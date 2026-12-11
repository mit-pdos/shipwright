import Std.Async
import Std.Sync
import Std.Time
import Framework.Server.Flags
import Framework.Server.Net
import Framework.Server.Protocol
import Framework.NodeRuntime
import Framework.Std.DropLater

open Std Server.Net Server.Wire

namespace Server.Node

@[extern "livebft_persist"]
opaque persistRaw.{u} {α : Type u} (a : @& α) : BaseIO String

def persist.{u} {α : Type u} (on : Bool) (entry : Nat) (what : String)
    (a : @& α) : IO Unit := do
  if on then
    println s!"node{entry}: PERSIST {what}: {← persistRaw a}"

def delta : Nat := 250 * 1000 * 1000

def drainPerStep : USize := 2
def drainIdle : USize := 16

@[noinline] def future (res : Procs.Pending Bool) (_ : Unit) : Bool :=
  Procs.force res

structure Unsafe2014 where
  self : Nat
  keys : Array (UInt8 × ByteArray)
  replicas : Array Nat
  rsa : Option (Option Crypto.RsaKey × Array (Option Crypto.RsaKey)) := none
  acceptMacs : Bool := false
  digestMacs : Bool := false

def Unsafe2014.kind (msg : ByteArray) : Nat :=
  if msg[0]? == some 0 then
    if msg[1]? == some 3 then 0 else if msg[1]? == some 1 then 1 else 2
  else 2

def Unsafe2014.slotLayer? (msg : ByteArray) : Option UInt8 :=
  if msg[0]? == some 1 && msg[1]? == some 0 && msg[2]? == some 0 &&
      msg[3]? == some 0 then
    let i := StreamCodec.natEndIn msg 4 msg.size
    msg[StreamCodec.natEndIn msg i msg.size]?
  else none

def Unsafe2014.unvectored (u : Unsafe2014) (msg : ByteArray) : Bool :=
  u.acceptMacs && match slotLayer? msg with
    | some 0 | some 1 => true
    | _ => false

def Unsafe2014.kindOf (u : Unsafe2014) (msg : ByteArray) : Nat :=
  if kind msg == 2 && u.unvectored msg then 3 else kind msg

def linkStamp (i : Nat) : ByteArray := putU32 "LNK1".toUTF8 i

def linkStampSize : Nat := 8

def Unsafe2014.digested (u : Unsafe2014) (msg : ByteArray) : Bool :=
  u.digestMacs && slotLayer? msg == some 0

def digestInput (msg : ByteArray) : ByteArray := "PPD1".toUTF8 ++ Crypto.md5 msg

def Unsafe2014.macInput (u : Unsafe2014) (msg : ByteArray) : ByteArray :=
  if u.digested msg then digestInput msg else msg

def Unsafe2014.vector (u : Unsafe2014) (msg : ByteArray) : ByteArray :=
  let m := u.macInput msg
  u.replicas.foldl (init := .empty) fun acc r =>
    match u.keys[r]? with
    | some (_, key) => acc ++ Crypto.hmac 0 key m
    | none => acc

def Unsafe2014.sign (u : Unsafe2014) (msg : ByteArray) : ByteArray :=
  match u.kindOf msg with
  | 0 => .empty
  | 1 => match u.rsa with
    | some (some own, _) => Crypto.rsaSignSha1 own msg
    | _ => .empty
  | 3 => linkStamp u.self
  | _ => u.vector msg

def Unsafe2014.verify (u : Unsafe2014) (src : Nat) (msg sig : ByteArray) : Bool :=
  match u.kindOf msg with
  | 0 => true
  | 1 => match u.rsa with
    | some (_, pubs) => match pubs[src]? with
      | some (some pub) => Crypto.rsaVerifySha1 pub msg sig
      | _ => false
    | none => true
  | 3 => sig == linkStamp src
  | _ =>
    match u.replicas.idxOf? u.self, u.keys[src]? with
    | some p, some (_, key) =>
      sig.size == u.replicas.size * 16 &&
        sig.extract (p * 16) (p * 16 + 16) == Crypto.hmac 0 key (u.macInput msg)
    | _, _ => false

def Unsafe2014.check (u : Unsafe2014) : VerifyMemo.Check :=
  fun i msg sig => u.verify i msg sig

structure SelfPre (u : Unsafe2014) where
  i : Nat
  msg : ByteArray
  sig : ByteArray
  res : Bool
  sound : res = u.check i msg sig

def SelfPre.make (u : Unsafe2014) (i : Nat) (msg sig : ByteArray) : SelfPre u :=
  ⟨i, msg, sig, u.check i msg sig, rfl⟩

structure SelfPreQ where
  u : Unsafe2014
  q : Queue (Array (SelfPre u))

def ownVecMin : Nat := 4096

def digestTask (u : Unsafe2014) (msg : ByteArray) : Option (Task ByteArray) :=
  if u.digested msg then some (Task.spawn fun _ => digestInput msg) else none

def part (u : Unsafe2014) (msg : ByteArray) (d : Option (Task ByteArray)) (r : Nat) :
    Option (Task ByteArray) :=
  match u.keys[r]? with
  | some (_, key) => some (match d with
    | some t => t.map fun m => Crypto.hmac 0 key m
    | none => Task.spawn fun _ => Crypto.hmac 0 key msg)
  | none => none

theorem part_get (u : Unsafe2014) (msg : ByteArray) (r : Nat) :
    (part u msg (digestTask u msg) r).map Task.get =
      (u.keys[r]?).map fun k => Crypto.hmac 0 k.2 (u.macInput msg) := by
  unfold part digestTask Unsafe2014.macInput
  cases u.keys[r]? with
  | none => rfl
  | some k => by_cases h : u.digested msg <;> simp [h, Task.map, Task.spawn]

def joinParts (parts : Array (Option (Task ByteArray))) : ByteArray :=
  parts.foldl (init := .empty) fun acc o =>
    match o with
    | some t => acc ++ t.get
    | none => acc

theorem joinParts_eq (u : Unsafe2014) (msg : ByteArray) (sp : Option (Task ByteArray))
    (hs : sp = part u msg (digestTask u msg) u.self) :
    joinParts (u.replicas.map fun r =>
        if r = u.self then sp else part u msg (digestTask u msg) r) =
      u.vector msg := by
  subst hs
  have hf : (fun r => if r = u.self then part u msg (digestTask u msg) u.self
      else part u msg (digestTask u msg) r) = part u msg (digestTask u msg) := by
    funext r; split <;> simp_all
  rw [hf, joinParts, Array.foldl_map]
  unfold Unsafe2014.vector
  congr 1
  funext acc r
  have h := part_get u msg r
  generalize part u msg (digestTask u msg) r = o at h ⊢
  generalize u.keys[r]? = ko at h ⊢
  cases o <;> cases ko <;> simp_all

theorem sign_of_kind2 (u : Unsafe2014) (msg : ByteArray)
    (hk : u.kindOf msg = 2) : u.sign msg = u.vector msg := by
  unfold Unsafe2014.sign; rw [hk]; rfl

def sealedRes (u : Unsafe2014) (msg sig : ByteArray) (sp : Option (Task ByteArray)) :
    Bool :=
  match u.replicas.idxOf? u.self, sp with
  | some p, some t =>
    sig.size == u.replicas.size * 16 && sig.extract (p * 16) (p * 16 + 16) == t.get
  | _, _ => false

theorem sealedRes_eq (u : Unsafe2014) (msg sig : ByteArray) (sp : Option (Task ByteArray))
    (hk : u.kindOf msg = 2) (hs : sp = part u msg (digestTask u msg) u.self) :
    sealedRes u msg sig sp = u.check u.self msg sig := by
  subst hs
  have h := part_get u msg u.self
  unfold sealedRes Unsafe2014.check Unsafe2014.verify
  rw [hk]
  generalize part u msg (digestTask u msg) u.self = sp at h ⊢
  generalize u.keys[u.self]? = ko at h ⊢
  cases u.replicas.idxOf? u.self <;> cases sp <;> cases ko <;> simp_all

structure Seal (u : Unsafe2014) where
  msg : ByteArray
  hk : u.kindOf msg = 2
  sp : Option (Task ByteArray)
  hs : sp = part u msg (digestTask u msg) u.self
  parts : Array (Option (Task ByteArray))

structure LazyMac where
  u : Unsafe2014
  cache : IO.Ref (VerifyMemo.Cache Bool id u.check)
  lookups : IO.Ref Nat
  hits : IO.Ref Nat
  signs : IO.Ref Nat
  pre : Option (Queue (Array (SelfPre u))) := none
  prechecks : IO.Ref Nat
  par : Nat := 0
  seals : IO.Ref (Array (Seal u))
  sealed : IO.Ref Nat
  vectored : IO.Ref Nat
  stamped : IO.Ref Nat
  stampChecks : IO.Ref Nat
  stampFails : IO.Ref Nat

def LazyMac.new (u : Unsafe2014) (pre : Option (Queue (Array (SelfPre u))) := none)
    (par : Nat := 0) : BaseIO LazyMac := do
  return { u, cache := ← IO.mkRef {}, lookups := ← IO.mkRef 0,
           hits := ← IO.mkRef 0, signs := ← IO.mkRef 0, pre,
           prechecks := ← IO.mkRef 0, par, seals := ← IO.mkRef #[],
           sealed := ← IO.mkRef 0, vectored := ← IO.mkRef 0,
           stamped := ← IO.mkRef 0, stampChecks := ← IO.mkRef 0,
           stampFails := ← IO.mkRef 0 }

def LazyMac.drainSeals (L : LazyMac) : BaseIO Unit := do
  if L.par == 0 then return
  let ss ← L.seals.modifyGet fun a => (a, #[])
  if ss.isEmpty then return
  let mut keep := #[]
  for s in ss do
    let mut done := true
    for o in s.parts do
      if let some t := o then
        unless ← IO.hasFinished t do done := false; break
    if done then
      let sig := joinParts s.parts
      L.cache.modify (·.insert ⟨L.u.self, s.msg, sig, sealedRes L.u s.msg sig s.sp,
        sealedRes_eq L.u s.msg sig s.sp s.hk s.hs⟩)
      L.sealed.modify (· + 1)
    else keep := keep.push s
  unless keep.isEmpty do L.seals.modify (keep ++ ·)

def LazyMac.drain (L : LazyMac) : BaseIO Unit := do
  L.drainSeals
  let some q := L.pre | return
  repeat
    let some b ← q.tryPop | break
    L.prechecks.modify (· + b.size)
    L.cache.modify fun c => b.foldl (init := c) fun c p =>
      c.insert ⟨p.i, p.msg, p.sig, p.res, p.sound⟩

def LazyMac.sign (L : LazyMac) (msg : ByteArray) :
    BaseIO {p : Procs.Pending ByteArray // p.val = L.u.sign msg} := do
  let u := L.u
  let k := u.kindOf msg
  if k == 0 then return ⟨.ready (u.sign msg), rfl⟩
  if k == 3 then
    L.stamped.modify (· + 1)
    return ⟨.ready (u.sign msg), rfl⟩
  if k == 2 then L.vectored.modify (· + 1)
  L.signs.modify (· + 1)
  if hk : u.kindOf msg = 2 ∧ L.par > 0 ∧ msg.size ≥ L.par then
    let d := digestTask u msg
    let sp := part u msg d u.self
    let parts := u.replicas.map fun r => if r = u.self then sp else part u msg d r
    L.seals.modify (·.push ⟨msg, hk.1, sp, rfl, parts⟩)
    let ⟨slot, h⟩ ← Procs.Slot.new fun () => joinParts parts
    return ⟨.later slot, by
      simp only [Procs.Pending.val, h, u, parts, d]
      rw [joinParts_eq _ _ sp rfl, sign_of_kind2 _ _ hk.1]⟩
  let ⟨slot, h⟩ ← Procs.Slot.new fun () => u.sign msg
  return ⟨.later slot, by simp [Procs.Pending.val, h, u]⟩

def LazyMac.verify (L : LazyMac) (i : Nat) (msg sig : ByteArray) :
    BaseIO {b : Bool // b = L.u.check i msg sig} := do
  let k := L.u.kindOf msg
  if k == 0 || (k == 1 && L.u.rsa.isNone) then
    return ⟨L.u.check i msg sig, rfl⟩
  if k == 3 then
    let b := L.u.check i msg sig
    L.stampChecks.modify (· + 1)
    unless b do L.stampFails.modify (· + 1)
    return ⟨b, rfl⟩
  L.lookups.modify (· + 1)
  let hit ← L.cache.modifyGet fun c0 =>
    match hl : c0.lookup i msg sig with
    | (some r, c) =>
      (some (⟨r, VerifyMemo.Cache.lookup_sound _ (by rw [hl])⟩ :
        {b : Bool // id b = L.u.check i msg sig}), c)
    | (none, c) => (none, c)
  if let some ⟨r, hr⟩ := hit then
    L.hits.modify (· + 1)
    return ⟨r, hr⟩
  let b := L.u.check i msg sig
  L.cache.modify (·.insert ⟨i, msg, sig, b, rfl⟩)
  return ⟨b, rfl⟩

def LazyMac.report (L : LazyMac) (id : Nat) : BaseIO Unit := do
  let n ← L.lookups.get
  let h ← L.hits.get
  let pct := if n == 0 then 0 else h * 1000 / n
  IO.eprintln s!"node{id}: LAZYMAC: {← L.signs.get} lazy signatures; verify memo \
    {h}/{n} hits ({pct / 10}.{pct % 10}%)" |>.catchExceptions fun _ => pure ()
  if L.u.acceptMacs then
    IO.eprintln s!"node{id}: ACCEPTMAC: {← L.vectored.get} statements signed \
      with a MAC vector, {← L.stamped.get} with a link stamp (unvectored); \
      {← L.stampChecks.get} stamps checked, {← L.stampFails.get} refused"
      |>.catchExceptions fun _ => pure ()
  if L.par > 0 then
    IO.eprintln s!"node{id}: OWNVEC: {← L.sealed.get} own statements' entries \
      sealed; {(← L.seals.get).size} pending" |>.catchExceptions fun _ => pure ()
  if L.pre.isSome then
    IO.eprintln s!"node{id}: MD5V: {← L.prechecks.get} own statements checked \
      by the loopback thread" |>.catchExceptions fun _ => pure ()

unsafe def LazyMac.signImpl (L : LazyMac) (msg : ByteArray) :
    Procs.Pending ByteArray :=
  unsafeBaseIO do return (← L.sign msg).1

unsafe def LazyMac.verifyImpl (L : LazyMac) (i : Nat) (msg sig : ByteArray) :
    Bool :=
  unsafeBaseIO do return (← L.verify i msg sig).1

@[implemented_by LazyMac.signImpl]
opaque LazyMac.signPure (L : LazyMac) (msg : ByteArray) : Procs.Pending ByteArray

@[implemented_by LazyMac.verifyImpl]
opaque LazyMac.verifyPure (L : LazyMac) (i : Nat) (msg sig : ByteArray) : Bool

@[noinline] def LazyMac.future (b : Bool) (_ : Unit) : Bool := b

theorem Unsafe2014.check_req {u : Unsafe2014} {i : Nat} {msg sig : ByteArray}
    {own : Option Crypto.RsaKey} {pubs : Array (Option Crypto.RsaKey)}
    {pub : Crypto.RsaKey} (hk : u.kindOf msg = 1)
    (hr : u.rsa = some (own, pubs)) (hp : pubs[i]? = some (some pub)) :
    u.check i msg sig = Crypto.rsaVerifySha1 pub msg sig := by
  simp [Unsafe2014.check, Unsafe2014.verify, hk, hr, hp]

def Unsafe2014.reqKey? (u : Unsafe2014) (i : Nat) (msg : ByteArray) :
    Option {pub : Crypto.RsaKey // ∀ sig, u.check i msg sig =
      Crypto.rsaVerifySha1 pub msg sig} :=
  if hk : u.kindOf msg = 1 then
    match hr : u.rsa with
    | some (_, pubs) =>
      match hp : pubs[i]? with
      | some (some pub) => some ⟨pub, fun _ => Unsafe2014.check_req hk hr hp⟩
      | _ => none
    | none => none
  else none

def RsaRing.start (u : Unsafe2014) (ingress : Bool) (i : Nat)
    (msg sig : ByteArray) :
    BaseIO (Option {p : Procs.Pending Bool // p.val = u.check i msg sig}) := do
  match u.reqKey? i msg with
  | some ⟨pub, h⟩ =>
    let job ← Procs.Ring.rsaVerify pub msg sig ingress
    return some ⟨.ring (fun () => Crypto.rsaVerifySha1 pub msg sig) job
      Procs.Ring.getBool, by simp [Procs.Pending.val, h]⟩
  | none => return none

structure Precheck (u : Unsafe2014) where
  i : Nat
  msg : ByteArray
  sig : ByteArray
  res : Procs.Pending Bool
  sound : res.val = u.check i msg sig

structure RsaRing where
  u : Unsafe2014
  cache : IO.Ref (VerifyMemo.Cache (Procs.Pending Bool) Procs.Pending.val u.check)
  pre : Option (Queue (Array (Precheck u)))
  lookups : IO.Ref Nat
  hits : IO.Ref Nat
  started : IO.Ref Nat
  prechecks : IO.Ref Nat

def RsaRing.new (u : Unsafe2014) (pre : Option (Queue (Array (Precheck u)))) :
    BaseIO RsaRing := do
  return { u, cache := ← IO.mkRef {}, pre, lookups := ← IO.mkRef 0,
           hits := ← IO.mkRef 0, started := ← IO.mkRef 0,
           prechecks := ← IO.mkRef 0 }

@[inline] def RsaRing.handles (R : RsaRing) (msg : ByteArray) : Bool :=
  Unsafe2014.kind msg == 1 && R.u.rsa.isSome

def RsaRing.verify (R : RsaRing) (i : Nat) (msg sig : ByteArray) :
    BaseIO {p : Procs.Pending Bool // p.val = R.u.check i msg sig} := do
  R.lookups.modify (· + 1)
  let hit ← R.cache.modifyGet fun c0 =>
    match hl : c0.lookup i msg sig with
    | (some r, c) =>
      (some (⟨r, VerifyMemo.Cache.lookup_sound _ (by rw [hl])⟩ :
        {p : Procs.Pending Bool // p.val = R.u.check i msg sig}), c)
    | (none, c) => (none, c)
  if let some r := hit then
    R.hits.modify (· + 1)
    return r
  match ← RsaRing.start R.u false i msg sig with
  | some ⟨p, hp⟩ =>
    R.started.modify (· + 1)
    R.cache.modify (·.insert ⟨i, msg, sig, p, hp⟩)
    return ⟨p, hp⟩
  | none => return ⟨.ready (R.u.check i msg sig), rfl⟩

def RsaRing.drain (R : RsaRing) : BaseIO Unit := do
  let some q := R.pre | return
  repeat
    let some b ← q.tryPop | break
    R.prechecks.modify (· + b.size)
    R.cache.modify fun c => b.foldl (init := c) fun c p =>
      c.insert ⟨p.i, p.msg, p.sig, p.res, p.sound⟩

def RsaRing.report (R : RsaRing) (id : Nat) : BaseIO Unit := do
  let n ← R.lookups.get
  let h ← R.hits.get
  let pct := if n == 0 then 0 else h * 1000 / n
  IO.eprintln s!"node{id}: RSARING: request memo {h}/{n} hits \
    ({pct / 10}.{pct % 10}%); {← R.started.get} checks queued by the protocol \
    thread, {← R.prechecks.get} by the ingress thread"
    |>.catchExceptions fun _ => pure ()

unsafe def RsaRing.verifyImpl (R : RsaRing) (i : Nat) (msg sig : ByteArray) :
    Procs.Pending Bool :=
  unsafeBaseIO do return (← R.verify i msg sig).1

@[implemented_by RsaRing.verifyImpl]
opaque RsaRing.verifyPure (R : RsaRing) (i : Nat) (msg sig : ByteArray) :
    Procs.Pending Bool

def procedures (procs : Procs.Procs)
    (keyIds : Std.HashMap Runtime.PublicKey Nat)
    (clock : Nat)
    (u2014 : Option Unsafe2014 := none)
    (lazyMac : Option LazyMac := none)
    (rsaRing : Option RsaRing := none) :
    Procedures where
  sign msg := if let some L := lazyMac then L.signPure msg else
    if let some u := u2014 then .ready (u.sign msg) else
    Procs.signPure procs msg
  verify pk msg sig := match keyIds[pk]? with
    | some i =>
      if let some R := rsaRing.filter (·.handles msg) then
        Runtime.Future.of (future (R.verifyPure i msg sig)) else
      if let some L := lazyMac then Runtime.Future.of (LazyMac.future (L.verifyPure i msg sig)) else
      if let some u := u2014 then Runtime.Future.const (u.verify i msg sig) else
      Runtime.Future.of (future (Procs.verifyPure procs i msg sig))
    | none => Runtime.Future.const false
  hash msg := if u2014.isSome then Crypto.md5 msg else Crypto.sha512 msg
  clock _ := clock

def inboxCapacity : Nat := 4096

structure Load (In : Type) where
  waker : Waker
  own : Queue In
  taken : Queue Unit
  offering : BaseMutex

def Load.offer {In} (l : Load In) (op : In) : IO Bool := do
  l.offering.lock
  try
    unless ← l.own.push op do return false
    l.waker.wake
    match ← l.taken.pop with
    | .item () => return true
    | _ => return false
  finally
    l.offering.unlock

def showNs (ns : Nat) : String :=
  let s := ns / 1000000000
  let frac := ns % 1000000000
  if frac ==
    0 then s!"{s}s" else s!"{s}.{(toString (frac + 1000000000)).drop 1}s"

inductive Sel (In : Type) where
  | load (op : In)
  | tick
  | msg (tx : Packet)
  | quit

structure Env (In : Type) where
  id : Nat
  entry : Nat
  keyIds : Std.HashMap Runtime.PublicKey Nat
  addrIds : Std.HashMap Runtime.Address Nat
  chatty : Bool
  procs : Procs.Procs
  inbox : Queue Packet
  waker : Waker
  own : Queue In
  loopback : Option (Queue Transmission)
  senders : Array (Option Sender)
  egress : Option Egress
  macKeys : Option (Array (UInt8 × ByteArray)) := none
  u2014 : Option Unsafe2014 := none
  quietNoConn : Bool := false
  taken : Queue Unit
  lastTick : IO.Ref Nat
  start : Nat
  prof : Option Prof.Profiler
  num : Nat
  admitted : IO.Ref (Std.HashMap UInt32 Nat)
  ingressQ : Option (Queue (Array Packet)) := none
  spinNs : Nat := 0
  lazyMac : Option LazyMac := none
  rsaRing : Option RsaRing := none

structure LoopState (Node DState : Type) where
  node : Node
  clock : Nat
  dstate : DState
  lastTick : Nat
  watched : List (String × Nat) := []
  tookLoad : Bool := false
  reader : Reader

def readySigs : List (Procs.Pending ByteArray) → Option (List ByteArray)
  | [] => some []
  | .ready s :: rest => (s :: ·) <$> readySigs rest
  | .later _ :: _ => none
  | .ring .. :: _ => none

def deliver {In} (env : Env In) (txs : List Transmission) : IO Unit := do
  let mut batches : Array (Array Outgoing) := #[]
  let mut mine : Array Transmission := #[]
  for tx in txs do
    let some dest := env.addrIds[tx.dest]? | do
      println s!"note: dropped msg to {tx.dest}: no such node"
    if dest == env.id then
      match env.loopback with
      | some _ => mine := mine.push tx
      | none =>
        let sigs ← tx.sigs.mapM (·.wait)
        discard <| env.inbox.push { msg := tx.msg, sigs } (bounded := false)
    else if h : dest < env.senders.size then
      match env.senders[dest] with
      | none =>
        unless env.quietNoConn do
          println s!"note: dropped msg to dest {dest}: no connection"
      | some snd =>
        let item : Except String Outgoing :=
          if env.egress.isSome then .ok (.pending tx.msg tx.sigs) else
          match readySigs tx.sigs with
          | none => .ok (.pending tx.msg tx.sigs)
          | some sigs => Outgoing.frame <$> macFrame snd.mac tx.msg sigs
        match item with
        | .error e => println s!"note: dropped msg to dest {dest}: {e}"
        | .ok item =>
          if batches.isEmpty then
            batches := Array.replicate env.senders.size #[]
          batches := batches.modify dest (·.push item)
    else
      println s!"note: dropped msg to dest {dest} >= {env.senders.size}"
  if let some lb := env.loopback then discard <| lb.pushAll mine (defer := true)
  if let some eg := env.egress then
    let mut handed := #[]
    for h : i in [0:batches.size] do
      let b := batches[i]
      if b.isEmpty then continue
      handed := handed.push (i, b)
    eg.hand handed
    return
  for h : i in [0:batches.size] do
    let b := batches[i]
    if b.isEmpty then continue
    if let some (some s) := env.senders[i]? then s.sendAll b (defer := true)

def wakeHelpers {In} (env : Env In) : BaseIO Unit := do
  env.procs.pool.flush
  if let some lb := env.loopback then lb.flush
  if let some eg := env.egress then
    eg.flush
    return
  for s in env.senders do
    if let some s := s then s.flush

def startLoopback (inbox : Queue Packet) (waker : Waker)
    (pre : Option SelfPreQ := none) (sealMin : Nat := 0) : IO (Queue Transmission) := do
  let q ← Queue.new
  let _ ← IO.asTask (prio := .dedicated) do
    Prof.setThreadName "loopback"
    repeat
      let .item tx ← q.pop | return
      let sigs ← tx.sigs.mapM (·.wait)
      if let some p := pre then
        if p.u.kindOf tx.msg == 2 && !(sealMin > 0 && tx.msg.size ≥ sealMin) then
          let a := sigs.foldl (init := #[]) fun a s =>
            a.push (SelfPre.make p.u p.u.self tx.msg s)
          discard <| p.q.push a (bounded := false)
      unless ← inbox.push { msg := tx.msg, sigs } do return
      waker.wake
  return q

def startTicker (waker : Waker) (lastTick : IO.Ref Nat) : IO Unit := do
  let _ ← IO.asTask (prio := .dedicated) do
    Prof.setThreadName "ticker"
    let mut floor := 0
    repeat
      let due := max floor ((← lastTick.get) + delta)
      let now ← IO.monoNanosNow
      if now < due then
        IO.sleep ((due - now + 999999) / 1000000).toUInt32
      else
        waker.wake
        floor := now + delta
  return ()

def helloMagic : ByteArray := "livebft-hello-1".toUTF8

def helloMsg (src dest : Nat) (nonce : ByteArray) : ByteArray :=
  putU32 (putU32 helloMagic src) dest ++ nonce

def hello (seed : ByteArray) (src dest : Nat) (nonce : ByteArray) : ByteArray :=
  let msg := helloMsg src dest nonce
  match encodeFrame { msg, sigs := [Crypto.signMessage seed msg] } with
  | .ok f => f
  | .error _ => .empty

#guard 4 + (helloMsg 0 0 (.mk (.replicate 32 0))).size + 2 + 2 + 64 == helloSize

def greet {In} (env : Env In) (nonce : ByteArray) (tx : Packet) :
    Except String Nat := do
  unless helloMagic.size ≤ tx.msg.size &&
      tx.msg.extract 0 helloMagic.size == helloMagic do
    throw "first frame is not a hello"
  let src := getBE tx.msg helloMagic.size 4
  unless src < env.num && src != env.id do
    throw s!"hello from node {src}, which is not a peer"
  unless nonce.size == 32 && tx.msg == helloMsg src env.id nonce do
    throw s!"hello from node {src} not over this node and its nonce"
  match tx.sigs, env.procs.pubkeys[src]? with
  | [sig], some pub =>
    unless Procs.checkWith pub tx.msg sig do
      throw s!"hello from node {src} with a bad signature"
  | _, _ => throw s!"hello from node {src} without one signature"
  return src

def connOfNode (conns : Std.HashMap UInt32 Nat) (node : Nat) :
    Option UInt32 :=
  conns.fold (init := none) fun found cid n =>
    if found.isNone && n == node then some cid else found

def admitHello {In} (env : Env In) (r : Reader)
    (conns : Std.HashMap UInt32 Nat) (cid : UInt32) (conn : Conn)
    (tx : Packet) : IO (Reader × Std.HashMap UInt32 Nat) := do
  match greet env conn.nonce tx with
  | .error reason => return (← r.close cid reason, conns)
  | .ok node =>
    let mut r := r
    let mut conns := conns
    if let some ocid := connOfNode conns node then
      if let some o := r.conns[ocid]? then
        if o.seq > conn.seq then
          let reason := s!"node {node} has a newer connection, from {o.peer}"
          return (← r.close cid reason, conns)
      r ← r.close ocid s!"node {node} connected again, from {conn.peer}"
      conns := conns.erase ocid
    r := r.admit cid node
    return (r, conns.insert cid node)

def checkMac (keys : Array (UInt8 × ByteArray)) (node : Nat) (tx : Packet)
    (stamp : Bool := false) : Option Packet := do
  let (alg, key) ← keys[node]?
  let mac ← tx.sigs.getLast?
  let sigs := tx.sigs.dropLast
  if Crypto.hmac alg key (macInput tx.msg sigs) == mac then
    if stamp then
      some { tx with sigs := sigs.map fun s =>
        if s.size == linkStampSize then linkStamp node else s }
    else some { tx with sigs }
  else none

def gate {In} (env : Env In) (r : Reader) : IO Reader := do
  let mut r := r
  let mut conns ← env.admitted.modifyGet fun m => (m, {})
  let mut kept : Array (Packet × UInt32) := #[]
  for (tx, cid) in r.frames do
    if cid == selfConn then
      kept := kept.push (tx, cid)
    else if let some node := conns[cid]? then
      match env.macKeys with
      | none => kept := kept.push (tx, cid)
      | some keys =>
        match checkMac keys node tx (env.u2014.any (·.acceptMacs)) with
        | some tx' => kept := kept.push (tx', cid)
        | none => println s!"note: dropped a frame from node {node}: bad link MAC"
    else if let some conn := r.conns[cid]? then
      let (r', conns') ← admitHello env r conns cid conn tx
      r := r'
      conns := conns'
  for cid in r.dropped do
    conns := conns.erase cid
  env.admitted.set conns
  return { r with frames := kept, next := 0 }

structure Ingress where
  id : Nat
  num : Nat
  pubkeys : Array Crypto.PreparedKey
  macKeys : Option (Array (UInt8 × ByteArray))
  stamp : Bool := false

structure IngressPre where
  u : Unsafe2014
  pq : Queue (Array (Precheck u))

def requestOf? (msg : ByteArray) : Option (Nat × ByteArray) := Id.run do
  if msg.size < 3 || msg.get! 0 != 0 || msg.get! 1 != 0 then return none
  let mut src := 0
  let mut k := 2
  let mut shift := 1
  for _ in [0:4] do
    if k ≥ msg.size then return none
    let b := (msg.get! k).toNat
    src := src + (b % 128) * shift
    shift := shift * 128
    k := k + 1
    if b < 128 then return some (src, msg.extract k msg.size)
  return none

def IngressPre.precheck (p : IngressPre) (acc : IO.Ref (Array (Precheck p.u)))
    (tx : Packet) : BaseIO Unit := do
  let [sig] := tx.sigs | return
  let some (src, raw) := requestOf? tx.msg | return
  if let some ⟨res, sound⟩ ← RsaRing.start p.u true src raw sig then
    acc.modify (·.push ⟨src, raw, sig, res, sound⟩)

def greetI (ig : Ingress) (nonce : ByteArray) (tx : Packet) :
    Except String Nat := do
  unless helloMagic.size ≤ tx.msg.size &&
      tx.msg.extract 0 helloMagic.size == helloMagic do
    throw "first frame is not a hello"
  let src := getBE tx.msg helloMagic.size 4
  unless src < ig.num && src != ig.id do
    throw s!"hello from node {src}, which is not a peer"
  unless nonce.size == 32 && tx.msg == helloMsg src ig.id nonce do
    throw s!"hello from node {src} not over this node and its nonce"
  match tx.sigs, ig.pubkeys[src]? with
  | [sig], some pub =>
    unless Procs.checkWith pub tx.msg sig do
      throw s!"hello from node {src} with a bad signature"
  | _, _ => throw s!"hello from node {src} without one signature"
  return src

def admitHelloI (ig : Ingress) (r : Reader)
    (conns : Std.HashMap UInt32 Nat) (cid : UInt32) (conn : Conn)
    (tx : Packet) : IO (Reader × Std.HashMap UInt32 Nat) := do
  match greetI ig conn.nonce tx with
  | .error reason => return (← r.close cid reason, conns)
  | .ok node =>
    let mut r := r
    let mut conns := conns
    if let some ocid := connOfNode conns node then
      if let some o := r.conns[ocid]? then
        if o.seq > conn.seq then
          let reason := s!"node {node} has a newer connection, from {o.peer}"
          return (← r.close cid reason, conns)
      r ← r.close ocid s!"node {node} connected again, from {conn.peer}"
      conns := conns.erase ocid
    r := r.admit cid node
    return (r, conns.insert cid node)

def gateI (ig : Ingress) (r : Reader) (conns : Std.HashMap UInt32 Nat)
    (pre : Option (Packet → BaseIO Unit) := none) :
    IO (Array Packet × Reader × Std.HashMap UInt32 Nat) := do
  let mut r := r
  let mut conns := conns
  let mut kept : Array Packet := #[]
  for (tx, cid) in r.frames do
    if let some node := conns[cid]? then
      match ig.macKeys with
      | none => kept := kept.push tx
      | some keys =>
        match checkMac keys node tx ig.stamp with
        | some tx' =>
          kept := kept.push tx'
          if let some f := pre then f tx'
        | none => println s!"note: dropped a frame from node {node}: bad link MAC"
    else if let some conn := r.conns[cid]? then
      let (r', conns') ← admitHelloI ig r conns cid conn tx
      r := r'
      conns := conns'
  for cid in r.dropped do
    conns := conns.erase cid
  return (kept, { r with frames := #[], next := 0 }, conns)

partial def ingressLoop (ig : Ingress) (q : Queue (Array Packet)) (wake : Waker)
    (r : Reader) (conns : Std.HashMap UInt32 Nat)
    (pre : Option (IngressPre) := none) : IO Unit := do
  r.inb.waker.sleeping true
  let r ← r.poll (wait := true)
  r.inb.waker.sleeping false
  let (kept, r, conns) ← match pre with
    | none => gateI ig r conns
    | some p => do
      let acc ← IO.mkRef (#[] : Array (Precheck p.u))
      let res ← gateI ig r conns (some (p.precheck acc))
      let b ← acc.get
      if !b.isEmpty then
        discard <| p.pq.push b (bounded := false)
        Procs.Ring.flushIngress
      pure res
  if !kept.isEmpty then
    unless ← q.push kept do return
    wake.wake
  ingressLoop ig q wake r conns pre

partial def loop {Cfg In Obs} (proto : Protocol Cfg In Obs)
    (prof : Profile proto.Node)
    (drv : Driver Obs) (env : Env In)
    (st : LoopState proto.Node drv.State) : IO Unit := do
  let (sel, reader) ← next st.lastTick (!st.tookLoad) st.reader
  let (ev, op, tick) ← match sel with
    | .quit => return
    | .load op =>
      discard <| env.taken.push ()
      pure (Event.interrupt, some op, false)
    | .msg tx =>
      if env.chatty then println s!"<- {env.id} message {tx.msg.toList}"
      pure (Event.message tx.msg tx.sigs, none, false)
    | .tick => pure (Event.interrupt, none, true)
  let mut ev := ev
  let mut clock1 := st.clock
  let mut lastTick := st.lastTick
  if tick then
    let t ← IO.monoNanosNow
    lastTick := t
    env.lastTick.modify fun _ => t
    let offset := t - env.start
    if env.chatty then println s!"<- {env.id} timeout {showNs offset}"
    ev := Event.timeout offset
    clock1 := max clock1 offset
  let step := fun (_ : Unit) => proto.handle st.node
        (procedures env.procs env.keyIds clock1 env.u2014
          env.lazyMac env.rsaRing) op ev
  let (node', txs, obs) ← match env.prof with
    | none => IO.lazyPure step
    | some p => do
      let w0 ← IO.monoNanosNow
      let c0 ← Prof.threadCpuNs
      let h0 ← IO.getNumHeartbeats
      let r ← IO.lazyPure step
      let h1 ← IO.getNumHeartbeats
      let c1 ← Prof.threadCpuNs
      let w1 ← IO.monoNanosNow
      let kind := match sel, ev with
        | .msg tx, _ => Prof.kindOf prof.classify true false false tx.msg
        | _, .timeout _ => "timeout"
        | _, _ => Prof.kindOf prof.classify false false op.isSome .empty
      p.step kind (w1 - w0) (c1 - c0).toNat (h1 - h0) r.2.1.length
      p.sample w1 (drv.progress st.dstate) (fun () => Prof.footprint r.1)
        (fun () => prof.parts r.1)
      pure r
  env.procs.pool.flush
  deliver env txs
  discard <| drainGarbage drainPerStep
  let watched := prof.watch node'
  if watched != st.watched then
    for (name, v) in watched do
      let old := (st.watched.lookup name).map toString |>.getD "-"
      if old != toString v then event env.entry name s!"from={old} to={v}"
  let some dstate ← drv.observe st.dstate op.isSome obs | return
  loop proto prof drv env
    { node := node', clock := clock1, dstate, lastTick, watched,
      tookLoad := sel matches .load _, reader }
where
  next (lastTick : Nat) (ownFirst : Bool) (r : Reader) :
      IO (Sel In × Reader) := do
    if (← IO.monoNanosNow) - lastTick ≥ delta then return (.tick, r)
    if ← env.waker.closed then return (.quit, r)
    let mut r := r
    unless ownFirst do
      let (x, r') ← frame r
      r := r'
      if let some x := x then return (x, r)
    if let some op ← env.own.tryPop then return (.load op, r)
    let (x, r') ← frame r
    r := r'
    if let some x := x then return (x, r)
    if (← drainGarbage drainIdle) != 0 then return ← next lastTick ownFirst r
    if env.ingressQ.isSome && env.spinNs > 0 then
      let t0 ← IO.monoNanosNow
      repeat
        let (x, r') ← frame r
        r := r'
        if let some x := x then return (x, r)
        if (← IO.monoNanosNow) - t0 ≥ env.spinNs then break
    env.waker.sleeping true
    let (x, r') ← frame r
    r := r'
    if let some x := x then
      env.waker.sleeping false
      return (x, r)
    if r.woken then return ← next lastTick true r
    if let some op ← env.own.tryPop then
      env.waker.sleeping false
      return (.load op, r)
    if (← IO.monoNanosNow) - lastTick ≥ delta then
      env.waker.sleeping false
      return (.tick, r)
    if ← env.waker.closed then return (.quit, r)
    wakeHelpers env
    r ← match env.ingressQ with
      | none => gate env (← r.poll (wait := true))
      | some _ => r.poll (wait := true)
    env.waker.sleeping false
    next lastTick true r
  take (r : Reader) : Option (Sel In × Reader) := do
    let ((tx, _), r') ← r.take?
    return (.msg tx, r')
  frame (r : Reader) : IO (Option (Sel In) × Reader) := do
    if let some (x, r) := take r then return (some x, r)
    wakeHelpers env
    let mut mine := #[]
    repeat
      let some tx ← env.inbox.tryPop | break
      mine := mine.push tx
    if let some L := env.lazyMac then L.drain
    let r ← match env.ingressQ with
      | none => gate env (← r.poll (wait := false) mine)
      | some q => do
        let mut fs := mine.map (·, selfConn)
        repeat
          let some b ← q.tryPop | break
          for tx in b do fs := fs.push (tx, (0 : UInt32))
        if let some R := env.rsaRing then R.drain
        pure { r with frames := fs, next := 0, dropped := #[], woken := false }
    match take r with
    | some (x, r) => return (some x, r)
    | none => return (none, r)

def cluster (cfg : Flags.Config) :
    IO (Nat × Nat × Array String × (Inbound → IO Unit)) := do
  if cfg.id < 0 then
    println s!"id: {cfg.id}"
    die "missing/negative node ID!"
  let id := cfg.id.toNat
  if cfg.addrbook == "" then
    if cfg.port < 0 then
      println s!"port: {cfg.port}"
      die "missing/negative port number!"
    let num := cfg.num
    let port := cfg.port.toNat
    let addrbook := (List.range num).toArray.map fun i => s!":{port + i}"
    if id ≥ num then
      println s!"id: {id} *numNodes: {num}"
      die "ID out of range!"
    let addr := addrbook[id]!
    return (id, num, addrbook, fun inb => serve id addr addr inb)
  else
    let addrbook ← readAddrbook cfg.addrbook
    if cfg.set.contains "num" && cfg.num != addrbook.size then
      die s!"--num {cfg.num}, but {cfg.addrbook} lists {addrbook.size} nodes"
    let num := addrbook.size
    if id ≥ num then
      println s!"id: {id} *numNodes: {num}"
      die "ID out of range!"
    println s!"read {num} addresses from {cfg.addrbook}: [{"
        ".intercalate addrbook.toList}]"
    let port :=
        match splitHostPort
        addrbook[id]! with | .ok (_, p) => p | .error _ => ""
    return (id, num, addrbook, fun inb => serve id s!":{port}" s!":{port}" inb)

def readKeys (cfg : Flags.Config) (id num : Nat) :
    IO (ByteArray × Array ByteArray) := do
  if cfg.key == "" then
    die "--key FILE is required: this node's ed25519 seed, 32 bytes as 64 hex \
      characters (keygen writes one a node)"
  if cfg.pubkeys == "" then
    die "--pubkeys FILE is required: a JSON list of the nodes' public keys, 64 \
      hex characters each (keygen writes it as pub.json)"
  let keyText ← try IO.FS.readFile cfg.key catch e => die s!"key {cfg.key}: {e}"
  let some seed :=
      Crypto.ofHex? (String.ofList (keyText.toList.filter (!·.isWhitespace)))
    | die s!"key {cfg.key}: not 64 hex characters"
  unless seed.size == 32 do
    die s!"key {cfg.key}: {seed.size} bytes, not the 32 of an ed25519 seed"
  let pubText ← try IO.FS.readFile cfg.pubkeys
    catch e => die s!"pubkeys {cfg.pubkeys}: {e}"
  let entries ← match Lean.Json.parse pubText >>= (·.getArr?) with
    | .ok a => pure a
    | .error e => die s!"pubkeys {cfg.pubkeys}: not a JSON list: {e}"
  unless entries.size == num do
    die s!"pubkeys {cfg.pubkeys}: {entries.size} keys, but the cluster has \
      {num} nodes"
  let mut pubkeys : Array ByteArray := #[]
  for i in [0:entries.size] do
    let .ok str := entries[i]!.getStr?
      | die s!"pubkeys {cfg.pubkeys}: entry {i} is not a string"
    let some pub := Crypto.ofHex? str
      | die s!"pubkeys {cfg.pubkeys}: entry {i} is not 64 hex characters"
    unless pub.size == 32 do
      die s!"pubkeys {cfg.pubkeys}: entry {i} is {pub.size} bytes, not the 32 \
        of an ed25519 public key"
    if let some j := pubkeys.findIdx? (· == pub) then
      die s!"pubkeys {cfg.pubkeys}: entries {j} and {i} are the same key"
    pubkeys := pubkeys.push pub
  unless Crypto.ed25519PublicKey seed == pubkeys[id]! do
    die s!"key {cfg.key}: its public key is not entry {id} of {cfg.pubkeys}, \
      node {id}'s"
  return (seed, pubkeys)

def directory (addrbook : Array String) (pubkeys : Array ByteArray) :
    IO (Runtime.Directory.Indexed × Array ByteArray) := do
  let keys := pubkeys.map fun b => (⟨b⟩ : Runtime.PublicKey)
  let some dir := Runtime.Directory.Indexed.ofEntries? (keys.zip addrbook)
    | die "the address book repeats an address (or two of its entries share \
        a key, which readKeys refuses)"
  return (dir, dir.entries.map (·.1.bytes))

def idsBy {α : Type} [BEq α] [Hashable α] (dir : Runtime.Directory.Indexed)
    (f : Runtime.PublicKey × Runtime.Address → α) : Std.HashMap α Nat :=
  dir.entries.zipIdx.foldl (init := {}) fun m (e, i) => m.insert (f e) i

structure Keys where
  seed : ByteArray
  key : Runtime.PublicKey
  dir : Runtime.Directory.Indexed
  pubkeys : Array ByteArray

def keys (cfg : Flags.Config) (entry num : Nat) (addrbook : Array String) :
    IO Keys := do
  let (seed, entrykeys) ← readKeys cfg entry num
  println s!"node{entry}: key {cfg.key}; {num} public keys from {cfg.pubkeys}"
  let (dir, pubkeys) ← directory addrbook entrykeys
  return { seed, key := ⟨Crypto.ed25519PublicKey seed⟩, dir, pubkeys }

def replicaDirectory (cfg : Flags.Config) (ks : Keys) (num : Nat)
    (addrbook : Array String) : IO Runtime.Directory.Indexed := do
  let book := addrbook.extract 0 (num - cfg.clients)
  let some replicas := Runtime.Directory.Indexed.ofEntries?
      (ks.dir.entries.filter fun e => book.contains e.2)
    | die "the replicas' directory"
  return replicas

def unsafe2014Setup (cfg : Flags.Config) (id entry : Nat) (bookOrder : Array String)
    (dir : Runtime.Directory.Indexed) (isReplica : Nat → Bool) :
    IO Unsafe2014 := do
  let path (f : String) := System.FilePath.mk cfg.rsaDir / f
  let entryOf (i : Nat) : Nat :=
    match dir.entries[i]? with
    | some e => (bookOrder.idxOf? e.2).getD i
    | none => i
  let readJson (f : String) : IO (Array Lean.Json) := do
    let t ← try IO.FS.readFile (path f) catch e => die s!"--unsafe-macs: {path f}: {e}"
    match Lean.Json.parse t >>= (·.getArr?) with
    | .ok a => pure a
    | .error e => die s!"--unsafe-macs: {path f}: {e}"
  let hexAt (a : Array Lean.Json) (i : Nat) : Option ByteArray :=
    match a[i]? with
    | some j => (j.getStr?.toOption).bind Crypto.ofHex?
    | none => none
  let pubs ← readJson "rsapub.json"
  let dh ← readJson "dh.json"
  let own := entry
  let needPriv := isReplica id || cfg.unsafeRsaRequests
  let privDer ← if needPriv then
      try IO.FS.readBinFile (path s!"rsa{own}.der")
      catch e => die s!"--unsafe-macs: {path s!"rsa{own}.der"}: {e}"
    else pure .empty
  let n := dir.entries.size
  let mut keys : Array (UInt8 × ByteArray) := #[]
  for j in [0:n] do
    let ej := entryOf j
    if isReplica id && isReplica j then
      let some d := dh[ej]? | die s!"--unsafe-macs: no DH value for entry {ej}"
      let dpub := ((d.getObjValAs? String "pub").toOption).bind Crypto.ofHex?
      let dsig := ((d.getObjValAs? String "sig").toOption).bind Crypto.ofHex?
      let (some dpub, some dsig, some rpub) := (dpub, dsig, hexAt pubs ej)
        | die s!"--unsafe-macs: DH value or RSA key of entry {ej} missing"
      unless Crypto.rsaVerifySha1 (Crypto.rsaPub rpub) dpub dsig do
        die s!"--unsafe-macs: entry {ej} sent an invalid signature!"
      let secret := Crypto.dhSharedDec privDer dpub
      if secret.isEmpty then die s!"--unsafe-macs: DH with entry {ej} failed"
      keys := keys.push (0, if secret.size > 64 then Crypto.md5 secret else secret)
    else
      let (c, r) := if isReplica id then (ej, own) else (own, ej)
      keys := keys.push (1, s!"{c}:{r}".toUTF8)
  let rsa ← if cfg.unsafeRsaRequests then do
      let ownKey := if isReplica id then none else some (Crypto.rsaPriv privDer)
      if let some k := ownKey then
        unless Crypto.rsaValid k do die s!"--unsafe-rsa-requests: bad RSA key"
      let byId := (List.range n).toArray.map fun j =>
        (hexAt pubs (entryOf j)).map Crypto.rsaPub
      pure (some (ownKey, byId))
    else pure none
  let u : Unsafe2014 :=
    Unsafe2014.mk id keys ((List.range n).toArray.filter isReplica) rsa
      cfg.unsafeAcceptMacs
      cfg.unsafeDigestMacs
  if isReplica id then
    let m := "livebft-unsafe-macs-selftest".toUTF8
    let v := u.vector m
    let some p := u.replicas.idxOf? id | die "--unsafe-macs: self not a replica"
    let bad := v.set! (p * 16) (v.get! (p * 16) ^^^ 1)
    unless u.verify id m v && !u.verify id m .empty && !u.verify id m bad &&
        v.size == u.replicas.size * 16 do
      die s!"node{id}: --unsafe-macs self-test failed"
    if cfg.lazyMacs then
      let L ← LazyMac.new u
      let lv ← (← L.sign m).1.wait
      let m2 := "livebft-unsafe-macs-selftest!".toUTF8
      let mut ok := lv == v
      for _ in [0:2] do
        ok := ok && (← L.verify id m lv).1 && !(← L.verify id m bad).1 &&
          !(← L.verify id m2 lv).1 && !(← L.verify id m .empty).1
      unless ok && (← L.hits.get) == 2 do
        die s!"node{id}: --lazy-macs self-test failed"
      println s!"node{id}: LAZYMAC: --lazy-macs self-test ok"
    if u.acceptMacs then
      let other := (id + 1) % n
      let pp := ByteArray.mk #[1, 0, 0, 0, 3, 200, 1, 0, 7, 7]
      let pv := ByteArray.mk #[1, 0, 0, 0, 3, 200, 1, 1, 3, 9]
      let cv := ByteArray.mk #[1, 0, 0, 0, 3, 200, 1, 2, 3, 9]
      let vc := ByteArray.mk #[1, 0, 1, 3, 0, 9]
      unless u.kindOf pp == 3 && u.kindOf pv == 3 && u.kindOf cv == 2 &&
          u.kindOf vc == 2 && u.sign pv == linkStamp id && u.verify id pv (u.sign pv) &&
          !u.verify other pv (u.sign pv) && !u.verify id pv .empty &&
          u.verify id cv (u.sign cv) && !u.verify id cv (linkStamp id) do
        die s!"node{id}: --unsafe-accept-macs self-test failed"
      println s!"node{id}: ACCEPTMAC: --unsafe-accept-macs self-test ok"
    if u.digestMacs && !u.acceptMacs then
      let some p := u.replicas.idxOf? id | die "--unsafe-macs: self not a replica"
      let some (_, key) := u.keys[id]? | die "--unsafe-macs: no own key"
      let pp := ByteArray.mk #[1, 0, 0, 0, 3, 200, 1, 0, 7, 7]
      let pp2 := ByteArray.mk #[1, 0, 0, 0, 3, 200, 1, 0, 7, 8]
      let cv := ByteArray.mk #[1, 0, 0, 0, 3, 200, 1, 2, 3, 9]
      let vp := u.sign pp
      let vc := u.sign cv
      unless u.digested pp && !u.digested cv && !u.digested m &&
          (digestInput pp).size == 20 &&
          vp.extract (p * 16) (p * 16 + 16) == Crypto.hmac 0 key (digestInput pp) &&
          vc.extract (p * 16) (p * 16 + 16) == Crypto.hmac 0 key cv &&
          u.verify id pp vp && u.verify id cv vc && !u.verify id pp2 vp &&
          !u.verify id pp (u.sign pp2) do
        die s!"node{id}: --unsafe-digest-macs self-test failed"
      println s!"node{id}: DIGESTMAC: --unsafe-digest-macs self-test ok"
    println s!"node{id}: --unsafe-macs: {n} link keys, MAC vectors of \
      {u.replicas.size} HMAC-MD5 entries; self-test ok"
  return u

def runNode {Cfg In Obs : Type} (cfg : Flags.Config) (ks : Keys)
    (entry num : Nat) (addrbook : Array String) (listen : Inbound → IO Unit)
    (proto : Protocol Cfg In Obs) (pcfg : Cfg)
    (drv : Driver Obs) (stopped : IO Unit) (workload : Load In → IO (IO Unit))
    (profile : Profile proto.Node := {}) :
    IO Unit := do
  let persistOn := (← IO.getEnv "LIVEBFT_PERSIST") != some "0"
  persist persistOn entry "protocol" proto
  persist persistOn entry "configuration" pcfg
  persist persistOn entry "keys and directory" ks
  persist persistOn entry "address book" addrbook
  let { seed, key := mykey, dir, pubkeys } := ks
  let inbox : Queue Packet ← Queue.new (capacity := some inboxCapacity)
  let inb ← Inbound.new
  let waker := inb.waker
  let inbI ← if cfg.readers > 0 then Inbound.new else pure inb
  listen inbI
  let keyIds := idsBy dir (·.1)
  let addrIds := idsBy dir (·.2)
  let some id := keyIds[mykey]?
    | die s!"node{entry}: not in the directory"
  let bookOrder := addrbook
  let addrbook := dir.entries.map (·.2)
  println s!"node{entry}: id {id} in the directory"
  let paramset := proto.makeParameters pcfg
  let showP : Option proto.Params → String
    | some p => proto.showParams p
    | none => "None"
  let shown := dir.entries.toList.map fun e => showP (paramset e.1)
  println s!"[{", ".intercalate shown}]"
  for s in shown do
    println s
  let some params :=
      paramset mykey | die s!"node{id}: no parameters for this node"
  println s!"node{id}: sleeping for 2s before setup"
  IO.sleep 2000
  let deadline := (← IO.monoMsNow) + cfg.dialwait * 1000
  let replicas := cfg.replicaCount num
  let replicaBook := bookOrder.extract 0 replicas
  let isReplica (i : Nat) : Bool :=
    replicas == 0 || match dir.entries[i]? with
      | some e => replicaBook.contains e.2
      | none => false
  let unsafeMacs := cfg.unsafeMacs ||
    (← IO.getEnv "LIVEBFT_UNSAFE_MACS") == some "1"
  let u2014 ← if unsafeMacs then
      some <$> unsafe2014Setup cfg id entry bookOrder dir isReplica
    else pure none
  let macKeys := u2014.map (·.keys)
  persist persistOn id "id maps" (keyIds, addrIds)
  persist persistOn id "parameters" params
  if let some u := u2014 then persist persistOn id "link keys" u
  let mut senders : Array (Option Sender) := #[]
  for i in [0:addrbook.size] do
    if i == id || (cfg.sparseClients && !isReplica id && !isReplica i) then
      senders := senders.push none
      continue
    let addr := addrbook[i]!
    let c ← if !cfg.sparseClients || cfg.eagerDial || isReplica i then
        let c ← dial id addr deadline (hello seed id i)
        println s!"node{id}: successfully dialed {addr}"
        pure (some c)
      else pure none
    senders := senders.push (some (← Sender.start id i c addr (hello seed id i)
      (mac := macKeys.bind (·[i]?))))
  let egressPar := if cfg.ownvec ≥ 2 && cfg.lazyMacs && unsafeMacs then ownVecMin else 0
  let egress ← if (← IO.getEnv "LIVEBFT_EGRESS") == some "0" then pure none
    else some <$> Egress.start senders egressPar
  if unsafeMacs then
    println s!"node{id}: WARNING: --unsafe-macs (BFTSMART-COMPARE): \
      {Flags.unsafe2014Warning}; the view change may be UNSAFE (a MAC vector \
      can verify at some replicas and not at others; no view-change \
      acknowledgements)\
      {if cfg.unsafeRsaRequests then "; requests signed with SHA1withRSA-1024" else ""}"
  if unsafeMacs && cfg.unsafeAcceptMacs then
    println s!"node{id}: ACCEPTMAC: --unsafe-accept-macs (BFTSMART-COMPARE): \
      MAC vectors on commit votes, checkpoints, view change and new view only; \
      pre-prepares and prepares carry a link stamp, checked against the link's \
      peer where received directly, not in a forwarded certificate (UNSAFE)"
  else if cfg.unsafeAcceptMacs then
    println s!"node{id}: ACCEPTMAC: --unsafe-accept-macs ignored: needs --unsafe-macs"
  if unsafeMacs && cfg.unsafeDigestMacs then
    println s!"node{id}: DIGESTMAC: --unsafe-digest-macs (BFTSMART-COMPARE): \
      pre-prepares' MAC vector entries are HMAC-MD5 of \"PPD1\" and their MD5 \
      digest, not of their bytes (rests on MD5 collision resistance)\
      {if cfg.unsafeAcceptMacs then "; no effect with --unsafe-accept-macs" else ""}"
  else if cfg.unsafeDigestMacs then
    println s!"node{id}: DIGESTMAC: --unsafe-digest-macs ignored: needs --unsafe-macs"
  if cfg.sparseClients then
    println s!"node{id}: --sparse-clients: clients dial the replicas only \
      ({replicas} replicas)"
  println s!"node{id}: finished setup"
  event entry "setup-done" ""
  let taken ← Queue.new
  let own ← Queue.new
  let finish ← workload { waker, own, taken, offering := ← BaseMutex.new }
  IO.FS.createDirAll cfg.outdir
  IO.FS.writeFile (System.FilePath.mk cfg.outdir / s!"node{entry}.prof") ""
  let start ← IO.monoNanosNow
  if cfg.pool > 0 then
    println s!"node{id}: signing and verifying on a pool of {cfg.pool} threads"
  if cfg.pool > 0 && cfg.poolRing > 0 then
    println s!"node{id}: POOLRING: --pool-ring {cfg.poolRing}\
      {if cfg.poolRing ≥ 2 then s!" (C ring, workers spin {cfg.poolSpinUs} µs, \
        grace {cfg.poolGraceUs} µs, spinners {cfg.poolSpinners}, help {cfg.poolHelp}, eager wake {cfg.poolEagerWake})" else " (deferred wake)"}"
  let pool ← Procs.Pool.new cfg.pool cfg.poolRing cfg.poolSpinUs cfg.poolGraceUs
    cfg.poolSpinners (cfg.poolHelp > 0) (cfg.poolEagerWake > 0)
  let lazyMacs := cfg.lazyMacs && u2014.isSome
  let selfPre : Option SelfPreQ ← match u2014, cfg.selfPrecheck && lazyMacs with
    | some u, true => do pure (some { u, q := ← Queue.new })
    | _, _ => pure none
  if selfPre.isSome then
    println s!"node{id}: MD5V: --self-precheck: own statements' MACs checked \
      by the loopback thread"
  else if cfg.selfPrecheck then
    println s!"node{id}: MD5V: --self-precheck ignored: needs --unsafe-macs \
      --lazy-macs"
  let ownPar := if lazyMacs && cfg.ownvec > 0 then ownVecMin else 0
  if ownPar > 0 then
    println s!"node{id}: OWNVEC: --ownvec {cfg.ownvec}: vectors of statements of \
      {ownPar} bytes or more made as {u2014.map (·.replicas.size) |>.getD 0} HMACs in \
      parallel, own entry sealed{if cfg.ownvec ≥ 2 then "; their link MACs in parallel" else ""}"
  else if cfg.ownvec > 0 then
    println s!"node{id}: OWNVEC: --ownvec ignored: needs --unsafe-macs --lazy-macs"
  let loopback ← if cfg.pool > 0 || lazyMacs
      then some <$> startLoopback inbox waker selfPre ownPar else pure none
  if lazyMacs then
    println s!"node{id}: LAZYMAC: --lazy-macs: MAC vectors made by the egress \
      and loopback threads; verify memoized"
  else if cfg.lazyMacs then
    println s!"node{id}: LAZYMAC: --lazy-macs ignored: no --unsafe-macs"
  let rsaOk := u2014.any (·.rsa.isSome) && cfg.pool > 0 && cfg.poolRing ≥ 2
  let rsaMode : Nat := if cfg.rsaRing == 0 || !rsaOk then 0
    else if cfg.rsaRing ≥ 2 && cfg.readers > 0 then 2 else 1
  if rsaMode > 0 then
    println s!"node{id}: RSARING: --rsa-ring {rsaMode}: requests' SHA1withRSA \
      checks on the C ring{if rsaMode == 2 then ", started by the ingress thread as they arrive" else ", queued by the protocol thread"}; memoized"
  else if cfg.rsaRing > 0 then
    println s!"node{id}: RSARING: --rsa-ring ignored: needs --unsafe-macs \
      --unsafe-rsa-requests --pool N --pool-ring 2 or 3"
  if cfg.rsaRing ≥ 2 && rsaMode == 1 then
    println s!"node{id}: RSARING: --rsa-ring {cfg.rsaRing} without --readers: \
      as --rsa-ring 1"
  let rsaPre : Option IngressPre ← match u2014, rsaMode == 2 with
    | some u, true => do
      Procs.Ring.ingressOn
      pure (some { u, pq := ← Queue.new })
    | _, _ => pure none
  let rsaTest : Option (ByteArray × ByteArray) ← if rsaMode > 0 && isReplica id then do
      let der ← try IO.FS.readBinFile (System.FilePath.mk cfg.rsaDir / s!"rsa{entry}.der")
        catch e => die s!"--rsa-ring: {e}"
      let m := ByteArray.mk #[0, 1] ++ "livebft-rsa-ring-selftest".toUTF8
      pure (some (m, Crypto.rsaSignSha1 (Crypto.rsaPriv der) m))
    else pure none

  let prof ← if cfg.profile then
      some <$> Prof.Profiler.new cfg.outdir entry start profile.partNames
    else pure none
  let lastTick ← IO.mkRef start
  startTicker waker lastTick
  let ingressQ : Option (Queue (Array Packet)) ← if cfg.readers > 0 then
      some <$> Queue.new (capacity := some 4)
    else pure none
  if let some q := ingressQ then
    println s!"node{id}: LOOPMOVE: inbound connections read and gated on an \
      ingress thread"
    let _ ← IO.asTask (prio := .dedicated) do
      Prof.setThreadName "ingress"
      let r ← Reader.new id cfg.chatty inbI
      let r := if cfg.sparseClients then
          { r with maxPend := max maxPending (addrbook.size + 16) }
        else r
      let ig : Ingress := { id, num, macKeys, stamp := u2014.any (·.acceptMacs),
                            pubkeys := pubkeys.map Crypto.ed25519Prepare }
      try ingressLoop ig q waker r {} rsaPre
      catch e => println s!"node{id}: ingress thread: {e}"
  let loopDone ← IO.Promise.new
  let _ ← IO.asTask (prio := .dedicated) do
    Prof.setThreadName "protocol"
    try
      let procs ← Procs.Procs.new seed pubkeys pool
      let reader ← if ingressQ.isSome then
          Reader.new id cfg.chatty { accepted := ← Queue.new, waker }
        else Reader.new id cfg.chatty inb
      let reader := if cfg.sparseClients then
          { reader with maxPend := max maxPending (addrbook.size + 16) }
        else reader
      let env : Env In := {
        id, entry, keyIds, addrIds, chatty :=
            cfg.chatty, procs, inbox, waker, own,
        loopback,
        senders, egress, macKeys, u2014,
        quietNoConn := cfg.sparseClients, taken, lastTick, start, prof, num,
        admitted := ← IO.mkRef {}, ingressQ,
        spinNs := cfg.readersSpinUs * 1000,
        lazyMac := ← match selfPre with
          | some p => some <$> (LazyMac.new p.u (some p.q) ownPar : IO LazyMac)
          | none => if lazyMacs then u2014.mapM fun u => (LazyMac.new u none ownPar : IO LazyMac) else pure none,
        rsaRing := ← match rsaPre, u2014, decide (rsaMode > 0) with
          | some p, _, _ => some <$> RsaRing.new p.u (some p.pq)
          | none, some u, true => some <$> RsaRing.new u none
          | _, _, _ => pure none }
      if let some (m, sg) := rsaTest then
        if let some u := u2014 then
          let T ← RsaRing.new u none
          let bad := sg.set! 0 (sg.get! 0 ^^^ 1)
          let mut ok := true
          for _ in [0:2] do
            ok := ok && (← (← T.verify id m sg).1.wait)
            ok := ok && !(← (← T.verify id m bad).1.wait)
            ok := ok && !(← (← T.verify id m .empty).1.wait)
          unless ok && (← T.hits.get) == 3 && (← T.started.get) == 3 do
            die s!"node{id}: --rsa-ring self-test failed"
          println s!"node{id}: RSARING: --rsa-ring self-test ok"
      if ownPar > 0 && isReplica id then
        if let some u := u2014 then
          let m := ByteArray.mk #[0, 2] ++ ByteArray.mk (Array.replicate (ownPar + 100) 7)
          let T ← LazyMac.new u none ownPar
          let lv ← (← T.sign m).1.wait
          let v := u.vector m
          let k := (u.replicas.idxOf? u.self).getD 0 * 16
          let bad := if k < v.size then v.set! k (v.get! k ^^^ 1) else v
          T.drain
          let g ← T.verify u.self m lv
          let b ← T.verify u.self m bad
          unless lv == v && g.1 && !b.1 && (← T.hits.get) == 1 && (← T.sealed.get) == 1 do
            die s!"node{id}: --ownvec self-test failed"
          println s!"node{id}: OWNVEC: --ownvec self-test ok"
      if let some sp := selfPre then
        if isReplica id then
          let u := sp.u
          let m := ByteArray.mk #[0, 2] ++ "livebft-md5v-selftest".toUTF8
          let v := u.vector m
          let k := (u.replicas.idxOf? u.self).getD 0 * 16
          let bad := if k < v.size then v.set! k (v.get! k ^^^ 1) else v
          let q ← Queue.new
          let T ← LazyMac.new u (some q)
          discard <| q.push #[SelfPre.make u u.self m v, SelfPre.make u u.self m bad]
          T.drain
          let g ← T.verify u.self m v
          let b ← T.verify u.self m bad
          unless g.1 && !b.1 && (← T.hits.get) == 2 && (← T.prechecks.get) == 2 do
            die s!"node{id}: --self-precheck self-test failed"
          println s!"node{id}: MD5V: --self-precheck self-test ok"
      loop proto profile drv env
        { node := proto.init params, clock := 0, dstate := drv.init,
          lastTick := start, reader }
      if let some L := env.lazyMac then L.report entry
      if let some R := env.rsaRing then R.report entry
    finally
      stopped
      loopDone.resolve ()
  IO.sleep (cfg.timeout * 1000).toUInt32
  event entry "stopping" s!"after={cfg.timeout}s"
  println s!"node{id}: exiting given unconditional timeout after {cfg.timeout}s"
  own.close
  inbox.close
  waker.close
  taken.close
  finish
  IO.sleep 2000
  match prof with
  | some p =>
    let _ ← IO.waitAny
        [loopDone.result!, (← IO.sleep 1000 |>.asTask).map fun _ => ()]
    p.finish
  | none =>
    IO.FS.writeFile (System.FilePath.mk cfg.outdir / s!"heap{entry}.prof") ""
    IO.FS.writeFile (System.FilePath.mk cfg.outdir / s!"alloc{entry}.prof") ""
  (← IO.getStdout).flush
  IO.Process.exit 0

end Server.Node
