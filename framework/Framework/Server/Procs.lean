import Std.Data.HashMap
import Std.Sync
import Framework.Server.Crypto
import Framework.Server.Prof
import Framework.Server.Queue
import Framework.VerifyMemo

namespace Server.Procs

open Std

structure Slot (α : Type) where
  work : Unit → α
  taken : IO.Ref Bool
  value : IO.Promise α

def Slot.new {α} [Nonempty α] (work : Unit → α) :
    BaseIO {s : Slot α // s.work = work} := do
  return ⟨{ work, taken := ← IO.mkRef false, value := ← IO.Promise.new }, rfl⟩

opaque RingJobPointed : NonemptyType
def RingJob : Type := RingJobPointed.type
instance : Nonempty RingJob := RingJobPointed.property

namespace Ring
@[extern "livebft_ring_start"]
opaque start (threads spinUs graceUs spinners : UInt32) (help eager : Bool) :
    BaseIO Unit
@[extern "livebft_ring_verify"]
opaque verify (key : @& Crypto.PreparedKey) (msg sig : @& ByteArray) :
    BaseIO RingJob
@[extern "livebft_ring_sign"]
opaque sign (seed pub msg : @& ByteArray) (hash : Bool) : BaseIO RingJob
@[extern "livebft_ring_get_bool"]
opaque getBool (job : @& RingJob) : BaseIO Bool
@[extern "livebft_ring_get_bytes"]
opaque getBytes (job : @& RingJob) : BaseIO ByteArray
@[extern "livebft_ring_is_done"]
opaque isDone (job : @& RingJob) : BaseIO Bool
@[extern "livebft_ring_flush"]
opaque flush : BaseIO Unit
@[extern "livebft_ring_rsa_verify"]
opaque rsaVerify (key : @& Crypto.RsaKey) (msg sig : @& ByteArray)
    (ingress : Bool) : BaseIO RingJob
@[extern "livebft_ring_ingress_on"]
opaque ingressOn : BaseIO Unit
@[extern "livebft_ring_flush_ingress"]
opaque flushIngress : BaseIO Unit
@[extern "livebft_pool_mark_producer"]
opaque markProducer : BaseIO Unit
@[extern "livebft_pool_stats_on"]
opaque statsOn : BaseIO Bool
@[extern "livebft_pool_now_ns"]
opaque nowNs : BaseIO UInt64
@[extern "livebft_pool_lean_wait"]
opaque leanWait (ns : UInt64) : BaseIO Unit
@[extern "livebft_pool_lean_force"]
opaque leanForce (claim : Bool) : BaseIO Unit
end Ring

inductive Pending (α : Type) where
  | ready (value : α)
  | later (slot : Slot α)
  | ring (work : Unit → α) (job : RingJob) (get : RingJob → BaseIO α)

instance {α} [Inhabited α] : Inhabited (Pending α) := ⟨.ready default⟩

def Pending.val {α} : Pending α → α
  | .ready v => v
  | .later s => s.work ()
  | .ring w _ _ => w ()

def Slot.force {α} [Nonempty α] (s : Slot α) : BaseIO α := do
  let timed ← Ring.statsOn
  if ← s.taken.modifyGet fun t => (t, true) then
    if timed then Ring.leanForce false
    let t0 ← if timed then Ring.nowNs else pure 0
    let r ← IO.wait s.value.result?
    if timed then Ring.leanWait ((← Ring.nowNs) - t0)
    match r with
    | some v => return v
    | none => return s.work ()
  else
    if timed then Ring.leanForce true
    let v := s.work ()
    s.value.resolve v
    return v

def Pending.wait {α} [Nonempty α] : Pending α → BaseIO α
  | .ready v => pure v
  | .later s => s.force
  | .ring _ j g => g j

unsafe def Slot.peekImpl {α} (s : Slot α) :
    BaseIO (Option {v : α // v = s.work ()}) := do
  if ← IO.hasFinished s.value.result? then
    match s.value.result?.get with
    | some v => return some (unsafeCast v)
    | none => return none
  else return none

@[implemented_by Slot.peekImpl]
opaque Slot.peek {α} (s : Slot α) : BaseIO (Option {v : α // v = s.work ()}) :=
  pure none

unsafe def ringPeekImpl {α} (w : Unit → α) (j : RingJob)
    (g : RingJob → BaseIO α) : BaseIO (Option {v : α // v = w ()}) := do
  if ← Ring.isDone j then return some (unsafeCast (← g j))
  else return none

@[implemented_by ringPeekImpl]
opaque ringPeek {α} (w : Unit → α) (j : RingJob) (g : RingJob → BaseIO α) :
    BaseIO (Option {v : α // v = w ()}) := pure none

def Pending.peek {α} : (x : Pending α) → BaseIO (Option {v : α // v = x.val})
  | .ready v => pure (some ⟨v, rfl⟩)
  | .later s => s.peek
  | .ring w j g => ringPeek w j g

structure Jobs.State where
  jobs : Std.Queue (IO Unit) := .empty
  total : Nat := 0
  closed : Bool := false
  threads : Nat := 0
  parked : Nat := 0
  owed : Bool := false

def Jobs.State.wanted (st : Jobs.State) : Nat :=
  min st.parked (st.total - (st.threads - st.parked))

structure Jobs where
  mutex : BaseMutex
  ready : Condvar
  state : IO.Ref Jobs.State

namespace Jobs

def new (threads : Nat) : BaseIO Jobs := do
  return { mutex := ← BaseMutex.new, ready := ← Condvar.new,
           state := ← IO.mkRef { threads } }

private def wake (q : Jobs) (n parked : Nat) : BaseIO Unit := do
  if n == 0 then return
  if n ≥ parked then q.ready.notifyAll
  else
    for _ in [0:n] do q.ready.notifyOne

@[inline] private def pushed (st : State) (defer : Bool) :
    (Nat × Nat) × State :=
  if defer then ((0, 0), { st with owed := true })
  else ((st.wanted, st.parked), st)

def push (q : Jobs) (job : IO Unit) (defer := false) : BaseIO Unit := do
  q.mutex.lock
  let (n, parked) ← q.state.modifyGet fun st =>
    pushed { st with jobs := st.jobs.enqueue job, total := st.total + 1 } defer
  q.mutex.unlock
  q.wake n parked

def flush (q : Jobs) : BaseIO Unit := do
  q.mutex.lock
  let (n, parked) ← q.state.modifyGet fun st =>
    if st.owed then ((st.wanted, st.parked), { st with owed := false })
    else ((0, 0), st)
  q.mutex.unlock
  q.wake n parked

private partial def await (q : Jobs) : BaseIO Unit := do
  if ← q.state.modifyGet fun st => (st.total > 0 || st.closed, st) then return
  q.state.modify fun st => { st with parked := st.parked + 1 }
  q.ready.wait q.mutex
  q.state.modify fun st => { st with parked := st.parked - 1 }
  q.await

def pop (q : Jobs) : BaseIO (Option (IO Unit)) := do
  q.mutex.lock
  q.await
  let r ← q.state.modifyGet fun st =>
    if st.closed then (none, st)
    else match st.jobs.dequeue? with
      | some (job, jobs) => (some job, { st with jobs, total := st.total - 1 })
      | none => (none, st)
  q.mutex.unlock
  return r

end Jobs

structure Pool where
  jobs : Option Jobs
  mode : Nat := 0

def Pool.ring (pool : Pool) : Bool := pool.mode ≥ 2

def Pool.active (pool : Pool) : Bool := pool.jobs.isSome || pool.ring

def Pool.new (threads : Nat) (mode : Nat := 0) (spinUs : Nat := 0)
    (graceUs : Nat := 20) (spinners : Nat := 0) (help : Bool := true)
    (eager : Bool := true) : IO Pool := do
  if threads == 0 then return ⟨none, 0⟩
  if mode ≥ 2 then
    Ring.start threads.toUInt32 spinUs.toUInt32 graceUs.toUInt32
      spinners.toUInt32 help eager
    return ⟨none, mode⟩
  let jobs ← Jobs.new threads
  for _ in [0:threads] do
    let _ ← IO.asTask (prio := .dedicated) do
      Prof.setThreadName "pool"
      repeat
        let some job ← jobs.pop | break
        try job catch _ => pure ()
  return ⟨some jobs, mode⟩

def Pool.start {α} [Nonempty α] (pool : Pool) (work : Unit → α) :
    BaseIO {p : Pending α // p.val = work ()} := do
  let some jobs := pool.jobs | return ⟨.ready (work ()), rfl⟩
  let ⟨slot, h⟩ ← Slot.new work
  jobs.push (discard slot.force) (defer := pool.mode == 1)
  return ⟨.later slot, by simp [Pending.val, h]⟩

def Pool.flush (pool : Pool) : BaseIO Unit := do
  if let some jobs := pool.jobs then jobs.flush
  else if pool.ring then Ring.flush

structure Bytes where
  data : ByteArray

instance : BEq Bytes := ⟨fun a b => a.data == b.data⟩
instance : Hashable Bytes := ⟨fun a => hash a.data⟩

open VerifyMemo (Memo)

abbrev Keys := Array Crypto.PreparedKey

def checkWith (pub : Crypto.PreparedKey) (msg sig : ByteArray) : Bool :=
  sig.size == 64 && Crypto.ed25519VerifyPrepared pub (Crypto.sha512 msg) sig

def Pool.startCheck (pool : Pool) (pub : Crypto.PreparedKey)
    (msg sig : ByteArray) :
    BaseIO {p : Pending Bool // p.val = checkWith pub msg sig} := do
  if pool.ring then
    let job ← Ring.verify pub msg sig
    return ⟨.ring (fun () => checkWith pub msg sig) job Ring.getBool, rfl⟩
  pool.start fun () => checkWith pub msg sig

def Pool.startSign (pool : Pool) (seed pub d : ByteArray) :
    BaseIO {p : Pending ByteArray // p.val = Crypto.ed25519SignFast seed pub d} := do
  if pool.ring then
    let job ← Ring.sign seed pub d false
    return ⟨.ring (fun () => Crypto.ed25519SignFast seed pub d) job
      Ring.getBytes, rfl⟩
  pool.start fun () => Crypto.ed25519SignFast seed pub d

def Pool.startSignMsg (pool : Pool) (seed pub msg : ByteArray) :
    BaseIO {p : Pending ByteArray //
      p.val = Crypto.ed25519SignFast seed pub (Crypto.sha512 msg)} := do
  if pool.ring then
    let job ← Ring.sign seed pub msg true
    return ⟨.ring (fun () => Crypto.ed25519SignFast seed pub (Crypto.sha512 msg))
      job Ring.getBytes, rfl⟩
  pool.startSign seed pub (Crypto.sha512 msg)

def check (keys : Keys) : VerifyMemo.Check := fun i msg sig =>
  match keys[i]? with
  | some pub => checkWith pub msg sig
  | none => false

structure Signed (seed pub : ByteArray) where
  digest : ByteArray
  sig : Pending ByteArray
  sound : sig.val = Crypto.ed25519SignFast seed pub digest

structure Self (seed pub : ByteArray) (keys : Keys) where
  id : Nat
  key : keys[id]? = some (Crypto.ed25519Prepare pub)
  pub : pub = Crypto.ed25519PublicKey seed
  seed : seed.size = 32

def Self.find (seed : ByteArray) (raw : Array ByteArray) :
    Option (Self seed (Crypto.ed25519PublicKey seed)
      (raw.map Crypto.ed25519Prepare)) :=
  if hs : seed.size = 32 then
    (List.range raw.size).findSome? fun k =>
      match h : raw[k]? with
      | some x =>
        if hx : (x == Crypto.ed25519PublicKey seed) = true then
          some { id := k, pub := rfl, seed := hs,
                 key := (by simp [Array.getElem?_map, h,
                   VerifyMemo.bytes_eq_of_beq hx]) }
        else none
      | none => none
  else none

structure Unsealed (seed pub : ByteArray) where
  msg : ByteArray
  sig : Pending ByteArray
  sound : sig.val = Crypto.ed25519SignFast seed pub (Crypto.sha512 msg)

def unsealedMax : Nat := 64

structure Procs where
  seed : ByteArray
  pub : ByteArray
  pubkeys : Keys
  self : Option (Self seed pub pubkeys)
  pool : Pool
  signcache : IO.Ref (Memo Bytes (Signed seed pub))
  verifycache :
    IO.Ref (VerifyMemo.Cache (Pending Bool) Pending.val (check pubkeys))
  unsealed : IO.Ref (List (Unsealed seed pub))

def Procs.new (seed : ByteArray) (pubkeys : Array ByteArray) (pool : Pool) :
    IO Procs := do
  Ring.markProducer
  return { seed, pub := Crypto.ed25519PublicKey seed,
           pubkeys := pubkeys.map Crypto.ed25519Prepare,
           self := if pool.active then Self.find seed pubkeys else none,
           pool,
           signcache := ← IO.mkRef {}, verifycache := ← IO.mkRef {},
           unsealed := ← IO.mkRef [] }

theorem Self.check {seed pub : ByteArray} {keys : Keys}
    (me : Self seed pub keys)
    {msg d v : ByteArray} (hd : d = Crypto.sha512 msg)
    (hv : v = Crypto.ed25519SignFast seed pub d) : check keys me.id msg v =
      true := by
  obtain ⟨id, key, hpub, hseed⟩ := me
  subst hpub hd hv
  obtain ⟨h1, h2⟩ :=
      Crypto.ed25519SignFast_verifies seed (Crypto.sha512 msg) hseed
  simp [Procs.check, key, checkWith, h1, h2]

def Procs.selfEntry (p : Procs) (me : Self p.seed p.pub p.pubkeys)
    (u : Unsealed p.seed p.pub) (v : ByteArray) (hv : v = u.sig.val) :
    VerifyMemo.Entry (Pending Bool) Pending.val (check p.pubkeys) :=
  ⟨me.id, u.msg, v, .ready true, (me.check rfl (hv.trans u.sound)).symm⟩

def Procs.seal (p : Procs) (me : Self p.seed p.pub p.pubkeys) :
    BaseIO Unit := do
  let us ← p.unsealed.modifyGet fun l => (l, [])
  if us.isEmpty then return
  let mut keep := []
  for u in us do
    match ← u.sig.peek with
    | some ⟨v, hv⟩ => p.verifycache.modify (·.insert (p.selfEntry me u v hv))
    | none => keep := u :: keep
  p.unsealed.modify fun l => l ++ keep.reverse

def Procs.track (p : Procs) (u : Unsealed p.seed p.pub) : BaseIO Unit := do
  if let some me := p.self then
    match hx : u.sig with
    | .ready v =>
      p.verifycache.modify
        (·.insert (p.selfEntry me u v (by simp [hx, Pending.val])))
    | _ => p.unsealed.modify fun l => (u :: l).take unsealedMax

def Procs.sign (p : Procs) (msg : ByteArray) : IO (Pending ByteArray) := do
  if p.pool.mode ≥ 3 then
    let ⟨sig, h⟩ ← p.pool.startSignMsg p.seed p.pub msg
    p.track ⟨msg, sig, h⟩
    return sig
  let digest := Crypto.sha512 msg
  let key : Bytes := ⟨digest⟩
  let hit ← p.signcache.modifyGet fun m0 => m0.get? key
  if let some e := hit then return e.sig
  let seed := p.seed
  let pub := p.pub
  let ⟨sig, h⟩ ← p.pool.startSign seed pub digest
  let signed : Signed p.seed p.pub := ⟨digest, sig, h⟩
  p.signcache.modify (·.insert key signed)
  p.track ⟨msg, sig, h⟩
  return sig

def Procs.cached? (p : Procs) (i : Nat) (msg sig : ByteArray) : BaseIO
    (Option {r : Pending Bool // r.val = check p.pubkeys i msg sig}) := do
  p.verifycache.modifyGet fun c0 =>
    match hl : c0.lookup i msg sig with
    | (some r, c) => (some ⟨r, VerifyMemo.Cache.lookup_sound _ (by rw [hl])⟩, c)
    | (none, c) => (none, c)

def Procs.verify (p : Procs) (i : Nat) (msg sig : ByteArray) :
    BaseIO {r : Pending Bool // r.val = check p.pubkeys i msg sig} := do
  match hk : p.pubkeys[i]? with
  | none => return ⟨.ready false, by simp [Pending.val, check, hk]⟩
  | some pub =>
  if let some r ← p.cached? i msg sig then return r
  if let some me := p.self then
    if me.id == i && !(← p.unsealed.get).isEmpty then
      p.seal me
      if let some r ← p.cached? i msg sig then return r
  let ⟨res, hr⟩ ← p.pool.startCheck pub msg sig
  have h : res.val = check p.pubkeys i msg sig := by simp [hr, check, hk]
  p.verifycache.modify (·.insert ⟨i, msg, sig, res, h⟩)
  return ⟨res, h⟩

unsafe def signImpl (p : Procs) (msg : ByteArray) : Pending ByteArray :=
  unsafeBaseIO do
    match ← (p.sign msg).toBaseIO with
    | .ok s => pure s
    | .error _ => pure (.ready .empty)

unsafe def verifyImpl (p : Procs) (i : Nat) (msg sig : ByteArray) :
    Pending Bool :=
  unsafeBaseIO do return (← p.verify i msg sig).1

unsafe def forceImpl {α} [Nonempty α] [Inhabited α] (x : Pending α) : α :=
  match x with
  | .ready v => v
  | .later s => unsafeBaseIO s.force
  | .ring _ j g => unsafeBaseIO (g j)

@[implemented_by signImpl]
opaque signPure (p : Procs) (msg : ByteArray) : Pending ByteArray

@[implemented_by verifyImpl]
opaque verifyPure (p : Procs) (i : Nat) (msg sig : ByteArray) : Pending Bool

@[implemented_by forceImpl]
opaque force {α} [Nonempty α] [Inhabited α] (x : Pending α) : α

end Server.Procs
