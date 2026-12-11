import FrameworkFuzz.NetCommon

namespace Fuzz.Net.Sender

open Std Server Server.Net Server.Wire Server.Node

unsafe def slowImpl (ms : Nat) (b : ByteArray) : ByteArray :=
  unsafeBaseIO do
    IO.sleep ms.toUInt32
    return b

@[implemented_by slowImpl]
opaque slow (ms : Nat) (b : ByteArray) : ByteArray

def sigsOf (seq : Nat) : List ByteArray := Id.run do
  let mut r : Rng := ⟨mixSeed 0x5151 seq⟩
  let (k, r1) := rngBelow r 4
  r := r1
  let mut out := []
  for _ in [0:k] do
    let (b, r2) := rngBytes r 64
    r := r2
    out := out ++ [b]
  return out

def uidSmall : Nat := 7
def uidBig : Nat := 8

def bigMsg (seq call : Nat) : ByteArray := Id.run do
  let r : Rng := ⟨mixSeed 0xB16 seq⟩
  let (payload, _) := rngBytes r (1 <<< 20)
  let mut m := "FZB1".toUTF8
  m := putU64 m uidBig
  m := putU64 m seq
  m := putU64 m call
  m := putU32 m payload.size
  m := m ++ payload
  return putU64 m (fnv m).toNat

def msgOf (uid seq call : Nat) : ByteArray :=
  if uid == uidBig then bigMsg seq call else mkMsg "FZB1" uid seq call

def frameOf (uid seq call : Nat) : ByteArray :=
  match encodeFrame { msg := msgOf uid seq call, sigs := sigsOf seq } with
  | .ok f => f
  | .error _ => .empty

inductive Beh where
  | normal (slowMs : Nat)
  | stall (after ms : Nat)
  | closeAfter (n : Nat)
  | noRead
  | partialNonce (k : Nat) (trickle : Bool)
  | noNonce
  | closeNow
  deriving Inhabited, Repr

def Beh.lossless : Beh → Bool
  | .normal _ | .stall .. => true
  | _ => false

structure Conn where
  idx : Nat
  fd : UInt32
  beh : Beh
  before : Nat
  acceptedAt : Nat
  helloOk : Bool := false
  lastSeq : Option Nat := none
  frames : Nat := 0
  ended : Bool := false
  deriving Inhabited

structure St where
  completed : Nat := 0
  conns : Array Conn := #[]
  received : Std.HashSet Nat := {}
  fails : Array String := #[]
  sentSinceUp : Nat := 0
  stop : Bool := false

structure It where
  seed0 : ByteArray
  lfd : UInt32
  mutex : BaseMutex
  st : IO.Ref St
  handlers : IO.Ref (Array (Task (Except IO.Error Unit)))

def It.locked {α} (it : It) (f : St → α × St) : IO α := do
  it.mutex.lock
  let r ← it.st.modifyGet f
  it.mutex.unlock
  return r

def It.get (it : It) : IO St := it.locked fun s => (s, s)

def It.fail (it : It) (msg : String) : IO Unit :=
  it.locked fun s => ((), { s with fails := s.fails.push msg })

def It.setConn (it : It) (i : Nat) (f : Conn → Conn) : IO Unit :=
  it.locked fun s => ((), { s with conns := s.conns.modify i f })

partial def readFrames (it : It) (i : Nat) (fd : UInt32) (beh : Beh)
    (before : Nat) : IO Unit := do
  let mut bytes := 0
  let mut stalled := false
  repeat
    if let .closeAfter n := beh then
      if bytes ≥ n then
        tcpShutdown fd
        return
    if let .stall after ms := beh then
      if !stalled && bytes ≥ after then
        stalled := true
        IO.sleep ms.toUInt32
    if let .normal ms := beh then
      if ms > 0 then IO.sleep ms.toUInt32
    let some hdr ← recvExact fd .empty 4 | return
    let size := getBE hdr 0 4
    if size > maxFrame then
      it.fail s!"conn {i}: a frame of {size} bytes"
      return
    let some body ← recvExact fd .empty size
      | it.fail s!"conn {i}: the connection ended inside a frame of {size} \
          bytes"
        return
    bytes := bytes + 4 + size
    match parseFrame body with
    | .error e =>
      it.fail s!"conn {i}: a frame that does not parse: {e}"
      return
    | .ok p =>
      let some (uid, seq, call) := readMsg "FZB1" p.msg
        | it.fail s!"conn {i}: a frame not sent: {showBytes p.msg}"
          return
      if hdr ++ body != frameOf uid seq call then
        it.fail s!"conn {i}: frame {seq} altered"
        return
      if call ≤ before then
        it.fail s!"conn {i}: seq {seq} of sendAll call {call}, which had \
          completed ({before} had) before the connection was accepted"
      let dup ← it.locked fun s =>
        let c := s.conns[i]!
        let bad := match c.lastSeq with
          | some l => if seq ≤ l then some s!"conn {i}: seq {seq} after {l}"
                      else none
          | none => none
        let bad := if s.received.contains seq then
            some s!"conn {i}: seq {seq} received twice" else bad
        (bad, { s with received := s.received.insert seq,
                       conns := s.conns.modify i fun c =>
                         { c with lastSeq := some seq, frames := c.frames + 1 } })
      if let some m := dup then it.fail m

def handle (it : It) (g : Gen) (i : Nat) (fd : UInt32) (beh : Beh)
    (before acceptedAt : Nat) : IO Unit := do
  let nonce ← IO.getRandomBytes 32
  if beh matches .closeNow then
    tcpShutdown fd
    return
  let full ← match beh with
    | .noNonce =>
      IO.sleep 2300
      pure none
    | .partialNonce k trickle =>
      let k := min k 31
      if k > 0 then discard <| (tcpSend fd #[nonce.extract 0 k]).toBaseIO
      if trickle then
        IO.sleep (1800 + (← g.below 150)).toUInt32
        let mut sent := k
        let mut whole := none
        while sent < 32 do
          match ← (tcpSend fd #[nonce.extract sent (sent + 1)]).toBaseIO with
          | .ok () => pure ()
          | .error _ => break
          sent := sent + 1
          if sent == 32 then whole := some (← IO.monoMsNow)
          IO.sleep (← g.range 1 12).toUInt32
        pure whole
      else
        IO.sleep 2300
        pure none
    | _ =>
      discard <| (tcpSend fd #[nonce]).toBaseIO
      pure (some (← IO.monoMsNow))
  let some hdr ← recvExact fd .empty 4
    |
      if let some t := full then
        if t - acceptedAt < 300 then
          let s ← it.get
          unless s.stop do
            it.fail s!"conn {i} ({repr beh}): the whole nonce went at once, and \
              the dialer closed it without a hello"
      it.setConn i fun c => { c with ended := true }
      return
  if full.isNone then
    it.fail s!"conn {i} ({repr beh}): {showBytes hdr} from a dialer that never \
      got the whole nonce"
    return
  let want := hello it.seed0 0 1 nonce
  let some body ← recvExact fd .empty (getBE hdr 0 4 |>.min 4096)
    | it.setConn i fun c => { c with ended := true }
      return
  if hdr ++ body != want then
    it.fail s!"conn {i}: the hello is not node 0's over the nonce sent: \
      {showBytes (hdr ++ body)}"
    return
  it.locked fun s =>
    ((), { s with conns := s.conns.modify i fun c => { c with helloOk := true },
                  sentSinceUp := 0 })
  match beh with
  | .noRead =>
    discard <| waitFor 60000 (do
      let s ← it.get
      return s.stop || s.conns.size > i + 1) (every := 5)
    tcpShutdown fd
  | _ => readFrames it i fd beh before
  it.setConn i fun c => { c with ended := true }

def acceptLoop (it : It) (g : Gen) (plan : Array Beh) : IO Unit := do
  repeat
    let fd ← match ← (tcpAccept it.lfd).toBaseIO with
      | .ok fd => pure fd
      | .error _ => return
    let now ← IO.monoMsNow
    let (i, before, stop) ← it.locked fun s =>
      let i := s.conns.size
      let beh := plan[i]?.getD (.normal 0)
      ((i, s.completed, s.stop),
       { s with conns := s.conns.push { idx := i, fd, beh, before := s.completed,
                                        acceptedAt := now } })
    if stop then
      tcpShutdown fd
    let beh := plan[i]?.getD (.normal 0)
    let gh ← g.split
    let t ← spawn (handle it gh i fd beh before now)
    it.handlers.modify (·.push t)

initialize poolRef : IO.Ref (Option Procs.Pool) ← IO.mkRef none
initialize protoRef : IO.Ref (Option (Server.Queue (IO Unit))) ← IO.mkRef none

def onProtoThread (act : IO Unit) : IO (Task (Except IO.Error Unit)) := do
  let q ← match ← protoRef.get with
    | some q => pure q
    | none =>
      let q : Server.Queue (IO Unit) ← Server.Queue.new
      let _ ← spawn do
        repeat
          let .item job ← q.pop | break
          job
      protoRef.modify fun _ => (some q)
      pure q
  let done ← IO.Promise.new
  discard <| q.push (do
    let r ← act.toBaseIO
    done.resolve r)
  return done.result!
initialize churnRef : IO.Ref (Option (IO.Ref (Option String) × IO.Ref Nat)) ←
  IO.mkRef none
initialize iterNo : IO.Ref Nat ← IO.mkRef 0
initialize portRef : IO.Ref Nat ← IO.mkRef 0
initialize maxRss : IO.Ref Nat ← IO.mkRef 0

def pattern : ByteArray := ⟨(List.range 64).toArray.map fun i => (i * 37 + 11).toUInt8⟩

def startChurn : IO (IO.Ref (Option String) × IO.Ref Nat) := do
  if let some c ← churnRef.get then return c
  let port ← freePort 23500 23999
  let lfd ← tcpListen false loopback port.toUInt16 128
  let _ ← spawn do
    repeat
      let fd ← tcpAccept lfd
      discard <| (tcpSend fd #[pattern]).toBaseIO
      tcpClose fd
  let bad ← IO.mkRef none
  let count ← IO.mkRef 0
  let _ ← spawn do
    repeat
      match ← (tcpConnect false loopback port.toUInt16 1000).toBaseIO with
      | .error _ => IO.sleep 5
      | .ok fd =>
        let mut got := ByteArray.empty
        repeat
          match ← (tcpRecv fd .empty 0 128).toBaseIO with
          | .ok b => if b.size == 0 then break else got := got ++ b
          | .error _ => break
        tcpClose fd
        if got != pattern then
          bad.modify fun _ => (some s!"the churner's connection got {got.size} bytes, not \
            its 64: {showBytes got 64}")
        count.modify (· + 1)
        IO.sleep 1
  churnRef.modify fun _ => (some (bad, count))
  return (bad, count)

def getPool : IO Procs.Pool := do
  if let some p ← poolRef.get then return p
  let p ← Procs.Pool.new 2
  poolRef.modify fun _ => (some p)
  return p

def listenFresh : IO (String × UInt32) := do
  if (← portRef.get) == 0 then
    let p ← freePort 23500 23999
    portRef.modify fun _ => p
  let port ← portRef.get
  repeat
    let n ← iterNo.modifyGet fun n => (n, n + 1)
    let a := 1 + (n / 62500) % 250
    let b := (n / 250) % 250
    let c := 1 + n % 250
    let addr : ByteArray := ⟨#[127, a.toUInt8, b.toUInt8, c.toUInt8]⟩
    match ← (tcpListen false addr port.toUInt16 16).toBaseIO with
    | .ok fd => return (s!"127.{a}.{b}.{c}:{port}", fd)
    | .error _ => pure ()
  fail "unreachable"

def mkItems (g : Gen) (pool : Procs.Pool) (seq0 call n : Nat) (big : Bool) :
    IO (Array Outgoing) := do
  let mut out := #[]
  for k in [0:n] do
    let seq := seq0 + k
    let uid := if big then uidBig else uidSmall
    if !big && (← g.chance 1 3) then
      let mut sigs := []
      for b in sigsOf seq do
        let ms ← g.pick #[0, 0, 1, 3, 10]
        let ⟨p, _⟩ ← pool.start fun () => slow ms b
        sigs := sigs ++ [p]
      out := out.push (.pending (msgOf uid seq call) sigs)
    else
      out := out.push (.frame (frameOf uid seq call))
  return out

structure Calls where
  s : Sender
  eg : Option Egress := none
  pool : Procs.Pool
  it : It
  seq : IO.Ref Nat
  call : IO.Ref Nat

def Calls.flush (c : Calls) : BaseIO Unit :=
  match c.eg with
  | some eg => eg.flush
  | none => c.s.flush

def Calls.one (c : Calls) (g : Gen) (n : Nat) (big : Bool) : IO Unit := do
  let seq0 ← c.seq.modifyGet fun q => (q, q + n)
  let call ← c.call.modifyGet fun k => (k + 1, k + 1)
  let items ← mkItems g c.pool seq0 call n big
  let defer ← g.chance 1 2
  let t0 ← IO.monoNanosNow
  match c.eg with
  | some eg => eg.hand #[(0, items)]
  | none => c.s.sendAll items (defer := defer)
  let t1 ← IO.monoNanosNow
  if (t1 - t0) / 1000000 > 50 then
    c.it.fail s!"sendAll call {call} ({n} items) took {(t1 - t0) / 1000000} ms"
  let size := items.foldl (· + ·.size) 0
  c.it.locked fun st => ((), { st with
    completed := if c.eg.isSome then st.completed else call,
    sentSinceUp := st.sentSinceUp + size })
  if ← g.chance 2 3 then
    c.pool.flush
    let t2 ← IO.monoNanosNow
    c.flush
    if (← IO.monoNanosNow) - t2 > 50000000 then
      c.it.fail s!"flush after call {call} took over 50 ms"

def Conn.serving (c : Conn) : Bool :=
  c.helloOk && !c.ended && !(c.beh matches .noRead | .closeAfter _)

def iteration (g : Gen) (iter : Nat) : IO Unit := do
  let (churnBad, _) ← startChurn
  let pool ← getPool
  let (addr, lfd) ← listenFresh
  let seed0 ← IO.getRandomBytes 32
  let kind ← g.below 8
  let kind := match (← IO.getEnv "FUZZNET_KIND").bind String.toNat? with
    | some k => k
    | none => kind
  let mut plan : Array Beh := #[]
  if kind < 3 then
    plan := #[← g.pick #[.normal 0, .normal 0, .normal 1, .stall 1000 300,
      .stall 50000 1500]]
    if (← IO.getEnv "FUZZNET_PLAN") == some "normal" then plan := #[.normal 0]
  else if kind == 3 then
    plan := #[.noRead, .normal 0]
  else
    for _ in [0:← g.range 1 4] do
      let b ← match ← g.below 9 with
        | 0 => pure (.normal 0)
        | 1 => pure (.normal (← g.range 1 5))
        | 2 => pure (.stall (← g.size 100000) (← g.range 100 2500))
        | 3 => pure (.closeAfter (← g.size 100000))
        | 4 => pure (.partialNonce (← g.below 32) false)
        | 5 => pure (.partialNonce (← g.below 32) true)
        | 6 => pure (.partialNonce (← g.below 32) true)
        | 7 => pure .noNonce
        | _ => pure .closeNow
      plan := plan.push b
    plan := plan.push (.normal 0)
  let it : It := { seed0, lfd, mutex := ← BaseMutex.new, st := ← IO.mkRef {},
                   handlers := ← IO.mkRef #[] }
  let gAcc ← g.split
  let acc ← spawn (acceptLoop it gAcc plan)
  try
    let fd ← dial 0 addr ((← IO.monoMsNow) + 60000) (hello seed0 0 1)
    let s ← Sender.start 0 1 (some fd) addr (hello seed0 0 1)
    let eg ← if (← IO.getEnv "FUZZNET_EGRESS") == some "1" then
        some <$> Egress.start #[some s] else pure none
    let calls : Calls := { s, eg, pool, it, seq := ← IO.mkRef 1, call := ← IO.mkRef 0 }
    let gp ← g.split
    let rounds ← if kind == 3 then pure 100 else g.range 20 200
    let rounds := match (← IO.getEnv "FUZZNET_ROUNDS").bind String.toNat? with
      | some r => r
      | none => rounds
    let proto ← onProtoThread do
      for _ in [0:rounds] do
        let big := kind == 3
        let n ← if big then pure 1 else gp.range 1 8
        calls.one gp n big
        if !big && (← gp.chance 1 3) then IO.sleep (← gp.below 6).toUInt32
        if let some ms := (← IO.getEnv "FUZZNET_CALLSLEEP").bind String.toNat? then
          IO.sleep ms.toUInt32
      pool.flush
      calls.flush
    let bigDone ← IO.monoMsNow
    join proto
    let bigDone ← if kind == 3 then IO.monoMsNow else pure bigDone
    let deadline := (← IO.monoMsNow) + 20000
    repeat
      let st ← it.get
      if let some c := st.conns.back? then
        if c.serving && (kind != 3 || st.conns.size ≥ 2) then break
      calls.one gp (← gp.range 1 4) false
      if (← IO.monoMsNow) > deadline then
        fail s!"no serving connection 20 s after the last call: \
          {st.conns.size} accepted of {plan.size} planned, \
          {(st.conns.map fun c => (repr c.beh, c.helloOk, c.ended)).toList}, \
          fails {st.fails}"
      IO.sleep 5
    if kind == 3 then
      let st ← it.get
      check (st.conns.size ≥ 2) fun _ => "never dialed again over the bound"
      let t := st.conns[1]!.acceptedAt
      check (t ≤ bigDone + 10000) fun _ =>
        s!"dialed again {t - bigDone} ms after ~100 MiB to a peer not reading"
    IO.sleep 150
    let tail0 ← calls.seq.get
    for _ in [0:10] do
      calls.one g 2 false
    pool.flush
    calls.flush
    let tailEnd ← calls.seq.get
    let got ← waitFor 10000 (every := 5) do
      let st ← it.get
      return (List.range (tailEnd - tail0)).all fun k => st.received.contains (tail0 + k)
    let st ← it.get
    check got fun _ =>
      let missing := (List.range (tailEnd - tail0)).filter
        fun k => !st.received.contains (tail0 + k)
      s!"tail seqs {missing.map (· + tail0)} not received within 10 s \
        ({st.conns.size} connections, fails {st.fails})"
    if kind < 3 then
      let all ← waitFor 5000 (every := 5) do
        let st ← it.get
        return st.received.size == tailEnd - 1
      let st ← it.get
      check all fun _ =>
        s!"lossless: {st.received.size} of {tailEnd - 1} seqs received \
          ({st.conns.size} connections, {(st.conns.map (repr ·.beh)).toList})"
    s.mutex.lock
    let ss ← s.state.get
    s.mutex.unlock
    let hellos := (st.conns.filter (·.helloOk)).size
    check (ss.gen + 1 == hellos) fun _ =>
      s!"sender at generation {ss.gen}, {hellos} hellos received"
    check (ss.link matches .up _) fun _ => "sender's link not up at the end"
    let st ← it.get
    unless st.fails.isEmpty do fail s!"{st.fails.toList}"
    if let some m ← churnBad.get then fail m
    s.queue.close
    if let some eg := eg then eg.queue.close
    IO.sleep 20
    let rss ← rssMiB
    maxRss.modify (max rss)
    check (rss < 2048) fun _ => s!"resident memory {rss} MiB"
    if (← IO.getEnv "FUZZNET_RSS") == some "1" then
      eprintln s!"iteration {iter} kind {kind}: rss {rss} MiB, threads \
        {← threadCount}, fds {← fdCount}, conns {st.conns.size}"
  finally
    it.locked fun st => ((), { st with stop := true })
    tcpShutdown lfd
    discard <| IO.wait acc
    let st ← it.get
    for c in st.conns do tcpShutdown c.fd
    for t in ← it.handlers.get do discard <| IO.wait t
    for c in st.conns do tcpClose c.fd
    tcpClose lfd

def target : Target where
  name := "sender"
  doc := "outbound dial/Sender (writer thread, 64 MiB bound, redial, generations)"
  run := iteration
  iters := 100
  hang := 120

end Fuzz.Net.Sender

namespace Fuzz.Net.Sender

open Server Server.Net Server.Wire Server.Node

def spin (ms : Nat) : IO Unit := do
  let t := (← IO.monoMsNow) + ms
  let mut x : UInt64 := 1
  while (← IO.monoMsNow) < t do
    for _ in [0:10000] do x := x * 6364136223846793005 + 1
  if x == 0 then eprintln "."

def staleRun (g : Gen) (_ : Nat) : IO Unit := do
  let (churnBad, count) ← startChurn
  let (addr, lfd) ← listenFresh
  let seed0 ← IO.getRandomBytes 32
  let lis ← spawn do
    let fd ← tcpAccept lfd
    let k ← g.below 8
    if k > 0 then discard <| (tcpSend fd #[← IO.getRandomBytes k.toUSize]).toBaseIO
    IO.sleep (1985 - (← g.below 20)).toUInt32
    let mut sent := k
    let t := (← IO.monoMsNow) + 40
    while sent < 31 && (← IO.monoMsNow) < t do
      discard <| (tcpSend fd #[⟨#[7]⟩]).toBaseIO
      sent := sent + 1
      for _ in [0:← g.below 3000] do pure ()
    return fd
  let hogs ← (List.range 8).mapM fun _ => spawn do
    IO.sleep 1960
    spin 120
  let c0 ← count.get
  let r ← dialOnce 0 addr (hello seed0 0 1)
  let fd ← join lis
  for h in hogs do join h
  discard <| waitFor 200 (do return (← count.get) > c0 + 5)
  tcpClose fd
  tcpClose lfd
  if let .ok dfd := r then tcpClose dfd
  if let some m ← churnBad.get then fail m

def staleTarget : Target where
  name := "stale"
  doc := "dialOnce's nonce timeout: a stale readNonce task's recv on a reused fd"
  run := staleRun
  iters := 100
  hang := 30

end Fuzz.Net.Sender
