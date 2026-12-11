import Std.Async
import Std.Time
import Std.Sync
import Lean.Data.Json
import Framework.Server.Procs
import Framework.Server.Wire

open Std Std.Async Std.Net

namespace Server.Net

open Server.Wire

def die {α} (msg : String) : IO α := do
  IO.eprintln s!"panic: {msg}"
  (← IO.getStderr).flush
  (← IO.getStdout).flush
  IO.Process.exit 1

def println (s : String) : IO Unit := do
  let o ← IO.getStdout
  o.putStrLn s
  o.flush

def wallNow : IO String := do
  let ts ← Std.Time.Timestamp.now
  let w := Std.Time.PlainDateTime.ofWallTime
    (Std.Time.WallTime.ofTimestamp ts Std.Time.TimeZone.UTC.offset)
  return s!"{w} +0000 UTC"

def event (id : Nat) (kind details : String) : IO Unit := do
  println s!"event {kind} @ {← wallNow}: node{id} {details}"

def inboundLogRate : Nat := 20

initialize inboundLogs : Array (IO.Ref (Nat × Nat × Nat)) ←
  #[0, 1].mapM fun _ => IO.mkRef (0, 0, 0)

def inboundLogged (id : Nat) (admitted : Bool) : IO Bool := do
  let some ref := inboundLogs[if admitted then 1 else 0]? | return true
  let now ← IO.monoMsNow
  let (ok, report) ← ref.modifyGet fun (w, n, sup) =>
    if now - w ≥ 1000 then ((true, sup), (now, 1, 0))
    else if n < inboundLogRate then ((true, 0), (w, n + 1, sup))
    else ((false, 0), (w, n, sup + 1))
  if report > 0 then
    event id "inbound-suppressed" s!"count={report} admitted={admitted} \
      reason=over {inboundLogRate} lines a second"
  return ok

def splitHostPort (s : String) : Except String (String × String) :=
  if s.startsWith "[" then
    match s.splitOn "]:" with
    | [h, p] => .ok ((h.drop 1).toString, p)
    | _ => .error s!"address {s}: missing port in address"
  else
    match s.splitOn ":" with
    | [h, p] => .ok (h, p)
    | [_] => .error s!"address {s}: missing port in address"
    | _ => .error s!"address {s}: too many colons in address"

def joinHostPort (h p : String) : String :=
  if h.contains ':' then s!"[{h}]:{p}" else s!"{h}:{p}"

def defaultBookPort : Nat := 9000

def readAddrbook (path : String) : IO (Array String) := do
  let data ← try IO.FS.readFile path catch e => die (toString e)
  let entries ← match Lean.Json.parse data >>= (·.getArr?) with
    | .ok a => pure a
    | .error e => die s!"addrbook {path}: not a JSON list: {e}"
  let mut book := #[]
  for i in [0:entries.size] do
    let entry := entries[i]!
    match entry.getStr? with
    | .ok addr =>
      if let .error e :=
          splitHostPort addr then die s!"addrbook {path}: entry {i}: {e}"
      book := book.push addr
    | .error _ =>
      let priv := (entry.getObjValAs? String "private_ip").toOption.getD ""
      if priv == "" then
        die
            s!"addrbook {path}: entry {i} is neither host:port nor a record with a private_ip"
      let port := (entry.getObjValAs? Nat "port").toOption.getD 0
      let port := if port == 0 then defaultBookPort else port
      book := book.push (joinHostPort priv (toString port))
  return book

def resolve (addr : String) (listen : Bool) : IO SocketAddress := do
  let (host, port) ← match splitHostPort addr with
    | .ok hp => pure hp
    | .error e => die e
  let some port := port.toNat? | die s!"address {addr}: bad port"
  let port := port.toUInt16
  if host == "" then
    let a :=
        if listen then IPv4Addr.ofParts 0 0 0 0 else IPv4Addr.ofParts 127 0 0 1
    return .v4 ⟨a, port⟩
  if let some a := IPv4Addr.ofString host then return .v4 ⟨a, port⟩
  if let some a := IPv6Addr.ofString host then return .v6 ⟨a, port⟩
  let addrs ← (DNS.getAddrInfo host "").block
  match addrs.find? (·.family == .ipv4) |>.orElse fun _ => addrs[0]? with
  | some (.v4 a) => return .v4 ⟨a, port⟩
  | some (.v6 a) => return .v6 ⟨a, port⟩
  | none => die s!"address {addr}: no such host"

@[extern "livebft_tcp_listen"]
opaque tcpListen (v6 : Bool) (addr : @& ByteArray) (port : UInt16)
    (backlog : UInt32) : IO UInt32
@[extern "livebft_tcp_accept"]
opaque tcpAccept (fd : UInt32) : IO UInt32
@[extern "livebft_tcp_connect"]
opaque tcpConnect (v6 : Bool) (addr : @& ByteArray) (port : UInt16)
    (timeoutMs : UInt32) : IO UInt32
@[extern "livebft_tcp_recv"]
opaque tcpRecv (fd : UInt32) (buf : ByteArray) (pos : USize) (max : USize) :
    IO ByteArray
@[extern "livebft_tcp_send"]
opaque tcpSend (fd : UInt32) (frames : @& Array ByteArray) : IO Unit
@[extern "livebft_tcp_send_nb"]
opaque tcpSendNb (fd : UInt32) (frames : @& Array ByteArray) : IO USize
@[extern "livebft_tx_new"]
opaque txNew : Unit → IO USize
@[extern "livebft_tx_send"]
opaque txSend (ring : USize) (fds : @& Array UInt32)
    (frames : @& Array (Array ByteArray)) : IO (Array UInt64)
@[extern "livebft_tcp_close"]
opaque tcpClose (fd : UInt32) : IO Unit
@[extern "livebft_tcp_shutdown"]
opaque tcpShutdown (fd : UInt32) : IO Unit
@[extern "livebft_tcp_peer"]
opaque tcpPeer (fd : UInt32) : IO String

def rawAddr : SocketAddress → Bool × ByteArray × UInt16
  | .v4 a => (false, ⟨a.addr.octets.toArray⟩, a.port)
  | .v6 a =>
    (true, ⟨a.addr.segments.toArray.flatMap fun (w : UInt16) =>
        #[(w >>> 8).toUInt8, w.toUInt8]⟩, a.port)

@[extern "livebft_waker_new"]
opaque wakerNew : Unit → IO USize
@[extern "livebft_waker_wake"]
opaque wakerWake (w : USize) : IO Unit
@[extern "livebft_waker_sleeping"]
opaque wakerSleeping (w : USize) (on : Bool) : IO Unit
@[extern "livebft_waker_close"]
opaque wakerClose (w : USize) : IO Unit
@[extern "livebft_waker_closed"]
opaque wakerClosed (w : USize) : IO Bool
@[extern "livebft_rx_new"]
opaque rxNew (w : USize) : IO USize
@[extern "livebft_rx_add"]
opaque rxAdd (rx : USize) (fd : UInt32) : IO UInt32
@[extern "livebft_rx_poll"]
opaque rxPoll (rx : USize) (wait : Bool) : IO (Array ByteArray)
@[extern "livebft_rx_close"]
opaque rxClose (rx : USize) (conn : UInt32) : IO Unit
@[extern "livebft_errno"]
opaque throwErrno (e : UInt32) : IO Unit

structure Waker where
  h : USize

def Waker.new : IO Waker := return ⟨← wakerNew ()⟩
def Waker.wake (w : Waker) : IO Unit := wakerWake w.h
def Waker.close (w : Waker) : IO Unit := wakerClose w.h
def Waker.closed (w : Waker) : IO Bool := wakerClosed w.h
def Waker.sleeping (w : Waker) (on : Bool) : IO Unit := wakerSleeping w.h on

structure Inbound where
  accepted : Queue (UInt32 × String × ByteArray)
  waker : Waker

def Inbound.new : IO Inbound :=
  return { accepted := ← Queue.new, waker := ← Waker.new }

def rxData : Nat := 1
def rxEnd : Nat := 2
def rxWoken : Nat := 3
def rxHeader : Nat := 12

structure Conn where
  peer : String
  nonce : ByteArray := .empty
  since : Nat := 0
  seq : Nat := 0
  node : Option Nat := none
  buf : ByteArray := .empty
  pos : Nat := 0
  sized : Bool := false

def helloSize : Nat := 4 + 55 + 2 + 2 + 64

def Conn.nextSize (c : Conn) (ev : ByteArray) : Option Nat :=
  let held := c.buf.size - c.pos
  if held + (ev.size - rxHeader) < 4 then none
  else some <| (List.range 4).foldl (init := 0) fun n i =>
    let b := if i < held then c.buf.get! (c.pos + i)
      else ev.get! (rxHeader + i - held)
    256 * n + b.toNat

def maxPending : Nat := 64

def helloTimeout : Nat := 5 * 1000 * 1000 * 1000

partial def takeFrames (chatty : Bool) (cid : UInt32) (buf : @& ByteArray)
    (pos : Nat) (out : Array (Packet × UInt32)) :
    IO (Array (Packet × UInt32) × Except String Nat) := do
  let left := buf.size - pos
  if left < 4 then return (out, .ok pos)
  let size := getBE buf pos 4
  if size > maxFrame then
    return (out, .error s!"frame of {size} bytes, over the limit of {maxFrame}")
  if left < 4 + size then return (out, .ok pos)
  match parseFrame (buf.extract (pos + 4) (pos + 4 + size)) with
  | .error e => return (out, .error e)
  | .ok tx =>
    if chatty then println s!"got msg {tx}"
    takeFrames chatty cid buf (pos + 4 + size) (out.push (tx, cid))

def selfConn : UInt32 := 0xFFFFFFFF

structure Reader where
  id : Nat
  chatty : Bool
  inb : Inbound
  rx : USize
  conns : Std.HashMap UInt32 Conn := {}
  frames : Array (Packet × UInt32) := #[]
  next : Nat := 0
  dropped : Array UInt32 := #[]
  pending : Std.Queue UInt32 := .empty
  npending : Nat := 0
  refused : Nat := 0
  taken : Nat := 0
  woken : Bool := false
  maxPend : Nat := maxPending

def Reader.new (id : Nat) (chatty : Bool) (inb : Inbound) : IO Reader := do
  let rx ← try rxNew inb.waker.h catch e => die s!"node{id}: io_uring: {e}"
  return { id, chatty, inb, rx }

def Reader.close (r : Reader) (cid : UInt32) (reason : String) : IO Reader := do
  let some c := r.conns.get? cid | return r
  if ← inboundLogged r.id c.node.isSome then
    println s!"serve loop err: {reason}"
    event r.id "inbound-closed" s!"peer={c.peer} reason={reason}"
  rxClose r.rx cid
  let waiting := c.node.isNone
  return { r with conns := r.conns.erase cid, dropped := r.dropped.push cid,
                  npending := if waiting then r.npending - 1 else r.npending,
                  refused := if waiting then r.refused + 1 else r.refused }

def Reader.admit (r : Reader) (cid : UInt32) (node : Nat) : Reader :=
  match r.conns.get? cid with
  | some c => { r with conns := r.conns.insert cid { c with node := some node },
                       npending := r.npending - 1 }
  | none => r

partial def Reader.oldestPending (r : Reader) :
    IO (Option (UInt32 × Nat) × Reader) :=
  match r.pending.dequeue? with
  | none => return (none, r)
  | some (cid, rest) =>
    match r.conns.get? cid with
    | some c => if c.node.isNone then return (some (cid, c.since), r)
                else Reader.oldestPending { r with pending := rest }
    | none => Reader.oldestPending { r with pending := rest }

partial def Reader.sweep (r : Reader) (now : Nat) : IO Reader := do
  let (oldest, r) ← r.oldestPending
  let some (cid, since) := oldest | return r
  if r.npending > r.maxPend then
    let r ← r.close cid s!"over {r.maxPend} connections waiting for a hello"
    r.sweep now
  else if since + helloTimeout ≤ now then
    let r ← r.close cid s!"no hello within {helloTimeout / 1000000000}s"
    r.sweep now
  else return r

def Reader.event (r : Reader) (ev : ByteArray) : IO Reader := do
  let cid := (getBE ev 0 4).toUInt32
  let kind := getBE ev 4 4
  let num := getBE ev 8 4
  if kind == rxWoken then return { r with woken := true }
  let some c := r.conns.get? cid | return r
  let c ← if kind == rxEnd || c.node.isSome || c.sized then pure c else
    match c.nextSize ev with
    | none => pure c
    | some size =>
      if size > helloSize then
        return ← r.close cid
          s!"first frame of {size} bytes, over a hello's {helloSize}"
      pure { c with sized := true }
  if kind == rxEnd then
    let reason ← if num == 0 then
        pure (if c.buf.size == c.pos then "EOF" else "unexpected EOF")
      else try throwErrno num.toUInt32; pure "" catch e => pure (toString e)
    return ← r.close cid reason
  let r := { r with conns := r.conns.erase cid }
  let buf := c.buf
  let c := { c with buf := .empty }
  let (buf, pos) :=
    if c.pos == buf.size then (ev, rxHeader)
    else (ev.copySlice rxHeader buf buf.size (ev.size - rxHeader) false, c.pos)
  let (frames, res) ← takeFrames r.chatty cid buf pos r.frames
  let r := { r with frames }
  match res with
  | .error reason =>
    let r := { r with conns := r.conns.insert cid c }
    r.close cid reason
  | .ok pos =>
    let (buf, pos) :=
      if pos == buf.size then (.empty, 0)
      else if 2 * pos > buf.size then (buf.extract pos buf.size, 0)
      else (buf, pos)
    return { r with conns := r.conns.insert cid { c with buf, pos } }

def Reader.poll (r : Reader) (wait : Bool) (first : Array Packet := #[]) :
    IO Reader := do
  let mut r := { r with frames := first.map (·, selfConn), next := 0,
                         dropped := #[], woken := false }
  let mut now : Option Nat := none
  repeat
    let some (fd, peer, nonce) ← r.inb.accepted.tryPop | break
    let since ← match now with
      | some t => pure t
      | none => do
        let t ← IO.monoNanosNow
        now := some t
        pure t
    match ← (rxAdd r.rx fd).toBaseIO with
    | .ok cid =>
      r := { r with conns := r.conns.insert cid { peer, nonce, since,
                                                  seq := r.taken },
                    pending := r.pending.enqueue cid,
                    npending := r.npending + 1, taken := r.taken + 1 }
    | .error e =>
      if ← inboundLogged r.id false then
        println s!"serve loop err: {e}"
        Server.Net.event r.id "inbound-closed" s!"peer={peer} reason={e}"
      tcpClose fd
  if r.npending > 0 then
    r ← r.sweep (← match now with
      | some t => pure t
      | none => IO.monoNanosNow)
  (← rxPoll r.rx wait).foldlM Reader.event r

def Reader.take? (r : Reader) : Option ((Packet × UInt32) × Reader) :=
  if h : r.next < r.frames.size then
    some (r.frames[r.next], { r with next := r.next + 1 })
  else none

def serve (id : Nat) (shown listenAddr : String) (inb : Inbound) : IO Unit := do
  println s!"node{id}: listening for TCP conns at {shown}"
  let (v6, addr, port) := rawAddr (← resolve listenAddr true)
  let lfd ← try tcpListen v6 addr port 128 catch e =>
    die s!"listen tcp {shown}: {e}"
  let _ ← IO.asTask (prio := .dedicated) do
    Prof.setThreadName "accept"
    let mut noted : Option Nat := none
    repeat
      let r ← (do
        let fd ← tcpAccept lfd
        try
          let peer ← tcpPeer fd
          let nonce ← IO.getRandomBytes 32
          let sent ← try tcpSend fd #[nonce]; pure true catch _ => pure false
          pure (if sent then some (fd, peer, nonce) else none)
        catch e =>
          tcpClose fd
          throw e).toBaseIO
      match r with
      | .ok none => continue
      | .ok (some (fd, peer, nonce)) =>
        if ← inboundLogged id false then event id "inbound-open" s!"peer={peer}"
        discard <| inb.accepted.push (fd, peer, nonce)
        inb.waker.wake
      | .error e =>
        if let .invalidArgument .. := e then die s!"accept: {e}"
        let now ← IO.monoMsNow
        if noted.all (now - · ≥ 1000) then
          noted := some now
          println s!"note: accept: {e}; still listening"
        IO.sleep 100

partial def readNonce (fd : UInt32) (buf : ByteArray := .empty) :
    IO ByteArray := do
  if buf.size ≥ 32 then return buf.extract 0 32
  let buf' ← tcpRecv fd buf 0 (32 - buf.size).toUSize
  if buf'.size == buf.size then throw (IO.userError "closed before its nonce")
  readNonce fd buf'

def dialOnce (id : Nat) (addrStr : String) (hello : ByteArray → ByteArray) :
    IO (Except String UInt32) := do
  let (v6, addr, port) := rawAddr (← resolve addrStr false)
  try
    let fd ← tcpConnect v6 addr port 1000
    let nonce ← IO.asTask (readNonce fd) (prio := .dedicated)
    let timer ← IO.asTask (IO.sleep 2000) (prio := .dedicated)
    match ← IO.waitAny [nonce.map (·.toOption), timer.map fun _ => none] with
    | some n =>
      try tcpSend fd #[hello n]
      catch e =>
        tcpClose fd
        throw e
    | none =>
      tcpClose fd
      throw (IO.userError s!"no nonce from {addrStr} within 2s")
    return .ok fd
  catch e => return .error (toString e)

partial def dial (id : Nat) (addrStr : String) (deadline : Nat)
    (hello : ByteArray → ByteArray) (attempts : Nat := 1) : IO UInt32 := do
  match ← dialOnce id addrStr hello with
  | .ok fd =>
    if attempts > 1 then
      println s!"node{id}: dialed {addrStr} after {attempts} attempts"
    event id "outbound-open" s!"peer={addrStr} attempts={attempts}"
    return fd
  | .error err =>
    if (← IO.monoMsNow) > deadline then
      die s!"node{id}: gave up dialing {addrStr} after {attempts} attempts: \
        {err}"
    IO.sleep 100
    dial id addrStr deadline hello (attempts + 1)

def macInput (msg : ByteArray) (sigs : List ByteArray) : ByteArray :=
  sigs.foldl (fun acc sig => if sig.isEmpty then acc else acc ++ sig) msg

def macFrame (mac : Option (UInt8 × ByteArray)) (msg : ByteArray)
    (sigs : List ByteArray) : Except String ByteArray :=
  match mac with
  | none => encodeFrame { msg, sigs }
  | some (alg, key) =>
    encodeFrame { msg, sigs := sigs ++ [Crypto.hmac alg key (macInput msg sigs)] }

inductive Outgoing where
  | frame (bytes : ByteArray)
  | pending (msg : ByteArray) (sigs : List (Procs.Pending ByteArray))

def Outgoing.size : Outgoing → Nat
  | .frame bytes => bytes.size
  | .pending msg sigs => 10 + msg.size + 66 * sigs.length

def maxQueuedBytes : Nat := 64 * 1024 * 1024

inductive Sender.Link where
  | up (fd : UInt32)
  | closing (fd : UInt32)
  | down
  | idle

structure Sender.State where
  link : Sender.Link
  gen : Nat := 0
  queued : Nat := 0
  bytes : Nat := 0

structure Sender where
  id : Nat
  dest : Nat
  addr : String
  hello : ByteArray → ByteArray
  mac : Option (UInt8 × ByteArray) := none
  queue : Queue (Nat × Outgoing)
  mutex : BaseMutex
  state : IO.Ref Sender.State

def Sender.report (s : Sender) (reason : String) : IO Unit := do
  println (s!"note: lost the connection to dest {s.dest}: {reason}; " ++
    "dropping what is sent to it until it is dialed again")
  event s.id "outbound-lost" s!"dest={s.dest} reason={reason}"

def redialWait : Nat := 100
def redialWaitMax : Nat := 1000

partial def Sender.redialLoop (s : Sender) (attempts wait : Nat) : IO Unit := do
  match ← dialOnce s.id s.addr s.hello with
  | .ok fd =>
    s.mutex.lock
    s.state.modify fun st => { link := .up fd, gen := st.gen + 1 }
    s.mutex.unlock
    println s!"node{s.id}: dialed {s.addr} again after {attempts} attempts"
    event s.id "outbound-open" s!"peer={s.addr} attempts={attempts}"
  | .error _ =>
    IO.sleep wait.toUInt32
    s.redialLoop (attempts + 1) (min redialWaitMax (2 * wait))

def lazyDialAttempts : Nat := 8

partial def Sender.dialLazy (s : Sender) (attempts wait : Nat) :
    IO (Except String UInt32) := do
  match ← dialOnce s.id s.addr s.hello with
  | .ok fd =>
    println s!"node{s.id}: dialed {s.addr} on first use \
      ({attempts} attempts)"
    event s.id "outbound-open" s!"peer={s.addr} attempts={attempts} lazy=1"
    return .ok fd
  | .error e =>
    if attempts ≥ lazyDialAttempts then return .error e
    IO.sleep wait.toUInt32
    s.dialLazy (attempts + 1) (min redialWaitMax (2 * wait))

def Sender.redial (s : Sender) : IO Unit := do
  let _ ← IO.asTask (prio := .dedicated) do
    Prof.setThreadName s!"redial{s.dest}"
    s.redialLoop 1 redialWait

def Sender.lost (s : Sender) (fd : UInt32) (e : IO.Error) : IO Unit := do
  tcpClose fd
  s.report (toString e)
  s.redial

def Sender.start (id dest : Nat) (fd : Option UInt32) (addr : String)
    (hello : ByteArray → ByteArray) (mac : Option (UInt8 × ByteArray) := none) :
    IO Sender := do
  let s : Sender := { id, dest, addr, hello, mac, queue := ← Queue.new,
                      mutex := ← BaseMutex.new,
                      state := ← IO.mkRef
                        { link := match fd with | some fd => .up fd | none => .idle } }
  let _ ← IO.asTask (prio := .dedicated) do
    Prof.setThreadName s!"sender{dest}"
    repeat
      let some tagged ← s.queue.popAll | break
      s.mutex.lock
      let st ← s.state.get
      s.mutex.unlock
      let items := tagged.filterMap fun (g, item) =>
        if g == st.gen then some item else none
      let mut cur := st.link
      if cur matches .idle && !items.isEmpty then
        match ← s.dialLazy 1 redialWait with
        | .ok fd =>
          s.mutex.lock
          s.state.modify fun st => { st with link := .up fd }
          s.mutex.unlock
          cur := .up fd
        | .error e =>
          s.mutex.lock
          s.state.modify fun st => { st with link := .down }
          s.mutex.unlock
          cur := .down
          s.report s!"first dial failed: {e}"
          s.redial
      let mut failed : Option IO.Error := none
      if let .up fd := cur then
        let mut frames := #[]
        for item in items do
          match item with
          | .frame bytes => frames := frames.push bytes
          | .pending msg sigs =>
            match macFrame s.mac msg (← sigs.mapM (·.wait)) with
            | .ok bytes => frames := frames.push bytes
            | .error e => println s!"note: dropped msg to dest {dest}: {e}"
        unless frames.isEmpty do
          try tcpSend fd frames catch e => failed := some e
      let size := items.foldl (· + ·.size) 0
      s.mutex.lock
      let st' ← s.state.get
      let link := st'.link
      let link' := match link, failed with
        | .up _, some _ | .closing _, _ => .down
        | l, _ => l
      if st'.gen == st.gen then
        s.state.set { st' with link := link', queued := st'.queued - items.size,
                               bytes := st'.bytes - size }
      s.mutex.unlock
      if st'.gen != st.gen then continue
      match link, failed with
      | .up fd, some e => s.lost fd e
      | .closing fd, _ =>
        tcpClose fd
        s.redial
      | _, _ => pure ()
  return s

def unwritten (frames : Array ByteArray) (w : Nat) : Array ByteArray :=
    Id.run do
  let mut skip := w
  let mut rest := #[]
  for f in frames do
    if skip ≥ f.size then skip := skip - f.size
    else
      rest := rest.push (if skip == 0 then f else f.extract skip f.size)
      skip := 0
  return rest

def Sender.toWriter (s : Sender) (fd : Option UInt32) (items : Array Outgoing)
    (st : Sender.State) (defer : Bool) : IO Bool := do
  if items.isEmpty then
    s.mutex.unlock
    return true
  let size := items.foldl (· + ·.size) 0
  if st.bytes + size > maxQueuedBytes then
    match fd with
    | some fd =>
      s.state.set { st with link := .closing fd }
      tcpShutdown fd
      s.mutex.unlock
      s.report s!"queue over {maxQueuedBytes / (1024 * 1024)} MiB"
    | none =>
      s.mutex.unlock
      println s!"note: dropped msg to dest {s.dest}: queue over \
        {maxQueuedBytes / (1024 * 1024)} MiB while dialing it"
    return false
  s.state.set { st with queued := st.queued + items.size,
                        bytes := st.bytes + size }
  s.mutex.unlock
  discard <| s.queue.pushAll (items.map (st.gen, ·)) (defer := defer)
  return true

def Sender.claim (s : Sender) (items : Array Outgoing) (defer : Bool) :
    IO (Option (UInt32 × Array ByteArray × Array Outgoing)) := do
  if items.isEmpty then return none
  s.mutex.lock
  let st ← s.state.get
  let fd ← match st.link with
    | .up fd => pure fd
    | .idle =>
      discard <| s.toWriter none items st defer
      return none
    | _ => s.mutex.unlock; return none
  if st.queued > 0 then
    discard <| s.toWriter (some fd) items st defer
    return none
  s.mutex.unlock
  let ready := (items.findIdx? (· matches .pending ..)).getD items.size
  let frames := (items.extract 0 ready).filterMap fun
    | .frame bytes => some bytes
    | .pending .. => none
  return some (fd, frames, items.extract ready items.size)

def Sender.finish (s : Sender) (fd : UInt32) (frames : Array ByteArray)
    (rest : Array Outgoing) (written : Except IO.Error Nat) (defer : Bool) :
    IO Unit := do
  let left ← match written with
    | .ok w => pure (unwritten frames w)
    | .error e =>
      s.mutex.lock
      s.state.modify fun st => { st with link := .down }
      s.mutex.unlock
      s.lost fd e
      return
  let items := left.map Outgoing.frame ++ rest
  if items.isEmpty then return
  s.mutex.lock
  let st ← s.state.get
  if st.queued == 0 && st.bytes + items.foldl (· + ·.size) 0 >
      maxQueuedBytes then
    s.state.set { st with link := .down }
    s.mutex.unlock
    tcpClose fd
    s.report s!"queue over {maxQueuedBytes / (1024 * 1024)} MiB"
    s.redial
    return
  discard <| s.toWriter (some fd) items st defer

def Sender.sendAll (s : Sender) (items : Array Outgoing) (defer := false) :
    IO Unit := do
  let some (fd, frames, rest) ← s.claim items defer | return
  let written ← if frames.isEmpty then pure (.ok 0) else
    try (.ok ·.toNat) <$> tcpSendNb fd frames catch e => pure (.error e)
  s.finish fd frames rest written defer

def Sender.flush (s : Sender) : BaseIO Unit :=
  s.queue.flush

def Sender.send (s : Sender) (item : Outgoing) : IO Unit :=
  s.sendAll #[item]

structure Egress where
  queue : Queue (Nat × Array Outgoing)
  ring : USize
  senders : Array (Option Sender)
  parMin : Nat := 0

def errnoError (e : UInt32) : IO IO.Error := do
  try
    throwErrno e
    return IO.userError s!"errno {e}"
  catch err => return err

def Egress.write (eg : Egress) (batch : Array (Nat × Array Outgoing)) :
    IO Unit := do
  let mut per : Std.HashMap Nat (Array Outgoing) := {}
  let mut order : Array Nat := #[]
  for (d, items) in batch do
    match per[d]? with
    | some a => per := per.insert d (a ++ items)
    | none =>
      order := order.push d
      per := per.insert d items
  let mut claimed : Array (Sender × UInt32 × Array ByteArray) := #[]
  let mut fds : Array UInt32 := #[]
  let mut framess : Array (Array ByteArray) := #[]
  for d in order do
    let some (some s) := eg.senders[d]? | continue
    let mut items : Array Outgoing := #[]
    for item in per.getD d #[] do
      match item with
      | .frame _ => items := items.push item
      | .pending msg sigs =>
        match macFrame s.mac msg (← sigs.mapM (·.wait)) with
        | .ok bytes => items := items.push (.frame bytes)
        | .error e => println s!"note: dropped msg to dest {d}: {e}"
    let some (fd, frames, rest) ← s.claim items false | continue
    if frames.isEmpty then
      s.finish fd frames rest (.ok 0) false
      continue
    claimed := claimed.push (s, fd, frames)
    fds := fds.push fd
    framess := framess.push frames
  if claimed.isEmpty then return
  let res ← try txSend eg.ring fds framess catch e => do
    println s!"note: egress write failed: {e}"
    pure (Array.replicate claimed.size 0)
  for h : i in [0:claimed.size] do
    let (s, fd, frames) := claimed[i]
    let r := res.getD i 0
    let top : UInt64 := 0x8000000000000000
    let written ← if r ≥ top then .error <$> errnoError (r - top).toUInt32
      else pure (.ok r.toNat)
    s.finish fd frames #[] written false

def Egress.writePar (eg : Egress) (batch : Array (Nat × Array Outgoing)) :
    IO Unit := do
  let mut per : Std.HashMap Nat (Array Outgoing) := {}
  let mut order : Array Nat := #[]
  for (d, items) in batch do
    match per[d]? with
    | some a => per := per.insert d (a ++ items)
    | none =>
      order := order.push d
      per := per.insert d items
  let mut claimed : Array (Sender × UInt32 × Array ByteArray) := #[]
  let mut fds : Array UInt32 := #[]
  let mut framess : Array (Array ByteArray) := #[]
  let mut staged : Array (Nat × Sender × Array (Task (Except String Outgoing))) := #[]
  for d in order do
    let some (some s) := eg.senders[d]? | continue
    let mut its : Array (Task (Except String Outgoing)) := #[]
    for item in per.getD d #[] do
      match item with
      | .frame _ => its := its.push (.pure (.ok item))
      | .pending msg sigs =>
        let sg ← sigs.mapM (·.wait)
        if msg.size ≥ eg.parMin then
          its := its.push (Task.spawn fun _ => Outgoing.frame <$> macFrame s.mac msg sg)
        else
          its := its.push (.pure (Outgoing.frame <$> macFrame s.mac msg sg))
    staged := staged.push (d, s, its)
  for (d, s, its) in staged do
    let mut items : Array Outgoing := #[]
    for t in its do
      match t.get with
      | .ok item => items := items.push item
      | .error e => println s!"note: dropped msg to dest {d}: {e}"
    let some (fd, frames, rest) ← s.claim items false | continue
    if frames.isEmpty then
      s.finish fd frames rest (.ok 0) false
      continue
    claimed := claimed.push (s, fd, frames)
    fds := fds.push fd
    framess := framess.push frames
  if claimed.isEmpty then return
  let res ← try txSend eg.ring fds framess catch e => do
    println s!"note: egress write failed: {e}"
    pure (Array.replicate claimed.size 0)
  for h : i in [0:claimed.size] do
    let (s, fd, frames) := claimed[i]
    let r := res.getD i 0
    let top : UInt64 := 0x8000000000000000
    let written ← if r ≥ top then .error <$> errnoError (r - top).toUInt32
      else pure (.ok r.toNat)
    s.finish fd frames #[] written false

def Egress.start (senders : Array (Option Sender)) (parMin : Nat := 0) : IO Egress := do
  let eg : Egress := { queue := ← Queue.new, ring := ← txNew (), senders, parMin }
  let _ ← IO.asTask (prio := .dedicated) do
    Prof.setThreadName "egress"
    repeat
      let some batch ← eg.queue.popAll | break
      try (if eg.parMin > 0 then eg.writePar batch else eg.write batch)
      catch e => println s!"note: egress: {e}"
  return eg

def Egress.hand (eg : Egress) (batches : Array (Nat × Array Outgoing)) :
    BaseIO Unit :=
  discard <| eg.queue.pushAll batches (defer := true)

def Egress.flush (eg : Egress) : BaseIO Unit := eg.queue.flush

end Server.Net
