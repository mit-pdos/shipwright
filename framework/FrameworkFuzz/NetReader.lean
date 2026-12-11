import FrameworkFuzz.NetCommon

namespace Fuzz.Net.Reader

open Server Server.Net Server.Wire Server.Node

def numNodes : Nat := 4

structure Rec where
  cid : UInt32
  msg : ByteArray
  sigs : List ByteArray
  node : Option Nat
  bad : Option String := none

inductive Kind where
  | honest
  | bad (why : String)
  | silent
  deriving Inhabited

def Kind.isHonest : Kind → Bool
  | .honest => true
  | _ => false

structure UidInfo where
  kind : Kind
  node : Nat
  ordinal : Nat
  episode : Nat
  deriving Inhabited

structure Model where
  info : Std.HashMap Nat UidInfo := {}
  next : Std.HashMap Nat Nat := {}
  cidOf : Std.HashMap Nat UInt32 := {}
  uidOf : Std.HashMap UInt32 Nat := {}
  maxOrd : Std.HashMap Nat Nat := {}
  selfNext : Nat := 0
  delivered : Nat := 0

structure Setup where
  port : Nat
  seeds : Array ByteArray
  pubs : Array ByteArray
  va : Bool
  out : Queue Rec
  model : IO.Ref Model
  selfSent : IO.Ref Nat
  polls : IO.Ref Nat
  nextUid : IO.Ref Nat
  ordinals : IO.Ref (Std.HashMap Nat Nat)
  nonces : IO.Ref (Array ByteArray)

initialize setupRef : IO.Ref (Option Setup) ← IO.mkRef none
initialize inversions : IO.Ref Nat ← IO.mkRef 0
initialize paused : IO.Ref Bool ← IO.mkRef false

def mkPacket (seeds : Array ByteArray) (uid seq node : Nat) : Packet :=
  let msg := mkMsg "FZA1" uid seq node
  let real := if seq % 3 == 0 && node < seeds.size then
      [Crypto.signMessage seeds[node]! msg] else []
  { msg, sigs := real ++ mkJunkSigs uid seq }

def frameOf (p : Packet) : ByteArray :=
  match encodeFrame p with
  | .ok f => f
  | .error _ => .empty

def startProto (s : Setup) (inb : Inbound) (seed : UInt64) : IO Unit := do
  let _ ← spawn do
    let g ← Gen.new seed
    let pool ← Procs.Pool.new (if s.va then 2 else 0)
    let procs ← Procs.Procs.new s.seeds[0]! s.pubs pool
    let reader ← Reader.new 0 false inb
    let env : Env Unit := {
      id := 0, entry := 0, keyIds := {}, addrIds := {}, chatty := false, procs,
      inbox := ← Queue.new,
      waker := inb.waker, own := ← Queue.new, loopback := none,
      senders := #[], taken := ← Queue.new, lastTick := ← IO.mkRef 0,
      start := ← IO.monoNanosNow, prof := none, num := numNodes,
      admitted := ← IO.mkRef {}, egress := none }
    let mut r := reader
    repeat
      while ← paused.get do IO.sleep 1
      repeat
        let some ((tx, cid), r') := r.take? | break
        let node := (r'.conns[cid]?).bind (·.node)
        discard <| s.out.push { cid, msg := tx.msg, sigs := tx.sigs, node }
        r := r'
      wakeHelpers env
      s.polls.modify (· + 1)
      let mut mine := #[]
      if ← g.chance 1 30 then
        for _ in [0:← g.below 4] do
          let k ← s.selfSent.modifyGet fun k => (k, k + 1)
          mine := mine.push { msg := mkMsg "FZA1" 0 k 0, sigs := [] }
      if ← g.chance 1 2 then
        env.waker.sleeping true
        r ← gate env (← r.poll (wait := false) mine)
        if r.frames.size > 0 || r.woken then
          env.waker.sleeping false
          continue
        wakeHelpers env
        r ← gate env (← r.poll (wait := true))
        env.waker.sleeping false
      else
        r ← gate env (← r.poll (wait := false) mine)
        if r.frames.isEmpty then IO.sleep (← g.below 3).toUInt32
  let _ ← spawn do
    repeat
      IO.sleep 20
      inb.waker.wake
  return ()

def setup (seed : UInt64) : IO Setup := do
  if let some s ← setupRef.get then return s
  let (seeds, pubs) ← mkKeys numNodes
  let port ← freePort 23000 23499
  let inb ← Inbound.new
  serve 0 s!":{port}" s!":{port}" inb
  let s : Setup := {
    port, seeds, pubs, va := (← IO.getEnv "FUZZNET_POOL") == some "1", out := ← Queue.new,
    model := ← IO.mkRef {}, selfSent := ← IO.mkRef 0, polls := ← IO.mkRef 0,
    nextUid := ← IO.mkRef 1, ordinals := ← IO.mkRef {}, nonces := ← IO.mkRef #[] }
  startProto s inb (seed + 1)
  setupRef.modify fun _ => (some s)
  eprintln s!"reader: port {port}, pool {s.va}"
  return s

def checkRec (s : Setup) (rec : Rec) : IO Unit := do
  if let some why := rec.bad then fail why
  let m ← s.model.get
  let some (uid, seq, node) := readMsg "FZA1" rec.msg
    | fail s!"a frame no client sent reached the protocol (cid {rec.cid}): \
        {showBytes rec.msg}"
  if uid == 0 then
    check (rec.cid == selfConn) fun _ => s!"a self frame on connection {rec.cid}"
    check (seq == m.selfNext) fun _ =>
      s!"self frame {seq}, expected {m.selfNext}"
    check (rec.sigs.isEmpty && rec.msg == mkMsg "FZA1" 0 seq 0) fun _ =>
      s!"self frame {seq} altered"
    s.model.modify fun _ => { m with selfNext := seq + 1, delivered := m.delivered + 1 }
    return
  check (rec.cid != selfConn) fun _ => s!"uid {uid}'s frame said to be the node's own"
  let some info := m.info[uid]? | fail s!"frame of unknown uid {uid}"
  match info.kind with
  | .honest => pure ()
  | .bad why => fail s!"a frame of uid {uid} (bad first frame: {why}) reached \
      the protocol, seq {seq}, cid {rec.cid}"
  | .silent => fail s!"a frame of silent uid {uid} reached the protocol"
  check (node == info.node) fun _ => s!"uid {uid}: frame names node {node}"
  if let some n := rec.node then
    check (n == info.node) fun _ =>
      s!"uid {uid} of node {info.node} delivered on a connection the reader \
        has as node {n} (cid {rec.cid})"
  match m.cidOf[uid]? with
  | some c => check (c == rec.cid) fun _ =>
      s!"uid {uid} delivered on cid {rec.cid}, before on cid {c}"
  | none => pure ()
  match m.uidOf[rec.cid]? with
  | some u => check (u == uid) fun _ =>
      s!"cid {rec.cid} delivered uid {uid}'s frame, before uid {u}'s"
  | none => pure ()
  let want := m.next.getD uid 0
  check (seq == want) fun _ =>
    s!"uid {uid} (node {info.node}): frame {seq} delivered, expected {want}"
  let p := mkPacket s.seeds uid seq node
  check (p.msg == rec.msg) fun _ => s!"uid {uid} frame {seq}: message altered"
  check (p.sigs == rec.sigs) fun _ =>
    s!"uid {uid} frame {seq}: signatures altered ({rec.sigs.length} vs \
      {p.sigs.length})"
  let mo := m.maxOrd.getD info.node 0
  if info.ordinal < mo then
    let msg := s!"node {info.node}: a frame of its connection #{info.ordinal} \
      (uid {uid}) after one of its newer connection #{mo}"
    if (← IO.getEnv "FUZZNET_STRICT_ORDER") == some "1" then fail msg
    let n ← inversions.modifyGet fun n => (n + 1, n + 1)
    eprintln s!"note (inversion {n}): {msg}"
  let m' := { m with next := m.next.insert uid (seq + 1),
                       cidOf := m.cidOf.insert uid rec.cid,
                       uidOf := m.uidOf.insert rec.cid uid,
                       maxOrd := m.maxOrd.insert info.node (max mo info.ordinal),
                       delivered := m.delivered + 1 }
  s.model.modify fun _ => m'

def drain (s : Setup) : IO Unit := do
  repeat
    let some rec ← s.out.tryPop | break
    checkRec s rec

def delivered (s : Setup) (uid : Nat) : IO Nat :=
  return (← s.model.get).next.getD uid 0

structure Client where
  uid : Nat
  node : Nat
  kind : Kind
  frames : Nat
  fin : Bool
  replaced : IO.Ref Bool
  replacer : IO.Ref (Option (Nat × Bool))
  fd : IO.Ref (Option UInt32)
  watch : IO.Ref (Option EofWatch)
  helloSent : IO.Ref (Option Nat)
  sent : IO.Ref Nat
  sendFailed : IO.Ref Bool
  done : IO.Ref Bool
  expectEof : Bool

def newUid (s : Setup) (kind : Kind) (node episode : Nat) : IO (Nat × Nat) := do
  let uid ← s.nextUid.modifyGet fun u => (u, u + 1)
  let ord ← s.ordinals.modifyGet fun m =>
    let o := m.getD node 0 + 1
    (o, m.insert node o)
  s.model.modify fun m =>
    { m with info := m.info.insert uid { kind, node, ordinal := ord, episode } }
  return (uid, ord)

def mkClient (uid node frames : Nat) (kind : Kind) (fin expectEof : Bool) :
    IO Client := do
  return { uid, node, kind, frames, fin, expectEof,
           replaced := ← IO.mkRef false, replacer := ← IO.mkRef none, fd := ← IO.mkRef none,
           watch := ← IO.mkRef none, helloSent := ← IO.mkRef none,
           sent := ← IO.mkRef 0, sendFailed := ← IO.mkRef false,
           done := ← IO.mkRef false }

def connect (s : Setup) (c : Client) : IO (UInt32 × ByteArray) := do
  let fd ← tcpConnect false loopback s.port.toUInt16 2000
  c.fd.modify fun _ => (some fd)
  let nonce ← readNonce fd
  let w ← watchEof fd
  c.watch.modify fun _ => some w
  return (fd, nonce)

def honestRun (s : Setup) (g : Gen) (c : Client) (byByte : Bool) : IO Unit := do
  try
    let (fd, nonce) ← connect s c
    s.nonces.modify fun a => (if a.size > 64 then a.extract 32 a.size else a).push nonce
    let ok ← sendChunked g fd (hello s.seeds[c.node]! c.node 0 nonce) byByte
    let now ← IO.monoMsNow
    c.helloSent.modify fun _ => some now
    unless ok do c.sendFailed.modify fun _ => true
    if ok then
      for seq in [0:c.frames] do
        let f := frameOf (mkPacket s.seeds c.uid seq c.node)
        unless ← sendChunked g fd f do
          c.sendFailed.modify fun _ => true
          break
        c.sent.modify fun _ => (seq + 1)
        if ← g.chance 1 4 then IO.sleep (← g.below 3).toUInt32
    if c.fin then
      if let some w ← c.watch.get then closeWatched fd w
      c.fd.modify fun _ => none
  finally
    c.done.modify fun _ => true
    let now ← IO.monoMsNow
    c.helloSent.modify fun h => h.orElse fun _ => some now

def badFirst (s : Setup) (g : Gen) (uid : Nat) (nonce : ByteArray) :
    IO (ByteArray × String × Bool) := do
  let j ← g.range 1 (numNodes - 1)
  let seedJ := s.seeds[j]!
  let other := s.seeds[if j == 1 then 2 else 1]!
  let sign (seed msg : ByteArray) : ByteArray :=
    frameOf { msg, sigs := [Crypto.signMessage seed msg] }
  let good := helloMsg j 0 nonce
  match ← g.below 17 with
  | 0 =>
    let m := putU32 (putU32 "livebft-hello-2".toUTF8 j) 0 ++ nonce
    return (sign seedJ m, "wrong magic", false)
  | 1 =>
    let d ← g.pick #[1, 2, 3, 4, 0xFFFFFFFF]
    return (sign seedJ (helloMsg j d nonce), s!"dest {d}", false)
  | 2 =>
    let olds ← s.nonces.get
    let old ← if olds.isEmpty then IO.getRandomBytes 32 else g.pick olds
    return (sign seedJ (helloMsg j 0 old), "replayed nonce", false)
  | 3 => return (sign s.seeds[0]! (helloMsg 0 0 nonce), "src 0 (self)", false)
  | 4 =>
    let src ← g.pick #[4, 5, 255, 0xFFFFFFFF]
    return (sign (← IO.getRandomBytes 32) (helloMsg src 0 nonce), s!"src {src}",
      false)
  | 5 =>
    let sig := Crypto.signMessage seedJ good
    let i ← g.below 64
    let bit := (1 : UInt8) <<< (← g.below 8).toUInt8
    let flipped := sig.set! i (sig.get! i ^^^ bit)
    return (frameOf { msg := good, sigs := [flipped] }, "bit-flipped signature",
      false)
  | 6 =>
    let sig := Crypto.signMessage seedJ good
    return (frameOf { msg := good, sigs := [sig, sig] }, "two signatures", false)
  | 7 => return (frameOf { msg := good, sigs := [] }, "no signature", false)
  | 8 =>
    let n ← g.range 1 300
    return (← g.bytes n, "garbage", false)
  | 9 =>
    let size ← g.pick #[maxFrame + 1, maxFrame + 1000, 0xFFFFFFFF]
    return (putU32 .empty size ++ (← g.bytes (← g.below 40)), s!"size {size}",
      false)
  | 10 =>
    let f := frameOf (mkPacket s.seeds uid 0 j)
    return (f ++ hello seedJ j 0 nonce, "data before the hello", false)
  | 11 =>
    let sig := Crypto.signMessage seedJ good
    return (frameOf { msg := good, sigs := [sig.extract 0 63] }, "63-byte sig",
      false)
  | 12 =>
    let f := hello seedJ j 0 nonce
    let size := getBE f 0 4
    let f := putU32 .empty (size + 1) ++ f.extract 4 f.size |>.push 0
    return (f, "a byte left over in the hello", false)
  | 13 =>
    let f := hello seedJ j 0 nonce
    return (f.extract 0 (← g.range 1 (f.size - 1)), "hello cut short, FIN", true)
  | 14 => return (sign other (helloMsg j 0 nonce), "signed by another node", false)
  | 15 =>
    let i ← g.below 32
    let n2 := nonce.set! i (nonce.get! i ^^^ 1)
    return (sign seedJ (helloMsg j 0 n2), "nonce off by a bit", false)
  | _ => return (frameOf { msg := helloMagic, sigs := [] }, "magic alone", false)

def badRun (s : Setup) (g : Gen) (c : Client) (bytes : ByteArray)
    (fin : Bool) (extra : Nat) (node : Nat) : IO Unit := do
  try
    let some fd ← c.fd.get | return
    let ok ← sendChunked g fd bytes (← g.chance 1 6)
    if ok then
      for seq in [0:extra] do
        unless ← sendChunked g fd (frameOf (mkPacket s.seeds c.uid (seq + 1) node)) do
          break
    if fin then
      if let some w ← c.watch.get then closeWatched fd w
      c.fd.modify fun _ => none
  finally
    c.done.modify fun _ => true

def closeAll (cs : Array Client) : IO Unit := do
  for c in cs do
    if let some fd ← c.fd.get then
      if let some w ← c.watch.get then closeWatched fd w else tcpClose fd
      c.fd.modify fun _ => none

def waitDrained (s : Setup) (ms : Nat) (cond : IO Bool) : IO Bool :=
  waitFor ms (do drain s; cond) (every := 3)

def episode (g : Gen) (iter : Nat) : IO Unit := do
  let s ← setup (← g.u64)
  drain s
  let strictFin := (← IO.getEnv "FUZZNET_STRICT_FIN") == some "1"
  let mut all : Array Client := #[]
  let mut tasks : Array (Task (Except IO.Error Unit)) := #[]
  try
    if ← g.chance 1 12 then
      let n ← g.range 65 80
      let mut silent := #[]
      for _ in [0:n] do
        let (uid, _) ← newUid s .silent 99 iter
        let c ← mkClient uid 99 0 .silent false true
        discard <| connect s c
        c.done.modify fun _ => true
        silent := silent.push c
      all := all ++ silent
      let ok ← waitFor 3000 (do
        let mut k := 0
        for c in silent do
          if let some w ← c.watch.get then if ← w.ended then k := k + 1
        return k + 64 ≥ n)
      check ok fun _ => s!"{n} silent connections: not {n - 64} closed within 3 s"
    let mut perNode : Array (Array Client) := #[]
    for j in [1:numNodes] do
      let k ← g.pick #[0, 1, 1, 1, 2, 2, 3]
      let mut cs := #[]
      for i in [0:k] do
        let (uid, _) ← newUid s .honest j iter
        let fin := i + 1 == k && (← g.chance 1 4)
        let frames ← g.size 60
        cs := cs.push (← mkClient uid j frames .honest fin false)
      perNode := perNode.push cs
      all := all ++ cs
    for cs in perNode do
      if cs.isEmpty then continue
      let gn ← g.split
      tasks := tasks.push (← spawn do
        for h : i in [0:cs.size] do
          let c := cs[i]
          let gc ← gn.split
          let byByte ← gn.chance 1 8
          discard <| spawn (honestRun s gc c byByte)
          let ok ← waitFor 5000 (return (← c.helloSent.get).isSome)
          unless ok do fail s!"uid {c.uid}: no hello sent within 5 s"
          if h2 : i + 1 < cs.size then
            c.replaced.modify fun _ => true
            c.replacer.modify fun _ => (some (cs[i + 1].uid, cs[i + 1].fin))
            IO.sleep (← gn.below 50).toUInt32)
    for _ in [0:← g.pick #[0, 0, 1, 2, 3, 5]] do
      let (uid, _) ← newUid s (.bad "?") 98 iter
      let c0 ← mkClient uid 98 0 (.bad "?") false true
      let gb ← g.split
      let (_, nonce) ← connect s c0
      let (bytes, why, fin) ← badFirst s gb uid nonce
      s.model.modify fun m =>
        { m with info := m.info.modify uid fun i => { i with kind := .bad why } }
      let c := { c0 with kind := .bad why, fin, expectEof := !fin }
      all := all.push c
      let extra ← gb.pick #[0, 0, 1, 3]
      let node ← gb.range 1 3
      tasks := tasks.push (← spawn (badRun s gb c bytes fin extra node))
    for t in tasks do join t
    let ok ← waitFor 10000 (do
      let mut d := true
      for c in all do if !(← c.done.get) then d := false
      return d)
    check ok fun _ => "clients still writing after 10 s"
    let mut skip : Std.HashSet Nat := {}
    IO.sleep 50
    drain s
    for cs in perNode do
      if h : cs.size ≥ 2 then
        let c := cs[cs.size - 1]
        let d := cs[cs.size - 2]
        let closed ← match ← c.watch.get with
          | some w => do pure (!c.fin && (← w.ended))
          | none => pure false
        let dOpen ← match ← d.watch.get with
          | some w => do pure !(← w.ended)
          | none => pure false
        if (closed || (← c.sendFailed.get)) && dOpen then
          let n ← inversions.modifyGet fun n => (n + 1, n + 1)
          let msg := s!"node {c.node}: its older connection uid {d.uid} \
            (hello written before uid {c.uid} connected) took its place: uid \
            {c.uid} closed by the server, uid {d.uid} still open"
          if (← IO.getEnv "FUZZNET_STRICT_ORDER") == some "1" then fail msg
          eprintln s!"note (inversion {n}): {msg}"
          skip := (skip.insert c.uid).insert d.uid
    for c in all do
      unless c.kind.isHonest do continue
      if ← c.replaced.get then continue
      if skip.contains c.uid then continue
      if ← c.sendFailed.get then
        let port ← match ← c.fd.get with
          | some fd => localPort fd
          | none => pure "?"
        let mut info := ""
        for d in all do
          if d.node == c.node then
            let e ← match ← d.watch.get with
              | some w => pure (← w.at?.get)
              | none => pure none
            info := info ++ s!"\n    uid {d.uid} replaced={← d.replaced.get} \
              fin={d.fin} frames={d.frames} sent={← d.sent.get} \
              delivered={← delivered s d.uid} hello@{← d.helloSent.get} \
              eof@{e} failed={← d.sendFailed.get} done={← d.done.get}"
        fail s!"uid {c.uid} (node {c.node}, live): a write failed: the server \
          closed it? (sent {← c.sent.get} of {c.frames}; local port {port}; \
          now {← IO.monoMsNow}, hello@{← c.helloSent.get}){info}"
      let ok ← waitDrained s (if c.fin then 4000 else 10000) do
        return (← delivered s c.uid) ≥ c.frames
      let got ← delivered s c.uid
      unless ok do
        if c.fin && got == 0 && !strictFin then continue
        fail s!"uid {c.uid} (node {c.node}, fin {c.fin}): {got} of \
          {c.frames} frames delivered within the bound"
    for c in all do
      if skip.contains c.uid then continue
      let mut expect := c.expectEof || (← c.replaced.get)
      if let some (u, true) ← c.replacer.get then
        if (← delivered s u) == 0 then continue
      let some w ← c.watch.get | continue
      if expect then
        let ok ← waitDrained s 8000 w.ended
        unless ok do
          let why := match c.kind with
            | .bad w => s!"bad ({w})"
            | .silent => "silent"
            | .honest => "replaced"
          let mut info := ""
          for d in all do
            if d.node == c.node then
              let e ← match ← d.watch.get with
                | some w => pure (← w.at?.get)
                | none => pure none
              info := info ++ s!"\n    uid {d.uid} replaced={← d.replaced.get} fin={d.fin} \
                frames={d.frames} sent={← d.sent.get} delivered={← delivered s d.uid} \
                hello@{← d.helloSent.get} eof@{e} failed={← d.sendFailed.get}"
          fail s!"uid {c.uid} {why}: still open after 8 s (now {← IO.monoMsNow}){info}"
      else if c.kind.isHonest && !c.fin then
        if ← w.ended then
          let port ← match ← c.fd.get with
            | some fd => localPort fd
            | none => pure "?"
          fail s!"uid {c.uid} (node {c.node}, live): closed by the server \
            (local port {port})"
    drain s
  finally
    closeAll all

def orderRun (g : Gen) (iter : Nat) : IO Unit := do
  let s ← setup (← g.u64)
  drain s
  let (ua, _) ← newUid s .honest 1 iter
  let (ub, _) ← newUid s .honest 1 iter
  let a ← mkClient ua 1 0 .honest false false
  let b ← mkClient ub 1 0 .honest false false
  try
    let (fa, na) ← connect s a
    IO.sleep 100
    paused.modify fun _ => true
    IO.sleep 20
    discard <| tcpSend fa #[hello s.seeds[1]! 1 0 na]
    let (fb, nb) ← connect s b
    discard <| tcpSend fb #[hello s.seeds[1]! 1 0 nb]
    IO.sleep 100
    paused.modify fun _ => false
    let some wa ← a.watch.get | fail "no watch"
    let some wb ← b.watch.get | fail "no watch"
    let ended ← waitFor 3000 (do return (← wa.ended) || (← wb.ended))
    check ended fun _ => "neither connection closed in 3 s"
    IO.sleep 100
    let aEnded ← wa.ended
    check (!(← wb.ended)) fun _ =>
      s!"node 1's newer connection B (uid {ub}) was closed and the older A \
        (uid {ua}, whose hello was written before B connected) kept \
        (A ended: {aEnded})"
  finally
    paused.modify fun _ => false
    closeAll #[a, b]

def orderTarget : Target where
  name := "order"
  doc := "reader: a node's older connection's hello, taken after its newer's"
  run := orderRun
  iters := 20
  hang := 30

def helloBoundRun (g : Gen) (iter : Nat) : IO Unit := do
  let s ← setup (← g.u64)
  drain s
  let node ← g.range 1 (numNodes - 1)
  let helloBody := (hello s.seeds[node]! node 0 (ByteArray.mk (.replicate 32 0))).size - 4
  let size ← g.pick #[helloBody + 1, helloBody + 2, 1000, 65536, maxFrame - 1,
    maxFrame, helloBody + 1 + (← g.below (maxFrame - helloBody))]
  let (ua, _) ← newUid s (.bad s!"first frame of {size} bytes") node iter
  let (ub, _) ← newUid s .honest node iter
  let n ← g.range 10 60
  let a ← mkClient ua node 0 (.bad "oversized") false true
  let b ← mkClient ub node n .honest false false
  try
    let (fa, _) ← connect s a
    let body ← g.bytes (min (size - 1) (← g.below 200))
    discard <| tcpSend fa #[putU32 .empty size ++ body]
    let t0 ← IO.monoMsNow
    let (fb, nb) ← connect s b
    let frames := (List.range n).toArray.map fun seq =>
      frameOf (mkPacket s.seeds ub seq node)
    discard <| tcpSend fb (#[hello s.seeds[node]! node 0 nb] ++ frames)
    let some wa ← a.watch.get | fail "no watch"
    let some wb ← b.watch.get | fail "no watch"
    let closed ← waitDrained s 1500 wa.ended
    let dt := (← IO.monoMsNow) - t0
    check closed fun _ =>
      s!"a pending connection whose first frame is {size} bytes (a hello's is \
        {helloBody}) still open {dt} ms after its size came"
    let ok ← waitDrained s 3000 do return (← delivered s ub) ≥ n
    let got ← delivered s ub
    let bEnded ← wb.ended
    check ok fun _ =>
      s!"node {node}'s connection B: {got} of {n} frames sent \
        with its hello delivered within 3 s (B closed: {bEnded})"
    check (!bEnded) fun _ =>
      s!"node {node}'s connection B, hello then {n} frames, closed by the server"
  finally
    closeAll #[a, b]
    drain s

def helloBoundTarget : Target where
  name := "hellobound"
  doc := "reader: a pending connection's first frame bigger than a hello is \
    refused at its size; an honest one's frames sent with its hello are not"
  run := helloBoundRun
  iters := 50
  hang := 30

def target : Target where
  name := "reader"
  doc := "inbound Reader (io_uring), serve, the hello gate, over localhost TCP"
  run := episode
  iters := 200
  hang := 120

end Fuzz.Net.Reader
