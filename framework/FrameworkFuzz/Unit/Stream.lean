import FrameworkFuzz.Harness
import FrameworkFuzz.Unit.Wire
import Framework.Server.Net

namespace FuzzUnit

open Fuzz Server Server.Net Server.Wire

initialize readerCache : IO.Ref (Option Reader) ← IO.mkRef none

def theReader : IO Reader := do
  if let some r := ← readerCache.get then return r
  let r ← Reader.new 0 false (← Inbound.new)
  readerCache.set (some r)
  return r

def mkEvent (cid kind num : Nat) (data : ByteArray) : ByteArray :=
  ofList (beBytes 4 cid ++ beBytes 4 kind ++ beBytes 4 num) ++ data

def genSmallPacket (g : Gen) : BaseIO Packet := do
  let n ← g.below 4
  let sigs ← (List.range n).mapM fun _ => do g.bytes (← g.pick #[64, 64, 0, 5])
  let m ← if ← g.chance 1 30 then g.range 20000 200000 else g.size 600
  return { msg := ← cheapBytes g m, sigs }

def genTail (g : Gen) : BaseIO ByteArray := do
  match ← g.below 9 with
  | 0 =>
    return ofList (beBytes 4 (refMaxFrame + (← g.range 1 3) - 1 +
      (← g.pick #[0, 0, 1000, 2 ^ 31]))) ++ (← g.bytes (← g.size 20))
  | 1 =>
    return ofList (beBytes 4 refMaxFrame) ++ (← g.bytes (← g.size 100))
  | 2 =>
    let p ← genSmallPacket g
    let body := (refEncode p).extract 4 (refEncode p).size
    let bad ← mutate g p body
    return ofList (beBytes 4 bad.size) ++ bad ++ (← g.bytes (← g.size 30))
  | 3 =>
    let f := refEncode (← genSmallPacket g)
    return f.extract 0 (← g.below f.size)
  | 4 =>
    return ← g.bytes (← g.range 1 3)
  | 5 =>
    return ofList (beBytes 4 6 ++ beBytes 4 0 ++ beBytes 2 (← g.pick #[257, 65535]))
  | 6 =>
    return ofList (beBytes 4 (← g.below 4)) ++ (← g.bytes 3)
  | _ => return .empty

structure ConnPlan where
  cid : Nat
  stream : ByteArray
  events : Array ByteArray
  finish : Option Nat
deriving Inhabited

def genHelloSized (g : Gen) : BaseIO ByteArray := do
  let msg ← g.bytes (← g.below 56)
  let sigs ← if ← g.chance 3 4 then pure [← g.bytes 64] else pure []
  return refEncode { msg, sigs }

def genPlan (g : Gen) (cid : Nat) (pending : Bool) : BaseIO ConnPlan := do
  let mut s ← if pending then genHelloSized g else pure ByteArray.empty
  for _ in [0:← g.size 30] do s := s ++ refEncode (← genSmallPacket g)
  if ← g.chance 1 2 then s := s ++ (← genTail g)
  let cuts ← if ← g.chance 1 4 then
      pure ((List.range ((s.size + 16383) / 16384)).toArray.map fun i =>
        min 16384 (s.size - 16384 * i))
    else g.chunks s.size
  let mut events := #[]
  let mut off := 0
  for c in cuts do
    events := events.push (mkEvent cid rxData c (s.extract off (off + c)))
    off := off + c
  if ← g.chance 1 10 then
    let i ← g.below (events.size + 1)
    events := events.insertIdx! i (mkEvent cid rxData 0 .empty)
  let finish ← if ← g.chance 1 3 then some <$> g.pick #[0, 0, 104, 110, 32]
    else pure none
  return { cid, stream := s, events, finish }

structure RefConn where
  got : ByteArray := .empty
  pos : Nat := 0
  open_ : Bool := true
deriving Inhabited

def streamIter (g : Gen) (_ : Nat) : IO Unit := do
  let base ← theReader
  let k ← g.range 1 3
  let mut plans := #[]
  let mut r := { base with frames := #[], next := 0, dropped := #[],
                           woken := false, conns := {} }
  for j in [0:k] do
    let pending ← g.chance 1 2
    let p ← genPlan g (0x70000000 + j) pending
    plans := plans.push p
    let c : Conn :=
      { peer := s!"fuzz{p.cid}", node := if pending then none else some 1 }
    r := { r with conns := r.conns.insert p.cid.toUInt32 c }
  let mut queues := plans.map fun p =>
    p.events ++ (match p.finish with
      | some e => #[mkEvent p.cid rxEnd e .empty]
      | none => #[])
  let mut refs : Array RefConn := plans.map fun _ => {}
  let mut want : Array (Packet × UInt32) := #[]
  while queues.any (!·.isEmpty) do
    if ← g.chance 1 20 then
      r ← r.event (mkEvent (0x7F000000 + (← g.below 5)) rxData 3 (← g.bytes 3))
    if ← g.chance 1 30 then
      r ← r.event (mkEvent 0 rxWoken 0 .empty)
      check r.woken fun _ => "a wake event did not set woken"
      r := { r with woken := false }
    let live := (List.range queues.size).filter (!queues[·]!.isEmpty)
    let j ← g.pick live.toArray
    let ev := queues[j]![0]!
    queues := queues.set! j (queues[j]!.extract 1 queues[j]!.size)
    let cid := plans[j]!.cid
    r ← r.event ev
    let rc := refs[j]!
    if rc.open_ then
      let kind := rdBE ev 4 4
      if kind == 2 then refs := refs.set! j { rc with open_ := false }
      else
        let got := rc.got ++ ev.extract 12 ev.size
        let (fs, st) := refFrames got rc.pos #[]
        want := want ++ fs.map (·, cid.toUInt32)
        refs := refs.set! j (match st with
          | some pos => { got, pos }
          | none => { got, pos := rc.pos, open_ := false })
    check (r.frames.size == want.size) fun _ =>
      s!"conn {j}: {r.frames.size} frames out, reference {want.size}"
    for i in [0:want.size] do
      let (a, ca) := r.frames[i]!
      let (b, cb) := want[i]!
      check (ca == cb && packetEq a b) fun _ =>
        s!"frame {i} differs: cid {ca} vs {cb}, {a.msg.size}B vs {b.msg.size}B"
    let rc := refs[j]!
    match r.conns.get? cid.toUInt32 with
    | none => check (!rc.open_) fun _ =>
        s!"conn {j} closed, the reference has it open (pos {rc.pos} of \
          {rc.got.size}: tail {showBytes (rc.got.extract rc.pos rc.got.size)})"
    | some c =>
      check rc.open_ fun _ =>
        s!"conn {j} open, the reference says bad (pos {rc.pos} of {rc.got.size}: \
          tail {showBytes (rc.got.extract rc.pos rc.got.size)})"
      let tail := c.buf.extract c.pos c.buf.size
      let rtail := rc.got.extract rc.pos rc.got.size
      check (tail == rtail) fun _ =>
        s!"conn {j}: buffered {showBytes tail}, reference {showBytes rtail}"
      check (c.pos ≤ c.buf.size) fun _ => "pos past buf"
  for j in [0:plans.size] do
    let n := (r.dropped.filter (· == plans[j]!.cid.toUInt32)).size
    check (n == if refs[j]!.open_ then 0 else 1) fun _ =>
      s!"conn {j} dropped {n} times, open={refs[j]!.open_}"

def streamTarget : Target where
  name := "stream"
  doc := "Reader.event fed fabricated DATA/END events of 1-3 interleaved fake \
    connections: frames, closes and buffered remainders vs the reference"
  run := streamIter
  iters := 1000

def frameCost (n : Nat) : IO Nat := do
  let base ← theReader
  let cid : UInt32 := 0x7E000000
  let c0 : Conn := { peer := "cost", node := some 1 }
  let conns : Std.HashMap UInt32 Conn := ({} : Std.HashMap UInt32 Conn).insert cid c0
  let mut r := { base with frames := #[], dropped := #[], conns }
  let f := refEncode { msg := ByteArray.mk (Array.replicate n 7), sigs := [] }
  let evs := (List.range ((f.size + 16383) / 16384)).toArray.map fun i =>
    mkEvent cid.toNat rxData 0 (f.extract (16384 * i) (min f.size (16384 * (i + 1))))
  let t0 ← IO.monoMsNow
  for ev in evs do r ← r.event ev
  let t1 ← IO.monoMsNow
  check (r.frames.size == 1) fun _ => "the frame did not come out"
  return t1 - t0

def streamCostIter (_ : Gen) (_ : Nat) : IO Unit := do
  let small ← frameCost (1 <<< 20)
  let big ← frameCost (8 <<< 20)
  let max_ ← frameCost ((16 <<< 20) - 16)
  eprintln s!"streamcost: 1 MiB frame {small} ms, 8 MiB frame {big} ms, \
    16 MiB frame {max_} ms (linear would be ~8x and ~16x)"
  check (big ≤ 20 * max small 5) fun _ =>
    s!"reading one frame costs superlinear time in its size: 1 MiB {small} ms, \
      8 MiB {big} ms, in 16 KiB events"

def streamCostTarget : Target where
  name := "streamcost"
  doc := "the time Reader.event takes for one large frame in 16 KiB events: \
    1 MiB vs 8 MiB (quadratic buffering)"
  run := streamCostIter
  iters := 1
  hang := 300

end FuzzUnit
