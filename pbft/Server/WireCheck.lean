import Server.Rsm
import Framework.NodeRuntime
import Lib4.Pbft3.SumCodec2View

open Server

def fnv (h : UInt64) (b : ByteArray) : UInt64 :=
  b.foldl (fun h x => (h ^^^ x.toUInt64) * 1099511628211) h

def sampleProcs (clock : Nat) : Procedures where
  sign msg := .ready (ByteArray.mk #[(msg.size % 256).toUInt8])
  verify _ _ _ := { force := fun _ => true }
  hash msg := Crypto.sha512 msg
  clock _ := clock

def expected : String :=
    "rsm: frames 2286 notified 55 digest 6793508978391532500"

def expected42 : String :=
    "rsm 4+2: frames 863 notified 18 digest 7251685430370068826"

def run (n clients : Nat) (label : String) (period : Nat := 100)
    (window : Nat := 200) : IO String := do
  let proto := Server.Rsm.protocol kvApplication
  let some dir := Runtime.Directory.Indexed.ofEntries?
      ((List.range n).toArray.map fun i => (⟨s!"key{i}".toUTF8⟩, s!"node{i}"))
    | throw (IO.userError "directory")
  let some replicas := Runtime.Directory.Indexed.ofEntries?
      ((List.range (n - clients)).toArray.map fun i =>
        (⟨s!"key{i}".toUTF8⟩, s!"node{i}"))
    | throw (IO.userError "replicas")
  let ps := proto.makeParameters (Server.Rsm.config kvApplication dir replicas
    { leader := 0, cduration := 10000*1000000, vduration := 100000*1000000,
        capacity := 128,
      allotment := 16, period := period, window := window, ppspeculate := 1 })
  let mut nodes : Array proto.Node := #[]
  for i in [0:n] do
    let some p := ps (dir.key! i) | throw (IO.userError "params")
    nodes := nodes.push (proto.init p)
  let mut queue : Array (Nat × Transmission) := #[]
  let mut h : UInt64 := 14695981039346656037
  let mut sent := 0
  let mut clock := 0
  let mut notified := 0
  for round in [0:80] do
    clock := clock + (if round < 50 then 1000000 else 200000000000)
    for i in [0:n] do
      let op : Option KVOp :=
          if i == round % n && (clients == 0 || n - clients ≤ i) &&
            (round < 40 || (round ≥ 60 && i != 0)) then
          some (if round % 3 == 0 then .write ⟨ByteArray.mk #[round.toUInt8],
              (by decide : 1 < 2 ^ 64)⟩
            else .read round.toUInt64)
        else none
      let ev := if op.isSome then Event.interrupt else Event.timeout clock
      let some cur := nodes[i]? | throw (IO.userError "node")
      let (nd, txs, qy) := proto.handle cur (sampleProcs clock) op ev
      nodes := nodes.set! i nd
      notified := notified + (qy.notifications ()).length
      for tx in txs do queue := queue.push (i, tx)
    let mut steps := 0
    while queue.size > 0 && steps < 5000 do
      let some (src, tx) := queue[0]? | break
      queue := queue.extract 1 queue.size
      steps := steps + 1
      let sigs := tx.sigs.map fun | .ready v => v | _ => .empty
      let dest := (dir.idOfAddress? tx.dest).getD n
      h := fnv (fnv h (ByteArray.mk #[src.toUInt8, dest.toUInt8])) tx.msg
      for s in sigs do h := fnv h s
      sent := sent + 1
      if dest < n && !(round ≥ 50 && (src == 0 || dest == 0)) then
        let some cur := nodes[dest]? | throw (IO.userError "node")
        let (nd, txs, qy) := proto.handle cur (sampleProcs clock) none
            (Event.message tx.msg sigs)
        nodes := nodes.set! dest nd
        notified := notified + (qy.notifications ()).length
        for t in txs do queue := queue.push (dest, t)
  return s!"{label}: frames {sent} notified {notified} digest {h}"

def expectedCk : String :=
    "rsm ckpt: frames 2512 notified 55 digest 6319608850463694646"

def main : IO UInt32 := do
  let rsm ← run 4 0 "rsm"
  IO.println rsm
  let rsm42 ← run 6 2 "rsm 4+2"
  IO.println rsm42
  let rsmck ← run 4 0 "rsm ckpt" (period := 4) (window := 8)
  IO.println rsmck
  let c : Codec.Bytes Nat := ⟨fun x => [x.toUInt8].toByteArray,
        fun l => l.data.toList.head?.map (·.toNat)⟩
  let codec := SumCodec2View.fold2Codec c c
  IO.println
      s!"view: {codec.enc (.broadcast 5)} {codec.enc (.viewChange 7)} {repr (codec.dec [1, 9].toByteArray)}"
  let view :=
      s!"{codec.enc (.broadcast 5)} {codec.enc (.viewChange 7)} {repr (codec.dec [1, 9].toByteArray)}"
  let ok := rsm == expected && rsm42 == expected42 && rsmck == expectedCk &&
      view == "[0, 5] [1, 7] some (JoinProgram2Sum.U2.second 9)"
  IO.println (if ok then "ok" else "MISMATCH")
  return (if ok then 0 else 1)
