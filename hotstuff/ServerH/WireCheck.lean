import ServerH.Hs

open Server

namespace ServerH.WireCheck

def fnv (h : UInt64) (b : ByteArray) : UInt64 :=
  b.foldl (fun h x => (h ^^^ x.toUInt64) * 1099511628211) h

def sampleProcs (clock : Nat) : Procedures where
  sign msg := .ready (ByteArray.mk #[(msg.size % 256).toUInt8])
  verify _ _ _ := { force := fun _ => true }
  hash msg := Crypto.sha512 msg
  clock _ := clock

def expected : String :=
    "hotstuff: frames 3733 notified 45 digest 7654111980395707232"

def expected42 : String :=
    "hotstuff 4+2: frames 1644 notified 14 digest 1804905133827217874"

def run (n clients : Nat) (label : String) : IO String := do
  let proto := ServerH.Hs.protocol kvApplication
  let some dir := Runtime.Directory.Indexed.ofEntries?
      ((List.range n).toArray.map fun i => (⟨s!"key{i}".toUTF8⟩, s!"node{i}"))
    | throw (IO.userError "directory")
  let some replicas := Runtime.Directory.Indexed.ofEntries?
      ((List.range (n - clients)).toArray.map fun i =>
        (⟨s!"key{i}".toUTF8⟩, s!"node{i}"))
    | throw (IO.userError "replicas")
  let ps := proto.makeParameters (ServerH.Hs.config kvApplication dir replicas
    { leader := 0, cduration := 10000*1000000, vduration := 100000*1000000,
        capacity := 128,
      allotment := 16, period := 100, window := 200, ppspeculate := 1 })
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

def main : IO UInt32 := do
  let r4 ← run 4 0 "hotstuff"
  IO.println r4
  let r42 ← run 6 2 "hotstuff 4+2"
  IO.println r42
  let ok := r4 == expected && r42 == expected42
  IO.println (if ok then "ok" else "MISMATCH")
  return (if ok then 0 else 1)

end ServerH.WireCheck

def main : IO UInt32 := ServerH.WireCheck.main
