import Server.Rsm
import Server.Apps
import Framework.NodeRuntime
import Framework.Server.Prof
import Framework.Std.DropLater

set_option compiler.extract_closed false

open Server

initialize wireSizes : Bool ← return (← IO.getEnv "STEPBENCH_WIRE").isSome

initialize hashTime : Bool ← return (← IO.getEnv "STEPBENCH_HASHTIME").isSome

initialize curKind : IO.Ref String ← IO.mkRef ""

initialize hashLog : Bool ← return (← IO.getEnv "STEPBENCH_HASHLOG").isSome

initialize stepLog : Bool ← return (← IO.getEnv "STEPBENCH_STEPLOG").isSome

initialize hashCalls : IO.Ref Nat ← IO.mkRef 0
initialize hashBytes : IO.Ref Nat ← IO.mkRef 0
initialize hashNs : IO.Ref Nat ← IO.mkRef 0

@[noinline] def cpuAfter (h : ByteArray) : BaseIO UInt64 := do
  let t ← Prof.threadCpuNs
  return t + (h.size * 0).toUInt64

unsafe def timedHashImpl (msg : ByteArray) : ByteArray := unsafeBaseIO do
  let t0 ← Prof.threadCpuNs
  let h := Crypto.sha512 msg
  let t1 ← cpuAfter h
  hashCalls.modify (· + 1)
  hashBytes.modify (· + msg.size)
  hashNs.modify (· + (t1 - t0).toNat)
  if hashLog then
    let k ← curKind.get
    let e ← IO.getStderr
    let _ ← (e.putStrLn s!"HASH {k}|{msg.size}|{(t1 - t0).toNat}|{(msg.extract 0 (min 12 msg.size)).toList}").toBaseIO
  return h

@[implemented_by timedHashImpl] def timedHash (msg : ByteArray) : ByteArray :=
  Crypto.sha512 msg

def hashCounters : IO (Nat × Nat × Nat) :=
  return (← hashCalls.get, ← hashBytes.get, ← hashNs.get)

def benchProcs (clock : Nat) : Procedures where
  sign msg := .ready (if wireSizes then ByteArray.mk (Array.replicate 64 (msg.size % 256).toUInt8)
    else ByteArray.mk #[(msg.size % 256).toUInt8])
  verify _ _ _ := { force := fun _ => true }
  hash msg := if hashTime then timedHash msg else Crypto.sha512 msg
  clock _ := clock

structure BAcc where
  steps : Nat := 0
  allocs : Nat := 0
  cpu : Nat := 0
  hcalls : Nat := 0
  hbytes : Nat := 0
  hns : Nat := 0
  maxCpu : Nat := 0

def bump (acc : Std.HashMap String BAcc) (key : String) (k allocs cpu : Nat)
    (h0 h1 : Nat × Nat × Nat := (0, 0, 0)) :
    Std.HashMap String BAcc :=
  let a := acc.getD key {}
  acc.insert key ⟨a.steps + 1 + 0 * k, a.allocs + allocs, a.cpu + cpu,
    a.hcalls + (h1.1 - h0.1), a.hbytes + (h1.2.1 - h0.2.1),
    a.hns + (h1.2.2 - h0.2.2), max a.maxCpu cpu⟩

def pad3 (i : Nat) : String :=
  let s := toString i
  "".pushn '0' (3 - s.length) ++ s

def keyName (i : Nat) : String :=
  let s := "key" ++ pad3 i
  if wireSizes then s.pushn '_' (32 - s.length) else s

initialize traceRef : IO.Ref (Array String) ← IO.mkRef #[]

initialize traceOn : Bool ← return (← IO.getEnv "STEPBENCH_TRACE").isSome

initialize probeRef : IO.Ref (Array String) ← IO.mkRef #[]

@[noinline] def probeKey (kind : String) : IO Unit :=
  probeRef.set ((Array.mkEmpty 1).push kind)

@[noinline] def markStep (kind : String) : IO Unit := do
  if hashLog then curKind.set kind
  if traceOn then traceRef.modify (·.push kind) else probeKey kind

initialize drainBudget : USize ←
  return ((← IO.getEnv "STEPBENCH_DRAIN").bind String.toNat?).getD 2 |>.toUSize

structure DAcc where
  chunks : Nat := 0
  entries : Nat := 0
  wallNs : Nat := 0
  lat : Array Nat := #[]
  maxPending : Nat := 0

def drainStep (d : DAcc) : IO DAcc := do
  let p ← pendingGarbage
  if p == 0 then return d
  let t0 ← IO.monoNanosNow
  let k ← drainGarbage drainBudget
  let t1 ← IO.monoNanosNow
  if k == 0 then return { d with maxPending := max d.maxPending p.toNat }
  return { d with
    chunks := d.chunks + 1
    entries := d.entries + k.toNat
    wallNs := d.wallNs + (t1 - t0)
    lat := d.lat.push (t1 - t0)
    maxPending := max d.maxPending p.toNat }

def roleOf (R i : Nat) : String :=
  if i == 0 then "leader" else if i < R then "follower" else "client"

def runBench {Machine Op Res : Type} [DecidableEq Machine] [DecidableEq Res]
    (app : Application Machine Op Res) (mkOp : Nat → Nat → Op)
    (R C perClient : Nat) : IO Unit := do
  let n := R + C
  let proto := Server.Rsm.protocol app
  let some dir := Runtime.Directory.Indexed.ofEntries?
      ((List.range n).toArray.map fun i => (⟨(keyName i).toUTF8⟩, s!"node{pad3 i}"))
    | throw (IO.userError "directory")
  let some replicas := Runtime.Directory.Indexed.ofEntries?
      ((List.range R).toArray.map fun i =>
        (⟨(keyName i).toUTF8⟩, s!"node{pad3 i}"))
    | throw (IO.userError "replicas")
  let ps := proto.makeParameters (Server.Rsm.config app dir replicas
    { leader := 0, cduration := 1000*1000000, vduration := 100000*1000000,
        capacity := 16 * n + 1,
      allotment := 16, period := 32 * R, window := 64 * R, ppspeculate := 1,
      maxBatch := 800 })
  let mut nodes : Array proto.Node := #[]
  for i in [0:n] do
    let some p := ps (dir.key! i) | throw (IO.userError "params")
    nodes := nodes.push (proto.init p)
  let some ph := nodes[0]? | throw (IO.userError "node")
  let mut queue : Array (Nat × Transmission) := #[]
  let mut qhead := 0
  let mut clock := 1000000
  let mut issued : Array Nat := Array.replicate n 0
  let mut done : Array Nat := Array.replicate n 0
  let mut acc : Std.HashMap String BAcc := {}
  let mut round := 0
  let mut totalDone := 0
  let mut dacc : DAcc := {}
  while totalDone < C * perClient && round < 100000 do
    round := round + 1
    clock := clock + 100000
    let procs := benchProcs clock
    for i in [R:n] do
      let ev : Option (Event × Option Op) :=
        if issued[i]! == done[i]! && issued[i]! < perClient then
          some (Event.interrupt, some (mkOp i issued[i]!))
        else if round % 8 == 0 then some (Event.timeout clock, none)
        else none
      if let some (ev, op) := ev then
        if op.isSome then issued := issued.set! i (issued[i]! + 1)
        let (cur, nodes') := nodes.swapAt! i ph
        nodes := nodes'

        let kind := if op.isSome then "load" else "timeout"
        let key := s!"{roleOf R i} {kind}"
        markStep key
        let h0 ← IO.getNumHeartbeats
        let hc0 ← hashCounters
        let c0 ← Prof.threadCpuNs
        let r ← IO.lazyPure fun _ => proto.handle cur procs op ev
        let k := r.2.1.length + (r.2.2.notifications ()).length
        let c1 ← Prof.threadCpuNs
        let h1 ← IO.getNumHeartbeats
        let hc1 ← hashCounters
        acc := bump acc key k (h1 - h0) (c1 - c0).toNat hc0 hc1
        dacc ← drainStep dacc
        nodes := nodes.set! i r.1
        done := done.set! i (done[i]! + (r.2.2.notifications ()).length)
        totalDone := totalDone + (r.2.2.notifications ()).length
        for tx in r.2.1 do queue := queue.push (i, tx)
    if round % 8 == 0 then
      for i in [0:R] do
        let (cur, nodes') := nodes.swapAt! i ph
        nodes := nodes'

        let key := s!"{roleOf R i} timeout"
        markStep key
        let h0 ← IO.getNumHeartbeats
        let hc0 ← hashCounters
        let c0 ← Prof.threadCpuNs
        let r ← IO.lazyPure fun _ =>
          proto.handle cur procs none (Event.timeout clock)
        let k := r.2.1.length + (r.2.2.notifications ()).length
        let c1 ← Prof.threadCpuNs
        let h1 ← IO.getNumHeartbeats
        let hc1 ← hashCounters
        acc := bump acc key k (h1 - h0) (c1 - c0).toNat hc0 hc1
        dacc ← drainStep dacc
        nodes := nodes.set! i r.1
        for tx in r.2.1 do queue := queue.push (i, tx)
    while qhead < queue.size do
      let some (src, tx) := queue[qhead]? | break
      qhead := qhead + 1
      let sigs := tx.sigs.map fun | .ready v => v | _ => .empty
      let dest := (dir.idOfAddress? tx.dest).getD n
      if dest < n then
        let (cur, nodes') := nodes.swapAt! dest ph
        nodes := nodes'

        let key := s!"{roleOf R dest} {Server.Report.classify tx.msg}"
        markStep key
        let h0 ← IO.getNumHeartbeats
        let hc0 ← hashCounters
        let c0 ← Prof.threadCpuNs
        let r ← IO.lazyPure fun _ =>
          proto.handle cur procs none (Event.message tx.msg sigs)
        let k := r.2.1.length + (r.2.2.notifications ()).length
        let c1 ← Prof.threadCpuNs
        let h1 ← IO.getNumHeartbeats
        let hc1 ← hashCounters
        acc := bump acc key k (h1 - h0) (c1 - c0).toNat hc0 hc1
        if stepLog then
          IO.eprintln s!"STEP {key}|{(c1 - c0).toNat}|{hc1.2.2 - hc0.2.2}|{hc1.2.1 - hc0.2.1}|{hc1.1 - hc0.1}"
        dacc ← drainStep dacc
        nodes := nodes.set! dest r.1
        if dest ≥ R then
          done := done.set! dest (done[dest]! + (r.2.2.notifications ()).length)
          totalDone := totalDone + (r.2.2.notifications ()).length
        let _ := src
        for t in r.2.1 do queue := queue.push (dest, t)
      if qhead > 4096 then
        queue := queue.extract qhead queue.size
        qhead := 0
  if let some path ← IO.getEnv "STEPBENCH_TRACE" then
    IO.FS.writeFile path (String.intercalate "\n" (← traceRef.get).toList ++ "\n")
  let ops := max 1 totalDone
  IO.println s!"stepbench: {R} replicas, {C} clients, {totalDone} ops in {round} rounds"
  IO.println "role kind                     steps   steps/op  allocs/step  allocs/op  cpu_us/step  cpu_us/op"
  let rows := acc.toList.toArray.qsort (fun a b => a.1 < b.1)
  let mut tot : Std.HashMap String (Nat × Nat) := {}
  for (k, a) in rows do
    let sp := a.steps.toFloat / ops.toFloat
    IO.println s!"{k.pushn ' ' (30 - k.length)} {a.steps}  {sp}  {a.allocs / max 1 a.steps}  {a.allocs.toFloat / ops.toFloat}  {a.cpu.toFloat / 1000 / a.steps.toFloat}  {a.cpu.toFloat / 1000 / ops.toFloat}"
    if hashTime && a.hcalls > 0 then
      let st := a.steps.toFloat
      IO.println s!"    hash: calls/step {a.hcalls.toFloat / st}  bytes/step {a.hbytes.toFloat / st}  hash_us/step {a.hns.toFloat / 1000 / st}  share of step {100 * a.hns.toFloat / (max 1 a.cpu).toFloat}%  max step cpu_us {a.maxCpu.toFloat / 1000}"
    let role := (k.splitOn " ").head!
    let t := tot.getD role (0, 0)
    tot := tot.insert role (t.1 + a.allocs, t.2 + a.cpu)
  for (role, (al, cpu)) in tot.toList do
    IO.println s!"TOTAL {role}: allocs/op {al.toFloat / ops.toFloat}  cpu_us/op {cpu.toFloat / 1000 / ops.toFloat}"
  let lat := dacc.lat.qsort (· < ·)
  let pct (q : Float) : Nat :=
    lat.getD (min (lat.size - 1) (q * lat.size.toFloat).toUInt64.toNat) 0
  IO.println s!"DRAIN budget {drainBudget}: chunks {dacc.chunks} entries {dacc.entries} total_us {dacc.wallNs.toFloat / 1000} us/op {dacc.wallNs.toFloat / 1000 / ops.toFloat} chunk_ns p50 {pct 0.5} p99 {pct 0.99} p99.9 {pct 0.999} max {lat.back?.getD 0} max_pending {dacc.maxPending} left {(← pendingGarbage)}"

def main (args : List String) : IO UInt32 := do
  let C := (args.getD 0 "32").toNat!
  let per := (args.getD 1 "200").toNat!
  let which := args.getD 2 "pay"
  if which == "kv" then
    runBench kvApplication (fun i _ => .read i.toUInt64) 4 C per
  else if which == "null" then
    let req := (args.getD 3 "1024").toNat!
    let rep := (args.getD 4 "1024").toNat!
    runBench (nullApplication rep)
      (fun i k => (Blob.ofBytes? (ByteArray.mk (Array.replicate req ((i + k) % 251).toUInt8))).getD {})
      4 C per
  else
    let n := 4 + C
    let keys : List Runtime.PublicKey := (List.range n).map fun i => ⟨(keyName i).toUTF8⟩
    let (bal, _) := generateBalances (mkStdGen 0) keys maxbalBench
    runBench (paymentsApplication bal)
      (fun i _ => .pay (keys.getD ((i + 1) % n) ⟨ByteArray.empty⟩) 1) 4 C per
  return 0
where
  maxbalBench : Nat := 100 * 1000 * 1000
