import Std.Data.HashMap

namespace Server.Prof

open Std

@[extern "livebft_set_thread_name"]
opaque setThreadName : @& String → BaseIO Unit

@[extern "livebft_thread_cpu_ns"]
opaque threadCpuNs : BaseIO UInt64

@[extern "livebft_process_cpu_ns"]
opaque processCpuNs : BaseIO UInt64

structure Footprint where
  objs : UInt64
  bytes : UInt64
  deriving Inhabited

@[extern "livebft_footprint"]
opaque footprintRaw {α : Type} (x : @& α) : BaseIO Footprint

def footprint {α : Type} (x : α) : BaseIO Footprint := footprintRaw x

def bucketOf (v : Nat) : Nat :=
  if v == 0 then 0 else
    let e := v.log2
    let frac := if e ≥ 3 then (v >>> (e - 3)) % 8 else (v <<< (3 - e)) % 8
    e * 8 + frac + 1

def bucketFloor (b : Nat) : Nat :=
  if b == 0 then 0 else
    let e := (b - 1) / 8
    let f := (b - 1) % 8
    ((8 + f) <<< e) >>> 3

structure Hist where
  counts : Array Nat := #[]

def Hist.add (h : Hist) (v : Nat) : Hist :=
  let b := bucketOf v
  let c := if b < h.counts.size then h.counts else
    h.counts ++ Array.replicate (b + 1 - h.counts.size) 0
  ⟨c.modify b (· + 1)⟩

def Hist.percentile (h : Hist) (pct : Nat) : Nat := Id.run do
  let n := h.counts.foldl (· + ·) 0
  if n == 0 then return 0
  let rank := max 1 ((pct * n + 99) / 100)
  let mut seen := 0
  for b in [0:h.counts.size] do
    seen := seen + h.counts[b]!
    if seen ≥ rank then return bucketFloor b
  return bucketFloor h.counts.size

structure Stat where
  steps : Nat := 0
  wallNs : Nat := 0
  cpuNs : Nat := 0
  allocs : Nat := 0
  txs : Nat := 0
  maxWallNs : Nat := 0
  maxAllocs : Nat := 0
  wall : Hist := {}
  allocH : Hist := {}

structure Totals where
  steps : Nat := 0
  wallNs : Nat := 0
  cpuNs : Nat := 0
  allocs : Nat := 0
  txs : Nat := 0

structure Profiler where
  id : Nat
  outdir : System.FilePath
  start : Nat
  stats : IO.Ref (HashMap String Stat)
  totals : IO.Ref Totals
  heap : IO.FS.Handle
  lastSample : IO.Ref Nat
  lastWalk : IO.Ref Nat
  parts : List String

def every : Nat := 1000 * 1000 * 1000

def walkEvery : Nat := 5 * every

def Profiler.new (outdir : System.FilePath) (id start : Nat)
    (parts : List String) : IO Profiler := do
  let heap ← IO.FS.Handle.mk (outdir / s!"heap{id}.prof") .write
  let cols := parts.foldl (fun s p => s ++ s!",{p}_objs,{p}_bytes") ""
  heap.putStrLn
      s!"t_ms,rss_kb,hwm_kb,state_objs,state_bytes{cols},steps,busy_ms,cpu_ms,allocs,txs,committed,proc_cpu_ms"
  return { id, outdir, start, parts, heap,
           stats := ← IO.mkRef {}, totals := ← IO.mkRef {},
           lastSample := ← IO.mkRef 0, lastWalk := ← IO.mkRef 0 }

def kindOf (classify : ByteArray → String) (isMessage isTimeout hasOp : Bool)
    (msg : ByteArray) : String :=
  if isMessage then s!"message:{classify msg}"
  else if isTimeout then "timeout"
  else if hasOp then "load" else "interrupt"

def Profiler.step (p : Profiler) (kind : String)
    (wallNs cpuNs allocs txs : Nat) : IO Unit := do
  p.stats.modify fun m =>
    let s := m.getD kind {}
    m.insert kind { s with
      steps := s.steps + 1, wallNs := s.wallNs + wallNs, cpuNs :=
                     s.cpuNs + cpuNs,
      allocs := s.allocs + allocs, txs := s.txs + txs,
      maxWallNs := max s.maxWallNs wallNs, maxAllocs := max s.maxAllocs allocs,
      wall := s.wall.add wallNs, allocH := s.allocH.add allocs }
  p.totals.modify fun t =>
    { steps := t.steps + 1, wallNs := t.wallNs + wallNs, cpuNs :=
        t.cpuNs + cpuNs,
      allocs := t.allocs + allocs, txs := t.txs + txs }

def residentKb : IO (Nat × Nat) := do
  let text ← try IO.FS.readFile "/proc/self/status" catch _ => pure ""
  let field (name : String) : Nat :=
    match (text.splitOn "\n").find? (·.startsWith name) with
    | some line =>
      ((line.drop name.length).trimAscii.toString.splitOn " ").head!.toNat?.getD
          0
    | none => 0
  return (field "VmRSS:", field "VmHWM:")

def Profiler.sample (p : Profiler) (now committed : Nat)
    (state : Unit → BaseIO Footprint)
    (parts : Unit → BaseIO (List Footprint)) (force := false) : IO Unit := do
  let last ← p.lastSample.get
  unless force || now - last ≥ every do return
  p.lastSample.set now
  let (rss, hwm) ← residentKb
  let walk := force || now - (← p.lastWalk.get) ≥ walkEvery
  let (whole, cols) ← if walk then do
      p.lastWalk.set now
      let fp ← state ()
      let ps ← parts ()
      pure (s!"{fp.objs},{fp.bytes}",
          ps.foldl (fun s f => s ++ s!",{f.objs},{f.bytes}") "")
    else pure (",", p.parts.foldl (fun s _ => s ++ ",,") "")
  let t ← p.totals.get
  let proc ← processCpuNs
  p.heap.putStrLn (s!"{(now - p.start) / 1000000},{rss},{hwm},{whole}{cols}," ++
    s!"{t.steps},{t.wallNs / 1000000},{t.cpuNs / 1000000},{t.allocs},{t.txs},{committed}," ++
    s!"{proc.toNat / 1000000}")
  p.heap.flush

def Profiler.finish (p : Profiler) : IO Unit := do
  let stats :=
      (← p.stats.get).toList.toArray.qsort (fun a b => a.2.cpuNs > b.2.cpuNs)
  let us (ns : Nat) : String :=
    let s := toString (ns / 1000)
    s ++ "." ++ (toString (ns % 1000 + 1000)).drop 1
  let mut node :=
    "kind,steps,wall_ms,cpu_ms,allocs,txs,wall_mean_us,cpu_mean_us,allocs_mean,"
    ++ "wall_p50_us,wall_p90_us,wall_p99_us,wall_max_us,allocs_max\n"
  let mut alloc := "kind,allocs_floor,steps\n"
  for (kind, s) in stats do
    let n := max s.steps 1
    node := node ++
      s!"{kind},{s.steps},{s.wallNs / 1000000},{s.cpuNs / 1000000},{s.allocs},"
      ++ s!"{s.txs},{us (s.wallNs / n)},{us (s.cpuNs / n)},{s.allocs / n}," ++
      s!"{us (s.wall.percentile 50)},{us (s.wall.percentile 90)},{us (s.wall.percentile 99)}," ++
      s!"{us s.maxWallNs},{s.maxAllocs}\n"
    for b in [0:s.allocH.counts.size] do
      let c := s.allocH.counts[b]!
      if c > 0 then alloc := alloc ++ s!"{kind},{bucketFloor b},{c}\n"
  IO.FS.writeFile (p.outdir / s!"node{p.id}.prof") node
  IO.FS.writeFile (p.outdir / s!"alloc{p.id}.prof") alloc
  p.heap.flush

end Server.Prof
