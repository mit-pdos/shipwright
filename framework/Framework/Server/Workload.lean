import Std.Data.TreeMap
import Framework.Server.Net
import Framework.Server.Node
import Framework.Server.Prof

open Std Server.Net Server.Node

namespace Server.Workload

structure Samples where
  starts : Std.TreeMap Nat Nat compare := {}
  ends : Std.TreeMap Nat Nat compare := {}

def closedLoop {In Res σ : Type} (nsamples : Nat) (load : Load In)
    (output : Queue (Nat × Res)) (s0 : σ) (next : σ → In × σ)
    (report : Nat → In → Res → IO Unit) :
    IO (Task (Except IO.Error Samples)) :=
  IO.asTask (prio := .dedicated) do
    Prof.setThreadName "workload"
    let mut s : Samples := {}
    let mut g := s0
    for i in [0:nsamples] do
      let (op, g') := next g
      g := g'
      s := { s with starts := s.starts.insert i (← IO.monoNanosNow) }
      unless ← load.offer op do
        s := { s with starts := s.starts.erase i }
        break
      let .item (cnt, res) ← output.pop | break
      s := { s with ends := s.ends.insert cnt (← IO.monoNanosNow) }
      println s!"item received {cnt} @ {← wallNow}"
      report cnt op res
    return s

def openLoop {In Res : Type} (nsamples : Nat) (rate : Float) (load : Load In)
    (output : Queue (Nat × Res)) (op : Nat → In) (describe : Res → String) :
    IO (Task (Except IO.Error Samples)) := do
  let ends ← IO.mkRef ({} : Std.TreeMap Nat Nat compare)
  let received ← IO.asTask (prio := .dedicated) do
    Prof.setThreadName "results"
    repeat
      let .item (cnt, res) ← output.pop | break
      let t ← IO.monoNanosNow
      ends.modify (·.insert cnt t)
      println s!"item received {cnt} @ {← wallNow}{describe res}"
  IO.asTask (prio := .dedicated) do
    Prof.setThreadName "workload"
    let mut starts : Std.TreeMap Nat Nat compare := {}
    let t0 ← IO.monoNanosNow
    for i in [0:nsamples] do
      let x := op i
      let mut due ← IO.monoNanosNow
      if rate > 0 then
        due := t0 + (i.toFloat / rate * 1e9).toUInt64.toNat
        let now ← IO.monoNanosNow
        if due > now then IO.sleep ((due - now) / 1000000).toUInt32
      starts := starts.insert i due
      unless ← load.offer x do
        starts := starts.erase i
        break
    let _ ← IO.wait received
    return { starts, ends := ← ends.get }

def writeSamples (outdir : String) (id : Nat)
    (result : Task (Except IO.Error Samples)) : IO Unit := do
  let res ← match ← IO.wait result with
    | .ok s => pure s
    | .error e => die s!"workload: {e}"
  let dat ← IO.FS.Handle.mk (System.FilePath.mk outdir / s!"node{id}.dat")
      .write
  let tref ← IO.monoNanosNow
  let mut done := 0
  let mut total := 0
  for (cnt, st) in res.starts do
    total := total + 1
    if let some en := res.ends[cnt]? then
      done := done + 1
      let off0 : Int := ((st : Int) - tref).tdiv 1000
      let off1 : Int := ((en : Int) - tref).tdiv 1000
      dat.putStrLn s!"{off0},{off1}"
  dat.flush
  println s!"node-{id}: {done}/{total}"

def withHarness {In Obs Res α : Type} (outdir : String) (id : Nat)
    (driver : Queue (Nat × Res) → Driver Obs)
    (workload : Load In → Queue (Nat × Res) →
      IO (Task (Except IO.Error Samples)))
    (run : Driver Obs → IO Unit → (Load In → IO (IO Unit)) → IO α) : IO α := do
  let output ← Queue.new
  run (driver output) output.close fun load => do
    return writeSamples outdir id (← workload load output)

def withVerdict {In Obs α : Type} (entry : Nat) (label : String)
    (driver : Queue Obs → Driver Obs) (workload : Queue Obs → Load In → IO Bool)
    (run : Driver Obs → IO Unit → (Load In → IO (IO Unit)) → IO α) : IO α := do
  let output ← Queue.new
  run (driver output) output.close fun load => do
    let result ← IO.asTask (prio := .dedicated) (workload output load)
    return do
      let ok := match ← IO.wait result with | .ok b => b | .error _ => false
      println s!"node{entry}: {label} {if ok then "ok" else "MISMATCH"}"

end Server.Workload
