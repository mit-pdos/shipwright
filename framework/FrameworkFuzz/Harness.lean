import FrameworkFuzz.Gen

namespace Fuzz

structure Target where
  name : String
  doc : String
  run : Gen → Nat → IO Unit
  iters : Nat := 1000
  hang : Nat := 30

structure Opts where
  seed : UInt64 := 1
  iters : Option Nat := none
  start : Nat := 0
  time : Option Nat := none
  hang : Option Nat := none
  verbose : Bool := false

partial def parseOpts : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--verbose" :: rest, o => parseOpts rest { o with verbose := true }
  | flag :: v :: rest, o =>
    match v.toNat? with
    | none => .error s!"{flag}: not a number: {v}"
    | some n =>
      match flag with
      | "--seed" => parseOpts rest { o with seed := n.toUInt64 }
      | "--iters" => parseOpts rest { o with iters := some n }
      | "--start" => parseOpts rest { o with start := n }
      | "--time" => parseOpts rest { o with time := some n }
      | "--hang" => parseOpts rest { o with hang := some n }
      | _ => .error s!"unknown flag {flag}"
  | [flag], _ => .error s!"{flag} wants a value"

def eprintln (s : String) : IO Unit := do
  let e ← IO.getStderr
  e.putStrLn s
  e.flush

initialize watch : IO.Ref (Nat × Nat × String) ← IO.mkRef (0, 0, "")

def startWatchdog : IO Unit := do
  let _ ← spawn do
    repeat
      IO.sleep 200
      let (_, deadline, what) ← watch.get
      if deadline != 0 && (← IO.monoMsNow) > deadline then
        eprintln s!"HANG {what}"
        IO.Process.exit 3
  return ()

def runTarget (exe : String) (t : Target) (o : Opts) : IO Unit := do
  let iters := o.iters.getD (if o.time.isSome then 1000000000 else t.iters)
  let t0 ← IO.monoMsNow
  let hang := o.hang.getD t.hang
  let mut done := 0
  for i in [o.start:o.start + iters] do
    if let some s := o.time then
      if (← IO.monoMsNow) - t0 > s * 1000 then break
    let repro := s!"{exe} {t.name} --seed {o.seed} --start {i} --iters 1"
    let w := (i, (← IO.monoMsNow) + hang * 1000,
      s!"target={t.name} seed={o.seed} iter={i} (over {hang}s): {repro}")
    watch.modify fun _ => w
    let g ← Gen.new (mixSeed o.seed i)
    try t.run g i
    catch e =>
      eprintln s!"FAIL target={t.name} seed={o.seed} iter={i}: {e}"
      eprintln s!"  rerun: {repro}"
      IO.Process.exit 1
    done := done + 1
    if o.verbose && done % 100 == 0 then
      eprintln s!"{t.name}: {done} iterations"
  watch.modify fun _ => (0, 0, "")
  eprintln s!"ok target={t.name} seed={o.seed} iterations={done} \
    ({(← IO.monoMsNow) - t0} ms)"

def main (exe : String) (targets : List Target) (args : List String) :
    IO UInt32 := do
  match args with
  | [] | ["list"] =>
    for t in targets do eprintln s!"{t.name}: {t.doc}"
    return 0
  | name :: rest =>
    let o ← match parseOpts rest {} with
      | .ok o => pure o
      | .error e => eprintln e; return 2
    let chosen := if name == "all" then targets
      else targets.filter (·.name == name)
    if chosen.isEmpty then
      eprintln s!"no target {name}; `{exe} list`"
      return 2
    startWatchdog
    for t in chosen do runTarget exe t o
    IO.Process.exit 0

end Fuzz
