import FrameworkFuzz.Unit.Diag

namespace FuzzUnit

open Fuzz

def setIsSafe : Bool :=
  Lean.version.major > 4 || (Lean.version.major == 4 && Lean.version.minor ≥ 35)

initialize knownLosses : IO.Ref Nat ← IO.mkRef 0

def lostSet (msg : String) : IO Unit := do
  if setIsSafe then fail msg
  let n ← knownLosses.modifyGet fun n => (n, n + 1)
  if n == 0 then
    IO.eprintln s!"note: {msg} -- the known lean4#14775 of Lean \
      {Lean.versionString}, fixed in v4.35.0; not counted as a failure"

def ioRefIter (viaModify : Bool) (g : Gen) (_ : Nat) : IO Unit := do
  let flag ← IO.mkRef false
  let readers ← g.range 1 3
  let ts ← (List.range readers).toArray.mapM fun _ => spawn do
    let mut n := 0
    while !(← flag.get) do n := n + 1
    return n
  IO.sleep (← g.below 2).toUInt32
  if viaModify then publish flag true else flag.set true
  let ok ← waitFor 2000 (do return (← ts.allM fun t => IO.hasFinished t))
  unless ok do
    let msg := s!"IO.Ref.{if viaModify then "modify" else "set"} true lost: a \
      reader still sees false 2 s later (flag now {← flag.get})"
    if viaModify then fail msg
    lostSet msg
    flag.modify fun _ => true
  for t in ts do discard <| join t

def ioRefTarget : Target where
  name := "ioref"
  doc := "runtime check: a set of an IO.Ref concurrent with get in a loop on \
    another thread is not lost (from Lean v4.35; before, lean4#14775 is noted)"
  run := ioRefIter false
  iters := 2000

def ioRefModifyTarget : Target where
  name := "ioref-modify"
  doc := "runtime check: the same with the flag set by modify (Diag.publish), \
    which the targets use"
  run := ioRefIter true
  iters := 2000

structure Pub where
  seq : Nat
  pad : Array Nat

def ioRefPublishIter (viaModify : Bool) (g : Gen) (_ : Nat) : IO Unit := do
  let k ← g.range 1 300
  let heap ← g.chance 1 2
  let rp ← IO.mkRef ({ seq := 0, pad := #[0] } : Pub)
  let rn ← IO.mkRef (0 : Nat)
  let stop ← IO.mkRef false
  let readers ← g.range 1 3
  let ts ← (List.range readers).toArray.mapM fun _ => spawn do
    let mut n := 0
    repeat
      let seq ← if heap then (·.seq) <$> rp.get else rn.get
      if seq == k || (← stop.get) then break
      n := n + 1
    return n
  for j in [1:k + 1] do
    if heap then
      let v : Pub := { seq := j, pad := #[j, j + 1] }
      if viaModify then rp.modify fun _ => v else rp.set v
    else
      if viaModify then rn.modify fun _ => j else rn.set j
    if ← g.chance 1 50 then IO.sleep 0
  let ok ← waitFor 2000 (do return (← ts.allM fun t => IO.hasFinished t))
  let now ← if heap then (·.seq) <$> rp.get else rn.get
  publish stop true
  for t in ts do discard <| join t
  unless ok do
    let msg := s!"IO.Ref.{if viaModify then "modify" else "set"} of {k} values \
      ({if heap then "heap" else "Nat"}) racing {readers} readers' get: the \
      last was lost, the ref holds value {now} 2 s later"
    if viaModify then fail msg
    lostSet msg

def ioRefPublishTarget : Target where
  name := "ioref-publish"
  doc := "runtime check: values published one after another by modify, as the \
    server's shared refs are (pbft's verify-ahead snapshot, the ticker's \
    lastTick), read by get on other threads: the last is never lost"
  run := ioRefPublishIter true
  iters := 2000

def ioRefPublishSetTarget : Target where
  name := "ioref-publish-set"
  doc := "the same published by set, as the server did before c62ff84e: a \
    loss fails from Lean v4.35, and is noted as lean4#14775 before"
  run := ioRefPublishIter false
  iters := 2000

end FuzzUnit
