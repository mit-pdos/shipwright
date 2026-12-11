import FrameworkFuzz.Harness
import FrameworkFuzz.Unit.Diag
import Framework.Server.Node

namespace FuzzUnit

open Fuzz Server Server.Net Server.Node

initialize wakerCache : IO.Ref (Option Waker) ← IO.mkRef none

def theWaker : IO Waker := do
  if let some w := ← wakerCache.get then return w
  let w ← Waker.new
  wakerCache.set (some w)
  return w

def loadIter (multi : Bool) (g : Gen) (_ : Nat) : IO Unit := do
  let w ← if multi then g.range 2 4 else pure 1
  let l : Load Nat := { waker := ← theWaker, own := ← Queue.new,
                        taken := ← Queue.new, offering := ← Std.BaseMutex.new }
  let takenOps ← IO.mkRef ({} : Std.HashSet Nat)
  let stop ← IO.mkRef false
  let quitStarted ← IO.mkRef false
  let quitDone ← IO.mkRef false
  let phase ← IO.mkRef ({} : Std.HashMap String String)
  let lg ← g.split
  let loop ← spawn do
    while !(← stop.get) do
      match ← l.own.tryPop with
      | some op =>
        phase.modify (·.insert "loop" s!"took {op}")
        takenOps.modify (·.insert op)
        if ← lg.chance 1 4 then IO.sleep (← lg.below 2).toUInt32
        let ok ← l.taken.push ()
        phase.modify (·.insert "loop" s!"pushed taken for {op}: {ok}")
      | none =>
        if ← lg.chance 1 8 then IO.sleep 1 else IO.sleep 0
    phase.modify (·.insert "loop" "exited")
  let quitAt ← if ← g.chance 1 3 then some <$> g.below 30 else pure none
  let workers ← (List.range w).toArray.mapM fun i => do
    let g' ← g.split
    spawn do
      let k ← g'.range 1 60
      let mut wrong : Option String := none
      for j in [0:k] do
        let op := i * 1000 + j
        let after ← quitDone.get
        phase.modify (·.insert s!"w{i}" s!"offer {op} ({j}/{k})")
        let ok ← l.offer op
        phase.modify (·.insert s!"w{i}" s!"offered {op} → {ok}")
        if ok then
          unless (← takenOps.get).contains op do
            wrong := wrong <|> some s!"workload {i}'s offer of op {op} answered \
              true before the loop took it ({w} workload threads)"
          check (!after) fun _ => s!"offer {op} answered true after the quit"
        else
          check (← quitStarted.get) fun _ =>
            s!"offer {op} answered false before any quit"
        if ← g'.chance 1 10 then IO.sleep 0
      phase.modify (·.insert s!"w{i}" "returning")
      return wrong
  let endWatch ← watchIter s!"load w={w} quitAt={quitAt}" do
    let dumpQ {α} (q : Queue α) : IO String := do
      q.mutex.lock
      let st ← q.state.get
      q.mutex.unlock
      return s!"size={st.size} closed={st.closed} poked={st.poked}"
    return s!"own: {← dumpQ l.own}; taken: {← dumpQ l.taken}; \
      quitStarted={← quitStarted.get} quitDone={← quitDone.get} \
      threads={(← phase.get).toList}"
  if let some t := quitAt then
    IO.sleep t.toUInt32
    publish quitStarted true
    l.own.close
    if ← g.chance 1 2 then IO.sleep 1
    l.taken.close
    publish quitDone true
  phase.modify (·.insert "main" "joining workers")
  let results ← workers.mapM join
  publish stop true
  phase.modify (·.insert "main" "joining loop")
  join loop
  phase.modify (·.insert "main" "joined")
  endWatch
  if quitAt.isNone then
    l.own.close
    l.taken.close
  for r in results do
    if let some msg := r then fail msg

def loadTarget : Target where
  name := "load"
  doc := "Load.offer from one workload thread (pbft's use) against a fake loop: \
    true only once its op is taken, false only around quit"
  run := loadIter false
  iters := 300

def loadMultiTarget : Target where
  name := "load-multi"
  doc := "Load.offer from 2-4 workload threads: whether true still means that \
    thread's own op was taken (API contract)"
  run := loadIter true
  iters := 300

end FuzzUnit
