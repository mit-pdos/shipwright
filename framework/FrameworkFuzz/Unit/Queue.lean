import FrameworkFuzz.Harness
import FrameworkFuzz.Unit.Diag
import Framework.Server.Queue

namespace FuzzUnit

open Fuzz Server

abbrev QItem := Nat × Nat

structure QRun where
  q : Queue QItem
  phase : IO.Ref (Std.HashMap String String)
  closeCalled : IO.Ref Bool
  got : Array (IO.Ref (Array QItem))

def QRun.at (run : QRun) (who what : String) : BaseIO Unit :=
  run.phase.modify (·.insert who what)

def producer (g : Gen) (run : QRun) (p n : Nat) : IO (Array Nat) := do
  let who := s!"p{p}"
  let mut accepted := #[]
  let mut seq := 0
  let mut owed := false
  while seq < n do
    let op ← g.below 10
    run.at who s!"op {op} seq {seq}/{n}"
    if op < 3 then
      let ok ← run.q.push (p, seq) (bounded := op != 2)
      if ok then accepted := accepted.push seq
      else check (← run.closeCalled.get) fun _ => s!"push refused before close"
      seq := seq + 1
    else if op < 7 then
      let k ← g.range 1 (min 5 (n - seq))
      let xs := (List.range k).toArray.map fun i => (p, seq + i)
      let d := op ≥ 5
      let ok ← run.q.pushAll xs (defer := d)
      if ok then
        accepted := accepted ++ xs.map (·.2)
        if d then owed := true
      else check (← run.closeCalled.get) fun _ => s!"pushAll refused before close"
      seq := seq + k
    else if op < 8 then
      run.q.flush
      owed := false
    else if op < 9 then IO.sleep 0
    else if ← g.chance 1 4 then IO.sleep 1
  if owed then run.q.flush
  run.at who "done"
  return accepted

partial def drainRest (run : QRun) (got : IO.Ref (Array QItem)) : IO Unit := do
  match ← run.q.popAll with
  | some xs => got.modify (· ++ xs); drainRest run got
  | none => return

def consumer (g : Gen) (run : QRun) (c : Nat) (got : IO.Ref (Array QItem)) :
    IO Unit := do
  let who := s!"c{c}"
  let mut fin := false
  while !fin do
    if ← g.chance 1 50 then IO.sleep 1
    let op ← g.below 5
    run.at who s!"op {op} got {(← got.get).size}"
    match op with
    | 0 | 1 =>
      match ← run.q.pop with
      | .item x => got.modify (·.push x)
      | .poked => pure ()
      | .closed => fin := true
    | 2 =>
      match ← run.q.pop (drain := false) with
      | .item x => got.modify (·.push x)
      | .poked => pure ()
      | .closed => drainRest run got; fin := true
    | 3 =>
      match ← run.q.tryPop with
      | some x => got.modify (·.push x)
      | none => pure ()
    | _ =>
      match ← run.q.popAll with
      | some xs => got.modify (· ++ xs)
      | none => fin := true
  run.at who "done"

def queueIter (multi : Bool) (g : Gen) (_ : Nat) : IO Unit := do
  let np ← g.range 1 4
  let nc ← if multi then g.range 2 3 else pure 1
  let cap ← if ← g.chance 1 3 then pure none else some <$> g.range 1 8
  let early ← g.chance 1 4
  let q : Queue QItem ← Queue.new cap
  let run : QRun := { q, phase := ← IO.mkRef {}, closeCalled := ← IO.mkRef false,
                      got := ← (List.range nc).toArray.mapM fun _ => IO.mkRef #[] }
  let stop ← IO.mkRef false
  let consumers ← (List.range nc).toArray.mapM fun c => do
    let g' ← g.split
    let got ← rf run.got c
    spawn (consumer g' run c got)
  let pokerG ← g.split
  let poker ← spawn do
    while !(← stop.get) do
      if ← pokerG.chance 1 2 then q.poke
      IO.sleep (← pokerG.below 3).toUInt32
    run.at "poker" "exited"
  let ns ← (List.range np).toArray.mapM fun _ => g.size 400
  let producers ← (List.range np).toArray.mapM fun p => do
    let g' ← g.split
    spawn (producer g' run p ns[p]!)
  let endWatch ← watchIter s!"queue cap={cap} np={np} nc={nc} early={early}" do
    q.mutex.lock
    let st ← q.state.get
    q.mutex.unlock
    let ph ← run.phase.get
    return s!"size={st.size} closed={st.closed} poked={st.poked} owed={st.owed} \
      threads={ph.toList}"
  let doClose : IO Unit := do
    publish run.closeCalled true
    q.close
  if early then
    IO.sleep (← g.below 4).toUInt32
    doClose
  run.at "main" "joining producers"
  let accepted ← producers.mapM join
  let total := accepted.foldl (· + ·.size) 0
  let received : IO Nat := do
    let mut n := 0
    for r in run.got do n := n + (← r.get).size
    return n
  unless early do
    let ok ← waitFor 3000 (do return (← received) ≥ total)
    unless ok do
      fail s!"lost wakeup: {← received} of {total} accepted items received \
        3 s after the producers finished (cap {cap}, {np} producers, \
        {nc} consumers)"
    doClose
  run.at "main" "joining consumers"
  for c in consumers do join c
  publish stop true
  run.at "main" "joining poker"
  join poker
  run.at "main" "joined"
  endWatch
  let mut seen : Std.HashSet QItem := {}
  for r in run.got do
    let xs ← r.get
    let mut last : Array Int := Array.replicate np (-1)
    for (p, s) in xs do
      check (p < np && accepted[p]!.contains s) fun _ =>
        s!"received ({p}, {s}), never accepted"
      check (!seen.contains (p, s)) fun _ => s!"received ({p}, {s}) twice"
      seen := seen.insert (p, s)
      check ((s : Int) > last[p]!) fun _ =>
        s!"producer {p}'s items out of order: {s} after {last[p]!}"
      last := last.set! p s
  check (seen.size == total) fun _ =>
    s!"{total} accepted, {seen.size} received (cap {cap}, early close {early})"

def queueTarget : Target where
  name := "queue"
  doc := "Queue with 1-4 producers (push/pushAll/defer/flush), one consumer \
    (pop/tryPop/popAll), a poker and a closer: no loss, dup or reorder, no \
    lost wakeup"
  run := queueIter false
  iters := 300

def queueMultiTarget : Target where
  name := "queue-multi"
  doc := "Queue as queue but with 2-3 consumers (Load's taken queue with \
    several workload threads)"
  run := queueIter true
  iters := 300

def boundedIter (g : Gen) (_ : Nat) : IO Unit := do
  let cap ← g.range 1 8
  let u ← g.below 11
  let q : Queue Nat ← Queue.new (some cap)
  for i in [0:u] do
    if ← g.chance 1 2 then discard <| q.push (1000 + i) (bounded := false)
    else discard <| q.pushAll #[1000 + i]
  let want := cap + 3
  let done ← IO.mkRef 0
  let pusher ← spawn do
    let mut n := 0
    for i in [0:want] do
      unless ← q.push i do return n
      n := n + 1
      publish done n
    return n
  let mut size := u
  let mut model := 0
  while size < cap && model < want do
    model := model + 1
    size := size + 1
  for _ in [0:← g.range 1 6] do
    let m := model
    let ok ← waitFor 2000 (do return (← done.get) ≥ m)
    unless ok do
      fail s!"bounded push: {← done.get} completed, {m} expected (cap {cap}, \
        {u} queued first, {size} in the queue)"
    IO.sleep 5
    let d ← done.get
    check (d == m) fun _ =>
      s!"bounded push: {d} completed with room for {m} (cap {cap}, {u} \
        unbounded first)"
    if size == 0 then continue
    let took ← match ← g.below 3 with
      | 0 => do pure (← q.tryPop).isSome
      | 1 => do
        match ← q.pop with
        | .item _ => pure true
        | _ => pure false
      | _ => do
        match ← q.popAll with
        | some xs =>
          size := size - (xs.size - 1)
          pure true
        | none => pure false
    if took then
      size := size - 1
      while size < cap && model < want do
        model := model + 1
        size := size + 1
  let m := model
  discard <| waitFor 2000 (do return (← done.get) ≥ m)
  IO.sleep 2
  q.close
  let n ← join pusher
  check (n == model) fun _ => s!"bounded push: {n} completed, model {model}"

def boundedTarget : Target where
  name := "queue-bounded"
  doc := "bounded push with no consumer blocks exactly when the queue is full; \
    each item taken lets one more through; close refuses the waiter"
  run := boundedIter
  iters := 300

end FuzzUnit
