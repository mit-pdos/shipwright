import FrameworkFuzz.Harness
import FrameworkFuzz.Unit.Diag
import Framework.Server.Procs

namespace FuzzUnit

open Std Fuzz Server Server.Procs

initialize poolCache : IO.Ref (Array (Nat × Pool)) ← IO.mkRef #[]

def thePool (threads : Nat) : IO Pool := do
  if let some (_, p) := (← poolCache.get).find? (·.1 == threads) then return p
  let p ← Pool.new threads
  poolCache.modify (·.push (threads, p))
  return p

structure JobId where
  lane : Option Nat
  n : Nat
deriving BEq, Hashable, Repr, Inhabited

structure Log where
  mutex : BaseMutex
  started : IO.Ref (Array JobId)
  running : IO.Ref Nat

def mkJob (log : Log) (id : JobId) (sleepMs : Nat) : IO Unit := do
  log.mutex.lock
  log.started.modify (·.push id)
  log.running.modify (· + 1)
  log.mutex.unlock
  if sleepMs > 0 then IO.sleep sleepMs.toUInt32
  log.mutex.lock
  log.running.modify (· - 1)
  log.mutex.unlock

def jobsIter (g : Gen) (_ : Nat) : IO Unit := do
  let threads ← g.pick #[1, 1, 2, 3, 8]
  let pool ← thePool threads
  let some q := pool.jobs | fail "no pool"
  let log : Log := { mutex := ← BaseMutex.new, started := ← IO.mkRef #[],
                     running := ← IO.mkRef 0 }
  let mut own := 0
  let nops ← g.size 300
  for _ in [0:nops] do
    let sleepMs ← if ← g.chance 1 30 then g.below 3 else pure 0
    match ← g.below 8 with
    | 0 | 1 | 2 | 3 | 4 =>
      let d ← g.chance 1 2
      q.push (mkJob log ⟨none, own⟩ sleepMs) (defer := d)
      own := own + 1
    | 5 | 6 => q.flush
    | _ =>
      if ← g.chance 1 3 then IO.sleep (← g.below 3).toUInt32
  q.flush
  let ok ← waitFor 3000 do
    q.mutex.lock
    let st ← q.state.get
    q.mutex.unlock
    return st.total == 0 && st.parked == st.threads
  q.mutex.lock
  let st ← q.state.get
  q.mutex.unlock
  let started ← log.started.get
  unless ok do
    fail s!"lost wakeup: 3 s after the last flush, {st.total} jobs queued, \
      {st.parked} of {st.threads} threads parked, {started.size} of {own} \
      jobs run"
  check (!st.owed) fun _ => "a flush left the queue owing wakes"
  let mut seen : Std.HashSet JobId := {}
  for id in started do
    check (!seen.contains id) fun _ => s!"job {repr id} ran twice"
    seen := seen.insert id
  for n in [0:own] do
    check (seen.contains ⟨none, n⟩) fun _ => s!"job {n} never ran"
  if threads == 1 then
    let order := started.map (·.n)
    check (order == (List.range own).toArray) fun _ =>
      s!"jobs out of order: {order}"

def jobsTarget : Target where
  name := "jobs"
  doc := "the pool's Jobs from one protocol thread: push (defer), flush: \
    every job exactly once, no lost wakeup, nothing owed, FIFO with one thread"
  run := jobsIter
  iters := 300

end FuzzUnit
