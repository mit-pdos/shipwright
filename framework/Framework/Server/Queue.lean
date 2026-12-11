import Std.Sync

namespace Server

open Std

structure Queue.State (α : Type) where
  items : Std.Queue α := .empty
  size : Nat := 0
  closed : Bool := false
  poked : Bool := false
  owed : Bool := false

structure Queue (α : Type) where
  mutex : BaseMutex
  ready : Condvar
  room : Condvar
  state : IO.Ref (Queue.State α)
  capacity : Option Nat

inductive Queue.Pop (α : Type) where
  | item (x : α)
  | poked
  | closed

namespace Queue

variable {α : Type}

def new (capacity : Option Nat := none) : BaseIO (Queue α) := do
  return { mutex := ← BaseMutex.new, ready := ← Condvar.new,
            room := ← Condvar.new,
           state := ← IO.mkRef {}, capacity }

@[inline] private def look (q : Queue α) (f : State α → Bool) : BaseIO Bool :=
  q.state.modifyGet fun st => (f st, st)

def push (q : Queue α) (x : α) (bounded := true) : BaseIO Bool := do
  q.mutex.lock
  if bounded then
    if let some cap := q.capacity then
      q.room.waitUntil q.mutex (q.look fun st => st.closed || st.size < cap)
  let ok ← q.state.modifyGet fun st =>
    if st.closed then (false, st)
    else (true, { st with items := st.items.enqueue x, size := st.size + 1 })
  q.mutex.unlock
  if ok then q.ready.notifyOne
  return ok

def pushAll (q : Queue α) (xs : Array α) (defer := false) : BaseIO Bool := do
  if xs.isEmpty then return true
  q.mutex.lock
  let ok ← q.state.modifyGet fun st =>
    if st.closed then (false, st)
    else (true, { st with items := xs.foldl (·.enqueue ·) st.items,
                          size := st.size + xs.size,
                          owed := st.owed || defer })
  q.mutex.unlock
  if ok && !defer then q.ready.notifyOne
  return ok

def flush (q : Queue α) : BaseIO Unit := do
  q.mutex.lock
  let owed ← q.state.modifyGet fun st => (st.owed, { st with owed := false })
  q.mutex.unlock
  if owed then q.ready.notifyOne

def poke (q : Queue α) : BaseIO Unit := do
  q.mutex.lock
  q.state.modify fun st => { st with poked := true }
  q.mutex.unlock
  q.ready.notifyOne

def close (q : Queue α) : BaseIO Unit := do
  q.mutex.lock
  q.state.modify fun st => { st with closed := true }
  q.mutex.unlock
  q.ready.notifyAll
  q.room.notifyAll

def pop (q : Queue α) (drain := true) : BaseIO (Pop α) := do
  q.mutex.lock
  q.ready.waitUntil q.mutex
      (q.look fun st => st.size > 0 || st.poked || st.closed)
  let r ← q.state.modifyGet fun st =>
    if st.closed && !drain then (.closed, st)
    else match st.items.dequeue? with
      | some (x, items) =>
         (.item x, { st with items, size := st.size - 1, poked := false })
      | none =>
        if st.poked then (.poked, { st with poked := false }) else (.closed, st)
  q.mutex.unlock
  if let .item _ := r then
    if q.capacity.isSome then q.room.notifyOne
  return r

def tryPop (q : Queue α) : BaseIO (Option α) := do
  q.mutex.lock
  let r ← q.state.modifyGet fun st =>
    if st.closed then (none, st)
    else match st.items.dequeue? with
      | some (x, items) => (some x, { st with items, size := st.size - 1 })
      | none => (none, st)
  q.mutex.unlock
  if r.isSome then
    if q.capacity.isSome then q.room.notifyOne
  return r

def popAll (q : Queue α) : BaseIO (Option (Array α)) := do
  q.mutex.lock
  q.ready.waitUntil q.mutex (q.look fun st => st.size > 0 || st.closed)
  let r ← q.state.modifyGet fun st =>
    if st.size == 0 then (none, st)
    else (some st.items.toArray,
           { st with items := .empty, size := 0, poked := false })
  q.mutex.unlock
  if r.isSome then
    if q.capacity.isSome then q.room.notifyAll
  return r

end Queue

end Server
