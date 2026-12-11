import FrameworkFuzz.Unit.Jobs

namespace FuzzUnit

open Fuzz Server Server.Procs

unsafe def countedImpl (cnt : IO.Ref Nat) (v delay : Nat) (_ : Unit) : Nat :=
  unsafeBaseIO do
    cnt.modify (· + 1)
    if delay > 0 then IO.sleep delay.toUInt32
    return v

@[implemented_by countedImpl, noinline]
opaque counted (cnt : IO.Ref Nat) (v delay : Nat) : Unit → Nat

def slotIter (g : Gen) (_ : Nat) : IO Unit := do
  let ns ← g.range 1 4
  let usePool ← g.chance 1 3
  let pool ← if usePool then thePool (← g.pick #[1, 2, 8]) else pure { jobs := none }
  let mut slots : Array (Pending Nat) := #[]
  let mut counts : Array (IO.Ref Nat) := #[]
  let mut pooled : Array Bool := #[]
  for k in [0:ns] do
    let cnt ← IO.mkRef 0
    let v := 1000 + k
    let delay ← if ← g.chance 1 4 then g.below 3 else pure 0
    let work := counted cnt v delay
    let viaPool ← if usePool then g.chance 1 2 else pure false
    let p ← if viaPool then
        (·.1) <$> pool.start work
      else if ← g.chance 1 10 then pure (Pending.ready v)
      else (Pending.later ·.1) <$> Slot.new work
    slots := slots.push p
    counts := counts.push cnt
    pooled := pooled.push viaPool
  let tries ← (List.range ns).toArray.mapM fun _ => IO.mkRef 0
  let took ← (List.range ns).toArray.mapM fun _ => IO.mkRef false
  let nt ← g.range 2 8
  let arrived ← IO.mkRef 0
  let threads ← (List.range nt).toArray.mapM fun _ => do
    let g' ← g.split
    spawn do
      arrived.modify (· + 1)
      while (← arrived.get) < nt do pure ()
      for _ in [0:← g'.range 1 12] do
        let k ← g'.below ns
        let v := 1000 + k
        match slots[k]!, ← g'.below 5 with
        | .later s, 0 =>
          publish (← rf took k) true
          let x ← s.force
          check (x == v) fun _ => s!"force answered {x}, not {v}"
        | p, 1 =>
          if p matches .later _ then publish (← rf took k) true
          let x ← p.wait
          check (x == v) fun _ => s!"wait answered {x}, not {v}"
        | p, _ =>
          match ← p.peek with
          | some ⟨x, _⟩ => check (x == v) fun _ => s!"peek answered {x}, not {v}"
          | none => pure ()
  if usePool then pool.flush
  for t in threads do join t
  for k in [0:ns] do
    let v := 1000 + k
    let tr ← (← rf tries k).get
    let taken := (← (← rf took k).get) || pooled[k]!
    if let .ready _ := slots[k]! then continue
    if pooled[k]! then
      let ok ← waitFor 3000 (do return (← (← rf counts k).get) ≥ 1)
      check ok fun _ => s!"slot {k} started on the pool never ran"
      discard <| waitFor 1000 (do return (← slots[k]!.peek).isSome)
    let c ← (← rf counts k).get
    check (c ≤ 1) fun _ => s!"slot {k}'s work ran {c} times (tryRun true {tr})"
    check (tr ≤ 1) fun _ => s!"slot {k}: tryRun answered true {tr} times"
    check (tr ≤ c) fun _ => s!"slot {k}: tryRun true but the work ran {c} times"
    check (c == if taken then 1 else 0) fun _ =>
      s!"slot {k}: taken {taken}, work ran {c} times"
    match ← slots[k]!.peek with
    | some ⟨x, _⟩ =>
      check (taken && x == v) fun _ => s!"slot {k}: peek {x}, taken {taken}"
    | none => check (!taken) fun _ => s!"slot {k}: taken, yet peek answers none"

def slotTarget : Target where
  name := "slot"
  doc := "Slot/Pending: 2-8 threads force/wait/peek the same slots, some \
    also on a pool: work once, values right"
  run := slotIter
  iters := 1000

end FuzzUnit
