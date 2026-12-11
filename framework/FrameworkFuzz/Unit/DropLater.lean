import FrameworkFuzz.Gen
import FrameworkFuzz.Harness
import Framework.Std.DropLater

namespace FuzzUnit

open Fuzz

@[noinline] unsafe def exclusiveImpl (r : IO.Ref (Array Nat)) : BaseIO Bool :=
  r.modifyGet fun a => (isExclusiveUnsafe a, a)

@[implemented_by exclusiveImpl]
opaque exclusive (r : IO.Ref (Array Nat)) : BaseIO Bool

@[noinline] def dropTagged {α : Type} (x : α) (tag : Nat) : IO Nat := do
  let r ← IO.mkRef tag
  let t ← r.get
  return dropLater x t

def drainAll : IO Nat := do
  let mut n := 0
  repeat
    let k ← drainGarbage 64
    if k == 0 then break
    n := n + k.toNat
  return n

def keptVal (i len : Nat) : Array Nat :=
  (Array.range len).map fun j => 1000003 * i + j * j + 7

def dropLaterIter (g : Gen) (_ : Nat) : IO Unit := do
  discard drainAll
  check ((← pendingGarbage) == 0) fun _ => "pending after a full drain"
  let nk ← g.range 1 6
  let mut keeps : Array (IO.Ref (Array Nat)) := #[]
  let mut lens : Array Nat := #[]
  for i in [0:nk] do
    let len ← g.range 1 300
    keeps := keeps.push (← IO.mkRef (keptVal i len))
    lens := lens.push len
  let mut stack : Array (Option Nat) := #[]
  let ops ← g.range 1 300
  for op in [0:ops] do
    match ← g.below 10 with
    | 0 | 1 =>
      let v ← g.bytes (← g.size 4096)
      let tag ← g.below 100000
      let y ← dropTagged v tag
      check (y == tag) fun _ => s!"op {op}: dropLater answered {y}, not {tag}"
      stack := stack.push none
    | 2 =>
      let tag ← g.below 100000
      let y ← dropTagged (← g.below 1000) tag
      check (y == tag) fun _ => s!"op {op}: dropLater (scalar) answered {y}"
    | 3 | 4 =>
      let i ← g.below nk
      let some r := keeps[i]? | fail "no kept array"
      let a ← r.get
      let tag ← g.below 100000
      let y ← dropTagged a tag
      check (y == tag) fun _ => s!"op {op}: dropLater answered {y}, not {tag}"
      stack := stack.push (some i)
    | 5 | 6 =>
      let b ← g.below 21
      let k ← drainGarbage b.toUSize
      let want := Nat.min b stack.size
      check (k.toNat == want) fun _ =>
        s!"op {op}: drainGarbage {b} released {k}, the model {want} \
          (of {stack.size})"
      stack := stack.extract 0 (stack.size - want)
    | 7 =>
      let j ← g.below 50
      let t ← IO.asTask (prio := .dedicated) do
        let p0 ← pendingGarbage
        for _ in [0:j] do
          discard <| dropTagged (ByteArray.mk #[1, 2, 3]) 0
        let p1 ← pendingGarbage
        let d ← drainAll
        let p2 ← pendingGarbage
        return (p0, p1, d, p2)
      match ← IO.wait t with
      | .error e => throw e
      | .ok (p0, p1, d, p2) =>
        check (p0 == 0 && p1.toNat == j && d == j && p2 == 0) fun _ =>
          s!"op {op}: a fresh thread dropping {j}: pending {p0} -> {p1}, \
            drained {d}, then {p2}"
    | 8 =>
      let mut junk : Array ByteArray := #[]
      for _ in [0:← g.range 1 64] do
        junk := junk.push (ByteArray.mk (Array.replicate (← g.size 2048) 0x5a))
      check (junk.all fun b => b.data.all (· == 0x5a)) fun _ => "junk changed"
    | _ => pure ()
    let p ← pendingGarbage
    check (p.toNat == stack.size) fun _ =>
      s!"op {op}: pendingGarbage {p}, the model {stack.size}"
    for i in [0:nk] do
      let some r := keeps[i]? | fail "no kept array"
      let held := stack.any (· == some i)
      let ex ← exclusive r
      check (ex == !held) fun _ =>
        s!"op {op}: kept array {i} exclusive {ex}, but the model has \
          {if held then "a" else "no"} pending reference to it"
      let a ← r.get
      check (a == keptVal i lens[i]!) fun _ => s!"op {op}: kept array {i} changed"
  let d ← drainAll
  check (d == stack.size) fun _ => s!"final drain released {d}, the model {stack.size}"
  for i in [0:nk] do
    let some r := keeps[i]? | fail "no kept array"
    check (← exclusive r) fun _ => s!"kept array {i} still shared at the end"

def dropLaterTarget : Target where
  name := "droplater"
  doc := "dropLater / drainGarbage / pendingGarbage (ffi/prof.c DROPLATER): \
    counts, most recent first, released for real, per thread, against a model"
  run := dropLaterIter
  iters := 2000

end FuzzUnit
