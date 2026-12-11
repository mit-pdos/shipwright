namespace Fuzz

structure Rng where
  s : UInt64

def Rng.next (r : Rng) : UInt64 × Rng :=
  let s := r.s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

def mixSeed (seed : UInt64) (i : Nat) : UInt64 :=
  (Rng.next ⟨seed ^^^ (i.toUInt64 * 0xD1B54A32D192ED03)⟩).1

structure Gen where
  ref : IO.Ref Rng

namespace Gen

def new (seed : UInt64) : BaseIO Gen := return ⟨← IO.mkRef ⟨seed⟩⟩

def u64 (g : Gen) : BaseIO UInt64 := g.ref.modifyGet Rng.next

def split (g : Gen) : BaseIO Gen := do new (← g.u64)

def below (g : Gen) (n : Nat) : BaseIO Nat := do
  if n == 0 then return 0
  return (← g.u64).toNat % n

def range (g : Gen) (lo hi : Nat) : BaseIO Nat := do
  return lo + (← g.below (hi + 1 - lo))

def chance (g : Gen) (num den : Nat) : BaseIO Bool := do
  return (← g.below den) < num

def pick {α} [Inhabited α] (g : Gen) (xs : Array α) : BaseIO α := do
  return xs[← g.below xs.size]!

def size (g : Gen) (max : Nat) : BaseIO Nat := do
  let k ← g.below 16
  let n ← if k < 2 then g.pick #[0, 1, max]
    else if k < 9 then g.below 16
    else if k < 13 then g.below 256
    else if k < 15 then g.below 4096
    else g.below (max + 1)
  return Nat.min n max

def bytes (g : Gen) (n : Nat) : BaseIO ByteArray := do
  let mut out := ByteArray.emptyWithCapacity n
  let mut i := 0
  while i < n do
    let w ← g.u64
    for j in [0:8] do
      if i + j < n then out := out.push (w >>> (8 * j).toUInt64).toUInt8
    i := i + 8
  return out

def chunks (g : Gen) (n : Nat) : BaseIO (Array Nat) := do
  let mut out := #[]
  let mut left := n
  let whole ← g.chance 1 8
  while left > 0 do
    let c ← if whole then pure left else do
      let c ← g.size (Nat.min left 70000)
      pure (Nat.max 1 c)
    out := out.push (Nat.min c left)
    left := left - Nat.min c left
  return out

end Gen

def fuzzPrefix : String := "FUZZ: "

def fail {α} (msg : String) : IO α := throw (IO.userError (fuzzPrefix ++ msg))

def check (ok : Bool) (msg : Unit → String) : IO Unit := do
  unless ok do fail (msg ())

def showBytes (b : ByteArray) (max := 32) : String :=
  let hex := "0123456789abcdef".toList.toArray
  let s := (b.extract 0 max).foldl (init := "") fun s x =>
    (s.push hex[x.toNat / 16]!).push hex[x.toNat % 16]!
  if b.size > max then s!"{s}..({b.size} bytes)" else s

partial def waitFor (ms : Nat) (cond : IO Bool) (every : Nat := 2) : IO Bool := do
  let deadline := (← IO.monoMsNow) + ms
  let rec go : IO Bool := do
    if ← cond then return true
    if (← IO.monoMsNow) > deadline then return false
    IO.sleep every.toUInt32
    go
  go

def spawn {α} (act : IO α) : BaseIO (Task (Except IO.Error α)) :=
  IO.asTask act (prio := .dedicated)

def join {α} (t : Task (Except IO.Error α)) : IO α := do
  match ← IO.wait t with
  | .ok a => return a
  | .error e => throw e

end Fuzz
