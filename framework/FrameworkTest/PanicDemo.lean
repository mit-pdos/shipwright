namespace PanicDemo

def firstOrZero (xs : Array Nat) : Nat := xs[0]!

theorem firstOrZero_empty : firstOrZero #[] = 0 := by
  simp [firstOrZero]

partial def countDown (n : Nat) : Nat :=
  if n = 0 then 0 else countDown (n - 1)

theorem countDown_eq : countDown 3 = countDown 3 := rfl

def drain (n : Nat) : Nat := Id.run do
  let mut i := n
  while i > 0 do
    i := i - 1
  return i

theorem drain_eq : drain 3 = drain 3 := rfl

end PanicDemo

def main (args : List String) : IO Unit := do
  let f ← IO.mkRef PanicDemo.firstOrZero
  IO.println ((← f.get) (args.map String.length).toArray)
