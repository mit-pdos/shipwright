import FrameworkFuzz.Harness

namespace FuzzUnit

open Fuzz

def rf {β} (a : Array (IO.Ref β)) (i : Nat) : IO (IO.Ref β) :=
  match a[i]? with
  | some r => pure r
  | none => fail s!"no ref {i}"

def publish {β} (r : IO.Ref β) (v : β) : BaseIO Unit := r.modify fun _ => v

def watchIter (what : String) (dump : IO String) (ms : Nat := 15000) :
    IO (IO Unit) := do
  let done ← IO.mkRef false
  let _ ← spawn do
    let ok ← waitFor ms done.get (every := 50)
    unless ok do
      eprintln s!"STALL {what} after {ms} ms: {← dump}"
      IO.sleep 5000
      unless ← done.get do eprintln s!"STALL {what} +5 s: {← dump}"
  return publish done true

end FuzzUnit
