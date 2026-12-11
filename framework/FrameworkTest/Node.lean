import Framework.Server.Bridge
import Framework.Server.Node
import Framework.Server.TestNode
import FrameworkTest.LatchMain

open Server Server.Node Server.Bridge

namespace FrameworkNode

def write (v : Option Bool) : LatchAPI.Context := { write := fun () => v }

def ctx (v : Option Bool) :=
  ({ first :=
      ({ pp := write v, p := write v, c := write v } : JoinProgram3.X3 _ _ _),
     second := ({ iter := [0], kctx := fun _ => write v } :
         JoinProgram.MapContext Nat _) } :
    JoinProgram2Sum.X2 _ _)

def protocol : Protocol Runtime.Directory.Indexed Bool (List Bool) :=
  let (prog, queries) := LatchMain.build (Env := Env) (LazySig := LazySig)
  programProtocol prog queries
    (fun dir k =>
      match dir.idOfKey? k with
      | some i =>
        let p : LatchAPI.Parameters := { user := 0, id := i }
        some (((p, p), p), p)
      | none => none)
    ctx
    (fun q => [q.first.pp.busy (), q.first.p.busy (), q.first.c.busy (),
        (q.second.fn 0).busy ()])
    fun (((p, _), _), _) => s!"latch(user := {p.user}, id := {p.id})"

def driver (output : Queue (List Bool)) : Driver (List Bool) where
  State := Nat
  init := 0
  observe := fun n issued bits => do
    if issued then
      unless ← output.push bits do return none
      return some (n + 1)
    return some n
  progress := id

def writes : List Bool := [true, false, true, true, false]

def check (output : Queue (List Bool)) (load : Load Bool) : IO Bool := do
  let mut ok := true
  for v in writes do
    unless ← load.offer v do return false
    let .item bits ← output.pop | return false
    unless bits.all (· == v) do ok := false
  return ok

def main (args : List String) : IO Unit :=
  testMain "frameworknode" "latch" args (fun _ _ _ _ => pure ())
    (fun _ _ => protocol) (fun _ => driver) fun _ => check

end FrameworkNode

def main (args : List String) : IO Unit := FrameworkNode.main args
