import Framework.Server.Bridge
import Framework.Server.Node
import FrameworkTest.LatchMain

open Server Server.Node Server.Bridge

namespace FrameworkZeroExtension

def write (v : Option Bool) : LatchAPI.Context := { write := fun () => v }

def members (dir : Runtime.Directory.Indexed) : Runtime.Directory :=
  ZeroExtensionProgram.restrict dir.dir fun k =>
    match dir.idOfKey? k with
    | some i => decide (i < (dir.size + 1) / 2)
    | none => false

def protocol : Protocol Runtime.Directory.Indexed Bool (Option Bool) :=
  let (prog, queries) := LatchMain.zeroExtensionBuild (Env := Env)
    (LazySig := LazySig)
  programProtocol prog queries
    (fun dir k =>
      match dir.idOfKey? k with
      | some i =>
        if i < (dir.size + 1) / 2 then
          some { members := members dir, role := .inl { user := 0, id := i } }
        else
          some { members := members dir, role := .inr 0 }
      | none => none)
    write (·.map (·.busy ()))
    fun r =>
      match r.role with
      | .inl p => s!"member(user := {p.user}, id := {p.id})"
      | .inr _ => "zero"

def driver (output : Queue (Option Bool)) : Driver (Option Bool) where
  State := Nat
  init := 0
  observe := fun n issued bit => do
    if issued then
      unless ← output.push bit do return none
      return some (n + 1)
    return some n
  progress := id

def writes : List Bool := [true, false, true, true, false]

def main (args : List String) : IO Unit := do
  let (cfg, set) ←
    Flags.parse "frameworkzeroextension" Flags.runtimeFlags args {}
  let cfg := { cfg with set }
  let (id, num, addrbook, listen) ← cluster cfg
  let ks ← keys cfg id num addrbook
  let output ← Queue.new
  let member := match ks.dir.idOfKey? ks.key with
    | some i => decide (i < (ks.dir.size + 1) / 2)
    | none => false
  runNode cfg ks id num addrbook listen protocol ks.dir (driver output)
      output.close fun load => do
    let result ← IO.asTask (prio := .dedicated) do
      let mut ok := true
      for v in writes do
        unless ← load.offer v do return false
        let .item bit ← output.pop | return false
        unless bit == (if member then some v else none) do ok := false
      return ok
    return do
      let ok := match ← IO.wait result with | .ok b => b | .error _ => false
      let role := if member then "member" else "zero"
      Net.println s!"node{id}: {role} {if ok then "ok" else "MISMATCH"}"

end FrameworkZeroExtension

def main (args : List String) : IO Unit := FrameworkZeroExtension.main args
