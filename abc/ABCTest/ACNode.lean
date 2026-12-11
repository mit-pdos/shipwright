import Async.Server.Runner
import ABC.AC.Main

namespace ACNode

def value : ByteArray := "ac-value".toUTF8

def deployment (dir : Runtime.Directory.Indexed) : ACMain.Deployment :=
  { directory := dir, honest := List.replicate dir.size true }

def showParams (p : ACMain.Parameters) : String :=
  s!"ac(size := {p.size}, id := {p.id})"

def test : Async.Server.Runner.OneShot ByteArray ACAPI.Query :=
  { input _ := some value
    done _ q := (q.confirmed ()).isSome
    check _ q := q.confirmed () == some value && (q.detected ()).isNone }

def main : List String → IO Unit := Async.Server.Runner.Deployed.main {
  name := "ac"
  build := ACMain.build
  cond := ACMain.conditions
  deployment
  ctx op := { submit := fun () => op }
  observe _ q := q
  showParams } test

end ACNode

def main (args : List String) : IO Unit := ACNode.main args
