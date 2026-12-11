import Async.Server.Runner
import ABC.ABC.Main

namespace ABCNode

def value : ByteArray := "abc-value".toUTF8

def deployment (dir : Runtime.Directory.Indexed) : ABCMain.Deployment :=
  { directory := dir, honest := List.replicate dir.size true, leader := 0 }

def showParams (p : ABCMain.Parameters) : String :=
  s!"abc(leader := {p.leader}, size := {p.size}, id := {p.id})"

def test : Async.Server.Runner.OneShot ByteArray ABCAPI.Query :=
  { input _ := some value
    done _ q := (q.decided ()).isSome
    check _ q := q.decided () == some value && (q.detected ()).isNone }

def main : List String → IO Unit := Async.Server.Runner.Deployed.main {
  name := "abc"
  build := ABCMain.build
  cond := ABCMain.conditions
  deployment
  ctx op := { propose := fun () => op }
  observe _ q := q
  showParams } test

end ABCNode

def main (args : List String) : IO Unit := ABCNode.main args
