import Async.Server.Runner
import PB.Main

open Runtime (NodeID)

namespace PBNode

def sender : NodeID := 1

def input : ByteArray × ByteArray := ("pb-value".toUTF8, "pb-proof".toUTF8)

def deployment (dir : Runtime.Directory.Indexed) : PBMain.Deployment :=
  { directory := dir, honest := List.replicate dir.size true, sender }

def done (id : NodeID) (q : PBAPI.Query) : Bool :=
  if id == sender then (q.cert ()).isSome else (q.echoed ()).isSome

def check (id : NodeID) (q : PBAPI.Query) : Bool :=
  if id == sender then
    match q.cert () with
    | some (v, p, ts) => (v, p) == input && q.verifyCert v p ts
    | none => false
  else
    q.echoed () == some input

def showParams (p : PBMain.Parameters) : String :=
  s!"pb(sender := {p.sender}, size := {p.size}, id := {p.id})"

def test : Async.Server.Runner.OneShot (ByteArray × ByteArray) PBAPI.Query :=
  { input id := if id == sender then some input else none
    done
    check }

def main : List String → IO Unit := Async.Server.Runner.Deployed.main {
  name := "pb"
  build := PBMain.build
  cond := PBMain.conditions
  deployment
  ctx op := { propose := fun () => op }
  observe _ q := q
  showParams } test

end PBNode

def main (args : List String) : IO Unit := PBNode.main args
