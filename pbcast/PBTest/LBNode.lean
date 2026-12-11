import Async.Server.Runner
import PB.LB.Main

open Server.Bridge (LazySig Env)
open Runtime (NodeID)

namespace LBNode

def sender : NodeID := 1

def value : ByteArray := "lb-value".toUTF8

abbrev Obs := LBAPI.Query × (ByteArray → ByteArray → Bool)

def deployment (dir : Runtime.Directory.Indexed) : LBMain.Deployment :=
  { directory := dir, honest := List.replicate dir.size true, sender }

def done (id : NodeID) (q : LBAPI.Query) : Bool :=
  if id == sender then (q.cert ()).isSome else (q.lock ()).isSome

def check (id : NodeID) (obs : Obs) : Bool :=
  let (q, verify) := obs
  let codec :=
    (LBImplementation.program (Env := Env) (LazySig := LazySig)).codec
  let lockOk (v ts1 : ByteArray) :=
    v == value && verify (codec.enc (.first (.propose v ByteArray.empty))) ts1
  if id == sender then
    match q.cert () with
    | some (v, ts1, ts2) =>
      lockOk v ts1 && verify (codec.enc (.second (.propose v ts1))) ts2
    | none => false
  else
    match q.lock () with
    | some (v, ts1) => lockOk v ts1
    | none => false

def showParams (p : LBMain.Parameters) : String :=
  s!"lb(sender := {p.sender}, size := {p.size}, id := {p.id})"

def test : Async.Server.Runner.OneShot ByteArray Obs :=
  { input id := if id == sender then some value else none
    done id obs := done id obs.1
    check }

def main : List String → IO Unit := Async.Server.Runner.Deployed.main {
  name := "lb"
  build := LBMain.build
  cond := LBMain.conditions
  deployment
  ctx op := { propose := fun () => op }
  observe qp q := (q, fun msg ts => qp.threshold.verifyThreshold msg ts ())
  showParams } test

end LBNode

def main (args : List String) : IO Unit := LBNode.main args
