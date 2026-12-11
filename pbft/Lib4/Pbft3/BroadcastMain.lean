import Framework.Link.TopLevel
import Framework.Linkaux.Spec
import Framework.Linkaux.Spec2
import Lib4.Pbft3.BroadcastImplementation
import Lib4.Pbft3.ClientImplementation
import Lib4.Pbft3.EphemeralBroadcastImplementation
import Lib4.Pbft3.EphemeralLogImplementation
import Lib4.Pbft3.EphemeralVoteImplementation
import Lib4.Pbft3.LogMultiviewImplementation
import Lib4.Pbft3.LogViewImplementation
import Lib4.Pbft3.PreprepareImplementation
import Lib4.Pbft3.ViewChangeVoteImplementation
import Lib4.Pbft3.ProgramBuilderSum2Example
import Lib4.Pbft3.ProgramBuilderSum2View

open Runtime (NodeID PublicKey Time)
open ProtocolDefinitions (SeqNum View)

namespace BroadcastMain

abbrev Parameters := BroadcastImplementation.ImplParameters

abbrev EBNode (LazySig : Type) :=
  (PreprepareImplementation.Node × EphemeralVoteImplementation.Node LazySig) ×
    EphemeralVoteImplementation.Node LazySig

abbrev ELNode (LazySig : Type) :=
  JoinProgram.MapNode EphemeralLogAPI.Parameters SeqNum (EBNode LazySig)

abbrev LVNode (LazySig : Type) :=
    ELNode LazySig × ViewChangeVoteImplementation.Node LazySig

abbrev Node (LazySig : Type) :=
  JoinProgram.MapNode LogMultiviewAPI.Parameters View
    (LVNode LazySig) × ClientImplementation.Node

abbrev Initializer (LazySig : Type) :=
    Runtime.Initializer Parameters (Node LazySig)

abbrev Handler (Env LazySig : Type) :=
  Runtime.Handler (Node LazySig) Env BroadcastAPI.Context LazySig

abbrev Program (Env LazySig : Type) :=
  Runtime.Program Parameters (Node LazySig) Env BroadcastAPI.Context LazySig

abbrev QueryHandler (LazySig : Type) :=
  Runtime.QueryHandler (Node LazySig) LazySig BroadcastAPI.Query

structure PrivConfig where
  leader : NodeID
  cduration : Time
  vduration : Time

abbrev Priv := PrivConfig

structure Config (Priv : Type) where
  directory : Runtime.Directory.Indexed
  client : NodeID
  priv : Priv

def makeRecord (d : Config Priv) :
    PublicKey → Option (BroadcastAPI.Parameters BroadcastImplementation.Private) :=
  fun k =>
    match d.directory.idOfKey? k with
    | some id =>
      some ({ dir := d.directory, client := d.client,
              priv :=
                { leader := d.priv.leader, cduration := d.priv.cduration,
                   vduration := d.priv.vduration },
              id := id } : BroadcastImplementation.ImplParameters)
    | none => none

def checkParameters (d : Config Priv) : Bool :=
  decide (d.priv.leader < d.directory.size) &&
    decide (d.client < d.directory.size)

def Environment {Priv} (d : Config Priv) (honest : PublicKey → Bool) : Prop :=
  Quorum.supermajority d.directory.size
    (Partition.count (d.directory.dir.ranked.map honest)) = true

def conditions {Priv : Type} :
    ProofBuilderImplementation.DeploymentConditions (Config Priv)
      BroadcastAPI.PublicParameters :=
  { NodeAssumptions := Environment,
    directoryOf := fun d => d.directory.dir,
    publicOf := fun d => { client := d.client } }

def build {Env LazySig : Type} :
    Runtime.Program (BroadcastAPI.Parameters BroadcastImplementation.Private) (Node LazySig) Env
        BroadcastAPI.Context LazySig ×
      Runtime.QueryHandler (Node LazySig) LazySig BroadcastAPI.Query :=
  let ppp := PreprepareImplementation.leaf (Env := Env) (LazySig := LazySig)
  let ep := EphemeralVoteImplementation.leaf (Env := Env) (LazySig := LazySig)
  let pppcp := ProgramBuilderSum3.fold3 (ProgramBuilderSum3.Tree3.mk ppp ep ep)

  let ebe := EphemeralBroadcastImplementation.edge
  let ebp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk pppcp ebe)

  let elx := ProgramBuilder.foldNat
    (ProgramBuilder.TreeNat.mk (EphemeralLogImplementation.pp0 ebp.pp0)
      EphemeralLogImplementation.pp ebp)
  let ele := ProgramBuilder.Edge.mk (EphemeralLogImplementation.pp0 ebp.pp0)
    Function_.identity
    EphemeralLogImplementation.context EphemeralLogImplementation.interface
  let elp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk elx ele)

  let vcp := ViewChangeVoteImplementation.leaf (Env := Env) (LazySig := LazySig)
  let elvc :=
      ProgramBuilderSum2View.fold2 (ProgramBuilderSum2View.Tree2.mk elp vcp)

  let lve := LogViewImplementation.edge
  let lvp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk elvc lve)

  let vx := ProgramBuilder.foldNat
    (ProgramBuilder.TreeNat.mk (LogMultiviewImplementation.pp0 lvp.pp0)
      LogMultiviewImplementation.pp lvp)
  let vxe := ProgramBuilder.Edge.mk (LogMultiviewImplementation.pp0 lvp.pp0)
    Function_.identity
    LogMultiviewImplementation.context LogMultiviewImplementation.interface
  let mvp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk vx vxe)

  let rrp := ClientImplementation.leaf (Env := Env) (LazySig := LazySig)
  let rrv := ProgramBuilderSum2Example.fold2
      (ProgramBuilderSum2Example.Tree2.mk mvp rrp)

  let be := BroadcastImplementation.edge
  let bp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk rrv be)

  ProgramBuilder.build bp

def buildConstructor {Env LazySig : Type} : Initializer LazySig :=
  (build (Env := Env) (LazySig := LazySig)).1.init

def buildHandler {Env LazySig : Type} : Handler Env LazySig :=
  (build (Env := Env) (LazySig := LazySig)).1.handle

def buildQueries {Env LazySig : Type} : QueryHandler LazySig :=
  (build (Env := Env) (LazySig := LazySig)).2

end BroadcastMain
