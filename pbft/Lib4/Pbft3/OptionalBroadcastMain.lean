import Framework.Link.TopLevel
import Framework.Linkaux.Spec
import Framework.Linkaux.Spec2
import Lib4.Pbft3.ClientImplementation
import Lib4.Pbft3.EphemeralBroadcastImplementation
import Lib4.Pbft3.EphemeralVoteImplementation
import Lib4.Pbft3.MultiviewImplementation
import Lib4.Pbft3.OptionalBroadcastImplementation
import Lib4.Pbft3.PreprepareImplementation
import Lib4.Pbft3.ViewChangeVoteImplementation
import Lib4.Pbft3.ViewImplementation
import Lib4.Pbft3.ProgramBuilderSum2Example
import Lib4.Pbft3.ProgramBuilderSum2View

open Runtime (NodeID PublicKey Time)
open ProtocolDefinitions (View)

namespace OptionalBroadcastMain

abbrev Parameters := OptionalBroadcastImplementation.ImplParameters

abbrev Node (LazySig : Type) :=
  JoinProgram.MapNode MultiviewAPI.Parameters View
    (((PreprepareImplementation.Node ×
      EphemeralVoteImplementation.Node LazySig) ×
      EphemeralVoteImplementation.Node LazySig) ×
        ViewChangeVoteImplementation.Node LazySig) ×
  ClientImplementation.Node

abbrev Initializer (LazySig : Type) :=
    Runtime.Initializer Parameters (Node LazySig)

abbrev Handler (Env LazySig : Type) :=
  Runtime.Handler (Node LazySig) Env OptionalBroadcastAPI.Context LazySig

abbrev Program (Env LazySig : Type) :=
  Runtime.Program Parameters (Node LazySig) Env
    OptionalBroadcastAPI.Context LazySig

abbrev QueryHandler (LazySig : Type) :=
  Runtime.QueryHandler (Node LazySig) LazySig OptionalBroadcastAPI.Query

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
    PublicKey → Option (OptionalBroadcastAPI.Parameters OptionalBroadcastImplementation.Private) :=
  fun k =>
    match d.directory.idOfKey? k with
    | some id =>
      some ({ dir := d.directory, client := d.client,
              priv :=
                { leader := d.priv.leader, cduration := d.priv.cduration,
                   vduration := d.priv.vduration },
              id := id } : OptionalBroadcastImplementation.ImplParameters)
    | none => none

def checkParameters (d : Config Priv) : Bool :=
  decide (d.priv.leader < d.directory.size) &&
    decide (d.client < d.directory.size)

def Environment {Priv} (d : Config Priv) (honest : PublicKey → Bool) : Prop :=
  Quorum.supermajority d.directory.size
    (Partition.count (d.directory.dir.ranked.map honest)) = true

def conditions {Priv : Type} :
    ProofBuilderImplementation.DeploymentConditions (Config Priv)
      OptionalBroadcastAPI.PublicParameters :=
  { NodeAssumptions := Environment,
    directoryOf := fun d => d.directory.dir,
    publicOf := fun d => { client := d.client } }

def build {Env LazySig : Type} :
    Runtime.Program (OptionalBroadcastAPI.Parameters OptionalBroadcastImplementation.Private) (Node LazySig) Env
        OptionalBroadcastAPI.Context LazySig ×
      Runtime.QueryHandler (Node LazySig) LazySig OptionalBroadcastAPI.Query :=
  let ppp := PreprepareImplementation.leaf (Env := Env) (LazySig := LazySig)
  let ep := EphemeralVoteImplementation.leaf (Env := Env) (LazySig := LazySig)
  let pppcp := ProgramBuilderSum3.fold3 (ProgramBuilderSum3.Tree3.mk ppp ep ep)

  let ebe := EphemeralBroadcastImplementation.edge
  let ebp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk pppcp ebe)

  let vcp := ViewChangeVoteImplementation.leaf (Env := Env) (LazySig := LazySig)
  let ebvc :=
      ProgramBuilderSum2View.fold2 (ProgramBuilderSum2View.Tree2.mk ebp vcp)

  let ve := ViewImplementation.edge
  let vp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk ebvc ve)

  let vx := ProgramBuilder.foldNat
    (ProgramBuilder.TreeNat.mk (MultiviewImplementation.pp0 vp.pp0)
        MultiviewImplementation.pp vp)
  let vxe := ProgramBuilder.Edge.mk (MultiviewImplementation.pp0 vp.pp0)
    Function_.identity
    MultiviewImplementation.context MultiviewImplementation.interface
  let mvp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk vx vxe)

  let rrp := ClientImplementation.leaf (Env := Env) (LazySig := LazySig)
  let rrv := ProgramBuilderSum2Example.fold2
      (ProgramBuilderSum2Example.Tree2.mk mvp rrp)

  let obe := OptionalBroadcastImplementation.edge
  let obp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk rrv obe)

  ProgramBuilder.build obp

def buildConstructor {Env LazySig : Type} : Initializer LazySig :=
  (build (Env := Env) (LazySig := LazySig)).1.init

def buildHandler {Env LazySig : Type} : Handler Env LazySig :=
  (build (Env := Env) (LazySig := LazySig)).1.handle

def buildQueries {Env LazySig : Type} : QueryHandler LazySig :=
  (build (Env := Env) (LazySig := LazySig)).2

end OptionalBroadcastMain
