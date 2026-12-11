import Framework.Link.TopLevel
import Framework.Linkaux.Spec
import Framework.Linkaux.Spec2
import Lib4.Pbft3.ExecutorImplementation
import Lib4.Pbft3.PreprepareImplementation
import Lib4.Pbft3.RSMMain
import Lib4.Pbft3.ProgramBuilderSum2Example
import Lib4H.HotStuff.RelayedVoteImplementation
import Lib4H.HotStuff.HSViewChangeVoteImplementation
import Lib4H.HotStuff.HotStuffRoundImplementation
import Lib4H.HotStuff.HotStuffViewImplementation
import Lib4H.HotStuff.ChainImplementation
import Lib4H.HotStuff.ChainStateImplementation
import Lib4H.HotStuff.RClientsImplementation
import Lib4H.HotStuff.HotStuffLogServiceImplementation

open Runtime (NodeID Time Event Signature Verifier PublicKey)
open ProtocolDefinitions (SeqNum View)

namespace HotStuffMain

abbrev Parameters (Machine : Type) := RSMImplementation.ImplParameters Machine

abbrev RoundNode (LazySig : Type) :=
  PreprepareImplementation.Node × ((RelayedVoteImplementation.Node LazySig ×
      RelayedVoteImplementation.Node LazySig) ×
      RelayedVoteImplementation.Node LazySig)

abbrev ViewNode (LazySig : Type) :=
  RoundNode LazySig × HSViewChangeVoteImplementation.Node LazySig

abbrev ViewsNode (LazySig : Type) :=
  JoinProgram.MapNode ChainAPI.Parameters Nat (ViewNode LazySig)

abbrev LogServiceNode (LazySig : Type) :=
  (ViewsNode LazySig × ChainStateImplementation.Node) ×
    RClientsImplementation.Node

abbrev Node (LazySig Machine Result : Type) :=
  FrontendImplementation.Node ×
    ZeroExtensionProgram.Node
      (LogServiceNode LazySig × ExecutorAPI.Node Machine Result)

abbrev Initializer (LazySig Machine Result : Type) :=
  Runtime.Initializer (Parameters Machine) (Node LazySig Machine Result)

abbrev Handler (Env LazySig Machine Operation Result : Type) :=
  Runtime.Handler (Node LazySig Machine Result) Env
    (ReplicationServiceAPI.Context Operation) LazySig

abbrev Program (Env LazySig Machine Operation Result : Type) :=
  Runtime.Program (Parameters Machine) (Node LazySig Machine Result) Env
    (ReplicationServiceAPI.Context Operation) LazySig

abbrev QueryHandler (LazySig Machine Operation Result : Type) :=
  Runtime.QueryHandler (Node LazySig Machine Result) LazySig
    (ReplicationServiceAPI.Query Operation Result)

def build {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    Program Env LazySig A.Machine A.Operation A.Result × QueryHandler LazySig
      A.Machine A.Operation A.Result :=
  let ppp := PreprepareImplementation.leaf (Env := Env) (LazySig := LazySig)
  let rv := RelayedVoteImplementation.leaf (Env := Env) (LazySig := LazySig)
  let rvs := ProgramBuilderSum3.fold3 (ProgramBuilderSum3.Tree3.mk rv rv rv)
  let rdx := ProgramBuilderSum2Example.fold2
      (ProgramBuilderSum2Example.Tree2.mk ppp rvs)

  let rde := HotStuffRoundImplementation.edge
  let rdp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk rdx rde)

  let vcp :=
      HSViewChangeVoteImplementation.leaf (Env := Env) (LazySig := LazySig)
  let vx := ProgramBuilderSum2Example.fold2
      (ProgramBuilderSum2Example.Tree2.mk rdp vcp)

  let ve := HotStuffViewImplementation.edge
  let vp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk vx ve)

  let cx := ProgramBuilder.foldNat
    (ProgramBuilder.TreeNat.mk (ChainImplementation.pp0 vp.pp0)
      ChainImplementation.pp vp)
  let ce := ProgramBuilder.Edge.mk (ChainImplementation.pp0 vp.pp0)
    Function_.identity
    ChainImplementation.context ChainImplementation.interface
  let cp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk cx ce)

  let csp := ChainStateImplementation.leaf (Env := Env) (LazySig := LazySig)
  let clp := RClientsImplementation.leaf (Env := Env) (LazySig := LazySig)
  let ccs := ProgramBuilderSum2Example.fold2
      (ProgramBuilderSum2Example.Tree2.mk cp csp)
  let lsx := ProgramBuilderSum2Example.fold2
      (ProgramBuilderSum2Example.Tree2.mk ccs clp)

  let lse := HotStuffLogServiceImplementation.edge
      (RSMImplementation.wellformed A.opcodec)
  let lsp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk lsx lse)

  let xcp :=
      ExecutorImplementation.leaf (Env := Env) (LazySig := LazySig) A init0
  let rsx := ProgramBuilderSum2Example.fold2
      (ProgramBuilderSum2Example.Tree2.mk lsp xcp)
  let rpe := ReplicaImplementation.edge (Result := A.Result) init0
  let rpp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk rsx rpe)
  let lsz := ZeroExtensionProgram.leaf (Pub := Unit) rpp
  let fep := FrontendImplementation.leaf (Env := Env) (LazySig := LazySig)
  let fx := ProgramBuilderSum2Example.fold2
      (ProgramBuilderSum2Example.Tree2.mk fep lsz)

  let re := RSMImplementation.edge init0 A.opcodec A.rcodec
  let rp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk fx re)

  ProgramBuilder.build rp

def buildConstructor {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    Initializer LazySig A.Machine A.Result :=
  (build (Env := Env) (LazySig := LazySig) A init0).1.init

def buildHandler {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    Handler Env LazySig A.Machine A.Operation A.Result :=
  (build (Env := Env) (LazySig := LazySig) A init0).1.handle

def buildQueries {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    QueryHandler LazySig A.Machine A.Operation A.Result :=
  (build (Env := Env) (LazySig := LazySig) A init0).2

structure StepBox (Env LazySig Machine Operation Result : Type) where
  fn : Node LazySig Machine Result →
    Runtime.Input Env (ReplicationServiceAPI.Context Operation) LazySig →
      (Node LazySig Machine Result × Env) × ReplicationServiceAPI.Query
        Operation Result
  dummy : Nat

def buildStep {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    StepBox Env LazySig A.Machine A.Operation A.Result :=
  let b := build (Env := Env) (LazySig := LazySig) A init0
  { fn := fun node input =>
      (b.1.handle node input, b.2 node
         { sys :=
             { sign := input.sys.sign, verify := input.sys.verify, hash :=
                input.sys.hash },
           evt := input.evt }),
    dummy := 0 }

theorem buildStep_eq {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (node : Node LazySig A.Machine A.Result)
    (input : Runtime.Input Env (ReplicationServiceAPI.Context A.Operation)
        LazySig) :
    (buildStep A init0).fn node input = (buildHandler A init0 node input,
       buildQueries (Env := Env) A init0 node
         { sys :=
             { sign := input.sys.sign, verify := input.sys.verify, hash :=
                input.sys.hash },
           evt := input.evt }) := rfl

end HotStuffMain
