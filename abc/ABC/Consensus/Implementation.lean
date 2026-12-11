import Async.Std.Program.ProgramBuilderSum2
import ABC.Dissem.Implementation
import ABC.AC.Implementation
import ABC.Consensus.API

open Async.Runtime (Event)

namespace ConsensusImplementation

abbrev Parameters2 := DissemAPI.Parameters × ACAPI.Parameters

abbrev Context2 := JoinProgram2Sum.X2 DissemAPI.Context ACAPI.Context

abbrev Query2 := JoinProgram2Sum.X2 DissemAPI.Query ACAPI.Query

abbrev Message :=
  JoinProgram2Sum.U2 DissemImplementation.Message ACImplementation.Message

abbrev Node := DissemImplementation.Node × ACImplementation.Node

def pp0 : ConsensusAPI.Parameters := { leader := 0, dir := default, id := 0 }

def pp (params : ConsensusAPI.Parameters) : Parameters2 :=
  ({ leader := params.leader, dir := params.dir, id := params.id },
    { dir := params.dir, id := params.id })

def context {M : Type} (_codec : Codec.Bytes M) (_evt : Event) (qy : Query2)
    (ctx : ConsensusAPI.Context) : Context2 :=
  { first := { propose := ctx.propose },
    second := { submit := qy.first.recorded } }

def interface {M : Type} (_codec : Codec.Bytes M) (_evt : Event)
    (qy : Query2) : ConsensusAPI.Query :=
  { decided := qy.second.confirmed }

def edge {M : Type} :
    Async.ProgramBuilder.Edge M Parameters2 ConsensusAPI.Parameters
      Context2 Query2 ConsensusAPI.Context ConsensusAPI.Query :=
  ⟨pp0, pp, context, interface⟩

def folded {Env LazySig : Type} :=
  Async.ProgramBuilderSum2.fold2 (Async.ProgramBuilderSum2.Tree2.mk
      (DissemImplementation.leaf (Env := Env) (LazySig := LazySig))
      ACImplementation.leaf)

def program {Env LazySig : Type} :=
  Async.ProgramBuilder.fold1
    (Async.ProgramBuilder.Tree1.mk (folded (Env := Env) (LazySig := LazySig))
      edge)

end ConsensusImplementation
