import Async.Std.Program.ProgramBuilderSum2
import ABC.Consensus.Implementation
import ABC.ABC.API

open Async.Runtime (Event)

namespace ABCImplementation

abbrev Parameters2 := ConsensusAPI.Parameters × ACAPI.Parameters

abbrev Context2 := JoinProgram2Sum.X2 ConsensusAPI.Context ACAPI.Context

abbrev Query2 := JoinProgram2Sum.X2 ConsensusAPI.Query ACAPI.Query

abbrev Message :=
  JoinProgram2Sum.U2 ConsensusImplementation.Message ACImplementation.Message

abbrev Node := ConsensusImplementation.Node × ACImplementation.Node

def pp0 : ABCAPI.Parameters := { leader := 0, dir := default, id := 0 }

def pp (params : ABCAPI.Parameters) : Parameters2 :=
  ({ leader := params.leader, dir := params.dir, id := params.id },
    { dir := params.dir, id := params.id })

def context {M : Type} (_codec : Codec.Bytes M) (_evt : Event) (qy : Query2)
    (ctx : ABCAPI.Context) : Context2 :=
  { first := { propose := ctx.propose },
    second := { submit := qy.first.decided } }

def interface {M : Type} (_codec : Codec.Bytes M) (_evt : Event)
    (qy : Query2) : ABCAPI.Query :=
  { decided := qy.second.confirmed,
    detected := qy.second.detected,
    checkCulprit := qy.second.checkCulprit }

def edge {M : Type} :
    Async.ProgramBuilder.Edge M Parameters2 ABCAPI.Parameters Context2 Query2
      ABCAPI.Context ABCAPI.Query :=
  ⟨pp0, pp, context, interface⟩

def folded {Env LazySig : Type} :=
  Async.ProgramBuilderSum2.fold2 (Async.ProgramBuilderSum2.Tree2.mk
      (ConsensusImplementation.program (Env := Env) (LazySig := LazySig))
      ACImplementation.leaf)

def program {Env LazySig : Type} :=
  Async.ProgramBuilder.fold1
    (Async.ProgramBuilder.Tree1.mk (folded (Env := Env) (LazySig := LazySig))
      edge)

end ABCImplementation
