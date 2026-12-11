import Async.Std.Program.ProgramBuilder
import PB.Implementation

open Async.Runtime (Event)

namespace PBAlone

def pp (params : PBAPI.Parameters) : PBAPI.Parameters :=
  params

def context {M : Type} (_codec : Codec.Bytes M) (_evt : Event)
    (_qy : PBAPI.Query) (ctx : PBAPI.Input) : PBAPI.Context :=
  { propose := ctx.propose, ev := fun _ _ => true }

def interface {M : Type} (_codec : Codec.Bytes M) (_evt : Event)
    (qy : PBAPI.Query) : PBAPI.Query :=
  qy

def edge {M : Type} :
    Async.ProgramBuilder.Edge M PBAPI.Parameters PBAPI.Parameters PBAPI.Context
      PBAPI.Query PBAPI.Input PBAPI.Query :=
  ⟨PBImplementation.pp0, pp, context, interface⟩

def program {Env LazySig : Type} :=
  Async.ProgramBuilder.fold1 (Async.ProgramBuilder.Tree1.mk
      (PBImplementation.leaf (Env := Env) (LazySig := LazySig)) edge)

end PBAlone
