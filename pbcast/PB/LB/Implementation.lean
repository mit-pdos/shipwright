import Async.Std.Program.ProgramBuilderSum2
import PB.Implementation
import PB.LB.API

open Async.Runtime (Event)

namespace LBImplementation

abbrev Parameters2 := PBAPI.Parameters × PBAPI.Parameters

abbrev Context2 := JoinProgram2Sum.X2 PBAPI.Context PBAPI.Context

abbrev Query2 := JoinProgram2Sum.X2 PBAPI.Query PBAPI.Query

abbrev Message :=
  JoinProgram2Sum.U2 PBImplementation.Message PBImplementation.Message

abbrev Node := PBImplementation.Node × PBImplementation.Node

def pp0 : LBAPI.Parameters := { sender := 0, dir := default, id := 0 }

def pbParameters (params : LBAPI.Parameters) : PBAPI.Parameters :=
  { sender := params.sender, dir := params.dir, id := params.id }

def pp (params : LBAPI.Parameters) : Parameters2 :=
  (pbParameters params, pbParameters params)

def context1 (ctx : LBAPI.Context) : PBAPI.Context :=
  { propose := fun () => (ctx.propose ()).map (fun v => (v, ByteArray.empty)),
    ev := fun _ _ => true }

def context2 (qy : Query2) : PBAPI.Context :=
  { propose := fun () => (qy.first.cert ()).map (fun c => (c.1, c.2.2)),
    ev := fun v p => qy.first.verifyCert v ByteArray.empty p }

def context {M : Type} (_codec : Codec.Bytes M) (_evt : Event) (qy : Query2)
    (ctx : LBAPI.Context) : Context2 :=
  { first := context1 ctx, second := context2 qy }

def interface {M : Type} (_codec : Codec.Bytes M) (_evt : Event)
    (qy : Query2) : LBAPI.Query :=
  { lock := fun () => qy.second.echoed (),
    cert := fun () => qy.second.cert () }

def edge {M : Type} :
    Async.ProgramBuilder.Edge M Parameters2 LBAPI.Parameters Context2 Query2
      LBAPI.Context LBAPI.Query :=
  ⟨pp0, pp, context, interface⟩

def folded {Env LazySig : Type} :=
  Async.ProgramBuilderSum2.fold2 (Async.ProgramBuilderSum2.Tree2.mk
      (PBImplementation.leaf (Env := Env) (LazySig := LazySig))
      PBImplementation.leaf)

def program {Env LazySig : Type} :=
  Async.ProgramBuilder.fold1
    (Async.ProgramBuilder.Tree1.mk (folded (Env := Env) (LazySig := LazySig))
        edge)

end LBImplementation
