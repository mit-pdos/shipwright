import Framework.Progop.JoinProgram
import Async.ProgramCodec

open Async.Runtime (Event)
open JoinProgram (MapContext MapNode codecAt setOf_)

namespace Async.JoinProgram

abbrev ProgramT (MParams Node Env Msg Ctx LazySig Key : Type) :=
  ProgramCodec.ProgramT MParams
  (MapNode MParams Key Node)
  Env
  (Key × Msg)
  (MapContext Key Ctx)
  LazySig

def eventFor {Key Msg : Type} [DecidableEq Key] (key : Key)
    (dec : Runtime.Message → Option (Key × Msg)) (evt : Event) : Event :=
  match evt with
  | .message msg sigs =>
    let kmsg := dec msg
    match kmsg with
    | some km => if km.1 = key then .message msg sigs else .interrupt
    | none => .interrupt
  | .interrupt => .interrupt

def handleKey {MParams Params Node Env Ctx LazySig Key Msg : Type}
    [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Key → MParams → Params)
    (sys : Runtime.Procedures Env LazySig) (kctx : Key → Ctx)
    (evt : Event) (nodes0 : Dafny.Map Key Node)
    (nodes : Dafny.Map Key Node) (env : Env) (codec : Codec.Bytes (Key × Msg))
    (iter : List Key) : Dafny.Map Key Node × Env :=
  if h : iter.length = 0 then
    (nodes, env)
  else
    let key := iter[0]'(by omega)
    let codeck := codecAt codec key
    let eprog := ProgramCodec.program prog codeck
    let node :=
        if hk :
        key ∈ nodes then nodes.get key hk else eprog.init (pgen key mparams)
    let input : Runtime.Input Env Ctx LazySig :=
      { sys := sys, env := env, ctx := kctx key, evt :=
          eventFor key codec.dec evt }
    let (node', env') := eprog.handle node input
    let nodes' := if prog.empty (pgen key mparams) node' then nodes.erase key
      else nodes.insert key node'
    handleKey prog mparams pgen sys kctx evt nodes0 nodes' env'
        codec (iter.drop 1)
termination_by iter.length
decreasing_by simp; omega

def handleKeyImpl {MParams Params Node Env Ctx LazySig Key Msg : Type}
    [DecidableEq Key]
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Key → MParams → Params)
    (sys : Runtime.Procedures Env LazySig) (kctx : Key → Ctx)
    (evt : Event) (nodes0 : Dafny.Map Key Node)
    (nodes : Dafny.Map Key Node) (env : Env) (codec : Codec.Bytes (Key × Msg)) :
    List Key → Dafny.Map Key Node × Env
  | [] => (nodes, env)
  | key :: rest =>
    let codeck := codecAt codec key
    let eprog := ProgramCodec.program prog codeck
    let node :=
        if hk :
        key ∈ nodes then nodes.get key hk else eprog.init (pgen key mparams)
    let input : Runtime.Input Env Ctx LazySig :=
      { sys := sys, env := env, ctx := kctx key, evt :=
          eventFor key codec.dec evt }
    let (node', env') := eprog.handle node input
    let nodes' := if prog.empty (pgen key mparams) node' then nodes.erase key
      else nodes.insert key node'
    handleKeyImpl prog mparams pgen sys kctx evt nodes0 nodes' env' codec rest

@[csimp] theorem handleKey_eq_impl : @handleKey = @handleKeyImpl := by
  funext MParams Params Node Env Ctx LazySig Key Msg _ prog mparams pgen sys
    kctx evt nodes0 nodes env codec iter
  induction iter generalizing nodes env with
  | nil => rw [handleKey]; simp [handleKeyImpl]
  | cons key rest ih =>
    rw [handleKey]
    simp only [List.length_cons, Nat.add_one_ne_zero, dite_false,
      List.getElem_cons_zero, List.drop_one, List.tail_cons, handleKeyImpl]
    exact ih _ _

def handleIter {Key Msg Node : Type} [DecidableEq Key]
    (choice : Finset Key → Key) (dec : Runtime.Message → Option (Key × Msg))
    (iter0 : List Key) (nodes : Dafny.Map Key Node) (evt : Event) : List Key :=
  let iter := if iter0.length = (setOf_ iter0).card then iter0 else []
  match evt with
  | .message msg _ =>
    match dec msg with
    | some kmsg => if kmsg.1 ∉ iter then [kmsg.1] ++ iter else iter
    | none => iter
  | .interrupt => iter

noncomputable def handleHelper
    {MParams Params Node Env Ctx LazySig Key Msg : Type}
    [DecidableEq Key] (choice : Finset Key → Key)
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg))
    (nodes : MapNode MParams Key Node)
    (input : Runtime.Input Env (MapContext Key Ctx) LazySig) :
    MapNode MParams Key Node × Env :=
  let iter := handleIter choice codec.dec input.ctx.iter nodes.knode input.evt
  let nodes' := handleKey prog nodes.params pgen input.sys input.ctx.kctx
    input.evt nodes.knode nodes.knode input.env codec iter
  ({ params := nodes.params, kmap := Dafny.DescMap.ofMap nodes'.1 }, nodes'.2)

noncomputable def handle {MParams Params Node Env Ctx LazySig Key Msg : Type}
    [DecidableEq Key] (choice : Finset Key → Key)
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (pgen : Key → MParams → Params) (codec : Codec.Bytes (Key × Msg)) :
    Runtime.Handler (MapNode MParams Key Node) Env
      (MapContext Key Ctx) LazySig :=
  fun (nodes : MapNode MParams Key Node)
      (input : Runtime.Input Env (MapContext Key Ctx) LazySig) =>
    handleHelper choice prog pgen codec nodes input

noncomputable def compile {MParams Params Node Env Msg Ctx LazySig Key : Type}
    [DecidableEq MParams] [DecidableEq Node] [DecidableEq Key]
    (choice : Finset Key → Key)
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (pgen : Key → MParams → Params) :
    ProgramT MParams Node Env Msg Ctx LazySig Key :=
  { init := JoinProgram.init, empty := JoinProgram.empty, handle :=
      JoinProgram.handle choice prog pgen }

end Async.JoinProgram
