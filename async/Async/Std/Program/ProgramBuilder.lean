import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Framework.Std.Program.ProgramBuilder
import Async.Progop.JoinProgram
import Async.Progop.RestrictProgram

open Async.Runtime (Event)
open ProgramBuilder (sameBytes sameBytes_iff specializeCodec specializeCodec_eq
  specialized specialized_eq specOf specOf_eq specAt choiceNat natCodec NatQuery
  getOr_eq mapGetNat_eq mapAlterNat mapAlterNat_eq getNat_eq_mapGetNat
  alterNat_eq_mapAlterNat)

namespace Async.ProgramBuilder

structure Leaf (PP N E M C L Q : Type) where
  pp0 : PP
  init : Runtime.Initializer PP N
  empty : PP → N → Bool
  handle : Codec.Bytes M → Runtime.Handler N E C L
  iface : Codec.Bytes M → N → ProgramQuery.Input L → Q
  codec : Codec.Bytes M

structure Edge (M PP PP' C Q C' Q' : Type) where
  pp0 : PP'
  pp : PP' → PP
  ctx : Codec.Bytes M → Event → Q → C' → C
  qy : Codec.Bytes M → Event → Q → Q'

structure Tree1 (PP PP' N E M C L Q C' Q' : Type) where
  leaf : Leaf PP N E M C L Q
  edge : Edge M PP PP' C Q C' Q'

def buildQueryHandler {M N L Q : Type}
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (codec : Codec.Bytes M) : Runtime.QueryHandler N L Q :=
  fun (node : N) (input : Runtime.QueryInput L) =>
    let codec := match input.evt with
      | .message msg _ => specializeCodec codec msg
      | _ => codec
    let sys : ProgramQuery.Cryptography L :=
        { sign := input.sys.sign, verify := input.sys.verify,
            hash := input.sys.hash, threshold := input.sys.threshold }
    let input' : ProgramQuery.Input L := { sys := sys, evt := input.evt }
    iface codec node input'

def buildHandler {N E M C L : Type}
    (handle : Codec.Bytes M → Runtime.Handler N E C L) (codec : Codec.Bytes M) :
    Runtime.Handler N E C L :=
  fun (node : N) (input : Runtime.Input E C L) =>
    let codec := match input.evt with
      | .message msg _ => specializeCodec codec msg
      | _ => codec
    handle codec node input

def build {PP N E M C L Q : Type} (t : Leaf PP N E M C L Q) :
    Runtime.Program PP N E C L × Runtime.QueryHandler N L Q :=
  ({ init := t.init, handle := t.handle t.codec },
   buildQueryHandler t.iface t.codec)

def evtDecode {M : Type} (dec : Runtime.Message → Option M) :
    Runtime.Event → Option M
  | .message msg _ => dec msg
  | _ => none

def keyCodec {Msg : Type} (codec : Codec.Bytes (Nat × Msg))
    (evt : Runtime.Event) (kd : Option (Nat × Msg)) (key : Nat) :
    Codec.Bytes Msg × Runtime.Event :=
  match evt with
  | .message msg _ =>
    match kd with
    | some km =>
      if km.1 == key then
        (specOf (JoinProgram.codecAt codec key) msg (some km.2), evt)
      else (JoinProgram.codecAt codec key, .interrupt)
    | none => (JoinProgram.codecAt codec key, .interrupt)
  | _ => (JoinProgram.codecAt codec key, evt)

theorem keyCodec_eq {Msg : Type} (codec : Codec.Bytes (Nat × Msg))
    (evt : Runtime.Event) (key : Nat) :
    keyCodec codec evt (evtDecode codec.dec evt) key =
      (JoinProgram.codecAt codec key,
        JoinProgram.eventFor key codec.dec evt) := by
  cases evt with
  | interrupt => rfl
  | message msg sigs =>
    cases hd : codec.dec msg with
    | none => simp [keyCodec, evtDecode, JoinProgram.eventFor, hd]
    | some km =>
      by_cases hk : km.1 = key
      · simp only [keyCodec, evtDecode, JoinProgram.eventFor, hd, hk,
          beq_self_eq_true, ite_true]
        rw [specOf_eq _ _ _
          (by simp [JoinProgram.codecAt, JoinProgram.decoderAt, hd, hk])]
      · simp [keyCodec, evtDecode, JoinProgram.eventFor, hd, hk]

def keyCodecImpl {Msg : Type} (codec : Codec.Bytes (Nat × Msg))
    (evt : Runtime.Event) (kd : Option (Nat × Msg)) (key : Nat) :
    Codec.Bytes Msg × Runtime.Event :=
  match evt with
  | .message msg _ =>
    match kd with
    | some km =>
      if km.1 == key then (specAt codec key msg (some km.2), evt)
      else (JoinProgram.codecAt codec key, .interrupt)
    | none => (JoinProgram.codecAt codec key, .interrupt)
  | _ => (JoinProgram.codecAt codec key, evt)

@[csimp] theorem keyCodec_eq_impl : @keyCodec = @keyCodecImpl :=
  rfl

@[inline]
def buildImpl {PP N E M C L Q : Type} (t : Leaf PP N E M C L Q) :
    Runtime.Program PP N E C L × Runtime.QueryHandler N L Q :=
  ({ init := t.init,
     handle := fun (node : N) (input : Runtime.Input E C L) =>
       let codec := match input.evt with
         | .message msg _ => specialized t.codec msg
         | _ => t.codec
       t.handle codec node input },
   buildQueryHandler t.iface t.codec)

@[csimp] theorem build_eq_impl : @build = @buildImpl := by
  funext PP N E M C L Q t
  simp only [build, buildImpl]
  congr
  funext node input
  split <;> simp [specialized_eq]

@[inline]
def fold1 {PP PP' N E M C L Q C' Q' : Type}
    (t : Tree1 PP PP' N E M C L Q C' Q') : Leaf PP' N E M C' L Q' :=
  { pp0 := t.edge.pp0,
    init := Function_.compose t.edge.pp t.leaf.init,
    empty := fun (pp : PP') (n : N) => t.leaf.empty (t.edge.pp pp) n,
    handle := RestrictProgram.handle
      (ProgramQuery.instantiateContext t.leaf.iface t.edge.ctx) t.leaf.handle,
    iface := ProgramQuery.instantiateInterface t.leaf.iface t.edge.qy,
    codec := t.leaf.codec }

def natInterface {MPP PP M N L Q : Type} (pgen : Nat → MPP → PP) (init : PP → N)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (codec : Codec.Bytes (Nat × M)) (node : JoinProgram.MapNode MPP Nat N)
    (input : ProgramQuery.Input L) : NatQuery Q :=
  { fn := fun (key : Nat) =>
      let codeck := JoinProgram.codecAt codec key
      let nodek := if hk : key ∈ node.knode then node.knode.get key hk
        else init (pgen key node.params)
      let inputk : ProgramQuery.Input L :=
        { sys := input.sys, evt := JoinProgram.eventFor key
            codec.dec input.evt }
      iface codeck nodek inputk,
    dummy := 0 }

@[specialize]
def natInterfaceImpl {MPP PP M N L Q : Type} (pgen : Nat → MPP → PP)
    (init : PP → N) (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q) :
    Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
      ProgramQuery.Input L → NatQuery Q :=
  fun (codec : Codec.Bytes (Nat × M)) (node : JoinProgram.MapNode MPP Nat N)
      (input : ProgramQuery.Input L) =>
    let kd := evtDecode codec.dec input.evt
    { fn := fun (key : Nat) =>
        let ce := keyCodec codec input.evt kd key
        let nodek := match node.kmap.getNat key with
          | some n => n
          | none => init (pgen key node.params)
        let inputk : ProgramQuery.Input L := { sys := input.sys, evt := ce.2 }
        iface ce.1 nodek inputk,
      dummy := 0 }

@[csimp] theorem natInterface_eq_impl : @natInterface = @natInterfaceImpl := by
  funext MPP PP M N L Q pgen init iface codec node input
  simp only [natInterface, natInterfaceImpl, getOr_eq, keyCodec_eq,
    getNat_eq_mapGetNat]
  rfl

def evtKeyNat {M : Type} (dec : Runtime.Message → Option (Nat × M)) :
    Event → Option Nat
  | .message msg _ => match dec msg with
    | some km => some km.1
    | none => none
  | _ => none

structure TreeNat (MPP PP N E M C L Q : Type) where
  pp0 : MPP
  pgen : Nat → MPP → PP
  leaf : Leaf PP N E M C L Q

noncomputable def foldNat {MPP PP N E M C L Q : Type} [DecidableEq MPP]
    [DecidableEq N] (t : TreeNat MPP PP N E M C L Q) :
    Leaf MPP (JoinProgram.MapNode MPP Nat N) E (Nat × M)
      (JoinProgram.MapContext Nat C) L (NatQuery Q) :=
  let init := fun (mpp : MPP) =>
    ({ params := mpp, kmap := Dafny.DescMap.empty } :
        JoinProgram.MapNode MPP Nat N)
  let empty := fun (mpp : MPP) (n : JoinProgram.MapNode MPP Nat N) =>
    n == { params := mpp, kmap := Dafny.DescMap.empty }

  let prog0 :=
      JoinProgram.compile choiceNat ⟨t.leaf.init, t.leaf.empty, t.leaf.handle⟩
      t.pgen
  let prog := RestrictProgram.program ProgramQuery.identityContext prog0

  { pp0 := t.pp0,
    init := init,
    empty := empty,
    handle := prog.handle,
    iface := natInterface t.pgen t.leaf.init t.leaf.iface,
    codec := natCodec t.leaf.codec }

@[specialize prog]
def handleKeyNat {MParams Params Node Env Ctx LazySig Msg : Type}
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Nat → MParams → Params)
    (sys : Runtime.Procedures Env LazySig) (kctx : Nat → Ctx)
    (evt : Event) (kd : Option (Nat × Msg)) (nodes0 : Dafny.Map Nat Node)
    (nodes : Dafny.Map Nat Node) (env : Env) (codec : Codec.Bytes (Nat × Msg)) :
    List Nat → Dafny.Map Nat Node × Env
  | [] => (nodes, env)
  | key :: rest =>
    let ce := keyCodec codec evt kd key
    let eprog := ProgramCodec.program prog ce.1
    let input : Runtime.Input Env Ctx LazySig :=
      { sys := sys, env := env, ctx := kctx key, evt := ce.2 }
    let r := mapAlterNat nodes key (fun o =>
      let node := match o with
        | some n => n
        | none => eprog.init (pgen key mparams)
      let (node', env') := eprog.handle node input
      (if prog.empty (pgen key mparams) node' then none else some node', env'))
    handleKeyNat prog mparams pgen sys kctx evt kd nodes0 r.1 r.2 codec rest

theorem handleKey_nat {MParams Params Node Env Ctx LazySig Msg : Type}
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Nat → MParams → Params)
    (sys : Runtime.Procedures Env LazySig) (kctx : Nat → Ctx)
    (evt : Event) (nodes0 : Dafny.Map Nat Node)
    (nodes : Dafny.Map Nat Node) (env : Env) (codec : Codec.Bytes (Nat × Msg))
    (iter : List Nat) :
    JoinProgram.handleKey prog mparams pgen sys kctx evt nodes0 nodes env codec
        iter =
      handleKeyNat prog mparams pgen sys kctx evt (evtDecode codec.dec evt)
        nodes0 nodes env codec iter := by
  rw [JoinProgram.handleKey_eq_impl]
  induction iter generalizing nodes env with
  | nil => rfl
  | cons key rest ih =>
    simp only [JoinProgram.handleKeyImpl, handleKeyNat, getOr_eq, mapGetNat_eq,
      mapAlterNat_eq, keyCodec_eq]
    split <;> split <;> simp_all

@[specialize prog]
def handleKeyNatD {MParams Params Node Env Ctx LazySig Msg : Type}
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Nat → MParams → Params)
    (sys : Runtime.Procedures Env LazySig) (kctx : Nat → Ctx)
    (evt : Event) (kd : Option (Nat × Msg)) (nodes0 : Dafny.Map Nat Node)
    (nodes : Dafny.DescMap Nat Node) (env : Env)
    (codec : Codec.Bytes (Nat × Msg)) : List Nat → Dafny.DescMap Nat Node × Env
  | [] => (nodes, env)
  | key :: rest =>
    let ce := keyCodec codec evt kd key
    let eprog := ProgramCodec.program prog ce.1
    let input : Runtime.Input Env Ctx LazySig :=
      { sys := sys, env := env, ctx := kctx key, evt := ce.2 }
    let r := nodes.alterNat key (fun o =>
      let node := match o with
        | some n => n
        | none => eprog.init (pgen key mparams)
      let (node', env') := eprog.handle node input
      (if prog.empty (pgen key mparams) node' then none else some node', env'))
    handleKeyNatD prog mparams pgen sys kctx evt kd nodes0 r.1 r.2 codec rest

theorem handleKeyNatD_eq {MParams Params Node Env Ctx LazySig Msg : Type}
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (mparams : MParams) (pgen : Nat → MParams → Params)
    (sys : Runtime.Procedures Env LazySig) (kctx : Nat → Ctx)
    (evt : Event) (kd : Option (Nat × Msg)) (nodes0 : Dafny.Map Nat Node)
    (nodes : Dafny.DescMap Nat Node) (env : Env)
    (codec : Codec.Bytes (Nat × Msg)) (iter : List Nat) :
    handleKeyNatD prog mparams pgen sys kctx evt kd nodes0 nodes
      env codec iter =
      let r := handleKeyNat prog mparams pgen sys kctx evt kd nodes0 nodes.toMap
        env codec iter
      (Dafny.DescMap.ofMap r.1, r.2) := by
  induction iter generalizing nodes env with
  | nil => simp [handleKeyNatD, handleKeyNat]
  | cons key rest ih =>
    simp only [handleKeyNatD, handleKeyNat]
    rw [ih, ← alterNat_eq_mapAlterNat]

@[specialize prog]
def compileNat {MParams Params Node Env Msg Ctx LazySig : Type}
    [DecidableEq MParams] [DecidableEq Node]
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (pgen : Nat → MParams → Params) :
    JoinProgram.ProgramT MParams Node Env Msg Ctx LazySig Nat :=
  { init := JoinProgram.init, empty := JoinProgram.empty,
    handle := fun (codec : Codec.Bytes (Nat × Msg))
        (nodes : JoinProgram.MapNode MParams Nat Node)
        (input : Runtime.Input Env (JoinProgram.MapContext Nat Ctx) LazySig) =>
      let iter := JoinProgram.handleIter choiceNat codec.dec input.ctx.iter
        nodes.knode input.evt
      let nodes' := handleKeyNatD prog nodes.params pgen input.sys
        input.ctx.kctx input.evt (evtDecode codec.dec input.evt) nodes.knode
        nodes.kmap input.env codec iter
      ({ params := nodes.params, kmap := nodes'.1 }, nodes'.2) }

theorem compile_choiceNat {MParams Params Node Env Msg Ctx LazySig : Type}
    [DecidableEq MParams] [DecidableEq Node]
    (prog : ProgramCodec.ProgramT Params Node Env Msg Ctx LazySig)
    (pgen : Nat → MParams → Params) :
    JoinProgram.compile choiceNat prog pgen = compileNat prog pgen := by
  simp only [JoinProgram.compile, compileNat]
  congr 1
  funext codec nodes input
  simp only [JoinProgram.handle, JoinProgram.handleHelper,
    handleKey_nat, handleKeyNatD_eq]
  rfl

@[inline]
def foldNatImpl {MPP PP N E M C L Q : Type} [DecidableEq MPP] [DecidableEq N]
    (t : TreeNat MPP PP N E M C L Q) :
    Leaf MPP (JoinProgram.MapNode MPP Nat N) E (Nat × M)
      (JoinProgram.MapContext Nat C) L (NatQuery Q) :=
  let init := fun (mpp : MPP) =>
    ({ params := mpp, kmap := Dafny.DescMap.empty } :
        JoinProgram.MapNode MPP Nat N)
  let empty := fun (mpp : MPP) (n : JoinProgram.MapNode MPP Nat N) =>
    n == { params := mpp, kmap := Dafny.DescMap.empty }
  let prog0 := compileNat ⟨t.leaf.init, t.leaf.empty, t.leaf.handle⟩ t.pgen
  let prog := RestrictProgram.program ProgramQuery.identityContext prog0
  { pp0 := t.pp0,
    init := init,
    empty := empty,
    handle := prog.handle,
    iface := natInterface t.pgen t.leaf.init t.leaf.iface,
    codec := natCodec t.leaf.codec }

@[csimp] theorem foldNat_eq_impl : @foldNat = @foldNatImpl := by
  funext MPP PP N E M C L Q _ _ t
  simp only [foldNat, foldNatImpl, compile_choiceNat]

end Async.ProgramBuilder
