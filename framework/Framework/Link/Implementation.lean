import Framework.Link.Spec
import Framework.Link.TopLevel
import Framework.Netop.JoinNetworkImplementation
import Framework.Netop.RestrictNetworkImplementation
import Framework.Pbftaux.AbstractProtocolImplementation
import Framework.Link.AbstractProof
import Framework.Netaux.RankView

open Runtime (NodeID)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace ProofBuilderImplementation

export ProofBuilder
  (networkProgram Leaf LeafOkFor mapParams EdgeOkFor EdgeOk Tree nodesOverNat
      TreeOverNatQueryEquivAt TreeOverNatQueryEquiv TreeOverNatQueryValidAt
      TreeOverNatQueryValid wrapTransition overNatContext0
  treeOverNatVertexNodeKey treeOverNatVertexNode
    TreeOverNatQueryTickOk KeyInNodes
  TreeOverNatInitAt TreeOverNatInit treeOverNatVertexExtraKey
    treeOverNatVertexExtra
  TreeOverNatVertexFair treeOverNatContext0 OverNatEquiv TreeOverNatContextEquiv
    treeOverNatVertex TreeFrom2ParamsOk)

def treeFromLeafRefinement {PP M PC N NN O : Type}
    {S : ProofBuilder.Sig PP PC M} (l : ProofBuilder.Leaf N NN O S)
    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members) (params : List (Option PP)) :
    NetworkAbstraction.AbstractRefinement N M S.Context NN (S.State)
      S.ExtraTransition (ProofBuilder.AbstractTask S.Task) O :=
  let rte := l.rte crypto addr
  ProofBuilder.abstractRefinement crypto params rte.Less rte.refst rte.refn
    (ProofBuilder.interpretTransitionCodec crypto params rte.reftr)
      rte.measure rte.pfx0
    (ProofBuilder.InvarCodec params rte.Invar)

def treeFromLeaf {PP N M PC NN O : Type} {S : ProofBuilder.Sig PP PC M}
    (l : ProofBuilder.Leaf N NN O S) : ProofBuilder.Tree N NN O S :=
  let tref := treeFromLeafRefinement l
  { prog := l.prog, spec := l.spec, priv := l.priv, ref := tref, ImplParamsOk :=
      l.ImplParamsOk, ContextStep := l.ContextStep }

def OkFor {PP N M PC NN O : Type} {S : ProofBuilder.Sig PP PC M} [DecidableEq M]
    (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes M) (params : List (Option PP)) : Prop :=
  let tprog := ProofBuilder.networkProgram t.prog
  let vx := t.spec.vx
  let tspec := ProofBuilder.abstractSpec vx.Tickp
      (ProofBuilder.InitAt params (vx.Init (t.priv crypto) params))
    (vx.extra' crypto codec (t.priv crypto))
      (vx.node' crypto codec (t.priv crypto))
      (vx.Fair crypto codec (t.priv crypto))

  let txinvar := ProofBuilder.CrossInvar crypto vx.Tickp
      (vx.Qyp crypto codec (t.priv crypto)) t.prog.iface
  t.Admits (crypto.directory addr) params ∧ Codec.Invertible codec →
    Equivalence_.Relation vx.Eqvqy ∧
    ProofBuilder.QueryEquivalence crypto codec vx.Eqvqy t.prog.iface ∧
    ProofBuilder.QueryValidCompatible vx.Eqvqy
      (vx.Qyp crypto codec (t.priv crypto)) ∧
    NetworkAbstraction.SoundnessConditionsP crypto addr codec vx.Eqvctx params
      (t.ref crypto addr params) tprog tspec txinvar
      (ProofBuilder.ContextStepAt t.ContextStep crypto codec (t.priv crypto))

def Ok {PP N M PC NN O : Type} {S : ProofBuilder.Sig PP PC M} [DecidableEq M]
    (t : ProofBuilder.Tree N NN O S) : Prop :=
  Codec.Invertible t.prog.codec ∧
  JoinNetwork.InertUnderTimeout (ProofBuilder.networkProgram t.prog) ∧
  JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram t.prog) ∧
  (∀ crypto addr codec params, OkFor t crypto addr codec params)

theorem build_leaf {PP N M PC NN O : Type} {S : ProofBuilder.Sig PP PC M}
    [DecidableEq M] [Nonempty NN] (l : ProofBuilder.Leaf N NN O S)
    (h : ProofBuilder.LeafOk l) : Ok (treeFromLeaf l) := by
  obtain ⟨hc, hi, he, hf⟩ := h
  refine ⟨hc, hi, he, ?_⟩
  intro crypto addr codec params ⟨⟨hp, himp⟩, hinv⟩
  obtain ⟨hs, hqe, hqv, hrel⟩ :=
    ProofBuilder.reduction crypto addr codec params (l.rte crypto addr)
    (ProofBuilder.networkProgram l.prog) l.prog.iface l.spec.vx (l.priv crypto)
    l.ContextStep (hf crypto addr codec params himp ⟨hp, hinv⟩)
  exact ⟨hrel, hqe, hqv, hs⟩

noncomputable def treeAddEdgeRefinement
    {PP PC M CN APP APC NN O AO : Type} {S : ProofBuilder.Sig PP PC M}
    {AS : ProofBuilder.Sig APP APC M} (t : ProofBuilder.Tree CN NN O S)
    (ee : ProofBuilder.Edge NN AO S AS) (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (params : List (Option APP)) :
    NetworkAbstraction.AbstractRefinement CN M AS.Context NN AS.State
      AS.ExtraTransition (ProofBuilder.AbstractTask AS.Task) (AO × O) :=
  fun (codec : Codec.Bytes M) =>
    let pcall := t.priv crypto
    let eeref := ee.ref pcall params crypto
    let fn := ProgramQuery.instantiateContext t.prog.iface ee.prog.ctx
    let cparams := ProofBuilder.mapParams ee.prog.pp params
    let cvx := ee.cspec.vx
    let ztref :=
      AbstractProtocolImplementation.semiAbstractRefinement crypto eeref.Less
      eeref.refst eeref.refn eeref.reftr eeref.measure eeref.pfx0 eeref.Invar
        cvx.Tickp (cvx.Qyp crypto codec pcall)
      t.prog.iface
    let zxinvar := ProofBuilder.CrossInvar crypto cvx.Tickp
          (cvx.Qyp crypto codec pcall) t.prog.iface
    RestrictNetworkImplementation.extend fn crypto codec cvx.ctx0
      (t.ref crypto addr cparams) ztref zxinvar codec

noncomputable def treeAddEdge
    {PP PC M CN APP APC NN O AO : Type} {S : ProofBuilder.Sig PP PC M}
    {AS : ProofBuilder.Sig APP APC M} (t : ProofBuilder.Tree CN NN O S)
    (ee : ProofBuilder.Edge NN AO S AS) : ProofBuilder.Tree CN NN (AO × O) AS :=
  let tr1 : ProgramBuilder.Tree1 PP APP CN Buffer M S.Context
      LazySignature S.Query AS.Context AS.Query :=
    { leaf := t.prog, edge := ee.prog }
  let oprog := ProgramBuilder.fold1 tr1
  let tt' : ProofBuilder.Tree CN NN (AO × O) AS :=
    { prog := oprog,
      spec := ee.aspec,
      priv := Function_.compose t.priv ee.apcall,
      ref := treeAddEdgeRefinement t ee,
      ImplParamsOk := ProofBuilder.TreeAddEdgeImplParamsOk ee.ImplParamsOk
        ee.prog.pp t.ImplParamsOk,
      ContextStep := ee.aContextStep }
  tt'

theorem treeAddEdge_impl_at {PP PC M CN APP APC NN O AO : Type}
    {S : ProofBuilder.Sig PP PC M}
    {AS : ProofBuilder.Sig APP APC M} (t : ProofBuilder.Tree CN NN O S)
    (ee : ProofBuilder.Edge NN AO S AS) {dir : Runtime.Directory}
    {params : List (Option APP)} (he : ee.ImplParamsOk dir params)
    (ht : t.ImplParamsOk dir (ProofBuilder.mapParams ee.prog.pp params)) :
    (treeAddEdge t ee).ImplParamsOk dir params :=
  ⟨he, ht⟩

theorem inertUnderTimeout_with_edge {PP M C Q CN APP AC AQ : Type} [Nonempty C]
    (tprog : ProgramBuilder.Leaf PP CN Buffer M C LazySignature Q)
    (eeprog : ProgramBuilder.Edge M PP APP C Q AC AQ)
    (h : JoinNetwork.InertUnderTimeout (ProofBuilder.networkProgram tprog)) :
    JoinNetwork.InertUnderTimeout (ProofBuilder.networkProgram
          (ProgramBuilder.fold1 { leaf := tprog, edge := eeprog })) := by
  intro codec params input hto
  have := h codec (eeprog.pp params)
    (RestrictProgram.input
      (ProgramQuery.instantiateContext tprog.iface eeprog.ctx) codec
      (tprog.init (eeprog.pp params)) input) hto
  simpa [ProofBuilder.networkProgram, ProgramBuilder.fold1,
    RestrictProgram.handle,
    Function_.compose, RestrictProgram.input, Function.comp_apply] using this

theorem emptyIsInit_with_edge {PP M C Q CN APP AC AQ : Type} [Nonempty C]
    (tprog : ProgramBuilder.Leaf PP CN Buffer M C LazySignature Q)
    (eeprog : ProgramBuilder.Edge M PP APP C Q AC AQ)
    (h : JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram tprog)) :
    JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram
          (ProgramBuilder.fold1 { leaf := tprog, edge := eeprog })) := by
  intro params node hemp
  exact h (eeprog.pp params) node hemp

theorem initNodes_mapParams {PP APP N : Type} (pp : APP → PP)
    (init : Runtime.Initializer PP N) (params : List (Option APP)) :
    EnumeratedNetwork.initNodes init (ProofBuilder.mapParams pp params) =
      EnumeratedNetwork.initNodes (Function_.compose pp init) params := by
  apply List.ext_getElem
  · simp [EnumeratedNetwork.initNodes, ProofBuilder.mapParams]
  · intro i h1 h2
    have hi : i < params.length := by simpa [EnumeratedNetwork.initNodes] using h2
    simp only [EnumeratedNetwork.initNodes, ProofBuilder.mapParams, Dafny.Seq.gen,
      List.getElem_ofFn, Fin.getElem_fin]
    cases params[i] <;> rfl

theorem soundnessConditions_mapParams {PP APP N M C NN AS AT AF P : Type}
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes M)
    (eqv : C → C → Prop) (pp : APP → PP) (params : List (Option APP))
    (ref : NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)
    (prog1 : NetworkAbstraction.Program PP N M C)
    (prog2 : NetworkAbstraction.Program APP N M C)
    (spec : Codec.Bytes M → SimpleSpec.T AS (AbstractNetwork.Transition C NN AT)
        AF) (xinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop)
    (hi : prog2.init = Function_.compose pp prog1.init)
    (hh : prog2.handle = prog1.handle)
    (h : NetworkAbstraction.SoundnessConditions crypto addr codec eqv
      (ProofBuilder.mapParams pp params) ref prog1 spec xinvar cond) :
    NetworkAbstraction.SoundnessConditions crypto addr codec eqv params ref prog2
      spec xinvar cond := by
  have hlen : (ProofBuilder.mapParams pp params).length = params.length := by
    simp [ProofBuilder.mapParams]
  have hinit : EnumeratedNetwork.Init prog1.init (ProofBuilder.mapParams pp params) =
      EnumeratedNetwork.Init prog2.init params := by
    funext st
    simp only [EnumeratedNetwork.Init, hlen, hi, initNodes_mapParams]
  simp only [NetworkAbstraction.SoundnessConditions,
    NetworkAbstraction.InvarOkInit,
    NetworkAbstraction.InvarOkInitAt, SimpleNetwork.spec,
      ProgramCodec.program] at h ⊢
  rw [hinit, hlen] at h
  rw [hh]
  exact h

theorem build_edge_at {PP M PC CN APP APC NN O AO : Type}
    {S : ProofBuilder.Sig PP PC M} {AS : ProofBuilder.Sig APP APC M}
    [DecidableEq M] (t : ProofBuilder.Tree CN NN O S)
    (ee : ProofBuilder.Edge NN AO S AS) (h1 : Ok t)
    (h2 : ∀ crypto addr codec params,
      ProofBuilder.EdgeOkFor ee (t.priv crypto) crypto addr codec params)
    (h3 : t.spec.vx = ee.cspec.vx)
    (h4 : t.spec.ParamsOk = ee.cspec.ParamsOk)
    (h5 : t.ContextStep = ee.cContextStep) : Ok (treeAddEdge t ee) := by
  obtain ⟨hcodec, hinert, hempty, hok⟩ := h1
  refine ⟨hcodec, inertUnderTimeout_with_edge t.prog ee.prog hinert,
    emptyIsInit_with_edge t.prog ee.prog hempty, ?_⟩
  intro crypto addr codec params ⟨⟨hpar, himp⟩, hinv⟩
  have hpar' : ee.aspec.ParamsOk params := hpar
  let cparams := ProofBuilder.mapParams ee.prog.pp params
  let pcall := t.priv crypto
  obtain ⟨hcp, htsrc⟩ := h2 crypto addr codec params himp.1
  have htp : t.spec.ParamsOk cparams := by rw [h4]; exact hcp hpar'
  obtain ⟨hrel, hqe, hqvc, hsound⟩ :=
      hok crypto addr codec cparams ⟨⟨htp, himp.2⟩, hinv⟩
  rw [h3] at hrel hqe hqvc hsound
  rw [h5] at hsound
  obtain ⟨hqe2, hqvc2, hrel2, hsrc⟩ :=
    AbstractProtocolImplementation.transparent_semi_reduction
    crypto codec (ee.ref pcall params crypto) ee.prog.ctx
      ee.prog.qy cparams params
    ee.cspec.vx pcall ee.aspec.vx (ee.apcall pcall)
    { Binit := (SimpleNetwork.spec
        (ProgramCodec.program (ProofBuilder.networkProgram t.prog) codec)
        crypto addr cparams).Init,
      handle := (ProofBuilder.networkProgram t.prog).handle }
    t.prog.iface ee.cContextStep ee.aContextStep
    (ProofBuilder.honestNodes_mapParams ee.prog.pp params) hrel hqe htsrc
  have hssc :=
    AbstractProtocolImplementation.semi_reduction crypto addr codec cparams params
    (ee.ref pcall params crypto) ee.cspec.vx pcall ee.aspec.vx (ee.apcall pcall)
    (ProgramQuery.instantiateContext t.prog.iface ee.prog.ctx)
    { Binit := (SimpleNetwork.spec
        (ProgramCodec.program (ProofBuilder.networkProgram t.prog) codec)
        crypto addr cparams).Init,
      handle := (ProofBuilder.networkProgram t.prog).handle }
    t.prog.iface (ProgramQuery.instantiateInterface t.prog.iface ee.prog.qy)
    (ProofBuilder.ContextStepAt ee.cContextStep crypto codec pcall)
    (ProofBuilder.ContextStepAt ee.aContextStep crypto codec (ee.apcall pcall))
      hsrc
  have hext := RestrictNetworkImplementation.extension crypto addr codec cparams
    ee.cspec.vx.ctx0 (t.ref crypto addr cparams) (ProofBuilder.networkProgram t.prog)
    _ (ProgramQuery.instantiateContext t.prog.iface ee.prog.ctx) _ _ _ _
      _ _ _ _ hsound hssc
  refine ⟨hrel2, hqe2, hqvc2, ?_⟩
  exact soundnessConditions_mapParams crypto codec _ ee.prog.pp params _ _ _
      _ _ _ rfl rfl hext

theorem build_edge {PP M PC CN APP APC NN O AO : Type}
    {S : ProofBuilder.Sig PP PC M} {AS : ProofBuilder.Sig APP APC M}
    [DecidableEq M] (t : ProofBuilder.Tree CN NN O S)
    (ee : ProofBuilder.Edge NN AO S AS) (h1 : Ok t)
    (h2 : ProofBuilder.EdgeOk ee) (h3 : t.spec.vx = ee.cspec.vx)
    (h4 : t.spec.ParamsOk = ee.cspec.ParamsOk)
    (h5 : t.ContextStep = ee.cContextStep) : Ok (treeAddEdge t ee) :=
  build_edge_at t ee h1 (fun crypto addr codec params => h2 _ crypto addr codec params)
    h3 h4 h5

theorem codecAt_invertible {K M : Type} [DecidableEq K] [DecidableEq M]
    (codec : Codec.Bytes (K × M)) (key : K) (h : Codec.Invertible codec) :
    Codec.Invertible (JoinProgram.codecAt codec key) := by
  intro x
  have hx := h (key, x)
  simp only [Codec.invertibleFor, beq_iff_eq] at hx ⊢
  simp [JoinProgram.codecAt, JoinProgram.encoderAt, JoinProgram.decoderAt, hx]

theorem treeOverNatQueryEquiv_ok {MPP PP N M PC NN O : Type}
    {S : ProofBuilder.Sig PP PC M} [DecidableEq M]
    (pgen : Nat → MPP → PP) (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (Nat × M))
    (params : List (Option MPP)) (h1 : Ok t)
    (h2 : ProofBuilder.TreeOverNatParamsOk
        (t.Admits (crypto.directory addr)) pgen params)
    (h3 : Codec.Invertible codec) : Equivalence_.Relation
      (ProofBuilder.TreeOverNatQueryEquiv t.spec.vx) := by
  have hk : ∀ key, Equivalence_.Relation t.spec.vx.Eqvqy := fun key =>
    (h1.2.2.2 crypto addr (JoinProgram.codecAt codec key)
      (JoinNetwork.computeParams params pgen key)
      ⟨h2 key, codecAt_invertible codec key h3⟩).1
  refine ⟨fun x y => ?_, fun x y z ⟨hxy, hyz⟩ key => (hk key).2 _ _ _
      ⟨hxy key, hyz key⟩⟩
  exact forall_congr' fun key => (hk key).1 _ _

theorem treeOverNatQueryValid_compatible {MPP PP N M PC NN O : Type}
    {S : ProofBuilder.Sig PP PC M} [DecidableEq M] (pgen : Nat → MPP → PP)
    (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (Nat × M)) (params : List (Option MPP)) (h1 : Ok t)
    (h2 : ProofBuilder.TreeOverNatParamsOk
        (t.Admits (crypto.directory addr)) pgen params)
    (h3 : Codec.Invertible codec) : ProofBuilder.QueryValidCompatible
      (ProofBuilder.TreeOverNatQueryEquiv t.spec.vx)
      (ProofBuilder.TreeOverNatQueryValid t.spec.vx crypto codec
        (t.priv crypto)) := by
  intro st id evt qy qy' heqv
  apply forall_congr'
  intro key
  have hok := h1.2.2.2 crypto addr (JoinProgram.codecAt codec key)
    (JoinNetwork.computeParams params pgen key)
    ⟨h2 key, codecAt_invertible codec key h3⟩
  simp only [ProofBuilder.TreeOverNatQueryValidAt]
  exact exists_congr fun h => hok.2.2.1 _ id _ _ _ (heqv key)

theorem over_natQuery_interface_equivalence {MPP PP N M PC NN O : Type}
    {S : ProofBuilder.Sig PP PC M} [DecidableEq M] (pgen : Nat → MPP → PP)
    (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (Nat × M)) (params : List (Option MPP)) (h1 : Ok t)
    (h2 : ProofBuilder.TreeOverNatParamsOk
        (t.Admits (crypto.directory addr)) pgen params)
    (h3 : Codec.Invertible codec) : ProofBuilder.QueryEquivalence crypto codec
      (ProofBuilder.TreeOverNatQueryEquiv t.spec.vx)
      (ProgramBuilder.natInterface pgen t.prog.init t.prog.iface) := by
  intro node evt honest signed time key
  have hok := h1.2.2.2 crypto addr (JoinProgram.codecAt codec key)
    (JoinNetwork.computeParams params pgen key)
    ⟨h2 key, codecAt_invertible codec key h3⟩
  obtain ⟨hrel, hqe, -, -⟩ := hok
  let nodek := if hk : key ∈ node.knode then node.knode.get key hk
    else t.prog.init (pgen key node.params)
  let evtk := JoinProgram.eventFor key codec.dec evt
  have e1 := hqe nodek evtk honest signed time
  have e2 :=
      hqe nodek evtk honest (NetworkAbstraction.signedFilter codec signed) time
  simp only [ProofBuilder.QueryEquivalenceAt,
    JoinNetworkImplementation.signedFilter_at] at e1 e2
  simp only [ProofBuilder.TreeOverNatQueryEquivAt, ProgramBuilder.natInterface]
  exact hrel.2 _ _ _ ⟨e1, (hrel.1 _ _).1 e2⟩

theorem eq_stabilize_of_match {Context Nonce : Type}
    (tr : EnumeratedNetwork.Transition Context Nonce)
    (h : (match tr with | .global .stabilize => True | _ => False)) :
    tr = .global .stabilize := by
  cases tr with
  | global g => cases g <;> first | rfl | exact h.elim
  | local_ _ _ _ => exact h.elim

theorem eq_tick_of_match {Context Nonce : Type}
    (tr : EnumeratedNetwork.Transition Context Nonce)
    (h : (match tr with | .global .tick => True | _ => False)) :
    tr = .global .tick := by
  cases tr with
  | global g => cases g <;> first | rfl | exact h.elim
  | local_ _ _ _ => exact h.elim

def overNatRearrangeNode {K S N : Type}
    (st : K → Option (ProofBuilder.AbstractState S N)) (i : Nat) (k : K) :
    Option N :=
  if h : Dafny.IMap.Mem st k then
    let stk := Dafny.IMap.get st k h
    if hi : i < stk.nodes.length then
      match stk.nodes[i]'hi with
      | some v => some v
      | none => none
    else
      none
  else
    none

def overNatRearrangeStateNodes {MPP N AS AN : Type}
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (ProofBuilder.AbstractState AS AN))) :
    List (Option (Nat → Option AN)) :=
  Dafny.Seq.gen st.base.nodes.length (fun i : Fin st.base.nodes.length =>
    if (st.base.nodes[i]).isSome then
      some (overNatRearrangeNode st.abs i) else none)

def overNatRearrangeState {MPP N AS AN : Type}
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (ProofBuilder.AbstractState AS AN))) :
    ProofBuilder.AbstractState (Nat → Option AS) (Nat → Option AN) :=
  { stable := st.base.sched.stable,
    delay := st.base.sched.delay,
    time := st.base.sched.time,
    extra := fun (k : Nat) =>
      if h : Dafny.IMap.Mem st.abs
          k then some (Dafny.IMap.get st.abs k h).extra else none,
    nodes := overNatRearrangeStateNodes st }

def overNatRearrangeTransition {MPP N C NN AS AN AT : Type}
    (_st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (ProofBuilder.AbstractState AS AN)))
    (tr : AbstractNetwork.Transition (JoinProgram.MapContext Nat C)
        NN (Nat → AT)) (k : Nat) : AT :=
  tr.abs k

def AllKeysInInfiniteMap {K V : Type} (m : K → Option V) : Prop :=
  ∀ key : K, Dafny.IMap.Mem m key

def OverNatCrossInvar {MPP PP N M PC O NN : Type} {S : ProofBuilder.Sig PP PC M}
    (pgen : Nat → MPP → PP) (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) (params : List (Option MPP)) (key : Nat)
    (codec : Codec.Bytes M) : EnumeratedNetwork.State N → S.State → Prop :=
  let pcall := t.priv crypto
  let vx := t.spec.vx
  ProofBuilder.CrossInvar crypto vx.Tickp (vx.Qyp crypto codec pcall)
      t.prog.iface codec

def treeOverNatInnerRefinement {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    (pgen : Nat → MPP → PP) (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) (params : List (Option MPP))
    (codec : Codec.Bytes (Nat × M)) :
    RestrictNetwork.RefinementT (JoinProgram.MapNode MPP Nat N) (Nat × M)
      (JoinProgram.MapContext Nat S.Context) NN (Nat → Option (S.State))
      (Nat → S.ExtraTransition) (Nat × ProofBuilder.AbstractTask S.Task)
      ((ProofBuilder.overNat S MPP).State) (Nat → S.ExtraTransition)
      (ProofBuilder.AbstractTask (Nat × S.Task)) Nat :=
  let measure := fun (task : ProofBuilder.AbstractTask (Nat × S.Task))
      (_st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
        (Nat → Option (S.State))) =>
    match task with
    | .stabilizeF =>
        ((0, (0, .stabilizeF)) : Nat × (Nat × ProofBuilder.AbstractTask S.Task))
    | .tickF => (0, (0, .tickF))
    | .extraF task => (0, (task.1, .extraF task.2))
  let xinvark := OverNatCrossInvar pgen t crypto params
  let xinvar := JoinNetworkImplementation.MapCrossInvar codec
    ({ init := t.prog.init, empty := t.prog.empty, handle := t.prog.handle } :
      ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
  let invar := fun (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State))) =>
    AllKeysInInfiniteMap st.abs ∧
    xinvar codec st.base st.abs
  let ref1 :
      RestrictNetwork.RefinementT (JoinProgram.MapNode MPP Nat N) (Nat × M)
      (JoinProgram.MapContext Nat S.Context) NN (Nat → Option (S.State))
      (Nat → S.ExtraTransition) (Nat × ProofBuilder.AbstractTask S.Task)
      ((ProofBuilder.overNat S MPP).State) (Nat → S.ExtraTransition)
      (ProofBuilder.AbstractTask (Nat × S.Task)) Nat :=
    fun (_codec : Codec.Bytes (Nat × M)) =>
      { Less := Orders.Nat_,
        st := overNatRearrangeState,
        tr := overNatRearrangeTransition,
        measure := measure,
        Invar := invar }
  ref1

def overNatRefinement {MPP PP N M PC O NN : Type} {S : ProofBuilder.Sig PP PC M}
    (pgen : Nat → MPP → PP) (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members) (params : List (Option MPP)) (key : Nat) :
    NetworkAbstraction.AbstractRefinement N M S.Context NN (S.State)
      S.ExtraTransition (ProofBuilder.AbstractTask S.Task) O :=
  t.ref crypto addr (JoinNetwork.computeParams params pgen key)

noncomputable def treeOverNatRefinement {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    (pgen : Nat → MPP → PP) (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members) (params : List (Option MPP)) :
    NetworkAbstraction.AbstractRefinement (JoinProgram.MapNode MPP Nat N)
    (Nat × M) (JoinProgram.MapContext Nat S.Context) NN
      ((ProofBuilder.overNat S MPP).State) (Nat → S.ExtraTransition)
    (ProofBuilder.AbstractTask (Nat × S.Task)) (Nat × (Nat × O)) :=
  fun (codec : Codec.Bytes (Nat × M)) =>
    let ref0 := overNatRefinement pgen t crypto addr params
    let kctx := ProofBuilder.overNatContext0 t.spec.vx
    let ref1 := treeOverNatInnerRefinement pgen t crypto params codec
    let xinvark := OverNatCrossInvar pgen t crypto params
    let xinvar := JoinNetworkImplementation.MapCrossInvar codec
      ({ init := t.prog.init, empty := t.prog.empty, handle := t.prog.handle } :
        ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
    RestrictNetworkImplementation.extend ProgramQuery.identityContext crypto
      codec
      ({ iter := [], kctx := kctx } : JoinProgram.MapContext Nat S.Context)
      (JoinNetwork.compose (ProofBuilder.networkProgram t.prog) pgen ref0)
        ref1 xinvar codec

noncomputable def treeOverNat {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M} [DecidableEq MPP]
    [DecidableEq N] (pp0 : MPP) (pgen : Nat → MPP → PP)
    (t : ProofBuilder.Tree N NN O S) :
    ProofBuilder.Tree (JoinProgram.MapNode MPP Nat N) NN (Nat × (Nat × O))
    (ProofBuilder.overNat S MPP) :=
  { prog := ProgramBuilder.foldNat { pp0 := pp0, pgen := pgen, leaf := t.prog },
    spec := { ParamsOk := ProofBuilder.TreeOverNatParamsOk t.spec.ParamsOk pgen,
              vx := ProofBuilder.treeOverNatVertex pgen t.spec.vx },
    priv := t.priv,
    ref := treeOverNatRefinement pgen t,
    ImplParamsOk := fun dir =>
      ProofBuilder.TreeOverNatParamsOk (t.ImplParamsOk dir) pgen,
    ContextStep := ProofBuilder.treeOverNatContextStep t.spec.vx t.ContextStep }

theorem treeOverNat_admits {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    [DecidableEq MPP] [DecidableEq N] (pp0 : MPP) (pgen : Nat → MPP → PP)
    (t : ProofBuilder.Tree N NN O S) (dir : Runtime.Directory)
    (params : List (Option MPP)) : (treeOverNat pp0 pgen t).Admits dir params ↔
      ProofBuilder.TreeOverNatParamsOk (t.Admits dir) pgen params :=
  forall_and.symm

noncomputable def overNatAbstractSpec {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    (pgen : Nat → MPP → PP) (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) (params : List (Option MPP)) (key : Nat)
    (codec : Codec.Bytes M) : SimpleSpec.T (S.State) (S.Transition NN)
    (ProofBuilder.AbstractTask S.Task) :=
  let pcall := t.priv crypto
  let vx := t.spec.vx
  ProofBuilder.abstractSpec vx.Tickp
    (ProofBuilder.InitAt (JoinNetwork.computeParams params pgen key)
        (vx.Init pcall (JoinNetwork.computeParams params pgen key)))
    (vx.extra' crypto codec pcall) (vx.node' crypto codec pcall)
      (vx.Fair crypto codec pcall) codec

theorem invertible_codecPreservesKey {K M : Type} [DecidableEq K]
    [DecidableEq M] (codec : Codec.Bytes (K × M)) (h : Codec.Invertible codec) :
    JoinNetworkImplementation.CodecPreservesKey codec := by
  intro msg
  have hx := h msg
  simp only [Codec.invertibleFor, beq_iff_eq] at hx
  simp only [hx]

theorem choiceNat_valid :
    JoinNetworkImplementation.ValidChoice ProgramBuilder.choiceNat := by
  intro keys hk
  have hne : keys.Nonempty := Finset.nonempty_iff_ne_empty.mpr hk
  have hc : keys.card ≠ 0 := Finset.card_ne_zero.mpr hne
  simp only [ProgramBuilder.choiceNat, hc, dite_false]
  exact Finset.min'_mem _ _

theorem over_nat_paramsOk {MPP PP : Type} (paramsok : List (Option PP) → Prop)
    (pgen : Nat → MPP → PP) (params : List (Option MPP)) (k : Nat)
    (h : ProofBuilder.TreeOverNatParamsOk paramsok pgen params) :
    paramsok (JoinNetwork.computeParams params pgen k) :=
  h k

theorem overNatRearrangeNode_eq {K S N : Type}
    (st : K → Option (ProofBuilder.AbstractState S N)) (i : Nat) (k : K)
    (h : Dafny.IMap.Mem st k) (hi : i < (Dafny.IMap.get st k h).nodes.length) :
    overNatRearrangeNode st i k = (Dafny.IMap.get st k h).nodes[i] := by
  unfold overNatRearrangeNode
  simp only [h, hi, dite_true]
  cases (Dafny.IMap.get st k h).nodes[i] <;> rfl

theorem overNatRearrangeStateNodes_at_key {MPP N AS AN : Type}
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (ProofBuilder.AbstractState AS AN)))
    (key : Nat) (h : Dafny.IMap.Mem st.abs key)
    (hl : st.base.nodes.length = (Dafny.IMap.get st.abs key h).nodes.length)
    (hh : ProofBuilder.honestNodes st.base.nodes =
      ProofBuilder.honestNodes (Dafny.IMap.get st.abs key h).nodes) :
    nodesOverNat (overNatRearrangeStateNodes st) key =
      (Dafny.IMap.get st.abs key h).nodes := by
  apply List.ext_getElem
  · simp [nodesOverNat, overNatRearrangeStateNodes, hl]
  · intro i h1 h2
    have hi : i < st.base.nodes.length := by
      simpa [nodesOverNat, overNatRearrangeStateNodes] using h1
    have hhi := congrArg (fun l => l[i]?) hh
    simp [ProofBuilder.honestNodes, EnumeratedNetwork.honestNodes, hi, h2,
        List.getElem_map] at hhi
    simp only [nodesOverNat, overNatRearrangeStateNodes, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    by_cases hs : (st.base.nodes[i]'hi).isSome
    · simp only [hs, ite_true]
      have he := overNatRearrangeNode_eq st.abs i key h h2
      cases hv : (Dafny.IMap.get st.abs key h).nodes[i] with
      | none => simp [Dafny.IMap.Mem, he, hv]
      | some v =>
        have hm : Dafny.IMap.Mem (overNatRearrangeNode st.abs i) key := by
          simp [Dafny.IMap.Mem, he, hv]
        simp only [hm, dite_true]
        rw [← Dafny.IMap.get_eq, he, hv]
    · simp only [hs, Bool.false_eq_true, ite_false]
      rw [hhi] at hs
      cases hv : (Dafny.IMap.get st.abs key h).nodes[i] with
      | none => rfl
      | some v => simp [hv] at hs

theorem overNatRearrangeState_extra {MPP N AS AN : Type}
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (ProofBuilder.AbstractState AS AN)))
    (key : Nat) (h : Dafny.IMap.Mem st.abs key) :
    (overNatRearrangeState st).extra key =
      some (Dafny.IMap.get st.abs key h).extra := by
  simp only [overNatRearrangeState, h, dite_true]

theorem overNatRearrangeState_extra_mem {MPP N AS AN : Type}
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (ProofBuilder.AbstractState AS AN))) (key : Nat) :
    Dafny.IMap.Mem (overNatRearrangeState st).extra key ↔
      Dafny.IMap.Mem st.abs key := by
  by_cases h : Dafny.IMap.Mem st.abs key
  · refine ⟨fun _ => h, fun _ => ?_⟩
    unfold Dafny.IMap.Mem
    rw [overNatRearrangeState_extra st key h]
    rfl
  · refine ⟨fun hk => ?_, fun hk => absurd hk h⟩
    have he : (overNatRearrangeState st).extra key = none := by
      show (if h : Dafny.IMap.Mem st.abs key then some (Dafny.IMap.get
                                                   st.abs key h).extra
        else none) = none
      simp only [h, dite_false]
    unfold Dafny.IMap.Mem at hk
    rw [he] at hk
    simp at hk

theorem overNatRearrangeState_extra_get {MPP N AS AN : Type}
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (ProofBuilder.AbstractState AS AN)))
    (key : Nat) (h : Dafny.IMap.Mem st.abs key)
    (h' : Dafny.IMap.Mem (overNatRearrangeState st).extra key) :
    Dafny.IMap.get (overNatRearrangeState st).extra key h' =
      (Dafny.IMap.get st.abs key h).extra :=
  Option.some_injective _
    (by rw [← Dafny.IMap.get_eq, overNatRearrangeState_extra st key h])

theorem honestNodes_nodesAt {MPP PP K N M C : Type} [DecidableEq K]
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP) (nodes : List (Option (JoinProgram.MapNode MPP K N)))
    (k : K) : ProofBuilder.honestNodes (JoinNetwork.nodesAt prog pgen nodes k) =
      ProofBuilder.honestNodes nodes := by
  apply List.ext_getElem
  · simp [ProofBuilder.honestNodes, EnumeratedNetwork.honestNodes, JoinNetwork.nodesAt]
  · intro i h1 h2
    simp only [ProofBuilder.honestNodes, EnumeratedNetwork.honestNodes,
      JoinNetwork.nodesAt, Dafny.Seq.getElem_gen,
      Fin.getElem_fin, List.getElem_map]
    split <;> rename_i heq
    · rw [heq]; split <;> rfl
    · rw [heq]; rfl

theorem overNatRearrangeState_matching {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    (pp0 : MPP) (pgen : Nat → MPP → PP) (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M))
    (params : List (Option MPP))
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State))) (key : Nat)
    (h1 : Dafny.IMap.Mem (overNatRearrangeState st).extra key)
    (h2 : Dafny.IMap.Mem st.abs key) (h3 :
      let xinvark := OverNatCrossInvar pgen t crypto params
      let xinvar := JoinNetworkImplementation.MapCrossInvar codec
        ({ init := t.prog.init, empty := t.prog.empty, handle :=
            t.prog.handle } :
          ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
      xinvar codec st.base st.abs) :
    let ast := overNatRearrangeState st
    Dafny.IMap.get st.abs key h2 =
      ⟨ast.stable, ast.delay, ast.time, Dafny.IMap.get ast.extra key h1,
        ProofBuilder.nodesOverNat ast.nodes key⟩ := by
  obtain ⟨hl, hh, hs, hd, ht, -, -⟩ := h3 key h2
  simp only [JoinNetwork.stateAt, JoinNetwork.nodesAt_spec, honestNodes_nodesAt,
    JoinNetwork.scheduleAt] at hl hh hs hd ht
  intro ast
  rw [overNatRearrangeState_extra_get st key h2 h1]
  simp only [ast, overNatRearrangeState]
  rw [overNatRearrangeStateNodes_at_key st key h2 hl hh, hs, hd, ht]

theorem over_nat_rearrange_tickOk_abstract {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    (pp0 : MPP) (pgen : Nat → MPP → PP) (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M))
    (params : List (Option MPP))
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State)))
    (h1 : EnumeratedNetwork.TickOk st.base.sched st.base.nodes.length) (h2 :
      let xinvark := OverNatCrossInvar pgen t crypto params
      let xinvar := JoinNetworkImplementation.MapCrossInvar codec
        ({ init := t.prog.init, empty := t.prog.empty, handle :=
            t.prog.handle } :
          ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
      xinvar codec st.base st.abs) :
    (ProofBuilder.treeOverNatVertex pgen t.spec.vx).Tickp
      (overNatRearrangeState st) := by
  intro key hk
  have hm : Dafny.IMap.Mem st.abs key :=
      (overNatRearrangeState_extra_mem st key).1 hk
  have hx := h2 key hm
  obtain ⟨-, -, -, -, -, htick, -⟩ := hx
  have := htick (JoinNetworkImplementation.tickOk_at _ _ _ _ _ h1)
  rw [overNatRearrangeState_matching pp0 pgen t crypto codec params st key
      hk hm h2] at this
  exact this

theorem restrict_abstractSpec_next_valid {PP N M C NN AS AT AF C0 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes M) (ctx0 : C)
    (spec : Codec.Bytes M → SimpleSpec.T AS (AbstractNetwork.Transition C NN AT)
        AF) (xinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (prog : NetworkAbstraction.Program PP N M C)
    (binit : EnumeratedNetwork.State N → Prop)
    (st : AbstractNetwork.State N AS) (tr : AbstractNetwork.Transition C0 NN AT)
    (h : RestrictNetwork.ValidTransition fn (spec codec).next
      (NetworkAbstraction.EncodeCrossInvar codec xinvar) crypto addr codec ctx0
      (RestrictProgram.handle fn prog.handle codec) st tr) :
    (RestrictNetwork.abstractSpec fn crypto addr codec ctx0 spec xinvar
      { Binit := binit, handle := prog.handle }).next st tr =
      { base := EnumeratedNetwork.next crypto addr (prog.handle codec) st.base
          (RestrictNetwork.wrapTransition fn crypto codec ctx0 st.base tr.base),
        abs := (spec codec).next st.abs
          (RestrictNetwork.abstractTransition fn crypto codec
              ctx0 st tr) } := by
  obtain ⟨h1, -⟩ := h
  have h1' : xinvar codec
      (AbstractNetwork.nextHelper crypto addr (prog.handle codec)
        ((spec codec).next st.abs
            (RestrictNetwork.abstractTransition fn crypto codec ctx0 st tr))
        st (RestrictNetwork.abstractTransition fn crypto codec ctx0 st tr)).base
      ((spec codec).next st.abs
          (RestrictNetwork.abstractTransition fn crypto codec ctx0 st tr)) := by
    have hw := RestrictNetworkImplementation.next_wrap fn crypto addr codec ctx0 prog
        st.base tr.base
    simp only [AbstractNetwork.nextHelper, NetworkAbstraction.EncodeCrossInvar]
        at h1 ⊢
    rw [hw] at h1
    exact h1
  exact (ite_eq_left_iff.mpr (fun hn => absurd h1' hn)).trans rfl

theorem join_network_next_at {K M C NN AS AT AF : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF) (ast : K → Option AS)
    (atr : AbstractNetwork.Transition (JoinProgram.MapContext K C) NN (K → AT))
    (k : K) (h : Dafny.IMap.Mem ast k) : JoinNetwork.next codec spec ast atr k =
      some ((spec k (JoinProgram.codecAt codec k)).next (Dafny.IMap.get ast k h)
        (JoinNetwork.transitionAt codec atr k)) := by
  simp only [JoinNetwork.next, h, dite_true]

theorem over_nat_abstract_next_key_step {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    [DecidableEq MPP] [DecidableEq N] (pp0 : MPP) (pgen : Nat → MPP → PP)
    (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (Nat × M)) (params : List (Option MPP))
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State)))
    (tr : (ProofBuilder.overNat S MPP).Transition NN) (key : Nat) (h1 :
      let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
          ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
            LazySignature →
          JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
      let kctx := ProofBuilder.overNatContext0 t.spec.vx
      let ctx0 : JoinProgram.MapContext Nat S.Context :=
        { iter := [], kctx := kctx }
      let mspec := JoinNetworkImplementation.mapAbstractSpec
        (overNatAbstractSpec pgen t crypto params)
      let mxinvar := JoinNetworkImplementation.MapCrossInvar codec
        (ProofBuilder.networkProgram t.prog) pgen
          (OverNatCrossInvar pgen t crypto params)
      let mprog := JoinProgram.compile ProgramBuilder.choiceNat
        (ProofBuilder.networkProgram t.prog) pgen
      let handle := RestrictProgram.handle fn mprog.handle codec
      let trok := RestrictNetwork.ValidTransition fn (mspec codec).next
        (NetworkAbstraction.EncodeCrossInvar codec mxinvar) crypto
          addr codec ctx0 handle
      trok st tr)
    (h2 : Dafny.IMap.Mem st.abs key) :
    let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
        ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
          LazySignature →
        JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
    let kctx := ProofBuilder.overNatContext0 t.spec.vx
    let ctx0 : JoinProgram.MapContext Nat S.Context :=
      { iter := [], kctx := kctx }
    let mspec := JoinNetworkImplementation.mapAbstractSpec
      (overNatAbstractSpec pgen t crypto params)
    let xinvark := OverNatCrossInvar pgen t crypto params
    let xinvar := JoinNetworkImplementation.MapCrossInvar codec
      ({ init := t.prog.init, empty := t.prog.empty, handle := t.prog.handle } :
        ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
    let mprog := JoinProgram.compile ProgramBuilder.choiceNat
      (ProofBuilder.networkProgram t.prog) pgen
    let internal : AbstractNetwork.Internal _ _ _ _ :=
      { Binit := (SimpleNetwork.spec (ProgramCodec.program mprog codec)
          crypto addr params).Init,
        handle := mprog.handle }
    let cspec := RestrictNetwork.abstractSpec fn crypto addr codec ctx0 mspec
      xinvar internal
    let vxk := t.spec.vx
    let kctx := ProofBuilder.overNatContext0 t.spec.vx
    let ctx0 : JoinProgram.MapContext Nat S.Context :=
      { iter := [], kctx := kctx }
    let rtr := RestrictNetwork.abstractTransition fn crypto codec ctx0 st tr
    let st' := cspec.next st tr
    let codeck := JoinProgram.codecAt codec key
    ∃ h : Dafny.IMap.Mem st'.abs key, Dafny.IMap.get st'.abs key h =
        (ProofBuilder.abstractSpec vxk.Tickp
          (ProofBuilder.InitAt (JoinNetwork.computeParams params pgen key)
              (vxk.Init (t.priv crypto)
                  (JoinNetwork.computeParams params pgen key)))
                (vxk.extra' crypto (JoinProgram.codecAt codec key)
                  (t.priv crypto))
                (vxk.node' crypto (JoinProgram.codecAt codec key)
                  (t.priv crypto))
          (vxk.Fair crypto (JoinProgram.codecAt codec key) (t.priv crypto))
            codeck).next (Dafny.IMap.get st.abs key h2)
            (JoinNetwork.transitionAt codec rtr key) := by
  intro fn kctx ctx0 mspec xinvark xinvar mprog internal cspec vxk kctx'
      ctx0' rtr st' codeck
  have he : st' = _ :=
    restrict_abstractSpec_next_valid fn crypto codec ctx0 mspec xinvar mprog
    internal.Binit st tr h1
  have hk : st'.abs key = some ((ProofBuilder.abstractSpec vxk.Tickp
      (ProofBuilder.InitAt (JoinNetwork.computeParams params pgen key)
          (vxk.Init (t.priv crypto)
          (JoinNetwork.computeParams params pgen key)))
      (vxk.extra' crypto (JoinProgram.codecAt codec key) (t.priv crypto))
        (vxk.node' crypto (JoinProgram.codecAt codec key) (t.priv crypto))
        (vxk.Fair crypto (JoinProgram.codecAt codec key) (t.priv crypto))
        codeck).next (Dafny.IMap.get st.abs key h2)
        (JoinNetwork.transitionAt codec rtr key)) := by
    rw [he]
    exact join_network_next_at codec _ st.abs _ key h2
  have hm : Dafny.IMap.Mem st'.abs key := by unfold Dafny.IMap.Mem; rw [hk]; rfl
  refine ⟨hm, ?_⟩
  apply Option.some_injective
  rw [← Dafny.IMap.get_eq, hk]

theorem overNatRearrangeState_nodes_length {MPP N AS AN : Type}
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (ProofBuilder.AbstractState AS AN))) :
    (overNatRearrangeState st).nodes.length = st.base.nodes.length := by
  simp [overNatRearrangeState, overNatRearrangeStateNodes]

theorem overNatRearrangeState_nodes_isSome {MPP N AS AN : Type}
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (ProofBuilder.AbstractState AS AN)))
    (i : Nat) (h : i < (overNatRearrangeState st).nodes.length)
    (h' : i < st.base.nodes.length) :
    ((overNatRearrangeState st).nodes[i]'h).isSome =
      (st.base.nodes[i]'h').isSome := by
  simp only [overNatRearrangeState, overNatRearrangeStateNodes,
    Dafny.Seq.getElem_gen, Fin.getElem_fin]
  split <;> simp_all

theorem wrapTransition_rearrange {MPP N M C NN AS AN : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : C)
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (ProofBuilder.AbstractState AS AN)))
    (trb : EnumeratedNetwork.Transition C NN) :
    ProofBuilder.wrapTransition crypto codec ctx0
      (overNatRearrangeState st) trb =
      RestrictNetwork.wrapTransition ProgramQuery.identityContext crypto codec
        ctx0 st.base trb := by
  rcases trb with g | ⟨dest, c, l⟩
  · rfl
  · simp only [ProofBuilder.wrapTransition, RestrictNetwork.wrapTransition]
    by_cases hd : dest < st.base.nodes.length
    · have hd' : dest < (overNatRearrangeState st).nodes.length := by
        rwa [overNatRearrangeState_nodes_length]
      simp only [hd', dite_true]
      rw [overNatRearrangeState_nodes_isSome st dest hd' hd]
      by_cases hs : (st.base.nodes[dest]'hd).isSome
      · have hc : dest < st.base.nodes.length ∧
            st.base.nodes[dest]!.isSome = true := ⟨hd, by simpa [hd] using hs⟩
        simp only [hs, ite_true, hc]
        cases l <;> rfl
      · have hc : ¬ (dest < st.base.nodes.length ∧
            st.base.nodes[dest]!.isSome = true) := by
          intro hc; apply hs; simpa [hd] using hc.2
        simp only [hs, Bool.false_eq_true, ite_false, hc, dite_false]
        cases l <;> rfl
    · have hd' : ¬ dest < (overNatRearrangeState st).nodes.length := by
        rwa [overNatRearrangeState_nodes_length]
      have hc : ¬ (dest < st.base.nodes.length ∧
          st.base.nodes[dest]!.isSome = true) := fun hc => hd hc.1
      simp only [hd', dite_false, hc]
      cases l <;> rfl

theorem abstract_next_local {ES ET Node Ctx Nonce : Type}
    (tickOk : ProofBuilder.AbstractState ES Node → Prop)
    (nextExtra : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → ES)
    (nextNode : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Node → Node)
    (st : ProofBuilder.AbstractState ES Node)
    (tr : AbstractNetwork.Transition Ctx Nonce ET)
    (dest : Nat) (c : Ctx) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : tr.base = .local_ dest c l) :
    ProofBuilder.next tickOk nextExtra nextNode st tr =
      { st with extra := nextExtra st tr,
                nodes := ProofBuilder.nextNodes nextNode st tr } := by
  unfold ProofBuilder.next
  rw [h]
  simp

theorem abstract_next_noop {ES ET Node Ctx Nonce : Type}
    (tickOk : ProofBuilder.AbstractState ES Node → Prop)
    (nextExtra : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → ES)
    (nextNode : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Node → Node)
    (st : ProofBuilder.AbstractState ES Node)
    (tr : AbstractNetwork.Transition Ctx Nonce ET)
    (h : tr.base = .global .noop) :
    ProofBuilder.next tickOk nextExtra nextNode st tr = st := by
  unfold ProofBuilder.next
  rw [h]
  simp

theorem baseTransitionAt_local {K M C NN : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (dest : Nat) (c : JoinProgram.MapContext K C)
    (l : EnumeratedNetwork.LocalTransition NN) (k : K) :
    (∃ d c' l', JoinNetwork.baseTransitionAt codec (.local_ dest c l) k =
      .local_ d c' l') ∨
      JoinNetwork.baseTransitionAt codec (.local_ dest c l) k =
        .global .noop := by
  unfold JoinNetwork.baseTransitionAt
  cases l <;> simp only <;> (repeat' split) <;>
    first | exact .inl ⟨_, _, _, rfl⟩ | exact .inr rfl

theorem join_network_next_mem {K M C NN AS AT AF : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF) (ast : K → Option AS)
    (atr : AbstractNetwork.Transition (JoinProgram.MapContext K C) NN (K → AT))
    (k : K) : Dafny.IMap.Mem (JoinNetwork.next codec spec ast atr) k ↔
      Dafny.IMap.Mem ast k := by
  by_cases h : Dafny.IMap.Mem ast k
  · refine ⟨fun _ => h, fun _ => ?_⟩
    unfold Dafny.IMap.Mem
    rw [join_network_next_at codec spec ast atr k h]
    rfl
  · refine ⟨fun hk => ?_, fun hk => absurd hk h⟩
    have he : JoinNetwork.next codec spec ast atr k = none := by
      simp only [JoinNetwork.next, h, dite_false]
    unfold Dafny.IMap.Mem at hk
    rw [he] at hk
    simp at hk

theorem restrict_wrap_local {N M C NN C0 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : C)
    (st : EnumeratedNetwork.State N) (dest : Nat) (c : C0)
    (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ c', RestrictNetwork.wrapTransition fn crypto codec ctx0 st
      (.local_ dest c l) = .local_ dest c' l := by
  simp only [RestrictNetwork.wrapTransition]
  split <;> cases l <;> exact ⟨_, rfl⟩

theorem treeOverNatVertexExtra_at {PP M PC NN : Type}
    {S : ProofBuilder.Sig PP PC M} (vx : ProofBuilder.Vertex S NN)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M)) (pcall : PC)
    (st : ProofBuilder.OverNatState S)
    (tr : ProofBuilder.OverNatTransition S NN) (key : Nat)
    (h : Dafny.IMap.Mem st.extra key) :
    treeOverNatVertexExtra vx crypto codec pcall st tr key =
      some (treeOverNatVertexExtraKey vx crypto codec pcall st tr
        (Dafny.IMap.get st.extra key h) key) := by
  simp only [treeOverNatVertexExtra, h, dite_true]

theorem treeOverNatVertexExtra_mem {PP M PC NN : Type}
    {S : ProofBuilder.Sig PP PC M} (vx : ProofBuilder.Vertex S NN)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M)) (pcall : PC)
    (st : ProofBuilder.OverNatState S)
    (tr : ProofBuilder.OverNatTransition S NN) (key : Nat) :
    Dafny.IMap.Mem (treeOverNatVertexExtra vx crypto codec pcall st tr) key ↔
      Dafny.IMap.Mem st.extra key := by
  by_cases h : Dafny.IMap.Mem st.extra key
  · refine ⟨fun _ => h, fun _ => ?_⟩
    unfold Dafny.IMap.Mem
    rw [treeOverNatVertexExtra_at vx crypto codec pcall st tr key h]
    rfl
  · refine ⟨fun hk => ?_, fun hk => absurd hk h⟩
    have he : treeOverNatVertexExtra vx crypto codec pcall st tr
        key = none := by simp only [treeOverNatVertexExtra, h, dite_false]
    unfold Dafny.IMap.Mem at hk
    rw [he] at hk
    simp at hk

theorem over_nat_rearrange_extra_key {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    [DecidableEq MPP] [DecidableEq N] (pp0 : MPP) (pgen : Nat → MPP → PP)
    (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (Nat × M)) (params : List (Option MPP))
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State)))
    (tr : (ProofBuilder.overNat S MPP).Transition NN) (key : Nat) (h1 :
      let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
          ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
            LazySignature →
          JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
      let kctx := ProofBuilder.overNatContext0 t.spec.vx
      let ctx0 : JoinProgram.MapContext Nat S.Context :=
        { iter := [], kctx := kctx }
      let mspec := JoinNetworkImplementation.mapAbstractSpec
        (overNatAbstractSpec pgen t crypto params)
      let mxinvar := JoinNetworkImplementation.MapCrossInvar codec
        (ProofBuilder.networkProgram t.prog) pgen
          (OverNatCrossInvar pgen t crypto params)
      let mprog := JoinProgram.compile ProgramBuilder.choiceNat
        (ProofBuilder.networkProgram t.prog) pgen
      let handle := RestrictProgram.handle fn mprog.handle codec
      let trok := RestrictNetwork.ValidTransition fn (mspec codec).next
        (NetworkAbstraction.EncodeCrossInvar codec mxinvar) crypto
          addr codec ctx0 handle
      trok st tr)
    (h2 :
      let xinvark := OverNatCrossInvar pgen t crypto params
      let xinvar := JoinNetworkImplementation.MapCrossInvar codec
        ({ init := t.prog.init, empty := t.prog.empty, handle :=
            t.prog.handle } :
          ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
      xinvar codec st.base st.abs) :
    let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
        ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
          LazySignature →
        JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
    let kctx := ProofBuilder.overNatContext0 t.spec.vx
    let ctx0 : JoinProgram.MapContext Nat S.Context :=
      { iter := [], kctx := kctx }
    let mspec := JoinNetworkImplementation.mapAbstractSpec
      (overNatAbstractSpec pgen t crypto params)
    let xinvark := OverNatCrossInvar pgen t crypto params
    let xinvar := JoinNetworkImplementation.MapCrossInvar codec
      ({ init := t.prog.init, empty := t.prog.empty, handle := t.prog.handle } :
        ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
    let mprog := JoinProgram.compile ProgramBuilder.choiceNat
      (ProofBuilder.networkProgram t.prog) pgen
    let internal : AbstractNetwork.Internal _ _ _ _ :=
      { Binit := (SimpleNetwork.spec (ProgramCodec.program mprog codec)
          crypto addr params).Init,
        handle := mprog.handle }
    let cspec := RestrictNetwork.abstractSpec fn crypto addr codec ctx0 mspec
      xinvar internal
    let vx := ProofBuilder.treeOverNatVertex pgen t.spec.vx
    let aspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (t.priv crypto) params))
      (vx.extra' crypto codec (t.priv crypto))
        (vx.node' crypto codec (t.priv crypto))
        (vx.Fair crypto codec (t.priv crypto))

    let st' := cspec.next st tr
    let ast := overNatRearrangeState st
    let ast' := overNatRearrangeState st'
    let atr : (ProofBuilder.overNat S MPP).Transition NN :=
      { base := tr.base, abs := overNatRearrangeTransition st tr }
    let rtr := RestrictNetwork.abstractTransition fn crypto codec ctx0 st tr
    let codeck := JoinProgram.codecAt codec key
    let pcall := t.priv crypto
    let vxk := t.spec.vx
    (match atr.base with | .local_ .. => True | _ => False) ∧
    (∀ (ha : Dafny.IMap.Mem st.abs key) (hb : Dafny.IMap.Mem st'.abs key),
      Dafny.IMap.get st'.abs key hb = (ProofBuilder.abstractSpec vxk.Tickp
          (ProofBuilder.InitAt (JoinNetwork.computeParams params pgen key)
              (vxk.Init pcall (JoinNetwork.computeParams params pgen key)))
                (vxk.extra' crypto (JoinProgram.codecAt codec key) pcall)
                (vxk.node' crypto (JoinProgram.codecAt codec key) pcall)
          (vxk.Fair crypto (JoinProgram.codecAt codec key) pcall) codeck).next
            (Dafny.IMap.get st.abs key ha)
          (JoinNetwork.transitionAt codec rtr key))
    →
    (Dafny.IMap.Mem ast'.extra key ↔
      Dafny.IMap.Mem ((aspec codec).next ast atr).extra key) ∧
    (∀ (ha : Dafny.IMap.Mem ast'.extra key)
        (hb : Dafny.IMap.Mem ((aspec codec).next ast atr).extra key),
      Dafny.IMap.get ast'.extra key ha =
        Dafny.IMap.get ((aspec codec).next ast atr).extra key hb) := by
  intro fn kctx ctx0 mspec xinvark xinvar mprog internal cspec vx aspec st'
    ast ast' atr rtr codeck pcall vxk
  rintro ⟨hloc, hstep⟩
  have he : st' = _ :=
    restrict_abstractSpec_next_valid fn crypto codec ctx0 mspec xinvar mprog
    internal.Binit st tr h1
  obtain ⟨dest, c, l, htb⟩ : ∃ dest c l, tr.base = .local_ dest c l := by
    rcases hb : tr.base with g | ⟨dest, c, l⟩
    · simp only [atr, hb] at hloc
    · exact ⟨dest, c, l, rfl⟩
  have hanext : (aspec codec).next ast atr = _ :=
    abstract_next_local vx.Tickp (vx.extra' crypto codec (t.priv crypto))
      (vx.node' crypto codec (t.priv crypto)) ast atr dest c l htb
  have hmem' : Dafny.IMap.Mem st'.abs key ↔ Dafny.IMap.Mem st.abs key := by
    rw [he]
    exact join_network_next_mem codec _ st.abs _ key
  have hvxe : ((aspec codec).next ast atr).extra =
      treeOverNatVertexExtra t.spec.vx crypto codec pcall ast atr := by
    rw [hanext]; rfl
  rw [hvxe]
  refine ⟨?_, ?_⟩
  · rw [overNatRearrangeState_extra_mem, hmem', treeOverNatVertexExtra_mem,
      overNatRearrangeState_extra_mem]
  intro ha hb
  have hk' : Dafny.IMap.Mem st'.abs key :=
      (overNatRearrangeState_extra_mem st' key).1 ha
  have hk : Dafny.IMap.Mem st.abs key := hmem'.1 hk'
  have hka : Dafny.IMap.Mem ast.extra key :=
      (overNatRearrangeState_extra_mem st key).2 hk
  rw [overNatRearrangeState_extra_get st' key hk' ha, hstep hk hk']
  have hg : Dafny.IMap.get
      (treeOverNatVertexExtra t.spec.vx crypto codec pcall ast atr)
      key hb = treeOverNatVertexExtraKey t.spec.vx crypto codec pcall ast atr
        (Dafny.IMap.get ast.extra key hka) key :=
    Option.some_injective _
      (by rw [← Dafny.IMap.get_eq, treeOverNatVertexExtra_at])
  rw [hg]
  have hmatch := overNatRearrangeState_matching pp0 pgen t crypto codec params
      st key hka hk h2
  obtain ⟨c', hc'⟩ := restrict_wrap_local fn crypto codec ctx0 st.base dest c l
  have hrtr : rtr.base = .local_ dest c' l := by
    show RestrictNetwork.wrapTransition fn crypto codec ctx0 st.base tr.base = _
    rw [htb, hc']
  have htrk : JoinNetwork.transitionAt codec
      ({ base := ProofBuilder.wrapTransition crypto codec ctx0 ast atr.base,
          abs := atr.abs } :
        (ProofBuilder.overNat S MPP).Transition NN) key =
      JoinNetwork.transitionAt codec rtr key := by
    simp only [ast, wrapTransition_rearrange]
    rfl
  unfold treeOverNatVertexExtraKey
  simp only []
  rw [htrk, ← hmatch]
  rcases baseTransitionAt_local codec dest c' l key with ⟨d, c'', l', hx⟩ | hx
  · have hxb : (JoinNetwork.transitionAt codec rtr key).base =
        .local_ d c'' l' := by
      show JoinNetwork.baseTransitionAt codec rtr.base key = _
      rw [hrtr, hx]
    rw [hxb]
    show (ProofBuilder.next vxk.Tickp
      (vxk.extra' crypto (JoinProgram.codecAt codec key) pcall)
      (vxk.node' crypto (JoinProgram.codecAt codec key) pcall)
      (Dafny.IMap.get st.abs key hk)
        (JoinNetwork.transitionAt codec rtr key)).extra = _
    rw [abstract_next_local _ _ _ _ _ d c'' l' hxb]
  · have hxb : (JoinNetwork.transitionAt codec rtr key).base =
        .global .noop := by
      show JoinNetwork.baseTransitionAt codec rtr.base key = _
      rw [hrtr, hx]
    rw [hxb]
    show (ProofBuilder.next vxk.Tickp
      (vxk.extra' crypto (JoinProgram.codecAt codec key) pcall)
      (vxk.node' crypto (JoinProgram.codecAt codec key) pcall)
      (Dafny.IMap.get st.abs key hk)
        (JoinNetwork.transitionAt codec rtr key)).extra = _
    rw [abstract_next_noop _ _ _ _ _ hxb,
        overNatRearrangeState_extra_get st key hk hka]

theorem i_map_ext {K V : Type} {m m' : K → Option V}
    (h : ∀ k, (Dafny.IMap.Mem m k ↔ Dafny.IMap.Mem m' k) ∧
      (∀ (ha : Dafny.IMap.Mem m k) (hb : Dafny.IMap.Mem m' k),
        Dafny.IMap.get m k ha = Dafny.IMap.get m' k hb)) : m = m' := by
  funext k
  obtain ⟨h1, h2⟩ := h k
  by_cases ha : Dafny.IMap.Mem m k
  · rw [Dafny.IMap.get_eq m k ha, Dafny.IMap.get_eq m' k (h1.1 ha),
        h2 ha (h1.1 ha)]
  · have hb : ¬ Dafny.IMap.Mem m' k := fun hb => ha (h1.2 hb)
    simp only [Dafny.IMap.Mem, Option.not_isSome_iff_eq_none] at ha hb
    rw [ha, hb]

theorem abstract_next_global_extra {ES ET Node Ctx Nonce : Type}
    (tickOk : ProofBuilder.AbstractState ES Node → Prop)
    (nextExtra : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → ES)
    (nextNode : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Node → Node)
    (st : ProofBuilder.AbstractState ES Node)
    (tr : AbstractNetwork.Transition Ctx Nonce ET)
    (g : EnumeratedNetwork.GlobalTransition) (h : tr.base = .global g) (hg : g ≠ .noop)
    (ht : g = .tick → tickOk st) :
    (ProofBuilder.next tickOk nextExtra nextNode st tr).extra =
      nextExtra st tr := by
  unfold ProofBuilder.next
  rw [h]
  cases g with
  | noop => exact absurd rfl hg
  | stabilize => simp
  | tick => simp [ht rfl]

theorem over_nat_rearrange_extra {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    [DecidableEq MPP] [DecidableEq N] (pp0 : MPP) (pgen : Nat → MPP → PP)
    (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (Nat × M)) (params : List (Option MPP))
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State)))
    (tr : (ProofBuilder.overNat S MPP).Transition NN) (h1 :
      let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
          ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
            LazySignature →
          JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
      let kctx := ProofBuilder.overNatContext0 t.spec.vx
      let ctx0 : JoinProgram.MapContext Nat S.Context :=
        { iter := [], kctx := kctx }
      let mspec := JoinNetworkImplementation.mapAbstractSpec
        (overNatAbstractSpec pgen t crypto params)
      let mxinvar := JoinNetworkImplementation.MapCrossInvar codec
        (ProofBuilder.networkProgram t.prog) pgen
          (OverNatCrossInvar pgen t crypto params)
      let mprog := JoinProgram.compile ProgramBuilder.choiceNat
        (ProofBuilder.networkProgram t.prog) pgen
      let handle := RestrictProgram.handle fn mprog.handle codec
      let trok := RestrictNetwork.ValidTransition fn (mspec codec).next
        (NetworkAbstraction.EncodeCrossInvar codec mxinvar) crypto
          addr codec ctx0 handle
      trok st tr)
    (h2 :
      let xinvark := OverNatCrossInvar pgen t crypto params
      let xinvar := JoinNetworkImplementation.MapCrossInvar codec
        ({ init := t.prog.init, empty := t.prog.empty, handle :=
            t.prog.handle } :
          ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
      xinvar codec st.base st.abs) :
    let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
        ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
          LazySignature →
        JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
    let kctx := ProofBuilder.overNatContext0 t.spec.vx
    let ctx0 : JoinProgram.MapContext Nat S.Context :=
      { iter := [], kctx := kctx }
    let mspec := JoinNetworkImplementation.mapAbstractSpec
      (overNatAbstractSpec pgen t crypto params)
    let xinvark := OverNatCrossInvar pgen t crypto params
    let xinvar := JoinNetworkImplementation.MapCrossInvar codec
      ({ init := t.prog.init, empty := t.prog.empty, handle := t.prog.handle } :
        ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
    let mprog := JoinProgram.compile ProgramBuilder.choiceNat
      (ProofBuilder.networkProgram t.prog) pgen
    let internal : AbstractNetwork.Internal _ _ _ _ :=
      { Binit := (SimpleNetwork.spec (ProgramCodec.program mprog codec)
          crypto addr params).Init,
        handle := mprog.handle }
    let cspec := RestrictNetwork.abstractSpec fn crypto addr codec ctx0 mspec
      xinvar internal
    let vx := ProofBuilder.treeOverNatVertex pgen t.spec.vx
    let aspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (t.priv crypto) params))
      (vx.extra' crypto codec (t.priv crypto))
        (vx.node' crypto codec (t.priv crypto))
        (vx.Fair crypto codec (t.priv crypto))

    let st' := cspec.next st tr
    let ast := overNatRearrangeState st
    let ast' := overNatRearrangeState st'
    let atr : (ProofBuilder.overNat S MPP).Transition NN :=
      { base := tr.base, abs := overNatRearrangeTransition st tr }
    ast'.extra = ((aspec codec).next ast atr).extra := by
  intro fn kctx ctx0 mspec xinvark xinvar mprog internal cspec vx aspec
      st' ast ast' atr
  have he : st' = _ :=
    restrict_abstractSpec_next_valid fn crypto codec ctx0 mspec xinvar mprog
    internal.Binit st tr h1
  have hmem' : ∀ key, Dafny.IMap.Mem st'.abs key ↔
      Dafny.IMap.Mem st.abs key := by
    intro key
    rw [he]
    exact join_network_next_mem codec _ st.abs _ key
  let rtr := RestrictNetwork.abstractTransition fn crypto codec ctx0 st tr
  have hstep :
      ∀ key (ha : Dafny.IMap.Mem st.abs key) (hb : Dafny.IMap.Mem st'.abs key),
      Dafny.IMap.get st'.abs key hb =
        (overNatAbstractSpec pgen t crypto params key
          (JoinProgram.codecAt codec key)).next (Dafny.IMap.get st.abs key ha)
            (JoinNetwork.transitionAt codec rtr key) := by
    intro key ha hb
    apply Option.some_injective
    rw [← Dafny.IMap.get_eq]
    rw [he]
    exact join_network_next_at codec _ st.abs _ key ha
  apply i_map_ext
  rcases htb : tr.base with g | ⟨dest, c, l⟩
  · have hrtrb : rtr.base = .global g := by
      show RestrictNetwork.wrapTransition fn crypto codec ctx0 st.base tr.base =
          _
      rw [htb]; rfl
    have hxb : ∀ key, (JoinNetwork.transitionAt codec rtr key).base =
        .global g := by
      intro key
      show JoinNetwork.baseTransitionAt codec rtr.base key = _
      rw [hrtrb]; rfl
    have htrk : ∀ key, JoinNetwork.transitionAt codec
        ({ base := ProofBuilder.wrapTransition crypto codec ctx0 ast atr.base,
            abs := atr.abs } :
          (ProofBuilder.overNat S MPP).Transition NN) key =
        JoinNetwork.transitionAt codec rtr key := by
      intro key
      simp only [ast, wrapTransition_rearrange]
      rfl
    by_cases hnoop : g = .noop
    · subst hnoop
      have hn : (aspec codec).next ast atr = ast :=
        abstract_next_noop vx.Tickp (vx.extra' crypto codec (t.priv crypto))
          (vx.node' crypto codec (t.priv crypto)) ast atr htb
      rw [hn]
      intro key
      refine
          ⟨by rw [overNatRearrangeState_extra_mem, hmem',
               overNatRearrangeState_extra_mem], ?_⟩
      intro ha hb
      have hk' := (overNatRearrangeState_extra_mem st' key).1 ha
      have hk := (hmem' key).1 hk'
      rw [overNatRearrangeState_extra_get st' key hk' ha,
          overNatRearrangeState_extra_get st key hk hb,
        hstep key hk hk']
      show (ProofBuilder.next _ _ _ (Dafny.IMap.get st.abs key hk)
        (JoinNetwork.transitionAt codec rtr key)).extra = _
      rw [abstract_next_noop _ _ _ _ _ (hxb key)]
    · have htick : g = .tick → vx.Tickp ast := by
        intro hgt
        subst hgt
        exact over_nat_rearrange_tickOk_abstract pp0 pgen t crypto codec params
            st (h1.2 htb) h2
      have hn : ((aspec codec).next ast atr).extra =
          treeOverNatVertexExtra t.spec.vx crypto codec
            (t.priv crypto) ast atr :=
        abstract_next_global_extra vx.Tickp
          (vx.extra' crypto codec (t.priv crypto))
          (vx.node' crypto codec (t.priv crypto)) ast atr g htb hnoop htick
      rw [hn]
      intro key
      refine ⟨by rw [overNatRearrangeState_extra_mem, hmem',
                  treeOverNatVertexExtra_mem,
        overNatRearrangeState_extra_mem], ?_⟩
      intro ha hb
      have hk' := (overNatRearrangeState_extra_mem st' key).1 ha
      have hk := (hmem' key).1 hk'
      have hka : Dafny.IMap.Mem ast.extra key :=
          (overNatRearrangeState_extra_mem st key).2 hk
      rw [overNatRearrangeState_extra_get st' key hk' ha, hstep key hk hk']
      have hg : Dafny.IMap.get
          (treeOverNatVertexExtra t.spec.vx crypto codec (t.priv crypto)
          ast atr) key hb = treeOverNatVertexExtraKey t.spec.vx crypto codec
            (t.priv crypto) ast atr (Dafny.IMap.get ast.extra key hka) key :=
        Option.some_injective _
          (by rw [← Dafny.IMap.get_eq, treeOverNatVertexExtra_at])
      rw [hg]
      have hmatch :=
          overNatRearrangeState_matching pp0 pgen t crypto codec params
          st key hka hk h2
      have hkt : g = .tick → t.spec.vx.Tickp
          (Dafny.IMap.get st.abs key hk) := by
        intro hgt
        rw [hmatch]
        exact htick hgt key hka
      unfold treeOverNatVertexExtraKey
      simp only []
      rw [htrk key, ← hmatch, hxb key]
      show (ProofBuilder.next _ _ _ (Dafny.IMap.get st.abs key hk)
        (JoinNetwork.transitionAt codec rtr key)).extra = _
      rw [abstract_next_global_extra _ _ _ _ _ g (hxb key) hnoop hkt]
      cases g with
      | noop => exact absurd rfl hnoop
      | stabilize => rfl
      | tick => rfl
  · intro key
    have hloc : (match atr.base with | .local_ .. => True | _ => False) := by
      show (match tr.base with | .local_ .. => True | _ => False)
      rw [htb]; trivial
    exact over_nat_rearrange_extra_key pp0 pgen t crypto codec params st tr key
        h1 h2 ⟨hloc, hstep key⟩

theorem nodesAt_key_invar {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    (pgen : Nat → MPP → PP) (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M))
    (params : List (Option MPP))
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State))) (key : Nat) (hk : Dafny.IMap.Mem st.abs key)
    (h1 :
      let xinvark := OverNatCrossInvar pgen t crypto params
      let xinvar := JoinNetworkImplementation.MapCrossInvar codec
        ({ init := t.prog.init, empty := t.prog.empty, handle :=
            t.prog.handle } :
          ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
      xinvar codec st.base st.abs)
    (id : Nat) (h2 : id < st.base.nodes.length) :
    ∃ h : id < (Dafny.IMap.get st.abs key hk).nodes.length,
      ((Dafny.IMap.get st.abs key hk).nodes[id]'h).isSome =
        (st.base.nodes[id]'h2).isSome := by
  obtain ⟨hl, hh, -⟩ := h1 key hk
  simp only [JoinNetwork.stateAt, JoinNetwork.nodesAt_spec, honestNodes_nodesAt]
      at hl hh
  have hid : id < (Dafny.IMap.get st.abs key hk).nodes.length := hl ▸ h2
  refine ⟨hid, ?_⟩
  have := congrArg (fun l => l[id]?) hh
  simp [ProofBuilder.honestNodes, EnumeratedNetwork.honestNodes, h2, hid,
      List.getElem_map] at this
  exact this.symm

theorem over_nat_rearrange_key_in_node {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    (pp0 : MPP) (pgen : Nat → MPP → PP) (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M))
    (params : List (Option MPP))
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State))) (id : Nat) (key : Nat) (h1 :
      let xinvark := OverNatCrossInvar pgen t crypto params
      let xinvar := JoinNetworkImplementation.MapCrossInvar codec
        ({ init := t.prog.init, empty := t.prog.empty, handle :=
            t.prog.handle } :
          ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
      xinvar codec st.base st.abs)
    (h2 : id < st.base.nodes.length)
    (h3 : (st.base.nodes[id]'h2).isSome) :
    Dafny.IMap.Mem (overNatRearrangeNode st.abs id) key ↔
      Dafny.IMap.Mem st.abs key := by
  constructor
  · intro hm
    by_contra hn
    have he : overNatRearrangeNode st.abs id key = none := by
      simp only [overNatRearrangeNode, hn, dite_false]
    unfold Dafny.IMap.Mem at hm
    rw [he] at hm
    simp at hm
  · intro hk
    obtain ⟨hid, hs⟩ :=
        nodesAt_key_invar pgen t crypto codec params st key hk h1 id h2
    unfold Dafny.IMap.Mem
    rw [overNatRearrangeNode_eq st.abs id key hk hid, hs, h3]

theorem overNatRearrangeState_nodes_get {MPP N AS AN : Type}
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (ProofBuilder.AbstractState AS AN)))
    (id : Nat) (h : id < (overNatRearrangeState st).nodes.length)
    (hs : ((overNatRearrangeState st).nodes[id]'h).isSome) :
    ((overNatRearrangeState st).nodes[id]'h).get hs =
      overNatRearrangeNode st.abs id := by
  have h' : id < st.base.nodes.length := by
    rwa [overNatRearrangeState_nodes_length] at h
  have hb := (overNatRearrangeState_nodes_isSome st id h h').symm.trans hs
  apply Option.some_injective
  simp only [Option.some_get]
  simp only [overNatRearrangeState, overNatRearrangeStateNodes,
    Dafny.Seq.getElem_gen, Fin.getElem_fin, hb, ite_true]

theorem overNatRearrangeNode_identity {MPP N AS AN : Type}
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (ProofBuilder.AbstractState AS AN))) (id : Nat) (key : Nat)
    (h1 : Dafny.IMap.Mem st.abs key)
    (h2 : id < (Dafny.IMap.get st.abs key h1).nodes.length)
    (h3 : ((Dafny.IMap.get st.abs key h1).nodes[id]'h2).isSome)
    (h4 : id < (overNatRearrangeState st).nodes.length)
    (h5 : ((overNatRearrangeState st).nodes[id]'h4).isSome)
    (h6 : Dafny.IMap.Mem (((overNatRearrangeState st).nodes[id]'h4).get h5)
        key) :
    Dafny.IMap.get (((overNatRearrangeState st).nodes[id]'h4).get h5) key h6 =
      ((Dafny.IMap.get st.abs key h1).nodes[id]'h2).get h3 := by
  apply Option.some_injective
  rw [← Dafny.IMap.get_eq, overNatRearrangeState_nodes_get st id h4 h5,
    overNatRearrangeNode_eq st.abs id key h1 h2, Option.some_get]

theorem restrict_abstractSpec_next_cases {PP N M C NN AS AT AF C0 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes M) (ctx0 : C)
    (spec : Codec.Bytes M → SimpleSpec.T AS (AbstractNetwork.Transition C NN AT)
        AF) (xinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (prog : NetworkAbstraction.Program PP N M C)
    (binit : EnumeratedNetwork.State N → Prop) (st : AbstractNetwork.State N AS)
    (tr : AbstractNetwork.Transition C0 NN AT) :
    (RestrictNetwork.abstractSpec fn crypto addr codec ctx0 spec xinvar
      { Binit := binit, handle := prog.handle }).next st tr = st ∨
    (RestrictNetwork.abstractSpec fn crypto addr codec ctx0 spec xinvar
      { Binit := binit, handle := prog.handle }).next st tr =
      { base := EnumeratedNetwork.next crypto addr (prog.handle codec) st.base
          (RestrictNetwork.wrapTransition fn crypto codec ctx0 st.base tr.base),
        abs := (spec codec).next st.abs
          (RestrictNetwork.abstractTransition fn crypto codec
              ctx0 st tr) } := by
  show (if _ then _ else st) = st ∨ (if _ then _ else st) = _
  split
  · exact .inr rfl
  · exact .inl rfl

theorem nextNodes_at {ES ET Node Ctx Nonce : Type}
    (nextNode : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Node → Node)
    (st : ProofBuilder.AbstractState ES Node)
    (tr : AbstractNetwork.Transition Ctx Nonce ET)
    (id : Nat) (h : id < (ProofBuilder.nextNodes nextNode st tr).length)
    (h' : id < st.nodes.length) :
    (ProofBuilder.nextNodes nextNode st tr)[id]'h =
      match st.nodes[id]'h' with
      | some n => some (nextNode st tr id n)
      | none => none := by
  simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
  rfl

theorem nextNodes_get {ES ET Node Ctx Nonce : Type}
    (nextNode : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Node → Node)
    (st : ProofBuilder.AbstractState ES Node)
    (tr : AbstractNetwork.Transition Ctx Nonce ET)
    (id : Nat) (h : id < (ProofBuilder.nextNodes nextNode st tr).length)
    (hs : ((ProofBuilder.nextNodes nextNode st tr)[id]'h).isSome)
    (h' : id < st.nodes.length) (hs' : (st.nodes[id]'h').isSome) :
    ((ProofBuilder.nextNodes nextNode st tr)[id]'h).get hs =
      nextNode st tr id ((st.nodes[id]'h').get hs') := by
  apply Option.some_injective
  rw [Option.some_get, nextNodes_at nextNode st tr id h h']
  revert hs'
  cases st.nodes[id]'h' with
  | none => intro hs'; simp at hs'
  | some n => intro _; rfl

theorem treeOverNatVertexNode_at {PP M PC NN : Type}
    {S : ProofBuilder.Sig PP PC M} (vx : ProofBuilder.Vertex S NN)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M)) (pcall : PC)
    (st : ProofBuilder.OverNatState S)
    (tr : ProofBuilder.OverNatTransition S NN)
    (id : NodeID) (node : Nat → Option S.Node) (key : Nat)
    (h : Dafny.IMap.Mem st.extra key) (h' : Dafny.IMap.Mem node key) :
    treeOverNatVertexNode vx crypto codec pcall st tr id node key =
      some (treeOverNatVertexNodeKey vx crypto codec pcall st tr id
        (Dafny.IMap.get st.extra key h) (Dafny.IMap.get node key h') key) := by
  have hh : Dafny.IMap.Mem st.extra key ∧ Dafny.IMap.Mem node key := ⟨h, h'⟩
  simp only [treeOverNatVertexNode, hh, and_self, dite_true]

theorem overNatRearrangeNode_mem {K S N : Type}
    (st : K → Option (ProofBuilder.AbstractState S N)) (i : Nat) (k : K)
    (h : Dafny.IMap.Mem (overNatRearrangeNode st i) k) :
    ∃ hk : Dafny.IMap.Mem st k, ∃ hi : i <
      (Dafny.IMap.get st k hk).nodes.length,
      ((Dafny.IMap.get st k hk).nodes[i]'hi).isSome := by
  by_cases hk : Dafny.IMap.Mem st k
  · refine ⟨hk, ?_⟩
    by_cases hi : i < (Dafny.IMap.get st k hk).nodes.length
    · refine ⟨hi, ?_⟩
      unfold Dafny.IMap.Mem at h
      rwa [overNatRearrangeNode_eq st i k hk hi] at h
    · have he : overNatRearrangeNode st i k = none := by
        simp only [overNatRearrangeNode, hk, hi, dite_true, dite_false]
      unfold Dafny.IMap.Mem at h
      rw [he] at h
      simp at h
  · have he : overNatRearrangeNode st i k = none := by
      simp only [overNatRearrangeNode, hk, dite_false]
    unfold Dafny.IMap.Mem at h
    rw [he] at h
    simp at h

theorem getElem_get_of_eq {α : Type} {l l' : List (Option α)}
    (e : l = l') (i : Nat) (h : i < l.length) (hs : (l[i]'h).isSome) :
    (l[i]'h).get hs = (l'[i]'(e ▸ h)).get (by subst e; exact hs) := by
  subst e; rfl

theorem over_nat_rearrange_nodes_key {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    [DecidableEq MPP] [DecidableEq N] (pp0 : MPP) (pgen : Nat → MPP → PP)
    (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (Nat × M)) (params : List (Option MPP))
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State)))
    (tr : (ProofBuilder.overNat S MPP).Transition NN) (key : Nat) (id : Nat) :
    let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
        ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
          LazySignature →
        JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
    let kctx := ProofBuilder.overNatContext0 t.spec.vx
    let ctx0 : JoinProgram.MapContext Nat S.Context :=
      { iter := [], kctx := kctx }
    let mspec := JoinNetworkImplementation.mapAbstractSpec
      (overNatAbstractSpec pgen t crypto params)
    let xinvark := OverNatCrossInvar pgen t crypto params
    let xinvar := JoinNetworkImplementation.MapCrossInvar codec
      ({ init := t.prog.init, empty := t.prog.empty, handle := t.prog.handle } :
        ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
    let mprog := JoinProgram.compile ProgramBuilder.choiceNat
      (ProofBuilder.networkProgram t.prog) pgen
    let internal : AbstractNetwork.Internal _ _ _ _ :=
      { Binit := (SimpleNetwork.spec (ProgramCodec.program mprog codec)
          crypto addr params).Init,
        handle := mprog.handle }
    let cspec := RestrictNetwork.abstractSpec fn crypto addr codec ctx0 mspec
      xinvar internal
    let vx := ProofBuilder.treeOverNatVertex pgen t.spec.vx
    let aspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (t.priv crypto) params))
      (vx.extra' crypto codec (t.priv crypto))
        (vx.node' crypto codec (t.priv crypto))
        (vx.Fair crypto codec (t.priv crypto))

    let st' := cspec.next st tr
    let ast := overNatRearrangeState st
    let ast' := overNatRearrangeState st'
    let atr : (ProofBuilder.overNat S MPP).Transition NN :=
      { base := tr.base, abs := overNatRearrangeTransition st tr }
    let rtr := RestrictNetwork.abstractTransition fn crypto codec ctx0 st tr
    let xtr := JoinNetwork.transitionAt codec rtr key
    ∀ (_ : (match atr.base with | .local_ .. => True | _ => False))
      (h1 : id < ast.nodes.length)
      (h2 : id < ast'.nodes.length)
      (h3 : (ast'.nodes[id]'h2).isSome)
      (h4 : (ast.nodes[id]'h1).isSome)
      (h5 : id < ((aspec codec).next ast atr).nodes.length)
      (h6 : (((aspec codec).next ast atr).nodes[id]'h5).isSome)
      (_ : Dafny.IMap.Mem ((ast.nodes[id]'h1).get h4) key)
      (h8 : Dafny.IMap.Mem ((ast'.nodes[id]'h2).get h3) key)
      (h9 : Dafny.IMap.Mem ((((aspec codec).next ast atr).nodes[id]'h5).get h6)
          key)
      (_ : xinvar codec st.base st.abs)
      (h10 : Dafny.IMap.Mem st.abs key)
      (h11 : Dafny.IMap.Mem st'.abs key)
      (_ : (match xtr.base with | .local_ .. => True | _ => False) →
        (Dafny.IMap.get st'.abs key h11).nodes = ProofBuilder.nextNodes
            (t.spec.vx.node' crypto (JoinProgram.codecAt codec key)
                (t.priv crypto))
            (Dafny.IMap.get st.abs key h10)
            (JoinNetwork.transitionAt codec
              (RestrictNetwork.abstractTransition fn crypto codec ctx0 st tr)
                key)),
      Dafny.IMap.get ((ast'.nodes[id]'h2).get h3) key h8 =
        Dafny.IMap.get ((((aspec codec).next ast atr).nodes[id]'h5).get h6) key
          h9 := by
  intro fn kctx ctx0 mspec xinvark xinvar mprog internal cspec vx aspec st' ast
    ast' atr rtr xtr hloc h1 h2 h3 h4 h5 h6 hk7 h8 h9 hx h10 h11 hloc'
  obtain ⟨dest, c, l, htb⟩ : ∃ dest c l, tr.base = .local_ dest c l := by
    rcases hb : tr.base with g | ⟨dest, c, l⟩
    · simp only [atr, hb] at hloc
    · exact ⟨dest, c, l, rfl⟩
  have hN : ((aspec codec).next ast atr).nodes =
      ProofBuilder.nextNodes (vx.node' crypto codec (t.priv crypto)) ast
        atr := by
    show (ProofBuilder.next vx.Tickp (vx.extra' crypto codec (t.priv crypto))
        (vx.node' crypto codec (t.priv crypto)) ast atr).nodes = _
    rw [abstract_next_local vx.Tickp (vx.extra' crypto codec (t.priv crypto))
        (vx.node' crypto codec (t.priv crypto)) ast atr dest c l htb]
  have hka : Dafny.IMap.Mem ast.extra key :=
      (overNatRearrangeState_extra_mem st key).2 h10
  have hR : (((aspec codec).next ast atr).nodes[id]'h5).get h6 =
      treeOverNatVertexNode t.spec.vx crypto codec (t.priv crypto) ast atr id
        ((ast.nodes[id]'h1).get h4) := by
    rw [getElem_get_of_eq hN id h5 h6]
    exact nextNodes_get (vx.node' crypto codec (t.priv crypto)) ast
        atr id _ _ h1 h4
  have hR' :
      Dafny.IMap.get ((((aspec codec).next ast atr).nodes[id]'h5).get h6) key
      h9 = treeOverNatVertexNodeKey t.spec.vx crypto codec (t.priv crypto) ast
          atr id (Dafny.IMap.get ast.extra key hka)
          (Dafny.IMap.get ((ast.nodes[id]'h1).get h4) key hk7)
        key := by
    apply Option.some_injective
    rw [← Dafny.IMap.get_eq, hR, treeOverNatVertexNode_at]
  rw [hR']
  have hm : Dafny.IMap.Mem (overNatRearrangeNode st.abs id) key := by
    rw [← overNatRearrangeState_nodes_get st id h1 h4]; exact hk7
  obtain ⟨hk0, hi, his⟩ := overNatRearrangeNode_mem st.abs id key hm
  have hm' : Dafny.IMap.Mem (overNatRearrangeNode st'.abs id) key := by
    rw [← overNatRearrangeState_nodes_get st' id h2 h3]; exact h8
  obtain ⟨hk0', hi', his'⟩ := overNatRearrangeNode_mem st'.abs id key hm'
  rw [overNatRearrangeNode_identity st' id key h11 hi' his' h2 h3 h8,
    overNatRearrangeNode_identity st id key h10 hi his h1 h4 hk7]
  have hmatch := overNatRearrangeState_matching pp0 pgen t crypto codec params
      st key hka h10 hx
  obtain ⟨c', hc'⟩ := restrict_wrap_local fn crypto codec ctx0 st.base dest c l
  have hrtr : rtr.base = .local_ dest c' l := by
    show RestrictNetwork.wrapTransition fn crypto codec ctx0 st.base tr.base = _
    rw [htb, hc']
  have htrk : JoinNetwork.transitionAt codec
      ({ base := ProofBuilder.wrapTransition crypto codec ctx0 ast atr.base,
          abs := atr.abs } :
        (ProofBuilder.overNat S MPP).Transition NN) key = xtr := by
    simp only [ast, wrapTransition_rearrange]
    rfl
  unfold treeOverNatVertexNodeKey
  simp only []
  rw [htrk, ← hmatch]
  rcases baseTransitionAt_local codec dest c' l key with ⟨d, c'', l', hxl⟩ | hxn
  · have hxb : xtr.base = .local_ d c'' l' := by
      show JoinNetwork.baseTransitionAt codec rtr.base key = _
      rw [hrtr, hxl]
    rw [hxb]
    have hn := hloc' (by rw [hxb]; trivial)
    rw [getElem_get_of_eq hn id hi' his']
    exact nextNodes_get _ _ _ id _ _ hi his
  · have hxb : xtr.base = .global .noop := by
      show JoinNetwork.baseTransitionAt codec rtr.base key = _
      rw [hrtr, hxn]
    rw [hxb]
    have hst : (Dafny.IMap.get st'.abs key h11).nodes =
        (Dafny.IMap.get st.abs key h10).nodes := by
      have : st'.abs key = some (Dafny.IMap.get st.abs key h10) := by
        rcases restrict_abstractSpec_next_cases fn crypto codec ctx0 mspec
          xinvar mprog internal.Binit st tr with he | he
        · show (cspec.next st tr).abs key = _
          rw [he]
          exact Dafny.IMap.get_eq _ _ _
        · show (cspec.next st tr).abs key = _
          rw [he]
          exact (join_network_next_at codec _ st.abs _ key h10).trans
            (congrArg some (abstract_next_noop _ _ _ _ _ hxb))
      rw [Option.some_injective _ ((Dafny.IMap.get_eq _ _ h11).symm.trans this)]
    rw [getElem_get_of_eq hst id hi' his']

theorem nextState_is_some {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (trans : EnumeratedNetwork.Transition Context Nonce) (i : Nat)
    (h : i < (EnumeratedNetwork.nextState crypto addr handle st trans).nodes.length)
    (h' : i < st.nodes.length) :
    ((EnumeratedNetwork.nextState crypto addr handle st trans).nodes[i]'h).isSome =
      (st.nodes[i]'h').isSome := by
  unfold EnumeratedNetwork.nextState at h ⊢
  split
  · split <;> rfl
  next hok =>
    split
    next g _ _ => cases g <;> rfl
    next dest ctx l _ hok' =>
      simp only [List.getElem_set]
      split
      next he =>
        subst he
        have := (of_not_not hok').2.1
        rw [getElem!_pos st.nodes _ h'] at this
        simp [this]
      · rfl

theorem restrict_abstractSpec_next_xinvar {PP N M C NN AS AT AF C0 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes M) (ctx0 : C)
    (spec : Codec.Bytes M → SimpleSpec.T AS (AbstractNetwork.Transition C NN AT)
        AF) (xinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (prog : NetworkAbstraction.Program PP N M C)
    (binit : EnumeratedNetwork.State N → Prop)
    (st : AbstractNetwork.State N AS) (tr : AbstractNetwork.Transition C0 NN AT)
    (h : xinvar codec st.base st.abs) : xinvar codec
      ((RestrictNetwork.abstractSpec fn crypto addr codec ctx0 spec xinvar
        { Binit := binit, handle := prog.handle }).next st tr).base
      ((RestrictNetwork.abstractSpec fn crypto addr codec ctx0 spec xinvar
        { Binit := binit, handle := prog.handle }).next st tr).abs := by
  show xinvar codec (if _ then _ else st).base (if _ then _ else st).abs
  split
  · assumption
  · exact h

theorem treeOverNatVertexNode_mem {PP M PC NN : Type}
    {S : ProofBuilder.Sig PP PC M} (vx : ProofBuilder.Vertex S NN)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M)) (pcall : PC)
    (st : ProofBuilder.OverNatState S)
    (tr : ProofBuilder.OverNatTransition S NN)
    (id : NodeID) (node : Nat → Option S.Node) (key : Nat) :
    Dafny.IMap.Mem (treeOverNatVertexNode vx crypto codec pcall st tr id node)
      key ↔ Dafny.IMap.Mem st.extra key ∧ Dafny.IMap.Mem node key := by
  by_cases h : Dafny.IMap.Mem st.extra key ∧ Dafny.IMap.Mem node key
  · refine ⟨fun _ => h, fun _ => ?_⟩
    unfold Dafny.IMap.Mem
    rw [treeOverNatVertexNode_at vx crypto codec pcall st tr id
        node key h.1 h.2]
    rfl
  · refine ⟨fun hk => ?_, fun hk => absurd hk h⟩
    have he : treeOverNatVertexNode vx crypto codec pcall st tr id
        node key = none := by simp only [treeOverNatVertexNode, h, dite_false]
    unfold Dafny.IMap.Mem at hk
    rw [he] at hk
    simp at hk

theorem over_nat_rearrange_nodesAt {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    [DecidableEq MPP] [DecidableEq N] (pp0 : MPP) (pgen : Nat → MPP → PP)
    (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (Nat × M)) (params : List (Option MPP))
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State)))
    (tr : (ProofBuilder.overNat S MPP).Transition NN) (id : Nat) (h1 :
      let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
          ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
            LazySignature →
          JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
      let kctx := ProofBuilder.overNatContext0 t.spec.vx
      let ctx0 : JoinProgram.MapContext Nat S.Context :=
        { iter := [], kctx := kctx }
      let mspec := JoinNetworkImplementation.mapAbstractSpec
        (overNatAbstractSpec pgen t crypto params)
      let mxinvar := JoinNetworkImplementation.MapCrossInvar codec
        (ProofBuilder.networkProgram t.prog) pgen
          (OverNatCrossInvar pgen t crypto params)
      let mprog := JoinProgram.compile ProgramBuilder.choiceNat
        (ProofBuilder.networkProgram t.prog) pgen
      let handle := RestrictProgram.handle fn mprog.handle codec
      let trok := RestrictNetwork.ValidTransition fn (mspec codec).next
        (NetworkAbstraction.EncodeCrossInvar codec mxinvar) crypto
          addr codec ctx0 handle
      trok st tr)
    (h2 :
      let xinvark := OverNatCrossInvar pgen t crypto params
      let xinvar := JoinNetworkImplementation.MapCrossInvar codec
        ({ init := t.prog.init, empty := t.prog.empty, handle :=
            t.prog.handle } :
          ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
      xinvar codec st.base st.abs)
    (h3 : ¬ (match tr.base with | .global _ => True | _ => False))
    (h4 :
      let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
          ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
            LazySignature →
          JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
      let kctx := ProofBuilder.overNatContext0 t.spec.vx
      let ctx0 : JoinProgram.MapContext Nat S.Context :=
        { iter := [], kctx := kctx }
      let mspec := JoinNetworkImplementation.mapAbstractSpec
        (overNatAbstractSpec pgen t crypto params)
      let xinvark := OverNatCrossInvar pgen t crypto params
      let xinvar := JoinNetworkImplementation.MapCrossInvar codec
        ({ init := t.prog.init, empty := t.prog.empty, handle :=
            t.prog.handle } :
          ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
      let mprog := JoinProgram.compile ProgramBuilder.choiceNat
        (ProofBuilder.networkProgram t.prog) pgen
      let internal : AbstractNetwork.Internal _ _ _ _ :=
        { Binit := (SimpleNetwork.spec (ProgramCodec.program mprog codec)
            crypto addr params).Init,
          handle := mprog.handle }
      let cspec := RestrictNetwork.abstractSpec fn crypto addr codec ctx0 mspec
        xinvar internal
      let vx := ProofBuilder.treeOverNatVertex pgen t.spec.vx
      let aspec := ProofBuilder.abstractSpec vx.Tickp
          (ProofBuilder.InitAt params (vx.Init (t.priv crypto) params))
        (vx.extra' crypto codec (t.priv crypto))
          (vx.node' crypto codec (t.priv crypto))
          (vx.Fair crypto codec (t.priv crypto))

      let st' := cspec.next st tr
      let ast := overNatRearrangeState st
      let ast' := overNatRearrangeState st'
      let atr : (ProofBuilder.overNat S MPP).Transition NN :=
        { base := tr.base, abs := overNatRearrangeTransition st tr }
      id < ast'.nodes.length ∧
      ast'.nodes.length = ast.nodes.length ∧
      ast.nodes.length = ((aspec codec).next ast atr).nodes.length) :
    let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
        ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
          LazySignature →
        JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
    let kctx := ProofBuilder.overNatContext0 t.spec.vx
    let ctx0 : JoinProgram.MapContext Nat S.Context :=
        { iter := [], kctx := kctx }
    let mspec := JoinNetworkImplementation.mapAbstractSpec
      (overNatAbstractSpec pgen t crypto params)
    let xinvark := OverNatCrossInvar pgen t crypto params
    let xinvar := JoinNetworkImplementation.MapCrossInvar codec
      ({ init := t.prog.init, empty := t.prog.empty, handle := t.prog.handle } :
        ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
    let mprog := JoinProgram.compile ProgramBuilder.choiceNat
      (ProofBuilder.networkProgram t.prog) pgen
    let internal : AbstractNetwork.Internal _ _ _ _ :=
      { Binit := (SimpleNetwork.spec (ProgramCodec.program mprog codec)
          crypto addr params).Init,
        handle := mprog.handle }
    let cspec :=
        RestrictNetwork.abstractSpec fn crypto addr codec ctx0 mspec xinvar internal
    let vx := ProofBuilder.treeOverNatVertex pgen t.spec.vx
    let aspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (t.priv crypto) params))
      (vx.extra' crypto codec (t.priv crypto))
        (vx.node' crypto codec (t.priv crypto))
        (vx.Fair crypto codec (t.priv crypto))

    let st' := cspec.next st tr
    let ast := overNatRearrangeState st
    let ast' := overNatRearrangeState st'
    let atr : (ProofBuilder.overNat S MPP).Transition NN :=
      { base := tr.base, abs := overNatRearrangeTransition st tr }
    ast'.nodes[id]! = ((aspec codec).next ast atr).nodes[id]! := by
  intro fn kctx ctx0 mspec xinvark xinvar mprog internal cspec vx aspec
      st' ast ast' atr
  obtain ⟨hid', hl1, hl2⟩ := h4
  have hid : id < ast.nodes.length := hl1 ▸ hid'
  have hidA : id < ((aspec codec).next ast atr).nodes.length := hl2 ▸ hid
  rw [getElem!_pos ast'.nodes id hid', getElem!_pos _ id hidA]
  obtain ⟨dest, c, l, htb⟩ : ∃ dest c l, tr.base = .local_ dest c l := by
    rcases hb : tr.base with g | ⟨dest, c, l⟩
    · rw [hb] at h3; exact absurd trivial h3
    · exact ⟨dest, c, l, rfl⟩
  have hN : ((aspec codec).next ast atr).nodes =
      ProofBuilder.nextNodes (vx.node' crypto codec (t.priv crypto)) ast
        atr := by
    show (ProofBuilder.next vx.Tickp (vx.extra' crypto codec (t.priv crypto))
        (vx.node' crypto codec (t.priv crypto)) ast atr).nodes = _
    rw [abstract_next_local vx.Tickp (vx.extra' crypto codec (t.priv crypto))
        (vx.node' crypto codec (t.priv crypto)) ast atr dest c l htb]
  have he : st' = _ :=
    restrict_abstractSpec_next_valid fn crypto codec ctx0 mspec xinvar mprog
    internal.Binit st tr h1
  have hx' : xinvar codec st'.base st'.abs :=
    restrict_abstractSpec_next_xinvar fn crypto codec ctx0 mspec xinvar mprog
      internal.Binit st tr h2
  have hmem' : ∀ key, Dafny.IMap.Mem st'.abs key ↔
      Dafny.IMap.Mem st.abs key := by
    intro key
    rw [he]
    exact join_network_next_mem codec _ st.abs _ key
  have hidb : id < st.base.nodes.length := by
    rwa [overNatRearrangeState_nodes_length] at hid
  have hidb' : id < st'.base.nodes.length := by
    rwa [overNatRearrangeState_nodes_length] at hid'
  have hsome : (st'.base.nodes[id]'hidb').isSome =
      (st.base.nodes[id]'hidb).isSome := by
    have hb : st'.base = EnumeratedNetwork.nextState crypto addr (mprog.handle codec) st.base
        (RestrictNetwork.wrapTransition fn crypto codec ctx0
            st.base tr.base) := by
      rw [he]; rfl
    have := nextState_is_some crypto (mprog.handle codec) st.base
      (RestrictNetwork.wrapTransition fn crypto codec ctx0 st.base tr.base) id
        (hb ▸ hidb') hidb
    simp only [← hb] at this
    exact this
  have hsA : (((aspec codec).next ast atr).nodes[id]'hidA).isSome =
      (ast.nodes[id]'hid).isSome := by
    rw [show ((aspec codec).next ast atr).nodes[id]'hidA =
        (ProofBuilder.nextNodes (vx.node' crypto codec (t.priv crypto)) ast
            atr)[id]'(hN ▸ hidA) from by
      simp only [hN]]
    rw [nextNodes_at (vx.node' crypto codec (t.priv crypto)) ast atr id _ hid]
    cases ast.nodes[id]'hid <;> rfl
  have hs' : (ast'.nodes[id]'hid').isSome = (ast.nodes[id]'hid).isSome := by
    rw [overNatRearrangeState_nodes_isSome st' id hid' hidb', hsome,
      ← overNatRearrangeState_nodes_isSome st id hid hidb]
  by_cases hs : (ast.nodes[id]'hid).isSome
  · have hs1 : (ast'.nodes[id]'hid').isSome := hs'.trans hs
    have hs2 : (((aspec codec).next ast atr).nodes[id]'hidA).isSome :=
        hsA.trans hs
    rw [← Option.some_get hs1, ← Option.some_get hs2]
    congr 1
    have hR : (((aspec codec).next ast atr).nodes[id]'hidA).get hs2 =
        treeOverNatVertexNode t.spec.vx crypto codec (t.priv crypto) ast atr id
          ((ast.nodes[id]'hid).get hs) := by
      rw [getElem_get_of_eq hN id hidA hs2]
      exact nextNodes_get (vx.node' crypto codec (t.priv crypto)) ast
          atr id _ _ hid hs
    have hb1 : (st.base.nodes[id]'hidb).isSome := by
      rw [← overNatRearrangeState_nodes_isSome st id hid hidb]; exact hs
    have hb2 : (st'.base.nodes[id]'hidb').isSome := hsome.trans hb1
    have hkin : ∀ key, Dafny.IMap.Mem ((ast.nodes[id]'hid).get hs) key ↔
        Dafny.IMap.Mem st.abs key := by
      intro key
      rw [overNatRearrangeState_nodes_get st id hid hs]
      exact over_nat_rearrange_key_in_node pp0 pgen t crypto codec params st id
          key h2 hidb hb1
    have hkin' : ∀ key, Dafny.IMap.Mem ((ast'.nodes[id]'hid').get hs1) key ↔
        Dafny.IMap.Mem st'.abs key := by
      intro key
      rw [overNatRearrangeState_nodes_get st' id hid' hs1]
      exact over_nat_rearrange_key_in_node pp0 pgen t crypto codec params st' id
          key hx' hidb' hb2
    apply i_map_ext
    intro key
    refine ⟨?_, ?_⟩
    · rw [hkin', hmem', hR, treeOverNatVertexNode_mem, hkin,
        overNatRearrangeState_extra_mem, and_self]
    intro h8 h9
    have h11 := (hkin' key).1 h8
    have h10 := (hmem' key).1 h11
    have hk7 := (hkin key).2 h10
    have hloc : (match atr.base with | .local_ .. => True | _ => False) := by
      show (match tr.base with | .local_ .. => True | _ => False)
      rw [htb]; trivial
    refine over_nat_rearrange_nodes_key pp0 pgen t crypto codec params st tr key
      id hloc hid hid' hs1 hs hidA hs2 hk7 h8 h9 h2 h10 h11 ?_
    intro hxl
    obtain ⟨hh, heq⟩ :=
        over_nat_abstract_next_key_step pp0 pgen t crypto codec params
        st tr key h1 h10
    rw [heq]
    let rtr := RestrictNetwork.abstractTransition fn crypto codec ctx0 st tr
    rcases hxb :
        (JoinNetwork.transitionAt codec rtr key).base with g | ⟨d, c', l'⟩
    · exfalso
      revert hxl
      show (match (JoinNetwork.transitionAt codec rtr key).base with
        | .local_ .. => True | _ => False) → False
      rw [hxb]; exact fun h => h
    · exact congrArg ProofBuilder.AbstractState.nodes
        (abstract_next_local _ _ _ _ _ d c' l' hxb)
  · have hn1 : ast'.nodes[id]'hid' = none := by
      rw [← Option.not_isSome_iff_eq_none, hs']; exact hs
    have hn2 : ((aspec codec).next ast atr).nodes[id]'hidA = none := by
      rw [← Option.not_isSome_iff_eq_none, hsA]; exact hs
    rw [hn1, hn2]

theorem abstract_next_global_nodes {ES ET Node Ctx Nonce : Type}
    (tickOk : ProofBuilder.AbstractState ES Node → Prop)
    (nextExtra : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → ES)
    (nextNode : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Node → Node)
    (st : ProofBuilder.AbstractState ES Node)
    (tr : AbstractNetwork.Transition Ctx Nonce ET)
    (g : EnumeratedNetwork.GlobalTransition) (h : tr.base = .global g) :
    (ProofBuilder.next tickOk nextExtra nextNode st tr).nodes = st.nodes := by
  unfold ProofBuilder.next
  rw [h]
  cases g <;> dsimp only <;> split <;> rfl

theorem nextState_global_nodes {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (g : EnumeratedNetwork.GlobalTransition) :
    (EnumeratedNetwork.nextState crypto addr handle st (.global g)).nodes = st.nodes := by
  unfold EnumeratedNetwork.nextState
  split
  · rfl
  · cases g <;> rfl

theorem overNatRearrangeNode_bind {K S N : Type}
    (st : K → Option (ProofBuilder.AbstractState S N)) (i : Nat) (k : K) :
    overNatRearrangeNode st i k =
      ((st k).map ProofBuilder.AbstractState.nodes).bind
      (fun nodes => (nodes[i]?).join) := by
  unfold overNatRearrangeNode
  split
  next hk =>
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hk
    have hg : Dafny.IMap.get st k hk = s := Option.get_of_eq_some hk hs
    simp only [hg, hs, Option.map_some, Option.bind_some]
    split
    next hi =>
      rw [List.getElem?_eq_getElem hi]
      cases s.nodes[i] <;> rfl
    next hi =>
      rw [List.getElem?_eq_none (by omega)]
      rfl
  next hk =>
    have : st k = none := by simpa [Dafny.IMap.Mem] using hk
    simp [this]

theorem over_nat_rearrange_nodes {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    [DecidableEq MPP] [DecidableEq N] (pp0 : MPP) (pgen : Nat → MPP → PP)
    (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (Nat × M)) (params : List (Option MPP))
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State)))
    (tr : (ProofBuilder.overNat S MPP).Transition NN) (h1 :
      let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
          ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
            LazySignature →
          JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
      let kctx := ProofBuilder.overNatContext0 t.spec.vx
      let ctx0 : JoinProgram.MapContext Nat S.Context :=
        { iter := [], kctx := kctx }
      let mspec := JoinNetworkImplementation.mapAbstractSpec
        (overNatAbstractSpec pgen t crypto params)
      let mxinvar := JoinNetworkImplementation.MapCrossInvar codec
        (ProofBuilder.networkProgram t.prog) pgen
          (OverNatCrossInvar pgen t crypto params)
      let mprog := JoinProgram.compile ProgramBuilder.choiceNat
        (ProofBuilder.networkProgram t.prog) pgen
      let handle := RestrictProgram.handle fn mprog.handle codec
      let trok := RestrictNetwork.ValidTransition fn (mspec codec).next
        (NetworkAbstraction.EncodeCrossInvar codec mxinvar) crypto
          addr codec ctx0 handle
      trok st tr)
    (h2 :
      let xinvark := OverNatCrossInvar pgen t crypto params
      let xinvar := JoinNetworkImplementation.MapCrossInvar codec
        ({ init := t.prog.init, empty := t.prog.empty, handle :=
            t.prog.handle } :
          ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
      xinvar codec st.base st.abs) :
    let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
        ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
          LazySignature →
        JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
    let kctx := ProofBuilder.overNatContext0 t.spec.vx
    let ctx0 : JoinProgram.MapContext Nat S.Context :=
      { iter := [], kctx := kctx }
    let mspec := JoinNetworkImplementation.mapAbstractSpec
      (overNatAbstractSpec pgen t crypto params)
    let xinvark := OverNatCrossInvar pgen t crypto params
    let xinvar := JoinNetworkImplementation.MapCrossInvar codec
      ({ init := t.prog.init, empty := t.prog.empty, handle := t.prog.handle } :
        ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
    let mprog := JoinProgram.compile ProgramBuilder.choiceNat
      (ProofBuilder.networkProgram t.prog) pgen
    let internal : AbstractNetwork.Internal _ _ _ _ :=
      { Binit := (SimpleNetwork.spec (ProgramCodec.program mprog codec)
          crypto addr params).Init,
        handle := mprog.handle }
    let cspec := RestrictNetwork.abstractSpec fn crypto addr codec ctx0 mspec
      xinvar internal
    let vx := ProofBuilder.treeOverNatVertex pgen t.spec.vx
    let aspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (t.priv crypto) params))
      (vx.extra' crypto codec (t.priv crypto))
        (vx.node' crypto codec (t.priv crypto))
        (vx.Fair crypto codec (t.priv crypto))

    let st' := cspec.next st tr
    let ast := overNatRearrangeState st
    let ast' := overNatRearrangeState st'
    let atr : (ProofBuilder.overNat S MPP).Transition NN :=
      { base := tr.base, abs := overNatRearrangeTransition st tr }
    ast'.nodes = ((aspec codec).next ast atr).nodes := by
  intro fn kctx ctx0 mspec xinvark xinvar mprog internal cspec vx aspec
      st' ast ast' atr
  have he : st' = _ :=
    restrict_abstractSpec_next_valid fn crypto codec ctx0 mspec xinvar mprog
    internal.Binit st tr h1
  have hbase : st'.base = EnumeratedNetwork.nextState crypto addr (mprog.handle codec) st.base
      (RestrictNetwork.wrapTransition fn crypto codec ctx0
          st.base tr.base) := by
    rw [he]; rfl
  have hbl : st'.base.nodes.length = st.base.nodes.length := by
    rw [hbase]; exact (NetworkSimplification.nextState_facts _ _ _ _ _).2.2.1
  rcases htb : tr.base with g | ⟨dest, c, l⟩
  · have hA : ((aspec codec).next ast atr).nodes = ast.nodes :=
      abstract_next_global_nodes vx.Tickp
        (vx.extra' crypto codec (t.priv crypto))
        (vx.node' crypto codec (t.priv crypto)) ast atr g htb
    rw [hA]
    have hbn : st'.base.nodes = st.base.nodes := by
      rw [hbase]
      have :
          RestrictNetwork.wrapTransition fn crypto codec ctx0 st.base tr.base =
          .global g := by rw [htb]; rfl
      rw [this]
      exact nextState_global_nodes _ _ _ g
    have hxb : ∀ key, (JoinNetwork.transitionAt codec
        (RestrictNetwork.abstractTransition fn crypto codec ctx0 st tr)
          key).base = .global g := by
      intro key
      show JoinNetwork.baseTransitionAt codec
        (RestrictNetwork.wrapTransition fn crypto codec ctx0 st.base tr.base)
          key = _
      rw [htb]; rfl
    have hnode : ∀ i, overNatRearrangeNode st'.abs i =
        overNatRearrangeNode st.abs i := by
      intro i
      funext k
      rw [overNatRearrangeNode_bind, overNatRearrangeNode_bind]
      congr 1
      by_cases hk : Dafny.IMap.Mem st.abs k
      · have : st'.abs k = some ((overNatAbstractSpec pgen t crypto params k
            (JoinProgram.codecAt codec k)).next (Dafny.IMap.get st.abs k hk)
              (JoinNetwork.transitionAt codec
                (RestrictNetwork.abstractTransition fn crypto codec ctx0 st tr)
                  k)) := by
          rw [he]
          exact join_network_next_at codec _ st.abs _ k hk
        rw [this, Dafny.IMap.get_eq st.abs k hk, Option.map_some,
            Option.map_some]
        congr 1
        exact abstract_next_global_nodes _ _ _ _ _ g (hxb k)
      · have hk' : ¬ Dafny.IMap.Mem st'.abs k := fun h => hk (by
          rw [he] at h; exact (join_network_next_mem codec _ st.abs _ k).1 h)
        simp only [Dafny.IMap.Mem, Option.not_isSome_iff_eq_none] at hk hk'
        rw [hk, hk']
    show overNatRearrangeStateNodes st' = overNatRearrangeStateNodes st
    apply List.ext_getElem
    · simp [overNatRearrangeStateNodes, hbn]
    · intro i h h'
      simp only [overNatRearrangeStateNodes, Dafny.Seq.getElem_gen,
          Fin.getElem_fin, hnode]
      simp only [hbn]
  · have hA : ((aspec codec).next ast atr).nodes.length = ast.nodes.length := by
      show
          (ProofBuilder.next vx.Tickp (vx.extra' crypto codec (t.priv crypto))
              (vx.node' crypto codec (t.priv crypto)) ast atr).nodes.length =
          _
      rw [abstract_next_local vx.Tickp (vx.extra' crypto codec (t.priv crypto))
        (vx.node' crypto codec (t.priv crypto)) ast atr dest c l htb,
        ProofBuilder.nextNodes_spec]
    have hl : ast'.nodes.length = ast.nodes.length := by
      simp only [ast', ast, overNatRearrangeState_nodes_length, hbl]
    apply List.ext_getElem (hl.trans hA.symm)
    intro id hid hidA
    have h3 : ¬ (match tr.base with | .global _ => True | _ => False) := by
      rw [htb]; exact fun h => h
    have : ast'.nodes[id]! = ((aspec codec).next ast atr).nodes[id]! :=
      over_nat_rearrange_nodesAt pp0 pgen t crypto codec params
        st tr id h1 h2 h3
      ⟨hid, hl, hA.symm⟩
    rwa [getElem!_pos ast'.nodes id hid, getElem!_pos _ id hidA] at this

theorem network_honestNodes_nodesAt {MPP PP K N M C : Type} [DecidableEq K]
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP) (nodes : List (Option (JoinProgram.MapNode MPP K N)))
    (k : K) : EnumeratedNetwork.honestNodes (JoinNetwork.nodesAt prog pgen nodes k) =
      EnumeratedNetwork.honestNodes nodes := by
  rw [ProofBuilder.network_honestNodes_eq_map,
    ProofBuilder.network_honestNodes_eq_map,
    ← ProofBuilder.honestNodes_eq_map, ← ProofBuilder.honestNodes_eq_map,
    honestNodes_nodesAt]

theorem nodesAt_get_bang {MPP PP K N M C : Type} [DecidableEq K]
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP) (nodes : List (Option (JoinProgram.MapNode MPP K N)))
    (k : K)
    (id : Nat) (hid : id < nodes.length) (nd : JoinProgram.MapNode MPP K N)
    (hnd : nodes[id]! = some nd) :
    (JoinNetwork.nodesAt prog pgen nodes k)[id]! = some (if h : k ∈
          nd.knode then nd.knode.get k h else prog.init (pgen k nd.params)) :=
        by
  rw [getElem!_pos _ id (by simpa [JoinNetwork.nodesAt] using hid)]
  rw [getElem!_pos _ id hid] at hnd
  simp only [JoinNetwork.nodesAt, Dafny.Seq.getElem_gen, Fin.getElem_fin]
  split
  next nd' heq =>
    rw [hnd] at heq
    cases heq
    split <;> rfl
  next heq =>
    rw [hnd] at heq
    cases heq

theorem over_nat_rearrange_interfaceOk {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M} [DecidableEq M]
    (pp0 : MPP) (pgen : Nat → MPP → PP) (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (Nat × M))
    (params : List (Option MPP))
    (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP Nat N))
    (xast : Nat → Option (S.State)) (h1 : Ok t)
    (h2 : ProofBuilder.TreeOverNatParamsOk
        (t.Admits (crypto.directory addr)) pgen params)
    (h3 : Codec.Invertible codec) (h4 : AllKeysInInfiniteMap xast) (h5 :
      let xinvark := OverNatCrossInvar pgen t crypto params
      let xinvar := JoinNetworkImplementation.MapCrossInvar codec
        ({ init := t.prog.init, empty := t.prog.empty, handle :=
            t.prog.handle } :
          ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
      xinvar codec st xast) :
    AbstractNetwork.InterfaceOk
      (ProgramBuilder.natInterface pgen t.prog.init t.prog.iface) crypto codec
      ((ProofBuilder.treeOverNatVertex pgen t.spec.vx).Qyp crypto codec
          (t.priv crypto))
      st (overNatRearrangeState { base := st, abs := xast }) := by
  intro id evt hid key
  have hk : Dafny.IMap.Mem xast key := h4 key
  have hka :
      Dafny.IMap.Mem (overNatRearrangeState { base := st, abs := xast }).extra
      key := (overNatRearrangeState_extra_mem _ key).2 hk
  refine ⟨hka, ?_⟩
  have hmatch := overNatRearrangeState_matching pp0 pgen t crypto codec params
    { base := st, abs := xast } key hka hk h5
  simp only []
  rw [← hmatch]
  obtain ⟨-, hqe, hqvc, -⟩ := h1.2.2.2 crypto addr (JoinProgram.codecAt codec key)
    (JoinNetwork.computeParams params pgen key)
    ⟨over_nat_paramsOk (t.Admits (crypto.directory addr)) pgen params key h2,
        codecAt_invertible codec key h3⟩
  obtain ⟨hl, -, -, -, -, -, hif⟩ := h5 key hk
  let nd := (st.nodes[id]!).get hid.2
  have hnd : st.nodes[id]! = some nd := (Option.some_get hid.2).symm
  let evtk := JoinProgram.eventFor key codec.dec evt
  let stv := JoinNetwork.stateAt codec
    ({ init := t.prog.init, empty := t.prog.empty, handle := t.prog.handle } :
      ProgramCodec.ProgramT _ _ _ _ _ _) pgen st key
  have hnv : stv.nodes[id]! = some (if h : key ∈ nd.knode then nd.knode.get key
                                                                h
      else t.prog.init (pgen key nd.params)) :=
    nodesAt_get_bang _ pgen st.nodes key id hid.1 nd hnd
  have hidv : id < stv.nodes.length ∧ stv.nodes[id]!.isSome = true := by
    refine ⟨?_, by rw [hnv]; rfl⟩
    simpa [stv, JoinNetwork.stateAt, JoinNetwork.nodesAt] using hid.1
  have hv := hif id evtk hidv
  have hg : (stv.nodes[id]!).get hidv.2 = (if h : key ∈ nd.knode then nd.knode.get key h
      else t.prog.init (pgen key nd.params)) := Option.get_of_eq_some hidv.2 hnv
  rw [hg] at hv
  simp only [JoinNetwork.stateAt, JoinNetwork.scheduleAt, JoinNetwork.signedAt,
    network_honestNodes_nodesAt] at hv
  exact (hqvc _ id evtk _ _
    (hqe _ evtk (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
    (if id ∈ st.sched.donet then st.sched.donet.get! id else 0))).mpr hv

theorem schedHandle_stable {Argument Nonce : Type} (sched : EnumeratedNetwork.Schedule)
    (trans : EnumeratedNetwork.Transition Argument Nonce) :
    (EnumeratedNetwork.schedHandle sched trans).stable = sched.stable := by
  unfold EnumeratedNetwork.schedHandle
  split <;> (repeat' split) <;> rfl

theorem schedTransmit_stable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (sched : EnumeratedNetwork.Schedule)
    (transmits : Finset EnumeratedNetwork.Transmission)
    (src : Nat) : (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).stable =
      sched.stable := by
  unfold EnumeratedNetwork.schedTransmit
  dsimp only
  split <;> rfl

theorem nextState_local_sched {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (dest : Nat) (c : Context) (l : EnumeratedNetwork.LocalTransition Nonce) :
    (EnumeratedNetwork.nextState crypto addr handle st (.local_ dest c l)).sched.stable =
      st.sched.stable ∧
    (EnumeratedNetwork.nextState crypto addr handle st (.local_ dest c l)).sched.delay =
      st.sched.delay ∧
    (EnumeratedNetwork.nextState crypto addr handle st (.local_ dest c l)).sched.time =
      st.sched.time := by
  have hd := (NetworkSimplification.nextState_facts crypto addr handle st
      (.local_ dest c l)).2.1
  have ht := (NetworkSimplification.nextState_facts crypto addr handle st
    (.local_ dest c l)).1 (fun h => by cases h.1)
  refine ⟨?_, hd, ht⟩
  unfold EnumeratedNetwork.nextState
  split
  · split <;> simp only [schedHandle_stable]
  · dsimp only
    rw [schedTransmit_stable, schedHandle_stable]

theorem nextState_global_sched {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (g : EnumeratedNetwork.GlobalTransition)
    (h : g = .tick → EnumeratedNetwork.TickOk st.sched st.nodes.length) :
    (EnumeratedNetwork.nextState crypto addr handle st (.global g)).sched.stable =
      (if g = .stabilize then true else st.sched.stable) ∧
    (EnumeratedNetwork.nextState crypto addr handle st (.global g)).sched.delay =
      st.sched.delay ∧
    (EnumeratedNetwork.nextState crypto addr handle st (.global g)).sched.time =
      (if g = .tick then st.sched.time + 1 else st.sched.time) := by
  have hok : EnumeratedNetwork.TransitionOk st
      (.global g : EnumeratedNetwork.Transition Context Nonce) := by
    simp only [EnumeratedNetwork.TransitionOk]
    cases g <;> simp_all
  unfold EnumeratedNetwork.nextState
  have hn : ¬ ¬ EnumeratedNetwork.TransitionOk st
      (.global g : EnumeratedNetwork.Transition Context Nonce) := not_not_intro hok
  simp only [hn, dite_false]
  cases g <;> simp

theorem abstract_next_global_fields {ES ET Node Ctx Nonce : Type}
    (tickOk : ProofBuilder.AbstractState ES Node → Prop)
    (nextExtra : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → ES)
    (nextNode : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Node → Node)
    (st : ProofBuilder.AbstractState ES Node)
    (tr : AbstractNetwork.Transition Ctx Nonce ET)
    (g : EnumeratedNetwork.GlobalTransition) (h : tr.base = .global g)
    (ht : g = .tick → tickOk st) :
    (ProofBuilder.next tickOk nextExtra nextNode st tr).stable =
      (if g = .stabilize then true else st.stable) ∧
    (ProofBuilder.next tickOk nextExtra nextNode st tr).delay = st.delay ∧
    (ProofBuilder.next tickOk nextExtra nextNode st tr).time =
      (if g = .tick then st.time + 1 else st.time) := by
  unfold ProofBuilder.next
  rw [h]
  cases g with
  | stabilize => simp
  | tick => simp [ht rfl]
  | noop => simp

theorem abstractState_eq {ES Node : Type}
    (s s' : ProofBuilder.AbstractState ES Node)
    (h1 : s.stable = s'.stable) (h2 : s.delay = s'.delay)
    (h3 : s.time = s'.time)
    (h4 : s.extra = s'.extra) (h5 : s.nodes = s'.nodes) : s = s' := by
  cases s; cases s'; simp_all

theorem over_nat_rearrange_semirefinesLocal {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    [DecidableEq MPP] [DecidableEq N] (pp0 : MPP) (pgen : Nat → MPP → PP)
    (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (Nat × M)) (params : List (Option MPP))
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State)))
    (tr : (ProofBuilder.overNat S MPP).Transition NN) :
    let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
        ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
          LazySignature →
        JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
    let kctx := ProofBuilder.overNatContext0 t.spec.vx
    let ctx0 : JoinProgram.MapContext Nat S.Context :=
      { iter := [], kctx := kctx }
    let mspec := JoinNetworkImplementation.mapAbstractSpec
      (overNatAbstractSpec pgen t crypto params)
    let xinvark := OverNatCrossInvar pgen t crypto params
    let xinvar := JoinNetworkImplementation.MapCrossInvar codec
      ({ init := t.prog.init, empty := t.prog.empty, handle := t.prog.handle } :
        ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
    let mprog := JoinProgram.compile ProgramBuilder.choiceNat
      (ProofBuilder.networkProgram t.prog) pgen
    let internal : AbstractNetwork.Internal _ _ _ _ :=
      { Binit := (SimpleNetwork.spec (ProgramCodec.program mprog codec)
          crypto addr params).Init,
        handle := mprog.handle }
    let cspec := RestrictNetwork.abstractSpec fn crypto addr codec ctx0 mspec
      xinvar internal
    let vx := ProofBuilder.treeOverNatVertex pgen t.spec.vx
    let aspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (t.priv crypto) params))
      (vx.extra' crypto codec (t.priv crypto))
        (vx.node' crypto codec (t.priv crypto))
        (vx.Fair crypto codec (t.priv crypto))

    let handle := RestrictProgram.handle fn internal.handle codec
    let espec := mspec codec
    let mxinvar := JoinNetworkImplementation.MapCrossInvar codec
      (ProofBuilder.networkProgram t.prog) pgen
        (OverNatCrossInvar pgen t crypto params)
    let exinvar := NetworkAbstraction.EncodeCrossInvar codec mxinvar
    let ref1 := treeOverNatInnerRefinement pgen t crypto params codec
    let eref2 := ref1 codec
    let acond := ProofBuilder.ContextStepAt
      (ProofBuilder.treeOverNatContextStep t.spec.vx t.ContextStep) crypto codec
      (t.priv crypto)
    let trok := fun (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
        (Nat → Option (S.State)))
        (tr : (ProofBuilder.overNat S MPP).Transition NN) =>
      RestrictNetwork.ValidTransition fn espec.next exinvar crypto
        addr codec ctx0 handle st tr ∧
      acond (eref2.st st) (RestrictNetwork.semiInterpretTransition eref2.tr st
        tr)
    let ref := RestrictNetwork.abstractSemirefinement trok eref2
    SimpleInductive.SemirefinesLocal ref cspec (aspec codec) st tr := by
  intro fn kctx ctx0 mspec xinvark xinvar mprog internal cspec vx aspec
    handle espec mxinvar exinvar ref1 eref2 acond trok ref
  rintro ⟨⟨htrok, -⟩, hall, hx⟩
  have he : cspec.next st tr = _ :=
    restrict_abstractSpec_next_valid fn crypto codec ctx0 mspec xinvar
    mprog internal.Binit st tr htrok
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro key
    rw [he]
    exact (join_network_next_mem codec _ st.abs _ key).2 (hall key)
  · exact restrict_abstractSpec_next_xinvar fn crypto codec ctx0 mspec xinvar
      mprog internal.Binit st tr hx
  have hE :=
      over_nat_rearrange_extra pp0 pgen t crypto codec params st tr htrok hx
  have hN :=
      over_nat_rearrange_nodes pp0 pgen t crypto codec params st tr htrok hx
  have hbase : (cspec.next st tr).base =
      EnumeratedNetwork.nextState crypto addr (mprog.handle codec) st.base
      (RestrictNetwork.wrapTransition fn crypto codec ctx0
          st.base tr.base) := by
    rw [he]; rfl
  let A := ProofBuilder.next vx.Tickp (vx.extra' crypto codec (t.priv crypto))
      (vx.node' crypto codec (t.priv crypto)) (overNatRearrangeState st)
    ({ base := tr.base, abs := overNatRearrangeTransition st tr } :
      (ProofBuilder.overNat S MPP).Transition NN)
  have hfields : (cspec.next st tr).base.sched.stable = A.stable ∧
      (cspec.next st tr).base.sched.delay = A.delay ∧
      (cspec.next st tr).base.sched.time = A.time := by
    rw [hbase]
    rcases htb : tr.base with g | ⟨dest, c, l⟩
    · have hw : RestrictNetwork.wrapTransition fn crypto codec ctx0
          st.base (.global g) = .global g := rfl
      rw [hw]
      have htick : g = .tick →
          EnumeratedNetwork.TickOk st.base.sched st.base.nodes.length :=
        fun h => htrok.2 (by rw [htb, h])
      obtain ⟨a1, a2, a3⟩ :=
          nextState_global_sched crypto (mprog.handle codec) st.base g htick
      obtain ⟨b1, b2, b3⟩ := abstract_next_global_fields vx.Tickp
          (vx.extra' crypto codec (t.priv crypto))
          (vx.node' crypto codec (t.priv crypto))
        (overNatRearrangeState st)
        ({ base := tr.base, abs := overNatRearrangeTransition st tr } :
          (ProofBuilder.overNat S MPP).Transition NN) g htb
        (fun h => over_nat_rearrange_tickOk_abstract pp0 pgen t crypto codec
            params st (htick h) hx)
      rw [a1, a2, a3, b1, b2, b3]
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨c', hc'⟩ :=
          restrict_wrap_local fn crypto codec ctx0 st.base dest c l
      rw [hc']
      obtain ⟨a1, a2, a3⟩ :=
          nextState_local_sched crypto (mprog.handle codec) st.base dest c' l
      have hA : A = _ :=
        abstract_next_local vx.Tickp (vx.extra' crypto codec (t.priv crypto))
        (vx.node' crypto codec (t.priv crypto)) (overNatRearrangeState st)
        ({ base := tr.base, abs := overNatRearrangeTransition st tr } :
          (ProofBuilder.overNat S MPP).Transition NN) dest c l htb
      rw [hA]
      exact ⟨a1, a2, a3⟩
  exact abstractState_eq _ _ hfields.1 hfields.2.1 hfields.2.2 hE hN

theorem join_network_fair_at {K M C NN AS AT AF : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF)
    (atask : K × AF) (ast : K → Option AS)
    (atr : AbstractNetwork.Transition (JoinProgram.MapContext K C) NN (K → AT))
    (h : Dafny.IMap.Mem ast atask.1) :
    JoinNetwork.Fair codec spec atask ast atr ↔
      (spec atask.1 (JoinProgram.codecAt codec atask.1)).Fair atask.2
        (Dafny.IMap.get ast atask.1 h)
        (JoinNetwork.transitionAt codec atr atask.1) := by
  simp only [JoinNetwork.Fair, h, dite_true]

theorem baseTransitionAt_wrap_global {N K M C NN : Type} [DecidableEq K]
    (fn : Codec.Bytes (K × M) → N → ProgramQuery.Argument
      (JoinProgram.MapContext K C) LazySignature → JoinProgram.MapContext K C)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (K × M))
    (ctx0 : JoinProgram.MapContext K C) (st : EnumeratedNetwork.State N)
    (trb : EnumeratedNetwork.Transition (JoinProgram.MapContext K C) NN) (k : K)
    (g : EnumeratedNetwork.GlobalTransition) (hg : g ≠ .noop)
    (h : JoinNetwork.baseTransitionAt codec
      (RestrictNetwork.wrapTransition fn crypto codec ctx0 st trb) k =
        .global g) : trb = .global g := by
  rcases trb with g' | ⟨dest, c, l⟩
  · simpa [RestrictNetwork.wrapTransition, JoinNetwork.baseTransitionAt] using h
  · exfalso
    obtain ⟨c', hc'⟩ := restrict_wrap_local fn crypto codec ctx0 st dest c l
    rw [hc'] at h
    rcases baseTransitionAt_local codec dest c' l k with ⟨d, c'', l', hx⟩ | hx
    · rw [hx] at h; cases h
    · rw [hx] at h; cases h; exact hg rfl

theorem over_nat_rearrange_semirefinesTask {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    [DecidableEq MPP] [DecidableEq N] (pp0 : MPP) (pgen : Nat → MPP → PP)
    (t : ProofBuilder.Tree N NN O S) (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (Nat × M)) (params : List (Option MPP))
    (atask : ProofBuilder.AbstractTask (Nat × S.Task))
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State)))
    (tr : (ProofBuilder.overNat S MPP).Transition NN) :
    let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
        ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
          LazySignature →
        JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
    let kctx := ProofBuilder.overNatContext0 t.spec.vx
    let ctx0 : JoinProgram.MapContext Nat S.Context :=
      { iter := [], kctx := kctx }
    let mspec := JoinNetworkImplementation.mapAbstractSpec
      (overNatAbstractSpec pgen t crypto params)
    let xinvark := OverNatCrossInvar pgen t crypto params
    let xinvar := JoinNetworkImplementation.MapCrossInvar codec
      ({ init := t.prog.init, empty := t.prog.empty, handle := t.prog.handle } :
        ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
    let mprog := JoinProgram.compile ProgramBuilder.choiceNat
      (ProofBuilder.networkProgram t.prog) pgen
    let internal : AbstractNetwork.Internal _ _ _ _ :=
      { Binit := (SimpleNetwork.spec (ProgramCodec.program mprog codec)
          crypto addr params).Init,
        handle := mprog.handle }
    let cspec := RestrictNetwork.abstractSpec fn crypto addr codec ctx0 mspec
      xinvar internal
    let vx := ProofBuilder.treeOverNatVertex pgen t.spec.vx
    let aspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (t.priv crypto) params))
      (vx.extra' crypto codec (t.priv crypto))
        (vx.node' crypto codec (t.priv crypto))
        (vx.Fair crypto codec (t.priv crypto))

    let handle := RestrictProgram.handle fn internal.handle codec
    let espec := mspec codec
    let mxinvar := JoinNetworkImplementation.MapCrossInvar codec
      (ProofBuilder.networkProgram t.prog) pgen
        (OverNatCrossInvar pgen t crypto params)
    let exinvar := NetworkAbstraction.EncodeCrossInvar codec mxinvar
    let ref1 := treeOverNatInnerRefinement pgen t crypto params codec
    let eref2 := ref1 codec
    let acond := ProofBuilder.ContextStepAt
      (ProofBuilder.treeOverNatContextStep t.spec.vx t.ContextStep) crypto codec
      (t.priv crypto)
    let trok := fun (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
        (Nat → Option (S.State)))
        (tr : (ProofBuilder.overNat S MPP).Transition NN) =>
      RestrictNetwork.ValidTransition fn espec.next exinvar crypto
        addr codec ctx0 handle st tr ∧
      acond (eref2.st st) (RestrictNetwork.semiInterpretTransition eref2.tr st
        tr)
    let ref := RestrictNetwork.abstractSemirefinement trok eref2
    SimpleInductive.SemirefinesTask ref cspec (aspec codec) atask st tr := by
  intro fn kctx ctx0 mspec xinvark xinvar mprog internal cspec vx aspec
    handle espec mxinvar exinvar ref1 eref2 acond trok ref
  rintro ⟨⟨htrok, -⟩, hall, hx⟩
  by_cases hf : cspec.Fair (ref.measure atask st).2 st tr
  · left
    have hk : Dafny.IMap.Mem st.abs (ref.measure atask st).2.1 := hall _
    have hf' :=
      (join_network_fair_at codec (overNatAbstractSpec pgen t crypto params)
      (ref.measure atask st).2 st.abs
        (RestrictNetwork.abstractTransition fn crypto codec ctx0 st tr)
      hk).1 hf
    cases atask with
    | stabilizeF =>
      have hb := baseTransitionAt_wrap_global fn crypto codec ctx0 st.base
        tr.base 0 .stabilize (by decide) (eq_stabilize_of_match _ hf')
      simp only [aspec, ProofBuilder.abstractSpec, ProofBuilder.Fair, ref,
        RestrictNetwork.abstractSemirefinement,
          RestrictNetwork.semiInterpretTransition]
      rw [hb]
      trivial
    | tickF =>
      obtain ⟨hf1, -⟩ := hf'
      have hb := baseTransitionAt_wrap_global fn crypto codec ctx0 st.base
        tr.base 0 .tick (by decide) (eq_tick_of_match _ hf1)
      simp only [aspec, ProofBuilder.abstractSpec, ProofBuilder.Fair, ref,
        RestrictNetwork.abstractSemirefinement,
          RestrictNetwork.semiInterpretTransition]
      rw [hb]
      exact ⟨trivial,
        over_nat_rearrange_tickOk_abstract pp0 pgen t crypto codec params st
          (htrok.2 hb) hx⟩
    | extraF task =>
      rcases task with ⟨key, ft⟩
      simp only [aspec, ProofBuilder.abstractSpec, ProofBuilder.Fair, ref,
        RestrictNetwork.abstractSemirefinement,
          RestrictNetwork.semiInterpretTransition]
      show TreeOverNatVertexFair t.spec.vx crypto codec (t.priv crypto)
        (key, ft) (overNatRearrangeState st)
        ({ base := tr.base, abs := overNatRearrangeTransition st tr } :
          (ProofBuilder.overNat S MPP).Transition NN)
      intro hka
      have hk' : Dafny.IMap.Mem st.abs key := hk
      have hmatch :=
          overNatRearrangeState_matching pp0 pgen t crypto codec params
          st key hka hk' hx
      have htrk : JoinNetwork.transitionAt codec
          ({ base := ProofBuilder.wrapTransition crypto codec ctx0
              (overNatRearrangeState st) tr.base,
             abs := overNatRearrangeTransition st tr } :
            (ProofBuilder.overNat S MPP).Transition NN) key =
          JoinNetwork.transitionAt codec
            (RestrictNetwork.abstractTransition fn crypto codec ctx0 st tr)
              key := by
        simp only [wrapTransition_rearrange]
        rfl
      simp only []
      rw [htrk, ← hmatch]
      exact hf'
  · right; right
    refine ⟨hf, ?_, ?_⟩ <;> cases atask <;> rfl

theorem overNatRearrangeState_honest {MPP N AS AN : Type}
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (ProofBuilder.AbstractState AS AN))) :
    ProofBuilder.honestNodes st.base.nodes =
      ProofBuilder.honestNodes (overNatRearrangeState st).nodes := by
  apply List.ext_getElem
  · simp [ProofBuilder.honestNodes, EnumeratedNetwork.honestNodes,
        overNatRearrangeState_nodes_length]
  · intro i h1 h2
    simp only [ProofBuilder.honestNodes, EnumeratedNetwork.honestNodes, List.getElem_map]
    exact (overNatRearrangeState_nodes_isSome st i _ _).symm

theorem over_nat_rearrange_upgradeCrossInvarNext {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq M] (pp0 : MPP)
    (pgen : Nat → MPP → PP) (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (Nat × M))
    (params : List (Option MPP))
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State)))
    (tr : (ProofBuilder.overNat S MPP).Transition NN) (h1 : Ok t)
    (h2 : Codec.Invertible codec)
    (h3 : ProofBuilder.TreeOverNatParamsOk
        (t.Admits (crypto.directory addr)) pgen params) :
    let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
        ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
          LazySignature →
        JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
    let kctx := ProofBuilder.overNatContext0 t.spec.vx
    let ctx0 : JoinProgram.MapContext Nat S.Context :=
      { iter := [], kctx := kctx }
    let mspec := JoinNetworkImplementation.mapAbstractSpec
      (overNatAbstractSpec pgen t crypto params)
    let xinvark := OverNatCrossInvar pgen t crypto params
    let xinvar := JoinNetworkImplementation.MapCrossInvar codec
      ({ init := t.prog.init, empty := t.prog.empty, handle := t.prog.handle } :
        ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
    let mprog := JoinProgram.compile ProgramBuilder.choiceNat
      (ProofBuilder.networkProgram t.prog) pgen
    let internal : AbstractNetwork.Internal _ _ _ _ :=
      { Binit := (SimpleNetwork.spec (ProgramCodec.program mprog codec)
          crypto addr params).Init,
        handle := mprog.handle }
    let cspec := RestrictNetwork.abstractSpec fn crypto addr codec ctx0 mspec
      xinvar internal
    let vx := ProofBuilder.treeOverNatVertex pgen t.spec.vx
    let aspec := ProofBuilder.abstractSpec vx.Tickp
        (ProofBuilder.InitAt params (vx.Init (t.priv crypto) params))
      (vx.extra' crypto codec (t.priv crypto))
        (vx.node' crypto codec (t.priv crypto))
        (vx.Fair crypto codec (t.priv crypto))

    let handle := RestrictProgram.handle fn internal.handle codec
    let espec := mspec codec
    let mxinvar := JoinNetworkImplementation.MapCrossInvar codec
      (ProofBuilder.networkProgram t.prog) pgen
        (OverNatCrossInvar pgen t crypto params)
    let exinvar := NetworkAbstraction.EncodeCrossInvar codec mxinvar
    let ref1 := treeOverNatInnerRefinement pgen t crypto params codec
    let eref2 := ref1 codec
    let acond := ProofBuilder.ContextStepAt
      (ProofBuilder.treeOverNatContextStep t.spec.vx t.ContextStep) crypto codec
      (t.priv crypto)
    let trok := fun (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
        (Nat → Option (S.State)))
        (tr : (ProofBuilder.overNat S MPP).Transition NN) =>
      RestrictNetwork.ValidTransition fn espec.next exinvar crypto
        addr codec ctx0 handle st tr ∧
      acond (eref2.st st) (RestrictNetwork.semiInterpretTransition eref2.tr st
        tr)
    let ref := RestrictNetwork.abstractSemirefinement trok eref2
    let iface := ProgramBuilder.natInterface pgen t.prog.init t.prog.iface
    let espec2 := aspec codec
    let axinvar := ProofBuilder.CrossInvar crypto vx.Tickp
        (vx.Qyp crypto codec (t.priv crypto)) iface
    let exinvar2 := NetworkAbstraction.EncodeCrossInvar codec axinvar
    SimpleInductive.SemirefinesLocal ref cspec (aspec codec) st tr
    →
    RestrictNetwork.UpgradeCrossInvarNextAt fn ctx0 espec.next espec2.next
      exinvar exinvar2
      eref2.st eref2.tr eref2.Invar acond crypto addr codec handle st tr := by
  intro fn kctx ctx0 mspec xinvark xinvar mprog internal cspec vx aspec
    handle espec mxinvar
    exinvar ref1 eref2 acond trok ref iface espec2 axinvar exinvar2 hloc
  rintro ⟨-, ⟨hall, hx⟩, htrok, hcond⟩
  obtain ⟨⟨hall', hx'⟩, heq⟩ := hloc ⟨⟨htrok, hcond⟩, hall, hx⟩
  have he : cspec.next st tr = _ :=
    restrict_abstractSpec_next_valid fn crypto codec ctx0 mspec xinvar
    mprog internal.Binit st tr htrok
  have hbase : EnumeratedNetwork.next crypto addr handle st.base tr.base =
      (cspec.next st tr).base := by
    rw [he]
    exact RestrictNetworkImplementation.next_wrap fn crypto addr codec ctx0 mprog
        st.base tr.base
  show ProofBuilder.CrossInvarAt crypto vx.Tickp
    (vx.Qyp crypto codec (t.priv crypto)) iface codec
    (EnumeratedNetwork.next crypto addr handle st.base tr.base)
      ((aspec codec).next (overNatRearrangeState st)
      { base := tr.base, abs := overNatRearrangeTransition st tr })
  rw [hbase]
  have heq' : overNatRearrangeState (cspec.next st tr) =
      (aspec codec).next (overNatRearrangeState st)
      { base := tr.base, abs := overNatRearrangeTransition st tr } := heq
  rw [← heq']
  refine ⟨(overNatRearrangeState_nodes_length _).symm,
    overNatRearrangeState_honest _, rfl, rfl, rfl, ?_, ?_⟩
  · intro htick
    exact over_nat_rearrange_tickOk_abstract pp0 pgen t crypto codec
        params _ htick hx'
  · exact over_nat_rearrange_interfaceOk pp0 pgen t crypto codec params
      (cspec.next st tr).base (cspec.next st tr).abs h1 h3 h2 hall' hx'

theorem over_nat_rearrange_crossInvarAt {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M} [DecidableEq M]
    (pp0 : MPP) (pgen : Nat → MPP → PP) (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (Nat × M))
    (params : List (Option MPP))
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State))) (h1 : Ok t)
    (h2 : ProofBuilder.TreeOverNatParamsOk
        (t.Admits (crypto.directory addr)) pgen params)
    (h3 : Codec.Invertible codec) (h4 : AllKeysInInfiniteMap st.abs) (h5 :
      let xinvark := OverNatCrossInvar pgen t crypto params
      let xinvar := JoinNetworkImplementation.MapCrossInvar codec
        ({ init := t.prog.init, empty := t.prog.empty, handle :=
            t.prog.handle } :
          ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
      xinvar codec st.base st.abs) :
    let vx := ProofBuilder.treeOverNatVertex pgen t.spec.vx
    ProofBuilder.CrossInvarAt crypto vx.Tickp
      (vx.Qyp crypto codec (t.priv crypto))
      (ProgramBuilder.natInterface pgen t.prog.init t.prog.iface) codec st.base
      (overNatRearrangeState st) :=
  ⟨(overNatRearrangeState_nodes_length _).symm, overNatRearrangeState_honest
    _, rfl, rfl, rfl,
    fun htick => over_nat_rearrange_tickOk_abstract pp0 pgen t crypto codec
      params _ htick h5,
    over_nat_rearrange_interfaceOk pp0 pgen t crypto codec params st.base st.abs
      h1 h2 h3 h4 h5⟩

theorem over_nat_context_discharge {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    (pp0 : MPP) (pgen : Nat → MPP → PP) (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M))
    (params : List (Option MPP)) (cs : S.ContextStep NN)
    (st : AbstractNetwork.State (JoinProgram.MapNode MPP Nat N)
      (Nat → Option (S.State)))
    (tr : (ProofBuilder.overNat S MPP).Transition NN)
    (hx : let xinvark := OverNatCrossInvar pgen t crypto params
      let xinvar := JoinNetworkImplementation.MapCrossInvar codec
        ({ init := t.prog.init, empty := t.prog.empty, handle :=
            t.prog.handle } :
          ProgramCodec.ProgramT _ _ _ _ _ _) pgen xinvark
      xinvar codec st.base st.abs)
    (hcond : ProofBuilder.ContextStepAt
      (ProofBuilder.treeOverNatContextStep t.spec.vx cs) crypto codec
      (t.priv crypto) (overNatRearrangeState st)
      { base := tr.base, abs := overNatRearrangeTransition st tr }) :
    JoinNetworkImplementation.MapCond codec
      (fun k => ProofBuilder.ContextStepAt cs crypto
        (JoinProgram.codecAt codec k) (t.priv crypto))
      st.abs
      (RestrictNetwork.abstractTransition ProgramQuery.identityContext crypto
        codec
        ({ iter := [], kctx := ProofBuilder.overNatContext0 t.spec.vx } :
          JoinProgram.MapContext Nat S.Context) st tr) := by
  intro k hk
  cases cs with
  | none => trivial
  | some C =>
    have hka := (overNatRearrangeState_extra_mem st k).2 hk
    have hmatch := overNatRearrangeState_matching pp0 pgen t crypto codec
      params st k hka hk hx
    have := hcond k hka
    simp only [ProofBuilder.ContextStepAt] at this ⊢
    rw [wrapTransition_rearrange] at this
    simp only [RestrictNetwork.abstractTransition]
    rw [hmatch]
    exact this

theorem over_nat_rearrange {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M}
    [DecidableEq MPP] [DecidableEq N] [DecidableEq M] (pp0 : MPP)
    (pgen : Nat → MPP → PP) (t : ProofBuilder.Tree N NN O S)
    (crypto : Cryptosystem NN) {addr : EnumeratedNetwork.Addresses crypto.members} (codec : Codec.Bytes (Nat × M))
    (params : List (Option MPP)) (h1 : Ok t) (h2 : Codec.Invertible codec)
    (h3 : ProofBuilder.TreeOverNatParamsOk (t.Admits (crypto.directory addr))
        pgen params) (h4 :

      let eqvctx := JoinNetwork.MapContextEquiv
        (ProofBuilder.OverNatEquiv t.spec.vx)
      let mref := JoinNetwork.compose (ProofBuilder.networkProgram t.prog) pgen
        (overNatRefinement pgen t crypto addr params)
      let mprog := JoinProgram.compile ProgramBuilder.choiceNat
        (ProofBuilder.networkProgram t.prog) pgen
      let mspec := JoinNetworkImplementation.mapAbstractSpec
        (overNatAbstractSpec pgen t crypto params)
      let mxinvar := JoinNetworkImplementation.MapCrossInvar codec
        (ProofBuilder.networkProgram t.prog) pgen
          (OverNatCrossInvar pgen t crypto params)
      let mcond := JoinNetworkImplementation.MapCond codec
        (fun k => ProofBuilder.ContextStepAt t.ContextStep crypto
          (JoinProgram.codecAt codec k) (t.priv crypto))
      NetworkAbstraction.SoundnessConditions crypto addr codec eqvctx params mref
          mprog mspec mxinvar mcond) :

      let eqvctx := JoinNetwork.MapContextEquiv
        (ProofBuilder.OverNatEquiv t.spec.vx)
      let vx := ProofBuilder.treeOverNatVertex pgen t.spec.vx
      let iface := ProgramBuilder.natInterface pgen t.prog.init t.prog.iface
      let prog :=
          ProgramBuilder.foldNat { pp0 := pp0, pgen := pgen, leaf := t.prog }
      NetworkAbstraction.SoundnessConditionsP crypto addr codec eqvctx params
        (treeOverNatRefinement pgen t crypto addr params)
          (ProofBuilder.networkProgram prog)
        (ProofBuilder.abstractSpec vx.Tickp
          (ProofBuilder.InitAt params (vx.Init (t.priv crypto) params))
          (vx.extra' crypto codec (t.priv crypto))
            (vx.node' crypto codec (t.priv crypto))
            (vx.Fair crypto codec (t.priv crypto)))
        (ProofBuilder.CrossInvar crypto vx.Tickp
            (vx.Qyp crypto codec (t.priv crypto)) iface)
        (ProofBuilder.ContextStepAt
          (ProofBuilder.treeOverNatContextStep t.spec.vx t.ContextStep) crypto
          codec (t.priv crypto)) := by
  intro eqvctx vx iface prog
  let kctx := ProofBuilder.overNatContext0 t.spec.vx
  let ctx0 : JoinProgram.MapContext Nat S.Context :=
      { iter := [], kctx := kctx }
  let fn : Codec.Bytes (Nat × M) → JoinProgram.MapNode MPP Nat N →
      ProgramQuery.Argument (JoinProgram.MapContext Nat S.Context)
        LazySignature →
      JoinProgram.MapContext Nat S.Context := ProgramQuery.identityContext
  let mref := JoinNetwork.compose (ProofBuilder.networkProgram t.prog) pgen
    (overNatRefinement pgen t crypto addr params)
  let mprog := JoinProgram.compile ProgramBuilder.choiceNat
      (ProofBuilder.networkProgram t.prog) pgen
  let mspec := JoinNetworkImplementation.mapAbstractSpec
      (overNatAbstractSpec pgen t crypto params)
  let mxinvar := JoinNetworkImplementation.MapCrossInvar codec
    (ProofBuilder.networkProgram t.prog) pgen
      (OverNatCrossInvar pgen t crypto params)
  let ref1 := treeOverNatInnerRefinement pgen t crypto params codec
  let aspec := ProofBuilder.abstractSpec (Message := Nat × M) vx.Tickp
    (ProofBuilder.InitAt params (vx.Init (t.priv crypto) params))
      (vx.extra' crypto codec (t.priv crypto))
      (vx.node' crypto codec (t.priv crypto))
      (vx.Fair crypto codec (t.priv crypto))

  let axinvar := ProofBuilder.CrossInvar crypto vx.Tickp
      (vx.Qyp crypto codec (t.priv crypto)) iface
  let mcond := JoinNetworkImplementation.MapCond codec
    (fun k => ProofBuilder.ContextStepAt t.ContextStep crypto
      (JoinProgram.codecAt codec k) (t.priv crypto))
  let acond := ProofBuilder.ContextStepAt
    (ProofBuilder.treeOverNatContextStep (MPP := MPP) t.spec.vx t.ContextStep)
    crypto codec (t.priv crypto)
  have hs2 : RestrictNetwork.SoundnessConditions crypto addr codec ctx0 ref1 fn
      eqvctx eqvctx mspec mxinvar aspec axinvar
      { Binit := (SimpleNetwork.spec (ProgramCodec.program mprog codec)
          crypto addr params).Init,
        handle := mprog.handle } mcond acond := by
    refine ⟨?_, ?_, ⟨Orders.nat_spec, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro node input honest signed time
      exact .inl rfl
    · intro node input honest signed time ctx h
      exact h
    · intro st hinit
      obtain ⟨hb0, hji, hx⟩ := hinit
      have hall : AllKeysInInfiniteMap st.abs := fun k => (hji k).1
      have hpat : ProofBuilder.honestNodes (overNatRearrangeState st).nodes =
          ProofBuilder.honestNodes params := by
        rw [← overNatRearrangeState_honest, hb0.2]
        exact ProofBuilder.honestNodes_initNodes _ _
      show (AllKeysInInfiniteMap st.abs ∧ _) ∧
        ((overNatRearrangeState st).time = 0 ∧
        ProofBuilder.honestNodes (overNatRearrangeState st).nodes =
          ProofBuilder.honestNodes params ∧
            ProofBuilder.Params.PublicAt _ _ params ∧
        TreeOverNatInit pgen t.spec.vx (t.priv crypto) params
          (overNatRearrangeState st))
      refine ⟨⟨hall, hx⟩, ?_, hpat, fun _ _ _ => rfl, ?_⟩
      · obtain ⟨hk, hi0, -⟩ := hji 0
        have hka := (overNatRearrangeState_extra_mem st 0).2 hk
        have hmatch := overNatRearrangeState_matching pp0 pgen t crypto codec
            params st 0 hka hk hx
        rw [hmatch] at hi0
        exact hi0
      · intro key
        obtain ⟨hk, -, hik⟩ := hji key
        have hka := (overNatRearrangeState_extra_mem st key).2 hk
        refine ⟨hka, ?_, ?_⟩
        · intro id hid hs
          have hb : id < st.base.nodes.length := by
            rwa [overNatRearrangeState_nodes_length] at hid
          rw [overNatRearrangeState_nodes_get st id hid hs]
          exact (over_nat_rearrange_key_in_node pp0 pgen t crypto codec params
            st id key hx hb
            ((overNatRearrangeState_nodes_isSome st id hid hb).symm.trans hs)).2
              hk
        · have hmatch :=
              overNatRearrangeState_matching pp0 pgen t crypto codec params
              st key hka hk hx
          simp only []
          rw [← hmatch]
          exact hik.2
    · intro st tr
      exact over_nat_rearrange_semirefinesLocal pp0 pgen t crypto
          codec params st tr
    · intro atask st tr
      exact over_nat_rearrange_semirefinesTask pp0 pgen t crypto codec
          params atask st tr
    · intro st hinit
      obtain ⟨-, hji, hx⟩ := hinit
      exact over_nat_rearrange_crossInvarAt pp0 pgen t crypto codec
        params st h1 h3 h2 (fun k => (hji k).1) hx
    · intro st tr
      exact over_nat_rearrange_upgradeCrossInvarNext pp0 pgen t crypto codec
        params st tr h1 h2 h3
        (over_nat_rearrange_semirefinesLocal pp0 pgen t crypto
            codec params st tr)
    ·
      rintro st tr ⟨⟨-, hx⟩, hcond⟩
      exact over_nat_context_discharge pp0 pgen t crypto codec params
        t.ContextStep st tr hx hcond
  exact RestrictNetworkImplementation.extension crypto addr codec params ctx0 mref
    mprog ref1 fn eqvctx eqvctx mspec mxinvar aspec axinvar mcond acond h4 hs2

theorem inertUnderTimeout_join_nat {MPP PP N M C Q : Type} [DecidableEq MPP]
    [DecidableEq N] (tprog : ProgramBuilder.Leaf PP N Buffer M C
        LazySignature Q) (pp0 : MPP) (pgen : Nat → MPP → PP)
    (h : JoinNetwork.InertUnderTimeout (ProofBuilder.networkProgram tprog)) :
    JoinNetwork.InertUnderTimeout (ProofBuilder.networkProgram
        (ProgramBuilder.foldNat { pp0 := pp0, pgen := pgen, leaf := tprog })) :=
          by
  intro codec params input hevt
  obtain ⟨time, htime⟩ : ∃ time, input.evt = .timeout time := by
    revert hevt
    cases input.evt with
    | timeout time => exact fun _ => ⟨time, rfl⟩
    | _ => exact False.elim
  have hiter :
      JoinProgram.handleIter ProgramBuilder.choiceNat codec.dec input.ctx.iter
      (Dafny.Map.empty : Dafny.Map Nat N) input.evt = [] := by
    rw [htime]
    simp only [JoinProgram.handleIter]
    have hke : (Dafny.Map.empty : Dafny.Map Nat N).keys = ∅ := Finmap.keys_empty
    have hie :
        JoinProgram.iterFromKeySet ProgramBuilder.choiceNat (∅ : Finset Nat) =
        [] := by rw [JoinProgram.iterFromKeySet]; simp
    rw [hke]
    by_cases hl : input.ctx.iter.length =
        (JoinProgram.setOf_ input.ctx.iter).card
    · simp only [hl, ite_true]
      by_cases hs : JoinProgram.setOf_ input.ctx.iter = ∅
      · simp only [hs, ne_eq, not_true_eq_false, ite_false]
        rw [hs, Finset.card_empty] at hl
        exact List.eq_nil_of_length_eq_zero hl
      · simp only [hs, ne_eq, not_false_eq_true, ite_true, hie]
    · simp only [hl, ite_false]
      simp [JoinProgram.setOf_, hie]
  have hk : ∀ (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
      (mp : MPP) sys kctx evt (n0 n : Dafny.Map Nat N) env,
      JoinProgram.handleKey prog mp pgen sys kctx evt n0 n env codec [] =
        (n, env) := by
    intros
    rw [JoinProgram.handleKey]
    simp
  show (({ params := params, kmap := Dafny.DescMap.ofMap
            (JoinProgram.handleKey _ params pgen input.sys
      input.ctx.kctx input.evt Dafny.Map.empty Dafny.Map.empty input.env codec
      (JoinProgram.handleIter ProgramBuilder.choiceNat codec.dec input.ctx.iter
        Dafny.Map.empty input.evt)).1 },
    (JoinProgram.handleKey _ params pgen input.sys
      input.ctx.kctx input.evt Dafny.Map.empty Dafny.Map.empty input.env codec
      (JoinProgram.handleIter ProgramBuilder.choiceNat codec.dec input.ctx.iter
        Dafny.Map.empty
        input.evt)).2) : JoinProgram.MapNode MPP Nat N × Buffer) = _
  rw [hiter, hk]
  simp only [Dafny.DescMap.ofMap_empty]
  rfl

theorem emptyIsInit_join_nat {MPP PP N M C Q : Type} [DecidableEq MPP]
    [DecidableEq N] (tprog : ProgramBuilder.Leaf PP N Buffer M C
        LazySignature Q) (pp0 : MPP)
    (pgen : Nat → MPP → PP) : JoinNetwork.EmptyIsInit
      (ProofBuilder.networkProgram
        (ProgramBuilder.foldNat { pp0 := pp0, pgen := pgen, leaf := tprog })) :=
          by
  intro params node hnode
  exact beq_iff_eq.1 hnode

theorem natCodec_invertible {M : Type} [DecidableEq M] (c : Codec.Bytes M)
    (h : Codec.Invertible c) :
      Codec.Invertible (ProgramBuilder.natCodec c) := by
  rintro ⟨k, m⟩
  have hl := StreamCodec.nat_losslessFor k (c.enc m)
  have hm := h m
  simp only [StreamCodec.losslessFor, Codec.invertibleFor, beq_iff_eq]
      at hl hm ⊢
  show ProgramBuilder.natDecoder c.dec (StreamCodec.encodeNat k ++ c.enc m) =
      some (k, m)
  simp only [ProgramBuilder.natDecoder, hl, hm]

theorem build_treeOverNat {MPP PP N M PC O NN : Type}
    {S : ProofBuilder.Sig PP PC M} [DecidableEq MPP]
    [DecidableEq N] [DecidableEq M] (pp0 : MPP) (pgen : Nat → MPP → PP)
    (t : ProofBuilder.Tree N NN O S) (h : Ok t) :
    Ok (treeOverNat pp0 pgen t) := by
  refine ⟨natCodec_invertible _ h.1, inertUnderTimeout_join_nat t.prog
    pp0 pgen h.2.1, emptyIsInit_join_nat t.prog pp0 pgen, ?_⟩
  rintro crypto addr codec params ⟨hp', hc⟩
  have hp := (treeOverNat_admits pp0 pgen t (crypto.directory addr) params).1 hp'
  have hk : ∀ k, NetworkAbstraction.SoundnessConditions crypto
      addr (JoinProgram.codecAt codec k)
      (OverNatEquiv t.spec.vx k) (JoinNetwork.computeParams params pgen k)
      (overNatRefinement pgen t crypto addr params k)
        (ProofBuilder.networkProgram t.prog)
      (overNatAbstractSpec pgen t crypto params k)
        (OverNatCrossInvar pgen t crypto params k)
        (ProofBuilder.ContextStepAt t.ContextStep crypto
          (JoinProgram.codecAt codec k) (t.priv crypto)) := by
    intro k
    exact (h.2.2.2 crypto addr (JoinProgram.codecAt codec k)
      (JoinNetwork.computeParams params pgen k)
      ⟨over_nat_paramsOk (t.Admits (crypto.directory addr)) pgen params k hp,
          codecAt_invertible codec k hc⟩).2.2.2
  have hm := JoinNetworkImplementation.inertial_composition pgen params
    ProgramBuilder.choiceNat crypto addr codec (OverNatEquiv t.spec.vx)
      (overNatRefinement pgen t crypto addr params)
    (ProofBuilder.networkProgram t.prog)
      (overNatAbstractSpec pgen t crypto params)
    (OverNatCrossInvar pgen t crypto params)
    (fun k => ProofBuilder.ContextStepAt t.ContextStep crypto
      (JoinProgram.codecAt codec k) (t.priv crypto)) hk h.2.1 h.2.2.1
      (invertible_codecPreservesKey codec hc)
    choiceNat_valid
  exact ⟨treeOverNatQueryEquiv_ok pgen t crypto codec params h hp hc,
    over_natQuery_interface_equivalence pgen t crypto codec params h hp hc,
    treeOverNatQueryValid_compatible pgen t crypto codec params h hp hc,
    over_nat_rearrange pp0 pgen t crypto codec params h hc hp hm⟩

theorem publicAt_ranked {APP Pub : Type} (toPublic : APP → Pub) (pub : Pub)
    (dir : Runtime.Directory) (params : Runtime.PublicKey → Option APP)
    (h : ProofBuilder.Params.KeyedPublicAt toPublic pub params) :
    ProofBuilder.Params.PublicAt toPublic pub
      (Network.Params.ranked dir params) := by
  intro i p hp
  unfold HonestNode Network.Params.ranked at hp
  rw [List.getElem?_map] at hp
  cases hk : dir.ranked[i]? with
  | none => rw [hk] at hp; cases hp
  | some k =>
    rw [hk] at hp
    exact h k p (Option.some_injective _ hp)

theorem keyedCrossInvar_ranked {CNode Extra Node Message Nonce Query : Type}
    (crypto : Network.Cryptosystem Nonce)
    (tickOk : ProofBuilder.AbstractState Extra Node → Prop)
    (qok : ProofBuilder.AbstractState Extra Node → Runtime.NodeID →
      Runtime.Event → Query → Prop)
    (iface : AbstractNetwork.Interface CNode Message Query)
    (codec : Codec.Bytes Message) (st : Network.State CNode)
    (ast : ProofBuilder.AbstractState Extra Node)
    (hm : RankView.Mentions crypto.directory st) :
    ProofBuilder.KeyedCrossInvar crypto tickOk qok iface codec st ast ↔
      ProofBuilder.CrossInvar crypto.ranked tickOk qok iface codec
        (RankView.rankState crypto.directory st) ast := by
  unfold ProofBuilder.KeyedCrossInvar ProofBuilder.KeyedCrossInvarAt
    ProofBuilder.CrossInvar ProofBuilder.CrossInvarAt
  have hl : (RankView.rankState crypto.directory st).nodes.length =
      crypto.directory.size := by simp [RankView.rankState]
  rw [hl, RankView.interfaceOk_ranked _ _ _ _ _ hm, RankView.tickOk_ranked]
  rfl

theorem establish_topLevelStatement {PP N M PC NN O Config : Type}
    {S : ProofBuilder.Sig PP PC M} [DecidableEq M] [Nonempty NN]
    (t : ProofBuilder.Tree N NN O S)
    (NodeAssumptions : Config → (Runtime.PublicKey → Bool) → Prop)
    (checkParams : Config → Bool)
    (makeRecord : Config → Runtime.PublicKey → Option PP)
    (directoryOf : Config → Runtime.Directory)
    (publicOf : Config → S.Pub) (h : Ok t) (hpar : ∀ dir pub params,
      ProofBuilder.Params.PublicAt S.toPublic pub params →
      t.ImplParamsOk dir params → t.spec.ParamsOk params)
    (hdep : ∀ cfg honest, NodeAssumptions cfg honest → checkParams cfg = true →
      ProofBuilder.Params.KeyedPublicAt S.toPublic (publicOf cfg)
        (Network.Params.mask honest (makeRecord cfg)) ∧
      t.ImplParamsOk (directoryOf cfg)
        (Network.Params.ranked (directoryOf cfg)
          (Network.Params.mask honest (makeRecord cfg))))
    (hctx : t.ContextStep = none) : TopLevelStatement
      (treeToTopLevel t NodeAssumptions checkParams makeRecord directoryOf
        publicOf) := by
  refine ⟨hdep, ?_⟩
  obtain ⟨hcodec, -, -, hok⟩ := h
  intro kcrypto pub kparams hpub himp
  let crypto := kcrypto.ranked
  let addr : EnumeratedNetwork.Addresses crypto.members := kcrypto.addresses
  let params := Network.Params.ranked kcrypto.directory kparams
  have hpub' : ProofBuilder.Params.PublicAt S.toPublic pub params :=
    publicAt_ranked S.toPublic pub kcrypto.directory kparams hpub
  have himp' : t.ImplParamsOk (crypto.directory addr) params := himp
  have hpar := hpar (crypto.directory addr) pub params hpub' himp'
  let codec := t.prog.codec
  let vx := t.spec.vx
  let tspec := ProofBuilder.abstractSpec (Message := M) vx.Tickp
    (ProofBuilder.InitAt params (vx.Init (t.priv crypto) params))
      (vx.extra' crypto codec (t.priv crypto))
      (vx.node' crypto codec (t.priv crypto))
      (vx.Fair crypto codec (t.priv crypto))

  let tprog : ProgramCodec.ProgramT PP N Buffer M S.Context LazySignature :=
    { init := t.prog.init, empty := t.prog.empty, handle := t.prog.handle }
  let txinvar := ProofBuilder.CrossInvar crypto vx.Tickp
      (vx.Qyp crypto codec (t.priv crypto)) t.prog.iface
  let eprog := ProgramCodec.program tprog codec
  let exinvar := NetworkAbstraction.EncodeCrossInvar codec txinvar
  let ref0 := NetworkSimplification.refinement (Node := N)
      (Context := S.Context) (Nonce := NN)
  let tref := t.ref crypto addr params codec
  let condT := ProofBuilder.ContextStepAt t.ContextStep crypto codec
    (t.priv crypto)
  let refx := NetworkAbstraction.refinement crypto addr eprog.handle
      (tspec codec).next exinvar tref condT
  let cspec0 := EnumeratedNetwork.spec eprog crypto addr params
  let cspec := SimpleNetwork.spec eprog crypto addr params
  let saspec := AbstractNetwork.spec crypto addr tspec txinvar
    ({ Binit := cspec.Init, handle := tprog.handle } : AbstractNetwork.Internal
        N M S.Context NN) codec
  let ref1 := SimpleInductive.compose ref0 refx
  let sspec := TerminalSpec.embed cspec0
  obtain ⟨-, -, -, hsound⟩ := hok crypto addr codec params ⟨⟨hpar, himp'⟩, hcodec⟩
  have hxs := NetworkAbstraction.soundness crypto addr codec vx.Eqvctx params
      (t.ref crypto addr params) tprog tspec txinvar condT hsound
  have hx : SimpleInductive.Refines refx cspec saspec :=
    SimpleInductive.refines_of_semirefines refx cspec saspec _
      (fun st tr => by
        show ProofBuilder.ContextStepAt t.ContextStep crypto codec
          (t.priv crypto) _ _
        rw [hctx]
        trivial) hxs
  have h0 : SimpleInductive.Refines ref0 sspec cspec :=
    NetworkSimplification.soundness eprog crypto addr params
  have h1 : SimpleInductive.Refines ref1 sspec saspec :=
    SimpleInductive.transitivity ref0 refx sspec cspec saspec h0 hx
  let ktxinvar := ProofBuilder.KeyedCrossInvar kcrypto vx.Tickp
    (vx.Qyp crypto codec (t.priv crypto)) t.prog.iface
  let kref := RankView.keyedRefinement kcrypto.directory ref1
  let ksspec := TerminalSpec.embed (Network.spec eprog kcrypto kparams)
  let ksaspec := KeyedAbstractNetwork.spec kcrypto tspec ktxinvar
    ({ Binit := (Network.spec eprog kcrypto kparams).Init,
       handle := tprog.handle } :
        KeyedAbstractNetwork.Internal N M S.Context NN) codec
  have hk : SimpleInductive.Refines kref ksspec ksaspec :=
    RankView.keyed_refines kcrypto codec eprog kparams tprog.handle rfl tspec
      txinvar ktxinvar
      (fun st a hm => keyedCrossInvar_ranked kcrypto _ _ _ codec st a hm)
      cspec.Init ref1 (fun _ => rfl) (fun _ _ => rfl) h1
  let ref2 := SimpleInductive.embedC (Carrier := Nat) kref
  let sref := SimpleInductiveExtended.embed ref2
  let spec := SimpleSpec.embed ksspec
  let aspec := SimpleSpec.embed ksaspec
  have h2 :=
      SimpleInductive.refines_embedded_c (Carrier := Nat) kref ksspec ksaspec hk
  have h3 : SpecInductive.Refines sref spec aspec :=
    SimpleInductiveExtended.refines_embedded _ _ _ h2
  obtain ⟨hwf, h4⟩ := SpecInductive.refines_embedded sref spec aspec h3
  have h5 :=
      SpecContextual.soundness (SpecInductive.embed sref hwf) spec aspec h4
  refine ⟨(SpecInductive.embed sref hwf).interp, kref.Invar, h5, ?_, ?_, ?_⟩
  ·
    intro st tr
    exact ⟨rfl, rfl⟩
  ·
    intro st tr hinit
    have := hk.2.1 st hinit
    exact ⟨this.1, this.2.2.2⟩
  ·
    intro st tr tr' _ hinv
    have := (hk.2.2.1 st tr hinv).1
    exact ⟨this,
      (keyedCrossInvar_ranked kcrypto _ _ _ codec _ _ this.1).2 this.2.2.2.1⟩

theorem TopLevelStatement.deployed {PP N M PC NN Config : Type}
    {S : ProofBuilder.Sig PP PC M} {t : TopLevel N NN Config S}
    (h : TopLevelStatement t) (cfg : Config) (honest : Runtime.PublicKey → Bool)
    (hna : t.cond.NodeAssumptions cfg honest)
    (hc : t.cond.checkParams cfg = true) (crypto : Network.Cryptosystem NN)
    (hdir : crypto.directory = t.cond.directoryOf cfg) :
    TopLevelStatementFor t crypto
      (Network.Params.mask honest (t.cond.makeRecord cfg)) := by
  obtain ⟨hpub, himp⟩ := h.1 cfg honest hna hc
  exact h.2 crypto _ _ hpub (hdir ▸ himp)

end ProofBuilderImplementation
