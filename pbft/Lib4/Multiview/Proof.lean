import Lib4.Multiview.ReachableTask
import Framework.Link.AbstractProof
import Framework.Link.ParamsProof
import Framework.Linkaux.OkFrom

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewProof)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace MultiviewRestriction

theorem pf_t_extra_with {X : Type} (a b : AbstractMultiview.ExtraState X)
    (hp : a.params = b.params) (hs : a.send = b.send)
    (h0 : a.committed0 = b.committed0)
    (hc : a.committable = b.committable) (hps : a.pstable = b.pstable)
    (hpr : a.priv = b.priv) : a = { b with committing := a.committing } := by
  cases a; cases b; simp_all

theorem pf_t_global_get {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : match args.tr.base with | .global _ => True | .local_ .. => False)
    (v : View) (h : Dafny.IMap.Mem args.st.extra v)
    (h' : Dafny.IMap.Mem (next args).extra v) :
    Dafny.IMap.get (next args).extra v h' =
      Dafny.IMap.get args.st.extra v h := by
  obtain ⟨h'', e⟩ := global_extra_stable_aux args v h1 h
  exact e

theorem pf_t_interpretExtra_fields {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h0 : Dafny.IMap.Mem st.extra 0) :
    (interpretExtra pcall0 codec st).committing =
      ((Dafny.IMap.get st.extra 0 h0).committing && decide
          (ExtraCommitting st)) ∧ (interpretExtra pcall0 codec st).pstable =
      (Dafny.IMap.get st.extra 0 h0).cstable := by
  simp [interpretExtra, interpretExtraHelper, h0]

theorem pf_tit_committing {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h : QueryValidity args) (h0 : Dafny.IMap.Mem args.st.extra 0) :
    (interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr args.qy).committing =
        (interpretExtra args.pcall0 args.codec (next args)).committing := by
  unfold interpretTransition interpretTransitionHelper
  simp only [rn_it_args args h]
  have h0' : ¬ ¬ Dafny.IMap.Mem args.st.extra 0 := not_not.mpr h0
  simp only [h0', ↓reduceDIte]
  split <;> rfl

theorem pf_t_over_nat (nodes : List (Option Node))
    (v : View) (h : ViewsInNodes nodes v) (id : Nat)
    (hid : id < (ProofBuilder.nodesOverNat nodes v).length ∧
      (ProofBuilder.nodesOverNat nodes v)[id]!.isSome = true) :
    id < nodes.length ∧ nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem nodes[id]!.get! v ∧
      (ProofBuilder.nodesOverNat nodes v)[id]!.get! =
        (nodes[id]!.get! v).get! := by
  obtain ⟨a, b, c, -⟩ :=
      (mv_node_cond_and nodes v h id (fun _ => True)).2 ⟨hid.1, hid.2, trivial⟩
  refine ⟨a, b, c, ?_⟩
  rw [(rn_over_nat_get nodes v h id ⟨a, b⟩).2, Option.get!_some]

theorem pf_t_extraCommitting_global {M P Nonce : Type}
    (args : NextArgs M P Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hg : args.tr.base = .global g)
    (hvs : ViewsInState args.st) (hs : args.st.stable = true)
    (hc : ExtraCommitting args.st) : ExtraCommitting (next args) := by
  have h1 :
      match args.tr.base with | .global _ => True | .local_ .. => False := by
    rw [hg]; trivial
  have hn := gs_next_global_nodes args g hg
  obtain ⟨ht, hd, -⟩ := rn_next_global_time args g hg
  obtain ⟨h0, hvn, hpv⟩ := hvs 0
  obtain ⟨hto, hsync, h0', hdel⟩ := hc
  obtain ⟨h0n, -⟩ := global_extra_stable_aux args 0 h1 h0
  have hlen := mv_nodesOverNat_length args.st.nodes 0
  refine ⟨?_, ?_, h0n, ?_⟩
  · intro id hm hpre
    obtain ⟨hcm, hto'⟩ := hpre
    rw [pf_t_global_get args h1 0 h0 hm] at hcm hto'
    simp only [hn] at hto' ⊢
    have hto0 := hto id h0
    rcases ht with ht | ⟨-, htk, ht⟩
    · rw [ht] at hto'
      exact hto0 ⟨hcm, hto'⟩
    · rw [ht] at hto'
      obtain ⟨hid, hsome, hvp, hlt⟩ :=
          (AbstractView.nodeTimedOut_iff _ _ _ _).1 hto'
      by_cases hlt' :
          (ProofBuilder.nodesOverNat args.st.nodes 0)[id]!.get!.start +
          ProtocolDefinitions.duration
            (Dafny.IMap.get args.st.extra 0 h0).params.duration0
            (ProofBuilder.nodesOverNat args.st.nodes 0).length
            (Dafny.IMap.get args.st.extra 0 h0).params.view < args.st.time
      · exact hto0 ⟨hcm, (AbstractView.nodeTimedOut_iff _ _ _ _).2
            ⟨hid, hsome, hvp, hlt'⟩⟩
      · obtain ⟨a, b, c, e⟩ := pf_t_over_nat args.st.nodes 0 hvn id ⟨hid, hsome⟩
        have hnt := htk.2 hs id 0 ⟨a, b, c⟩ h0
        apply hnt.2
        rw [e] at hvp hlt hlt'
        rw [hlen, hpv] at hlt hlt'
        refine ⟨hcm, hvp, ?_⟩
        have : ∀ x y : Nat, x < y + 1 → ¬ x < y → x = y := by intro x y; omega
        exact this _ _ hlt hlt'
  · intro id hid
    simp only [hn, hd] at hid ⊢
    have hs0 := hsync id hid
    rcases ht with ht | ⟨-, htk, ht⟩
    · rw [ht]; exact hs0
    · rw [ht]
      obtain ⟨a, b, c, e⟩ := pf_t_over_nat args.st.nodes 0 hvn id hid
      have hnt := htk.2 hs id 0 ⟨a, b, c⟩ h0
      rw [e]
      have := hnt.1
      exact Nat.add_le_add_right this 1
  · rw [pf_t_global_get args h1 0 h0 h0n, hd, hn]
    exact hdel

theorem traversal_transition {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (aparams : List (Option MultiviewAPI.Parameters)) :
    let spec := @AbstractView.spec P M Nonce
    let apcall := interpretPrivateCall pcall0
    let cparams := ProofBuilder.mapParams Function_.identity aparams

    let tickp := ProofBuilder.TreeOverNatQueryTickOk spec
    let qyp := ProofBuilder.TreeOverNatQueryValid spec crypto codec pcall0

    let ctx0 := ProofBuilder.treeOverNatContext0 spec
    let extra' := ProofBuilder.treeOverNatVertexExtra spec crypto codec pcall0
    let node' := ProofBuilder.treeOverNatVertexNode spec crypto codec pcall0

    ProofBuilder.TransparentSemiReducedConditionsTransition crypto codec ctx0
      MultiviewImplementation.context (Invar pcall0)
        (interpretExtra pcall0) interpretNode
      (interpretTransition pcall0 cparams) extra'
        (AbstractMultiview.nextBase (apcall codec) crypto codec) node'
        tickp qyp AbstractMultiview.ContextStep := by
  intro spec apcall cparams tickp qyp ctx0 extra' node' st tr qy hpre
  obtain ⟨hI, hQ, hC⟩ := hpre
  obtain ⟨base, abs⟩ := tr
  let args : NextArgs M P Nonce :=
    { crypto := crypto, cparams := cparams, codec := codec, ctx0 := ctx0,
        pcall0 := pcall0,
      st := st, tr := ⟨base, abs⟩, qy := qy }
  have hI' : Invar' pcall0 codec st := hI.1
  have hQV : QueryValidity args := by
    refine ⟨?_, ?_, rfl⟩
    · have h1 := hQ.1
      rcases base with g | ⟨dest, c, l⟩ <;> exact h1
    show QueryValidityHelper args
    unfold QueryValidityHelper
    have h2 := hQ.2
    simp only [args]
    rcases qy with _ | q
    · trivial
    · rcases base with g | ⟨dest, c, l⟩
      · trivial
      · exact h2 q rfl
  intro brtr rtr ast atr st'
  have hCS : TkCtx args := hC
  have hsn := simplify_next args hI'.1 hQV
  have hst' : st' = next args := hsn.2
  have hinv' : Invar' pcall0 codec (next args) := by
    rw [simplify_next' args hI'.1 hQV]; exact simple_invar_next args hI' hQV
  have hP' : PartialInvar pcall0 codec (next args) :=
    rt_c_partial_next args hI' hQV hinv' hI.2 hCS
  refine ⟨by rw [hst']; exact ⟨hinv', hP'⟩, ?_⟩
  rw [hst']
  rcases base with g | ⟨dest, c, l⟩
  · have hg : args.tr.base = .global g := rfl
    have h1g :
        match args.tr.base with | .global _ => True | .local_ .. => False := by
      rw [hg]; trivial
    obtain ⟨h0, -, -⟩ := hI'.1 0
    obtain ⟨h0n, -, -⟩ := hinv'.1 0
    by_cases hno : g = .noop
    · subst hno
      have hN : next args = st := by
        unfold next; simp only [hg]; split_ifs <;> rfl
      rw [hN]; rfl
    have hNB : AbstractMultiview.nextBase (apcall codec) crypto codec ast atr =
        { ast.extra with
          committing :=
              (ast.stable && ast.extra.committing) || atr.abs.committing } := by
      cases g with
      | noop => exact absurd rfl hno
      | stabilize => rfl
      | tick => rfl
    rw [hNB]
    have hn := gs_next_global_nodes args g hg
    have hE : ast.extra = interpretExtra pcall0 codec st := rfl
    have hS : ast.stable = st.stable := rfl
    have hAm : atr.abs.committing =
        (interpretExtra pcall0 codec (next args)).committing :=
      pf_tit_committing args hQV h0
    rw [hE, hS, hAm]
    have hget := pf_t_global_get args h1g 0 h0 h0n
    have hcm : ((st.stable && (interpretExtra pcall0 codec st).committing) ||
        (interpretExtra pcall0 codec (next args)).committing) =
        (interpretExtra pcall0 codec (next args)).committing := by
      rw [(pf_t_interpretExtra_fields pcall0 codec st h0).1,
        (pf_t_interpretExtra_fields pcall0 codec (next args) h0n).1, hget]
      by_cases hs : st.stable = true
      · by_cases hc : ExtraCommitting st
        · have hc' := pf_t_extraCommitting_global args g hg hI'.1 hs hc
          simp only [hs, hc, hc', decide_true, Bool.and_true, Bool.true_and]
          cases (Dafny.IMap.get st.extra 0 h0).committing <;> rfl
        · simp [hc]
      · simp [hs]
    rw [hcm]
    apply pf_t_extra_with
    · rw [rn_interpretExtra_params pcall0 codec st h0,
        rn_interpretExtra_params pcall0 codec (next args) h0n, hget]
    · rw [rn_interpretExtra_send pcall0 codec st h0,
        rn_interpretExtra_send pcall0 codec (next args) h0n, hget]
    · rw [rn_interpretExtra_committed0, rn_interpretExtra_committed0, hn]
    · rw [rn_interpretExtra_committable pcall0 codec st h0,
        rn_interpretExtra_committable pcall0 codec (next args) h0n]
      simp only [hn]
      split_ifs
      · congr 2
        apply propext
        constructor
        · rintro ⟨hm', hx⟩
          obtain ⟨hm, -, -⟩ := hI'.1
              (pickFirstCommittableView st.nodes 0 (anyDormantView st.nodes))
          refine ⟨hm, ?_⟩
          rw [pf_t_global_get args h1g _ hm hm'] at hx
          exact hx
        · rintro ⟨hm, hx⟩
          obtain ⟨hm', -, -⟩ := hinv'.1
              (pickFirstCommittableView st.nodes 0 (anyDormantView st.nodes))
          refine ⟨hm', ?_⟩
          rw [pf_t_global_get args h1g _ hm hm']
          exact hx
      · rfl
    · rw [(pf_t_interpretExtra_fields pcall0 codec st h0).2,
        (pf_t_interpretExtra_fields pcall0 codec (next args) h0n).2, hget]
    ·
      obtain ⟨he, hn'⟩ := global_extra_unchanged_aux args h1g
      rw [rn_interpretExtra_priv, rn_interpretExtra_priv]
      show interpretPrivate (next args) = interpretPrivate st
      unfold interpretPrivate
      rw [he, hn']
  · have hloc : args.tr.base = .local_ dest c l := rfl
    by_cases hd : dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
    · have hd0 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
        have e1 := hd.1
        have e2 := hd.2
        simp only [ast, rn_ast_nodes, rn_semi_nodes_length, rn_semi_nodes_get]
            at e1 e2
        refine ⟨e1, ?_⟩
        rcases h : st.nodes[dest]! with _ | n
        · rw [h] at e2; simp at e2
        · rfl
      have hg : RnAGate args c := tkCtx_gate args hCS dest c l hloc hd0
      have R := reachable_node_nextExtra args hI hQV ⟨hinv', hP'⟩ dest c l hloc
        hI.2 hg hd
      rw [R, AbstractMultiview.nextBase_old]
      show _ = (if ¬ (dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true) then ast.extra
        else _)
      simp only [hd, not_true_eq_false, and_self, ↓reduceIte]
      rfl
    · have hd' : args.qy = none ∨ ¬ (dest < args.st.nodes.length ∧
              args.st.nodes[dest]!.isSome = true) := by
        right; intro h; apply hd
        refine ⟨by rw [rn_ast_nodes, rn_semi_nodes_length]; exact h.1, ?_⟩
        rw [rn_ast_nodes, rn_semi_nodes_get]
        cases hn : st.nodes[dest]! with
        | none => have := h.2; simp [args, hn] at this
        | some n => rfl
      obtain ⟨hn, he⟩ := rn_next_local_nodes_none args dest c l hloc hd'
      obtain ⟨ht, hdl, hs⟩ := rn_next_local_time args dest c l hloc
      have hst : next args = st := by
        cases hN : next args
        simp only [hN] at hn he ht hdl hs
        cases st; simp_all [args]
      rw [hst, AbstractMultiview.nextBase_old]
      show _ = (if ¬ (dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true) then ast.extra
        else _)
      simp only [hd, not_false_eq_true, ↓reduceIte]
      rfl

theorem pf_t_view_queryEquivalenceAt {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option MultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (qy qy' : Query) (view : View)
    (h1 : ProofBuilder.TreeOverNatQueryEquiv
        (@AbstractView.spec P M Nonce) qy qy') :
    AbstractView.QueryEquivalence (qy.fn view) (qy'.fn view) :=
  h1 view

theorem pf_t_unsealImpl_equivalence {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (cparams : List (Option MultiviewAPI.Parameters)) (qy qy' : Query)
    (view : View) (unseal_ unseal' : MultiviewAPI.UnsealQ)
    (h1 : ProofBuilder.TreeOverNatQueryEquiv
        (@AbstractView.spec P M Nonce) qy qy')
    (h2 : ∀ pf : ViewProof, unseal_ pf () = unseal' pf ()) :
    ∀ pf : ViewProof, MultiviewImplementation.unsealImpl qy view unseal_ pf () =
        MultiviewImplementation.unsealImpl qy' view unseal' pf () := by
  intro pf
  cases view with
  | zero =>
    simp only [MultiviewImplementation.unsealImpl, ↓reduceIte,
      MultiviewImplementation.unsealImplZero, h2 pf]
  | succ w =>
    have hcc := query_checkPrepareCertificateEquivalence pcall0 crypto
      codec cparams qy qy' (w + 1) h1
    have hrv :=
        (pf_t_view_queryEquivalenceAt pcall0 cparams crypto codec qy qy' w
        h1).2.2.2.2.2 _ _ hcc
    have e1 : ∀ x, (qy.fn w).checkReceivedNewViewMessage
        (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy (w + 1))
          x () =
        (qy'.fn w).checkReceivedNewViewMessage
          (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy'
              (w + 1)) x () :=
      fun x => hrv x
    simp only [MultiviewImplementation.unsealImpl, Nat.succ_ne_zero, ↓reduceIte,
      MultiviewImplementation.unsealImplNonzero, Nat.succ_sub_one,
        Nat.succ_eq_add_one,
      MultiviewImplementation.unsealImplHelper, e1]

theorem pf_t_checkViewProofImpl_equivalence {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (cparams : List (Option MultiviewAPI.Parameters)) (qy qy' : Query)
    (view : View) (unseal_ unseal' : MultiviewAPI.UnsealQ)
    (h1 : ProofBuilder.TreeOverNatQueryEquiv
        (@AbstractView.spec P M Nonce) qy qy')
    (h2 : ∀ pf : ViewProof, unseal_ pf () = unseal' pf ()) :
    AbstractView.CheckViewProofEquivalence
      (MultiviewImplementation.checkViewProofImpl qy view unseal_)
      (MultiviewImplementation.checkViewProofImpl qy' view unseal') := by
  have hu := pf_t_unsealImpl_equivalence pcall0 crypto codec cparams qy qy' view
    unseal_ unseal' h1 h2
  intro pf
  show RuntimeLibrary.futureOptionBool
    (MultiviewImplementation.unsealImpl qy view unseal_ pf) () =
    RuntimeLibrary.futureOptionBool
      (MultiviewImplementation.unsealImpl qy' view unseal' pf) ()
  simp only [RuntimeLibrary.futureOptionBool, hu pf]

theorem pf_t_viewContext_equivalence_at {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (cparams : List (Option MultiviewAPI.Parameters)) (qy qy' : Query)
    (ctx ctx' : MultiviewAPI.Context) (view : View)
    (h1 : ProofBuilder.TreeOverNatQueryEquiv
        (@AbstractView.spec P M Nonce) qy qy')
    (h2 : ctx.interrupt () = ctx'.interrupt ())
    (h4 : ∀ pay : ViewProof, ctx.unseal_ pay () =
        ctx'.unseal_ pay ()) : AbstractView.ContextEquivalence
      { pp := MultiviewImplementation.preprepareContext qy view ctx,
        checkEarlierPrepareCertificate :=
          MultiviewImplementation.checkEarlierPrepareCertificateImpl qy view }
      { pp := MultiviewImplementation.preprepareContext qy' view ctx',
        checkEarlierPrepareCertificate :=
          MultiviewImplementation.checkEarlierPrepareCertificateImpl
            qy' view } := by
  refine ⟨?_, pf_t_unsealImpl_equivalence pcall0 crypto codec cparams qy qy'
    view _ _ h1 h4,
    query_checkPrepareCertificateEquivalence pcall0 crypto codec cparams
      qy qy' view h1⟩
  show MultiviewImplementation.interruptImpl qy view ctx () =
    MultiviewImplementation.interruptImpl qy' view ctx' ()
  unfold MultiviewImplementation.interruptImpl
  cases view with
  | zero => simp only [↓reduceIte, h2]
  | succ w =>
    have hcc := query_checkPrepareCertificateEquivalence pcall0 crypto codec
        cparams qy qy' w h1
    have hvc :=
      pf_t_checkViewProofImpl_equivalence pcall0 crypto codec cparams qy qy' w
      ctx.unseal_ ctx'.unseal_ h1 h4
    have hsn :=
      (pf_t_view_queryEquivalenceAt pcall0 cparams crypto codec qy qy' w
      h1).2.2.2.2.1 _ _ _ _ ⟨hcc, hvc⟩
    have hsn' : (qy.fn w).checkSendableNewViewMessage
        (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy w)
        (MultiviewImplementation.checkViewProofImpl qy w ctx.unseal_) () =
        (qy'.fn w).checkSendableNewViewMessage
        (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy' w)
        (MultiviewImplementation.checkViewProofImpl qy' w ctx'.unseal_) () :=
          hsn
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, hsn']

theorem pf_t_nextNodes_some {ES ET Node Ctx Nonce : Type}
    (nextNode : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Node → Node)
    (st : ProofBuilder.AbstractState ES Node)
    (tr : AbstractNetwork.Transition Ctx Nonce ET)
    (id : Nat) (n : Node) (h : st.nodes[id]! = some n) :
    (ProofBuilder.nextNodes nextNode st tr)[id]! =
      some (nextNode st tr id n) := by
  have hid : id < st.nodes.length := by
    by_contra hc
    rw [getElem!_neg st.nodes id hc] at h; cases h
  have h' : id < (ProofBuilder.nextNodes nextNode st tr).length := by
    rw [ProofBuilder.nextNodes_spec]; exact hid
  rw [getElem!_pos (ProofBuilder.nextNodes nextNode st tr) id h']
  rw [getElem!_pos st.nodes id hid] at h
  simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
  simp only [h]

theorem pf_t_interpretNode_nodes {M P : Type} (codec : Codec.Bytes (View × M))
    (st st' : State P) (h : st'.nodes = st.nodes) (id : NodeID) (node : Node) :
    interpretNode codec st' id node = interpretNode codec st id node := by
  unfold interpretNode; rw [h]

theorem pf_t_queryValidity {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (cparams : List (Option MultiviewAPI.Parameters))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (hQ : ProofBuilder.QueryValidity crypto codec
      (ProofBuilder.TreeOverNatQueryValid (@AbstractView.spec P M Nonce) crypto
          codec pcall0) st tr.base qy) : QueryValidity
      ({ crypto := crypto, cparams := cparams, codec := codec,
         ctx0 :=
           ProofBuilder.treeOverNatContext0 (@AbstractView.spec P M Nonce),
         pcall0 := pcall0, st := st, tr := tr, qy :=
           qy } : NextArgs M P Nonce) := by
  obtain ⟨base, abs⟩ := tr
  refine ⟨?_, ?_, rfl⟩
  · have h1 := hQ.1
    rcases base with g | ⟨dest, c, l⟩ <;> exact h1
  · unfold QueryValidityHelper
    have h2 := hQ.2
    rcases qy with _ | q
    · trivial
    · rcases base with g | ⟨dest, c, l⟩
      · trivial
      · exact h2 q rfl

theorem traversal {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (aparams : List (Option MultiviewAPI.Parameters)) :
    Traverses pcall0 crypto codec aparams := by
  have hctx : ∀ (evt : Event) (qy qy' : Query)
      (ctx ctx' : MultiviewAPI.Context),
      ProofBuilder.TreeOverNatQueryEquiv (@AbstractView.spec P M Nonce) qy qy' →
      ctx.interrupt () = ctx'.interrupt () →
      (∀ pay, ctx.unseal_ pay () = ctx'.unseal_ pay ()) →
      ProofBuilder.TreeOverNatContextEquiv (@AbstractView.spec P M Nonce)
        (MultiviewImplementation.context codec evt qy ctx)
        (MultiviewImplementation.context codec evt qy' ctx') := by
    intro evt qy qy' ctx ctx' hq hi hu
    refine ⟨?_, fun view => ?_⟩
    · unfold MultiviewImplementation.context
      cases evt with
      | message m s => dsimp only; cases codec.dec m <;> rfl
      | _ => rfl
    · have hv := pf_t_viewContext_equivalence_at pcall0 crypto codec
        (ProofBuilder.mapParams Function_.identity aparams) qy qy' ctx
          ctx' view hq hi hu
      have hk : ∀ (q : Query) (c : MultiviewAPI.Context),
          (MultiviewImplementation.context codec evt q c).kctx view =
            { pp := MultiviewImplementation.preprepareContext q view c,
              checkEarlierPrepareCertificate :=
                MultiviewImplementation.checkEarlierPrepareCertificateImpl q
                  view } := by
        intro q c
        unfold MultiviewImplementation.context
        cases evt with
        | message m s => dsimp only; cases codec.dec m <;> rfl
        | _ => rfl
      show AbstractView.ContextEquivalence _ _
      rw [hk, hk]
      exact hv
  refine ⟨Orders.natNat_spec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨fun x y => ⟨fun h c c' hc => ?_, fun h c c' hc => ?_⟩,
      fun x y z ⟨h1, h2⟩ c c' hc => ?_⟩
    · have hc' : AbstractMultiview.UnsealEquivalent c' c :=
          fun pf => (hc pf).symm
      obtain ⟨a, b⟩ := h c' c hc'
      exact ⟨a.symm, fun v => (b v).symm⟩
    · have hc' : AbstractMultiview.UnsealEquivalent c' c :=
          fun pf => (hc pf).symm
      obtain ⟨a, b⟩ := h c' c hc'
      exact ⟨a.symm, fun v => (b v).symm⟩
    · have hr : AbstractMultiview.UnsealEquivalent c' c' := fun _ => rfl
      obtain ⟨a1, b1⟩ := h1 c c' hc
      obtain ⟨a2, b2⟩ := h2 c' c' hr
      exact ⟨a1.trans a2, fun v => (b1 v).trans (b2 v)⟩
  ·
    intro evt ctx qy qy' hq
    exact hctx evt qy qy' ctx ctx hq rfl (fun _ => rfl)
  ·
    intro evt qy qy' hq c c' hc
    have hc' : ∀ pf, c pf () = c' pf () := hc
    have hv : ∀ view, (qy.fn view).nowCommit
        (MultiviewImplementation.unsealImpl qy view c) = (qy'.fn view).nowCommit
          (MultiviewImplementation.unsealImpl qy' view c') := by
      intro view
      exact
        (pf_t_view_queryEquivalenceAt pcall0
          (ProofBuilder.mapParams Function_.identity aparams) crypto codec qy
            qy' view hq).1 _
        _
        (pf_t_unsealImpl_equivalence pcall0 crypto codec
            (ProofBuilder.mapParams Function_.identity aparams) qy qy'
            view c c' hq hc')
    refine ⟨?_, fun view => ?_⟩
    · show MultiviewImplementation.nowCommitHelper codec evt qy c =
        MultiviewImplementation.nowCommitHelper codec evt qy' c'
      unfold MultiviewImplementation.nowCommitHelper
      cases evt with
      | message m s => cases codec.dec m <;> simp only [hv]
      | _ => rfl
    · show ((qy.fn view).nowCommit
        (MultiviewImplementation.unsealImpl qy view c)).isSome =
        ((qy'.fn view).nowCommit
            (MultiviewImplementation.unsealImpl qy' view c')).isSome
      rw [hv]
  ·
    intro evt qy ctx ctx' h
    obtain ⟨hq, h⟩ := h
    subst h
    exact hctx evt qy qy ctx ctx hq rfl (fun _ => rfl)
  ·
    intro st id evt qy qy' hq
    have hr : ∀ u : MultiviewAPI.UnsealQ, qy.nowCommit u = qy'.nowCommit u :=
      fun u => (hq u u (fun _ => rfl)).1
    have he : qy.nowCommit = qy'.nowCommit := funext hr
    unfold AbstractMultiview.spec AbstractMultiview.QueryValid
    simp only [AbstractMultiview.queryValidHelper_old, he]
  ·
    intro st
    exact reachable_state pcall0 crypto codec aparams st
  · intro st id evt qy hpre
    obtain ⟨hI, hq⟩ := hpre
    by_cases hd : id < st.nodes.length ∧ st.nodes[id]!.isSome = true
    · exact reachable_query pcall0 crypto codec aparams st id evt qy hI.1 hq
          hd.1 hd.2 ⟨hI, hq⟩
    · intro node had
      exfalso; apply hd
      obtain ⟨h1, h2, -⟩ := honestNode_iff_get!.1 had
      rw [rn_ast_nodes, rn_semi_nodes_length] at h1
      rw [rn_ast_nodes, rn_semi_nodes_get] at h2
      refine ⟨h1, ?_⟩
      cases hn : st.nodes[id]! with
      | none => rw [hn] at h2; simp at h2
      | some n => rfl
  · exact traversal_transition pcall0 crypto codec aparams
  · intro st tr qy id hpre
    obtain ⟨hI, hQ, hid, hs, hC⟩ := hpre
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let args : NextArgs M P Nonce :=
      { crypto := crypto, cparams := cparams, codec := codec,
        ctx0 := ProofBuilder.treeOverNatContext0 (@AbstractView.spec P M Nonce),
        pcall0 := pcall0, st := st, tr := tr, qy := qy }
    have hI' : Invar' pcall0 codec st := hI.1
    have hCS : TkCtx args := hC
    have hQV : QueryValidity args :=
        pf_t_queryValidity pcall0 crypto codec cparams st tr qy hQ
    have hsn := simplify_next args hI'.1 hQV
    have hinv' : Invar' pcall0 codec (next args) := by
      rw [simplify_next' args hI'.1 hQV]; exact simple_invar_next args hI' hQV
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have hget : st.nodes[id]!.get hs = n := by simp [hn]
    have hget' : st.nodes[id]!.get! = n := by simp [hn]
    let V := ProofBuilder.treeOverNatVertex MultiviewImplementation.pp
        (@AbstractView.spec P M Nonce)
    obtain ⟨base, abs⟩ := tr
    have hst : ProofBuilder.next V.Tickp (V.extra' crypto codec pcall0)
        (V.node' crypto codec pcall0) st
        { base := ProofBuilder.restrictTransition
            MultiviewImplementation.context crypto codec
            V.ctx0 qy base, abs := abs } = next args := hsn.2
    rcases base with g | ⟨dest, c, l⟩
    · dsimp only
      rw [hst]
      exact pf_t_interpretNode_nodes codec st (next args)
        (gs_next_global_nodes args g rfl) id _
    · dsimp only
      have R := reachable_node_next_local args id hI' hQV hinv' dest c l rfl
        ⟨hid, hs⟩ hI.2 (fun hd0 => tkCtx_gate args hCS dest c l rfl hd0)
      have hnode :
            (next args).nodes[id]! = some ((V.node' crypto codec pcall0) st
            { base := ProofBuilder.restrictTransition
                MultiviewImplementation.context crypto
                codec V.ctx0 qy (.local_ dest c l), abs := abs } id n) := by
        rw [← hst]
        unfold ProofBuilder.next
        simp only
        exact pf_t_nextNodes_some   _ _ _ id n hn
      rw [hst, hget]
      dsimp only at R
      rw [hnode, Option.get!_some, hget'] at R
      exact R
  · intro atask st tr qy
    exact reachable_task_top
      { crypto := crypto, cparams := ProofBuilder.mapParams
          Function_.identity aparams,
        codec := codec,
        ctx0 := ProofBuilder.treeOverNatContext0 (@AbstractView.spec P M Nonce),
        pcall0 := pcall0, st := st, tr := tr, qy := qy } atask rfl

  ·
    intro st tr qy hpre
    obtain ⟨hI, hQ, hC⟩ := hpre
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let args : NextArgs M P Nonce :=
      { crypto := crypto, cparams := cparams, codec := codec,
        ctx0 := ProofBuilder.treeOverNatContext0 (@AbstractView.spec P M Nonce),
        pcall0 := pcall0, st := st, tr := tr, qy := qy }
    have hI' : Invar' pcall0 codec st := hI.1
    have hCS : TkCtx args := hC
    have hQV : QueryValidity args :=
        pf_t_queryValidity pcall0 crypto codec cparams st tr qy hQ
    have hBV := mv_wrap_base args hQV
    simp only at hBV
    simp only [ProofBuilder.ContextStepAt, ProofBuilder.treeOverNatContextStep,
      AbstractView.contextStep, ProofBuilder.TreeOverNatContextStepAt,
      JoinNetwork.transitionAt]
    intro key hk
    have hBV' : JoinNetwork.baseTransitionAt codec
        (ProofBuilder.wrapTransition crypto codec
          { iter := [], kctx := ProofBuilder.overNatContext0 AbstractView.spec }
          st (ProofBuilder.restrictTransition MultiviewImplementation.context
            crypto codec (ProofBuilder.treeOverNatVertex
              MultiviewImplementation.pp AbstractView.spec).ctx0 qy tr.base))
          key =
        baseV crypto codec tr.base
          (ProofBuilder.treeOverNatContext0 (@AbstractView.spec P M Nonce)) qy
          key := hBV key
    rw [hBV']
    unfold AbstractView.ContextStep
    split
    next dest vctx l' hb =>
      rintro ⟨node, hnode⟩
      obtain ⟨hdl, hds, -⟩ := honestNode_iff_get!.1 hnode
      have hvin : ViewsInNodes st.nodes key := (hI'.1 key).2.1
      rw [mv_nodesOverNat_length] at hdl
      rw [mv_nodesOverNat_bang st.nodes key hvin dest, Option.isSome_map] at hds
      obtain ⟨dest0, trctx, l, hloc⟩ : ∃ d c l, tr.base = .local_ d c l := by
        rcases h : tr.base with g | ⟨d, c, l⟩
        · exfalso; rw [h] at hb; simp [baseV] at hb
        · exact ⟨d, c, l, rfl⟩
      have hb0 := hb
      rw [hloc] at hb0
      simp only [baseV] at hb0
      obtain ⟨c', l'', e⟩ := mv_base_at_dest codec _ key dest vctx l' hb0
      have e1 : dest0 = dest := by injection e
      subst dest0
      have hq1 := hQV.1
      rw [show args.tr.base = .local_ dest trctx l from hloc] at hq1
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (hq1.mp ⟨hdl, hds⟩)
      obtain ⟨hk', hstep⟩ :=
          viewContext_step args key hI' hI.2.1 hQV dest trctx l hloc hdl hds q
          hq (fun h0 => by
            subst h0
            exact viewZeroContextOk_from_abstract args hI' dest trctx l hloc
              (tkCtx_gate args hCS dest trctx l hloc ⟨hdl, hds⟩))
      simp only [rn_transitionV_base] at hstep
      have hb'' : baseV args.crypto args.codec args.tr.base args.ctx0 args.qy
          key = .local_ dest vctx l' := hb
      rw [hb''] at hstep
      obtain ⟨hve, hvn⟩ := hstep
      have hpv : (Dafny.IMap.get st.extra key hk).params.view = key :=
          (hI'.1 key).2.2
      exact ⟨by rw [hpv]; exact hvn, hve⟩
    · trivial
theorem param_refinement {M P Nonce : Type}
    (aparams : List (Option MultiviewAPI.Parameters))
    (h1 : (proof (M := M) (P := P) (Nonce := Nonce)).aspec.ParamsOk aparams) :
    (proof (M := M) (P := P) (Nonce := Nonce)).cspec.ParamsOk
      (ProofBuilder.mapParams (proof (M := M) (P := P) (Nonce := Nonce)).prog.pp
        aparams) := by
  show ProofBuilder.TreeOverNatParamsOk
    (ProofBuilder.Params.Agree ViewAPI.Parameters.toPublicParameters)
    MultiviewImplementation.pp
      (ProofBuilder.mapParams Function_.identity aparams)
  intro k
  obtain ⟨pub, hpub⟩ := h1
  refine ⟨⟨pub.leader0, pub.duration0, k⟩, fun i q hq => ?_⟩
  obtain ⟨a, ha, rfl⟩ :=
    (ProofBuilder.Params.honestNode_computeParams_identity _ _ aparams i q).1 hq
  have h := hpub i a ha
  exact ViewAPI.PublicParameters.ext
    (congrArg MultiviewAPI.PublicParameters.leader0 h)
    (congrArg MultiviewAPI.PublicParameters.duration0 h) rfl

theorem proof_ok {M P Nonce : Type} [DecidableEq (Message M)] :
    ProofBuilder.EdgeOk (proof (M := M) (P := P) (Nonce := Nonce)) := by
  intro pcall crypto addr codec params _
  exact ⟨param_refinement params, traversal pcall crypto codec params⟩

theorem proof_from {M P Nonce : Type} [DecidableEq (Message M)] :
    ProofBuilderImplementation.EdgeFrom ProofBuilder.Params.UI
      (fun dir => ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.UI dir)
          MultiviewImplementation.pp)
      (proof (M := M) (P := P) (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ _ => trivial, fun _ _ h => MultiviewImplementation.pp_ui h⟩

end MultiviewRestriction
