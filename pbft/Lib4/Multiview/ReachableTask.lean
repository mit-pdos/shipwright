import Lib4.Multiview.Task

open Runtime (NodeID Time)
open ProtocolDefinitions (View)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace MultiviewRestriction

theorem rt_a_first_dormant_facts (nodes : List (Option Node))
    (hE : ExistsDormantView nodes)
    (hpos : pickFirstDormantView nodes 0 (anyDormantView nodes) > 0) :
    DormantView nodes (pickFirstDormantView nodes 0 (anyDormantView nodes)) ∧
    ¬ DormantView nodes
      (pickFirstDormantView nodes 0 (anyDormantView nodes) - 1) := by
  have hs := pickFirstDormantView_spec nodes 0 (anyDormantView nodes)
  have hdb := tk_anyDormantView_dormant nodes hE
  generalize pickFirstDormantView nodes 0 (anyDormantView nodes) =
      r at hs hpos ⊢
  generalize anyDormantView nodes = b at hs hdb
  unfold FirstDormantView at hs
  unfold View at *
  split_ifs at hs with g1 g2 g3
  · omega
  · omega
  · obtain ⟨-, -, hnone, hd⟩ := hs
    exact ⟨hd, hnone (r - 1) ⟨Nat.zero_le _, Nat.sub_lt hpos Nat.one_pos⟩⟩
  · obtain ⟨-, hrb, hnone, -⟩ := hs
    have : r = b := by omega
    subst this
    exact ⟨hdb, hnone (r - 1) ⟨Nat.zero_le _, Nat.sub_lt hpos Nat.one_pos⟩⟩

theorem rt_a_majoritySent_some (nodes : List (Option AbstractView.Node))
    (h : AbstractView.MajoritySent nodes) :
    ∃ i, i < nodes.length ∧ nodes[i]!.isSome = true ∧
      nodes[i]!.get!.vcsent = true := by
  unfold AbstractView.MajoritySent Quorum.majority at h
  have hpos : Partition.count (AbstractView.nodesSent nodes) > 0 := by
    simp only [decide_eq_true_eq] at h; omega
  obtain ⟨i, hi, hv⟩ := (Partition.count1 _).1 hpos
  have hi' : i < nodes.length := by simpa [AbstractView.nodesSent] using hi
  refine ⟨i, hi', ?_⟩
  simp only [AbstractView.nodesSent, Dafny.Seq.getElem_gen, Fin.getElem_fin,
    Bool.and_eq_true] at hv
  rw [getElem!_pos nodes i hi']
  exact hv

theorem rt_a_some_started_prev {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h1 : Invar' pcall0 codec st) (pview : View)
    (hd : DormantView st.nodes (pview + 2))
    (hnd : ¬ DormantView st.nodes (pview + 1)) : AbstractView.SomeNodeStarted
      (ProofBuilder.nodesOverNat st.nodes pview) := by
  have hns : ¬ NoNodesStartedView st.nodes (pview + 1) := by
    intro hn; apply hnd
    intro v hv
    rcases Nat.lt_or_ge v (pview + 2) with h | h
    · have : v = pview + 1 := by unfold View at *; omega
      subst this; exact hn
    · exact hd v h
  simp only [NoNodesStartedView, NodeDormantInView, not_forall,
    Bool.not_eq_true, Option.isNone_eq_false_iff] at hns
  obtain ⟨id, ⟨hid, hs, hm⟩, hvp⟩ := hns
  obtain ⟨hmp, hnp, -⟩ := h1.1 pview
  obtain ⟨hmc, hnc, -⟩ := h1.1 (pview + 1)
  have hI := h1.2.2.2 pview hmp hmc
  have hN2 := hI.2.2.2.2.2.2 id
  obtain ⟨hl1, hg1⟩ := rn_over_nat_get st.nodes pview hnp id ⟨hid, hs⟩
  obtain ⟨hl2, hg2⟩ := rn_over_nat_get st.nodes (pview + 1) hnc id ⟨hid, hs⟩
  have hmaj := (hN2 ⟨hl1, hl2, by rw [hg1]; rfl, by rw [hg2]; rfl⟩).2.2.1
    (by rw [hg2, Option.get!_some]; exact hvp)
  obtain ⟨idp, hip, hsp, hvc⟩ := rt_a_majoritySent_some _ hmaj.2.2.1
  have hN1 := hI.1.2.2.2.2.2.2 idp ⟨hip, hsp⟩
  exact (AbstractView.someNodeStarted_iff _).2 ⟨idp, hip, hsp, hN1.2.1 hvc⟩

theorem rt_a_interrupt_send (qy : Query) (ctx : MultiviewAPI.Context)
    (pview : View) (hres : ((qy.fn pview).checkSendableNewViewMessage
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy pview)
      (ViewAPI.checkViewProof
          (MultiviewImplementation.unsealImpl qy pview ctx.unseal_)) ()).isSome
      = true) :
    match (rnKctx qy ctx (pview + 1)).pp.interrupt () with
    | .send .. => True
    | .noop => False := by
  simp only [rnKctx, MultiviewImplementation.preprepareContext,
    MultiviewImplementation.interruptImpl, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel,
    MultiviewImplementation.checkViewProofImpl]
  simp only [hres, ↓reduceIte]

theorem rt_aNext_extra_view_send {M P Nonce : Type} (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (node : Node)
    (extra : AbstractView.ExtraState P)
    (view : View) (d : Nat) (vctx : ViewAPI.Context) (hb :
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy view).base =
      .local_ d vctx .interrupt) (hsend : extra.send = none)
    (hpv : extra.params.view = view)
    (hd : d = ProtocolDefinitions.leader extra.params.leader0
        args.st.nodes.length view)
    (hl : d < args.st.nodes.length ∧ args.st.nodes[d]!.isSome = true)
    (hi : match vctx.pp.interrupt () with | .send .. => True | .noop => False) :
    (nextExtraView args ctx qy args.st.nodes node extra view).send.isSome =
      true := by
  unfold nextExtraView AbstractView.nextExtra
  simp only [hb]
  generalize hstv :
    proxy (args.pcall0 (JoinProgram.codecAt args.codec view)) args.st extra
    args.st.nodes node view = stv
  generalize htrv : transitionV args.crypto args.codec args.tr args.ctx0 args.qy
      view = trv at hb
  have hex : stv.extra = extra := by rw [← hstv]; rfl
  have hsz : stv.size = args.st.nodes.length := by rw [← hstv]; rfl
  have hlo : stv.leaderok = true := by
    rw [← hstv]; simp only [proxy, ← hd, hl, decide_true, Bool.true_and]
  have hhon : AbstractView.HonestSendTransitionOk stv trv := by
    unfold AbstractView.HonestSendTransitionOk
    rw [hb]
    refine ⟨?_, hlo, by rw [hex, hsend]; rfl, hi⟩
    simp only [AbstractView.leader, hex, hsz, hpv]; exact hd
  have hok : stv.node.vproof.isNone = true →
      (AbstractView.nextNodeViewProof
        (args.pcall0 (JoinProgram.codecAt args.codec view))
        args.crypto (JoinProgram.codecAt args.codec view) stv trv).isSome =
          true := by
    intro hn
    have hwake : AbstractView.InterruptWakeTransitionOk stv trv := by
      unfold AbstractView.InterruptWakeTransitionOk
      rw [hb]
      exact ⟨by rw [hsz]; exact hl.1, hn, hi⟩
    unfold AbstractView.nextNodeViewProof
    have hn' : ¬ (stv.node.vproof.isSome = true) := by simp_all
    simp only [hn', ↓reduceIte, hb, hwake]
    simp only [reduceCtorEq, ↓reduceIte]
    revert hi
    rcases vctx.pp.interrupt () with _ | _ <;> simp
  split_ifs
  unfold AbstractView.nextSend
  simp only [hex, hsend, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, hhon, hb]
  revert hi
  rcases vctx.pp.interrupt () with _ | _ <;> simp

theorem leader_send_next_view {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (pview : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (MultiviewRestriction.next args))
    (hP : PartialInvar args.pcall0 args.codec args.st) (hCS : TkCtx args)
    (h6 : args.st.stable = true)
    (h7 : match atask with | .terminationF _ => True)
    (h8 : pview > 0)
    (h9 : Dafny.IMap.Mem args.st.extra (pview+1))
    (h10 : CommittingViewAboutToStart args.st (pview+1))
    (h11 :
      let brtr :=
        ProofBuilder.restrictTransition MultiviewImplementation.context
        args.crypto args.codec args.ctx0 args.qy args.tr.base
      let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
        { base := brtr, abs := args.tr.abs }
      let cleader := ProtocolDefinitions.leader
        (Dafny.IMap.get args.st.extra (pview+1) h9).params.leader0
          args.st.nodes.length (pview+1)

      ProofBuilder.Fair TickOk
        (Fair args.pcall0 args.cparams args.ctx0 args.qy args.crypto args.codec)
        (.extraF (pview, .terminateF cleader)) args.st rtr)
    (h12 :
      let st' := MultiviewRestriction.next args

      let bound : View := anyDormantView args.st.nodes
      let bound' : View := anyDormantView st'.nodes

      let dview : View := pickFirstDormantView args.st.nodes 0 bound
      let dview' : View := pickFirstDormantView st'.nodes 0 bound'

      dview' = dview ∧
      dview = pview+2)
    (h13 :
      let apcall := interpretPrivateCall args.pcall0
      let ast := ProofBuilder.semiInterpretStateExtra args.codec
        (interpretExtra args.pcall0) interpretNode args.st
      let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
          (AbstractMultiview.ExtraTransition (Private P)) :=
        { base := args.tr.base,
          abs := interpretTransition args.pcall0 args.cparams args.crypto
            args.codec args.st args.tr args.qy }

      AbstractMultiview.TerminationEnabled ast atr atask ∧
      ¬ AbstractMultiview.Fair (apcall args.codec) args.crypto args.codec
          atask ast atr) :
    ∃ h : Dafny.IMap.Mem (MultiviewRestriction.next args).extra (pview+1),
      (Dafny.IMap.get (MultiviewRestriction.next args).extra (pview+1)
          h).send.isSome = true := by
  obtain ⟨hcm, -, hpm, -, -, -, hsendn, hcl, -, -, -⟩ := h10
  obtain ⟨-, hdv⟩ := h12
  obtain ⟨hTE0, -⟩ := h13
  have h0 : Dafny.IMap.Mem args.st.extra 0 := (h1.1 0).1
  have hpi : PartialInvar args.pcall0 args.codec args.st := hP
  obtain ⟨hdd, hnd⟩ := rt_a_first_dormant_facts args.st.nodes h1.2.1 (by
    have : pickFirstDormantView args.st.nodes 0 (anyDormantView args.st.nodes) =
        pview + 2 := hdv
    rw [this]; exact Nat.succ_pos _)
  have hdv' :
      pickFirstDormantView args.st.nodes 0 (anyDormantView args.st.nodes) =
      pview + 2 := hdv
  rw [hdv'] at hdd hnd
  have hsome :=
      rt_a_some_started_prev args.pcall0 args.codec args.st h1 pview hdd hnd
  obtain ⟨hmp, hnp, hpp⟩ := h1.1 pview
  obtain ⟨hmc, hnc, hpc⟩ := h1.1 (pview + 1)
  have hpc' : (Dafny.IMap.get args.st.extra (pview + 1) h9).params.view =
      pview + 1 := hpc
  have hcl' : ProtocolDefinitions.leader
      (Dafny.IMap.get args.st.extra (pview + 1) h9).params.leader0
      args.st.nodes.length (pview + 1) < args.st.nodes.length ∧
      args.st.nodes[ProtocolDefinitions.leader
        (Dafny.IMap.get args.st.extra (pview + 1) h9).params.leader0
          args.st.nodes.length (pview + 1)]!.isSome = true := hcl
  have hsendn' :
      (Dafny.IMap.get args.st.extra (pview + 1) h9).send.isNone = true := hsendn
  generalize hcdef : ProtocolDefinitions.leader
    (Dafny.IMap.get args.st.extra (pview + 1) h9).params.leader0
      args.st.nodes.length (pview + 1)
    = cl at h11 hcl'
  simp only [ProofBuilder.Fair, Fair, FairHelper, hmp, dite_true,
    AbstractView.spec, AbstractView.Fair, AbstractView.fairHelper_old] at h11
  obtain ⟨hlen0, hget0⟩ := rn_over_nat_get args.st.nodes pview hnp cl hcl'
  have hI := h1.2.2.2 pview hmp hmc
  have hnv :
      ¬ (ProofBuilder.nodesOverNat args.st.nodes pview)[cl]!.get!.nvrecv =
      true := by
    have := hI.2.2.2.2.2.1
    simp only [mv_nodesOverNat_length] at this
    have e : (Dafny.IMap.get args.st.extra (pview + 1) hmc) =
      (Dafny.IMap.get args.st.extra (pview + 1) h9) := rfl
    rw [e, hcdef] at this
    exact this ⟨hcl'.1, by rw [hget0]; rfl, hsendn'⟩
  have hPre := And.intro hlen0 (And.intro
    (show (ProofBuilder.nodesOverNat args.st.nodes pview)[cl]!.isSome =
        true by rw [hget0]; rfl)
    (And.intro hnv (And.intro hsome h6)))
  have hBV : baseV args.crypto args.codec args.tr.base args.ctx0 args.qy pview =
      JoinNetwork.baseTransitionAt args.codec (ProofBuilder.restrictTransition
        MultiviewImplementation.context args.crypto args.codec args.ctx0
          args.qy args.tr.base)
        pview := by
    rcases args.tr.base with g | ⟨d, c, l⟩
    · simp
          [baseV, ProofBuilder.restrictTransition, JoinNetwork.baseTransitionAt]
    · rcases args.qy with _ | q <;> rfl
  generalize hB :
    JoinNetwork.baseTransitionAt args.codec (ProofBuilder.restrictTransition
    MultiviewImplementation.context args.crypto args.codec args.ctx0 args.qy
      args.tr.base) pview = B
    at h11 hBV
  rcases B with g | ⟨d', c', l'⟩
  · exact False.elim (h11 hPre)
  have hBV' := hBV
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · rw [hb] at hBV'; simp [baseV] at hBV'
  have hd' : d' = dest := by
    rw [hb] at hBV'
    obtain ⟨c'', l'', e⟩ := mv_base_at_dest args.codec _ pview d' c' l' hBV'
    injection e with e1
    exact e1.symm
  subst hd'
  have hP10 : d' < (ProofBuilder.nodesOverNat args.st.nodes pview).length ∧
      (ProofBuilder.nodesOverNat args.st.nodes pview)[d']!.isSome = true →
      AbstractView.ValidContextExtra (Dafny.IMap.get args.st.extra pview hmp)
        c'.pp.unseal_ ∧
      AbstractView.ValidContextNodes
        (args.pcall0 (JoinProgram.codecAt args.codec pview))
        (Dafny.IMap.get args.st.extra pview hmp).priv
        (ProofBuilder.nodesOverNat args.st.nodes pview)
        c'.pp.unseal_ c'.checkEarlierPrepareCertificate
        (Dafny.IMap.get args.st.extra pview hmp).params.view := by
    intro ⟨hl, hs⟩
    have hdl :
        d' < args.st.nodes.length := by rwa [mv_nodesOverNat_length] at hl
    have hds : args.st.nodes[d']!.isSome = true := by
      rw [mv_nodesOverNat_bang _ _ hnp, Option.isSome_map] at hs; exact hs
    obtain ⟨q, hq⟩ := rn_query_some args h2 d' ctx l hb ⟨hdl, hds⟩
    have hz : pview = 0 → ViewZeroContextOk args :=
        fun h0 => absurd h0 (Nat.pos_iff_ne_zero.mp h8)
    obtain ⟨hh, hM⟩ :=
        viewContext_step args pview h1 hpi.1 h2 d' ctx l hb hdl hds q hq hz
    have e : (transitionV args.crypto args.codec args.tr args.ctx0
        args.qy pview).base =
        .local_ d' c' l' := by rw [rn_transitionV_base]; exact hBV
    simp only [e] at hM
    have hpp' : (Dafny.IMap.get args.st.extra pview hmp).params.view = pview :=
        hpp
    rw [hpp']; exact hM
  have hconc := h11 hPre
  rcases l' with _ | t | ⟨cr, src, msg, ps⟩
  · exact hconc.elim
  · exact hconc.elim
  obtain ⟨hdd, hnvr⟩ := hconc
  subst hdd
  obtain ⟨q, hq⟩ := rn_query_some args h2 d' ctx l hb hcl'
  rw [hb, hq] at hBV
  cases l with
  | interrupt =>
    rw [rn_baseV_interrupt] at hBV
    split_ifs at hBV
    injection hBV with _ _ e; cases e
  | timeout t =>
    rw [rn_baseV_timeout] at hBV
    injection hBV with _ _ e; cases e
  | message cr0 src0 msg0 ps0 =>
  rcases hdc : args.codec.dec msg0 with _ | ⟨mv, vm⟩
  · rw [rn_baseV_message_none _ _ _ _ _ _ _ _ _ _ hdc] at hBV; cases hBV
  rw [rn_baseV_message _ _ _ _ _ _ _ _ _ _ mv vm hdc] at hBV
  split_ifs at hBV with hx1 hx2
  swap
  · injection hBV with _ _ e; cases e
  injection hBV with _ e2 e3
  injection e3 with e4 e5 e6 e7
  subst e2 e4 e5 e6 e7 hx1
  have hqyp := h2.2.1
  simp only [QueryValidityHelper, hq, hb] at hqyp
  obtain ⟨hk, hQV⟩ := mvf8_queryValid_at args.pcall0 args.crypto args.cparams
    args.codec args.st d'
    _ q hqyp pview
  have hCS :=
    ((hQV.1 _ (honestNode_iff_get!.2 ⟨hlen0, by rw [hget0]; rfl, rfl⟩)).2.2.2
    (MultiviewImplementation.checkEarlierPrepareCertificateImpl q pview)
    (MultiviewImplementation.unsealImpl q pview ctx.unseal_) (fun _ => none)).1
  have hev : JoinProgram.eventFor pview args.codec.dec
      (EnumeratedNetwork.transitionEvent args.crypto
        (EnumeratedNetwork.Transition.local_ d' ctx
            (EnumeratedNetwork.LocalTransition.message cr0 src0 msg0 ps0))) =
      EnumeratedNetwork.transitionEvent args.crypto
        (EnumeratedNetwork.Transition.local_ d' (rnKctx q ctx pview)
          (EnumeratedNetwork.LocalTransition.message cr0 src0 msg0 ps0)) := by
    simp [JoinProgram.eventFor, EnumeratedNetwork.transitionEvent, hdc]
  rw [hev] at hCS
  have hres := hCS.2 hnvr
  obtain ⟨hx', hex⟩ := rn_nextExtra_at args (pview + 1) h9 d' ctx _ hb hcl' q hq
  refine ⟨hx', ?_⟩
  rw [hex]
  have htrv : (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
      (pview + 1)).base = .local_ d' (rnKctx q ctx (pview + 1)) .interrupt := by
    rw [rn_transitionV_base, hb, hq, rn_baseV_message _ _ _ _ _ _ _ _ _
        _ pview vm hdc]
    simp
  exact rt_aNext_extra_view_send args ctx q _ _ (pview + 1) d' _ htrv
    (Option.isNone_iff_eq_none.mp hsendn') hpc' hcdef.symm hcl'
      (rt_a_interrupt_send q ctx pview hres)

theorem rt_aNext_node_local_start {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (hn : st.node.vproof.isNone = true)
    (hs : (AbstractView.nextNodeLocal pcall crypto codec st tr).vproof.isSome =
        true) : (AbstractView.nextNodeLocal pcall crypto codec st tr).start =
      st.node.time := by
  have hn' : st.node.vproof = none := Option.isNone_iff_eq_none.mp hn
  revert hs
  obtain ⟨base, abs⟩ := tr
  cases base with
  | local_ d c l =>
    cases l <;> simp [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      apply_ite AbstractView.Node.vproof, apply_ite AbstractView.Node.start,
        hn'] <;>
      (repeat' (first | split | intro)) <;> simp_all
  | global g =>
    simp [AbstractView.nextNodeLocal, hn']
    (repeat' (first | split | intro)) <;> simp_all

theorem rt_a_baseV_not_timeout {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (ctx0 : Context) (qy : Query) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hl : ∀ t, l ≠ .timeout t) (view : View) (d : Nat)
    (c : ViewAPI.Context) (l'' : EnumeratedNetwork.LocalTransition Nonce)
    (h : baseV crypto codec (.local_ dest ctx l) ctx0 (some qy) view =
        .local_ d c l'') : ∀ t, l'' ≠ .timeout t := by
  intro t ht
  subst ht
  cases l with
  | timeout t' => exact hl t' rfl
  | interrupt =>
    rw [rn_baseV_interrupt] at h
    split_ifs at h
    · injection h with _ _ e; cases e
  | message cr src msg ps =>
    rcases hdc : codec.dec msg with _ | ⟨mv, vm⟩
    · rw [rn_baseV_message_none _ _ _ _ _ _ _ _ _ _ hdc] at h; cases h
    · rw [rn_baseV_message _ _ _ _ _ _ _ _ _ _ mv vm hdc] at h
      split_ifs at h
      · injection h with _ _ e; cases e
      · injection h with _ _ e; cases e

theorem rt_a_node_view_step {M P Nonce : Type} (args : NextArgs M P Nonce)
    (extra : AbstractView.ExtraState P) (ctx : MultiviewAPI.Context)
    (qy : Query) (node : Node) (view : View) (hm : Dafny.IMap.Mem node view)
    (dest : Nat) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) (hqy : args.qy = some qy)
    (hl : ∀ t, l ≠ .timeout t) :
    (nextNodeView args extra ctx qy node view).time = (node view).get!.time ∧
    ((node view).get!.vproof.isSome = true →
      (nextNodeView args extra ctx qy node view).vproof =
        (node view).get!.vproof ∧
      (nextNodeView args extra ctx qy node view).start =
        (node view).get!.start) ∧ ((node view).get!.vproof.isNone = true →
      (nextNodeView args extra ctx qy node view).vproof.isSome = true →
      (nextNodeView args extra ctx qy node view).start =
        (node view).get!.time) := by
  unfold nextNodeView
  extract_lets vcodec stv trv vnodes
  have e : stv.node = (node view).get! := by simp [stv, proxy, hm]
  split
  next d c l'' hb =>
    have hb' : baseV args.crypto args.codec (.local_ dest ctx l) args.ctx0
        (some qy) view = .local_ d c l'' := by
      have : trv.base = _ := hb
      simp only [trv, transitionV, hloc, hqy] at this; exact this
    have hl'' := rt_a_baseV_not_timeout _ _ _ _ _ _ _ hl view d c l'' hb'
    have ht := mv_nextNodeLocal_time (args.pcall0 vcodec) args.crypto vcodec
        stv trv d c l'' hb
    rw [← e]
    refine ⟨?_, fun hv => ?_, fun hn hs => ?_⟩
    · rw [ht]; cases l'' with
      | timeout t => exact absurd rfl (hl'' t)
      | _ => rfl
    · exact pi_nextNodeLocal_vproof_keep (args.pcall0 vcodec)
        args.crypto vcodec stv trv hv
    · exact rt_aNext_node_local_start (args.pcall0 vcodec)
        args.crypto vcodec stv trv hn hs
  · rw [e]
    exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun hn hs => by simp_all⟩

theorem rt_aNext_extra_view_params {M P Nonce : Type}
    (args : NextArgs M P Nonce) (ctx : MultiviewAPI.Context) (qy : Query)
    (nodes : List (Option Node)) (node : Node)
    (extra : AbstractView.ExtraState P) (view : View) :
    (nextExtraView args ctx qy nodes node extra view).params =
      extra.params := by
  unfold nextExtraView AbstractView.nextExtra
  rcases h : (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
      view).base with
    g | ⟨d, c, l⟩ <;> simp only [h] <;> rfl

theorem committingViewAboutToStart_dormant_stable {M P Nonce : Type}
    (args : NextArgs M P Nonce) (atask : AbstractMultiview.Task) (cview : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (h4 : PartialInvar args.pcall0 args.codec args.st)
    (h5 : PartialInvar args.pcall0 args.codec (next args))
    (h6 : args.st.stable = true) (h7 : CommittingViewAboutToStart args.st cview)
    (h8 : SyncOk (next args)) :
    let st' := next args

    let bound : View := anyDormantView args.st.nodes
    let bound' : View := anyDormantView st'.nodes

    let dview : View := pickFirstDormantView args.st.nodes 0 bound
    let dview' : View := pickFirstDormantView st'.nodes 0 bound'

    cview+1 = dview
    →
    dview' = dview := by
  intro st' bound bound' dview dview' hcd
  have hdorm := tk_anyDormantView_dormant args.st.nodes h1.2.1
  by_cases hc : FirstDormantViewChanges args
  swap
  · exact next_firstDormantView_stable args h1 h3 h2 hdorm hc
  exfalso
  obtain ⟨hcm, hcpos, hpm, hDelay, -, -, -, -, hNTO, -, -⟩ := h7
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · simp [FirstDormantViewChanges, hb] at hc
  simp only [FirstDormantViewChanges, hb] at hc
  obtain ⟨hd, hs, hm, hm', hvn, hvs, hl⟩ := hc
  have hD :
      pickFirstDormantView args.st.nodes 0 (anyDormantView args.st.nodes) =
      cview + 1 := hcd.symm
  rw [hD] at hm hm' hvn hvs
  have hl' : ∀ t, l ≠ .timeout t := by intro t ht; subst ht; exact hl
  obtain ⟨qy, hqy⟩ := rn_query_some args h2 dest ctx l hb ⟨hd, hs⟩
  have hnodes' := rn_next_local_nodes args dest ctx l hb ⟨hd, hs⟩ qy hqy
  obtain ⟨htime', hdelay', hstable'⟩ := rn_next_local_time args dest ctx l hb
  have hlen' :
      (next args).nodes.length = args.st.nodes.length := by rw [hnodes']; simp
  obtain ⟨hmc', hnc', hpc'⟩ := h3.1 cview
  obtain ⟨hmd', hnd', hpd'⟩ := h3.1 (cview + 1)
  obtain ⟨-, hnc, hpc⟩ := h1.1 cview
  have hI := (h3.2.2.2 cview hmc' hmd').2.2.2.2.2.2 dest
  have hds' : (next args).nodes[dest]!.isSome = true := by
    rw [hnodes', getElem!_pos _ dest (by simpa using hd)]; simp
  have hb1 := mv_nodesOverNat_bang (next args).nodes cview hnc' dest
  have hb2 := mv_nodesOverNat_bang (next args).nodes (cview + 1) hnd' dest
  have hmaj := (hI ⟨by rw [mv_nodesOverNat_length, hlen']; exact hd,
    by rw [mv_nodesOverNat_length, hlen']; exact hd,
    by rw [hb1, Option.isSome_map]; exact hds', by
        rw [hb2, Option.isSome_map]; exact hds'⟩).2.2.1
  have hvp2 : ((ProofBuilder.nodesOverNat (next args).nodes
      (cview + 1))[dest]!.get!).vproof.isSome = true := by
    rw [(rn_over_nat_get _ _ hnd' dest ⟨by rw [hlen']; exact hd, hds'⟩).2]
    exact hvs
  have hmaj2 := (hmaj hvp2).2.2.1
  obtain ⟨i, hi, his, hiv⟩ := rt_a_majoritySent_some _ hmaj2
  have hnto := (h5.1 cview hmc').2 i ⟨hi, his⟩
  have hnto' := hnto.2.2.2.2.2 hiv
  simp only [AbstractView.NoNodesTimedOut, not_forall, not_not] at hnto'
  obtain ⟨id0, hto⟩ := hnto'
  obtain ⟨hx', hex⟩ :=
      rn_nextExtra_at args cview hcm dest ctx l hb ⟨hd, hs⟩ qy hqy
  have hpar : (Dafny.IMap.get (next args).extra cview hmc').params =
      (Dafny.IMap.get args.st.extra cview hcm).params := by
    have : Dafny.IMap.get (next args).extra cview hmc' =
        Dafny.IMap.get (next args).extra cview hx' :=
      rfl
    rw [this, hex, rt_aNext_extra_view_params]
  have hNTO' :=
      (convert_noNodesTimedOut args.st.time _ args.st.nodes cview hnc).1 hNTO
  apply hNTO' id0
  rw [AbstractView.nodeTimedOut_iff]
  obtain ⟨hid0, hs0, hvp0, hlt0⟩ :=
      (AbstractView.nodeTimedOut_iff _ _ _ _).1 hto
  rw [hpar, htime'] at hlt0
  rw [mv_nodesOverNat_length, hlen'] at hlt0 hid0
  have hid0' : id0 < args.st.nodes.length := hid0
  have hb0' := mv_nodesOverNat_bang (next args).nodes cview hnc' id0
  have hb0 := mv_nodesOverNat_bang args.st.nodes cview hnc id0
  by_cases hid : id0 = dest
  · subst hid
    have hnm : Dafny.IMap.Mem args.st.nodes[id0]!.get! cview := hnc id0 ⟨hd, hs⟩
    have hN' : (next args).nodes[id0]! =
        some (nextNode args ctx qy args.st.nodes[id0]!.get!) := by
      rw [hnodes', getElem!_pos _ id0 (by simpa using hd)]; simp
    have hN'' : ((next args).nodes[id0]!.get! cview).get! =
        nextNodeView args (Dafny.IMap.get args.st.extra cview hcm) ctx qy
          args.st.nodes[id0]!.get! cview := by
      rw [hN', Option.get!_some, rn_nextNode_mem_of args ctx qy _ cview hcm hnm,
          Option.get!_some]
    have hv' : (ProofBuilder.nodesOverNat (next args).nodes cview)[id0]!.get! =
        nextNodeView args (Dafny.IMap.get args.st.extra cview hcm) ctx qy
          args.st.nodes[id0]!.get! cview := by
      rw [(rn_over_nat_get _ _ hnc' id0 ⟨by rw [hlen']; exact hd, hds'⟩).2,
          Option.get!_some, hN'']
    have hv : (ProofBuilder.nodesOverNat args.st.nodes cview)[id0]! =
        some (args.st.nodes[id0]!.get! cview).get! :=
          (rn_over_nat_get _ _ hnc id0 ⟨hd, hs⟩).2
    rw [hv'] at hvp0 hlt0
    obtain ⟨ht, hkeep, hstart⟩ :=
      rt_a_node_view_step args (Dafny.IMap.get args.st.extra cview hcm)
      ctx qy args.st.nodes[id0]!.get! cview hnm id0 l hb hqy hl'
    by_cases hv0 : (args.st.nodes[id0]!.get! cview).get!.vproof.isSome = true
    · obtain ⟨-, hst⟩ := hkeep hv0
      refine
          ⟨by rw [mv_nodesOverNat_length]; exact hd, by
               rw [hv]; rfl, by rw [hv]; exact hv0, ?_⟩
      rw [hv, Option.get!_some, mv_nodesOverNat_length, ← hst]
      exact hlt0
    · exfalso
      have hn0 :
          (args.st.nodes[id0]!.get! cview).get!.vproof.isNone = true := by
        simpa using hv0
      have hst := hstart hn0 hvp0
      have hsync := h8 (by rw [hstable']; exact h6) cview id0
        ⟨by rw [hlen']; exact hd, hds',
             hnc' id0 ⟨by rw [hlen']; exact hd, hds'⟩⟩
      rw [hN'', htime', hdelay', ht] at hsync
      rw [hst] at hlt0
      unfold AbstractView.DelayOk AbstractView.delayLowerBound at hDelay
      unfold Time at *
      omega
  · have he : (next args).nodes[id0]! = args.st.nodes[id0]! := by
      rw [hnodes']
      by_cases hl0 : id0 < args.st.nodes.length
      · rw [getElem!_pos _ id0 (by simpa using hl0), getElem!_pos _ id0 hl0]
        simp [Ne.symm hid]
      · rw [getElem!_neg _ id0 (by simpa using hl0), getElem!_neg _ id0 hl0]
    rw [hb0', he, ← hb0] at hvp0 hlt0 hs0
    exact ⟨by rw [mv_nodesOverNat_length]; exact hid0', hs0, hvp0,
      by rw [mv_nodesOverNat_length]; exact hlt0⟩

theorem rt_a_get_congr {K V : Type} {m m' : K → Option V} (he : m' = m) (v : K)
    (h : Dafny.IMap.Mem m v) :
    ∃ h' : Dafny.IMap.Mem m' v, Dafny.IMap.get m' v h' =
      Dafny.IMap.get m v h := by
  subst he; exact ⟨h, rfl⟩

theorem rt_aNext_extra_view_vstable_local {M P Nonce : Type}
    (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (node : Node)
    (extra : AbstractView.ExtraState P)
    (view : View) (d : Nat) (vctx : ViewAPI.Context)
    (l' : EnumeratedNetwork.LocalTransition Nonce) (hb :
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy view).base =
      .local_ d vctx l') :
    (nextExtraView args ctx qy args.st.nodes node extra view).vstable =
      decide (AbstractView.NextViewProtocolStable
        (proxy (args.pcall0 (JoinProgram.codecAt args.codec view)) args.st extra
          args.st.nodes node view)
        (transitionV args.crypto args.codec args.tr args.ctx0
            args.qy view)) := by
  unfold nextExtraView AbstractView.nextExtra
  simp only [hb]

theorem view_protocolStable_next {M P Nonce : Type} (args : NextArgs M P Nonce)
    (view : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h5 : PartialInvarViews args.pcall0 args.codec args.st)
    (h6 : view = 0 → ViewZeroContextOk args)
    (h7 : Dafny.IMap.Mem args.st.extra view) (h8 : args.st.stable = true) :
    (Dafny.IMap.get args.st.extra view h7).vstable = true →
      ∃ h' : Dafny.IMap.Mem (next args).extra view,
        (Dafny.IMap.get (next args).extra view h').vstable = true := by
  intro hv
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · obtain ⟨h', e⟩ := global_extra_stable_aux args view (by rw [hb]; trivial) h7
    exact ⟨h', (congrArg (·.vstable) e).trans hv⟩
  by_cases hd : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  swap
  · obtain ⟨h', e⟩ := rt_a_get_congr
        (rn_next_local_nodes_none args dest ctx l hb (Or.inr hd)).2 view h7
    exact ⟨h', by rw [e]; exact hv⟩
  obtain ⟨qy, hqy⟩ := rn_query_some args h2 dest ctx l hb hd
  obtain ⟨hx', hex⟩ := rn_nextExtra_at args view h7 dest ctx l hb hd qy hqy
  refine ⟨hx', ?_⟩
  rw [hex]
  rcases htrv : (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
      view).base with
    g | ⟨d, vctx, l'⟩
  · rw [rn_nextExtraView_global args ctx qy _ _ _ view g htrv]; exact hv
  rw [rt_aNext_extra_view_vstable_local args ctx qy _ _ view d vctx l' htrv,
      decide_eq_true_iff]
  left
  exact ⟨hv, Or.inl h8⟩

theorem rt_a_sent_below_bound {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h1 : Invar' pcall0 codec st) (v : View) (hm : Dafny.IMap.Mem st.extra v)
    (hs : (Dafny.IMap.get st.extra v hm).send.isSome = true) :
    v < anyDormantView st.nodes := by
  obtain ⟨hm1, -⟩ := h1.1 (v + 1)
  have hI := (h1.2.2.2 v hm hm1).1
  have hns := hI.2.2.2.1 hs
  obtain ⟨-, hn, -⟩ := h1.1 v
  unfold NoNodesStartedView1 at hns
  simp only [not_forall, Bool.not_eq_true, Option.isNone_eq_false_iff] at hns
  obtain ⟨id, ⟨hid, hsome⟩, hvp⟩ := hns
  have hid' : id < st.nodes.length := by rwa [mv_nodesOverNat_length] at hid
  have hb := mv_nodesOverNat_bang st.nodes v hn id
  have hs' : st.nodes[id]!.isSome =
      true := by rw [hb, Option.isSome_map] at hsome; exact hsome
  have hget : (ProofBuilder.nodesOverNat st.nodes v)[id]!.get! =
      (st.nodes[id]!.get! v).get! := by
    rw [(rn_over_nat_get _ _ hn id ⟨hid', hs'⟩).2]; rfl
  rw [hget] at hvp
  by_contra hge
  have hd :=
    tk_anyDormantView_dormant st.nodes h1.2.1 v (Nat.le_of_not_lt hge) id
    ⟨hid', hs', hn id ⟨hid', hs'⟩⟩
  rw [Option.isNone_iff_eq_none] at hd
  rw [hd] at hvp
  simp at hvp

theorem rt_a_pick_about {P : Type} (extra : ExtraState P)
    (bound x : View) (hx : x < bound)
    (ha : ∃ h : Dafny.IMap.Mem extra x, ViewAboutToCommit
        (Dafny.IMap.get extra x h)) :
    pickFirstViewAboutToCommit extra 0 bound ≤ x ∧
    ∃ h : Dafny.IMap.Mem extra (pickFirstViewAboutToCommit extra 0 bound),
      ViewAboutToCommit
        (Dafny.IMap.get extra (pickFirstViewAboutToCommit extra 0 bound)
          h) := by
  have hs := pickFirstViewAboutToCommit_spec extra 0 bound
  generalize pickFirstViewAboutToCommit extra 0 bound = r at hs ⊢
  unfold FirstViewAboutToCommit at hs
  unfold View at *
  split_ifs at hs with g1 g2 g3
  · omega
  · subst hs; exact ⟨Nat.zero_le _, g2⟩
  · obtain ⟨-, -, hnone, hlt⟩ := hs
    refine ⟨?_, hlt⟩
    by_contra hc
    obtain ⟨h, ha⟩ := ha
    exact hnone x ⟨Nat.zero_le _, Nat.lt_of_not_le hc⟩ h ha
  · exfalso
    obtain ⟨-, hrb, hnone, -⟩ := hs
    obtain ⟨h, ha⟩ := ha
    exact hnone x ⟨Nat.zero_le _, Nat.lt_of_lt_of_le hx (Nat.le_of_not_lt g3)⟩ h
        ha

theorem rt_a_measure_about {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractMultiview.Task) (st : State P) (hs : st.stable = true)
    (hd : pickFirstDormantView st.nodes 0 (anyDormantView st.nodes) ≠ 0)
    (hx : ∃ h : Dafny.IMap.Mem st.extra
        (pickFirstViewAboutToCommit st.extra 0 (anyDormantView st.nodes)),
      ViewAboutToCommit (Dafny.IMap.get st.extra
        (pickFirstViewAboutToCommit st.extra 0 (anyDormantView st.nodes)) h)) :
    measure_ codec atask st =
      ((1, pickFirstViewAboutToCommit st.extra 0 (anyDormantView st.nodes)),
        .extraF
          (pickFirstViewAboutToCommit st.extra 0 (anyDormantView st.nodes),
          .commitF atask.dest)) := by
  unfold measure_
  simp only [hs, hd, hx, not_true_eq_false, ↓reduceIte]

theorem rt_a_fair_about {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h5 : args.st.stable = true)
    (hpi : PartialInvar args.pcall0 args.codec args.st) (hCS : TkCtx args) (h7 :
      let ast := ProofBuilder.semiInterpretStateExtra args.codec
        (interpretExtra args.pcall0) interpretNode args.st
      let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
          (AbstractMultiview.ExtraTransition (Private P)) :=
        { base := args.tr.base,
          abs := interpretTransition args.pcall0 args.cparams args.crypto
            args.codec args.st args.tr args.qy }
      AbstractMultiview.TerminationEnabled ast atr atask)
    (x : View) (hx : Dafny.IMap.Mem args.st.extra x)
    (hab : ViewAboutToCommit (Dafny.IMap.get args.st.extra x hx))
    (hC : ProofBuilder.Fair TickOk
      (Fair args.pcall0 args.cparams args.ctx0 args.qy args.crypto args.codec)
      (.extraF (x, .commitF atask.dest)) args.st
      { base := ProofBuilder.restrictTransition MultiviewImplementation.context
          args.crypto
          args.codec args.ctx0 args.qy args.tr.base, abs := args.tr.abs }) :
    AbstractMultiview.Fair ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec atask
        (ProofBuilder.semiInterpretStateExtra args.codec
        (interpretExtra args.pcall0) interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy } := by
  simp only [ProofBuilder.Fair, Fair, FairHelper, hx, dite_true,
    AbstractView.spec, AbstractView.Fair, AbstractView.fairHelper_old] at hC
  unfold AbstractMultiview.Fair AbstractMultiview.FairHelper
  intro evt node hn _
  obtain ⟨-, -, rfl⟩ := honestNode_iff_get!.1 hn
  obtain ⟨hte1, hte2, hte3, -⟩ :=
      (AbstractMultiview.terminationEnabled_old _ _ _).1 h7
  have hd1 : atask.dest < args.st.nodes.length := by
    have := hte1; rwa [rn_ast_nodes, rn_semi_nodes_length] at this
  have hd2 : args.st.nodes[atask.dest]!.isSome = true := by
    have :=
        hte2; rwa [rn_ast_nodes, rn_semi_nodes_get, Option.isSome_map] at this
  obtain ⟨hx0, hn, hpx0⟩ := h1.1 x
  have hpx : (Dafny.IMap.get args.st.extra x hx).params.view = x := hpx0
  obtain ⟨hlen0, hget0⟩ :=
      rn_over_nat_get args.st.nodes x hn atask.dest ⟨hd1, hd2⟩
  have hm : Dafny.IMap.Mem args.st.nodes[atask.dest]!.get! x :=
      hn atask.dest ⟨hd1, hd2⟩
  have hanode : (ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0)
      interpretNode args.st).nodes[atask.dest]!.get! =
      interpretNode args.codec args.st atask.dest
        args.st.nodes[atask.dest]!.get! := by
    rw [rn_ast_nodes, rn_semi_nodes_get]
    rcases e : args.st.nodes[atask.dest]! with _ | n
    · rw [e] at hd2; cases hd2
    · rfl
  have hP3 : (ProofBuilder.nodesOverNat args.st.nodes
      x)[atask.dest]!.get!.ccert.isNone = true := by
    rw [hget0, Option.get!_some]
    by_contra hc
    have hc' :
        (args.st.nodes[atask.dest]!.get! x).get!.ccert.isSome = true := by
      simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using hc
    have hvp := committed_node_has_viewProof args.pcall0 args.codec args.st
      atask.dest x h1 hpi.1 hd1 hd2 hm hc'
    have hbd := mvf8_started_below_bound args.st.nodes h1.2.1 atask.dest
        ⟨hd1, hd2⟩ x hm hvp
    have h0n : Dafny.IMap.Mem args.st.nodes[atask.dest]!.get! 0 :=
      (h1.1 0).2.1 atask.dest ⟨hd1, hd2⟩
    have :=
        mvf8_interpret_ccert args.codec args.st atask.dest _ x h0n hm hc' hbd
    rw [← hanode] at this
    rw [Option.isNone_iff_eq_none] at hte3
    rw [hte3] at this; cases this
  obtain ⟨ha1, ha2, ha3, ha4⟩ := hab
  have hBV : baseV args.crypto args.codec args.tr.base args.ctx0 args.qy x =
      JoinNetwork.baseTransitionAt args.codec (ProofBuilder.restrictTransition
        MultiviewImplementation.context args.crypto args.codec args.ctx0
          args.qy args.tr.base)
        x := by
    rcases args.tr.base with g | ⟨d, c, l⟩
    · simp
          [baseV, ProofBuilder.restrictTransition, JoinNetwork.baseTransitionAt]
    · rcases args.qy with _ | q <;> rfl
  have hPre := And.intro hlen0 (And.intro
    (show (ProofBuilder.nodesOverNat args.st.nodes x)[atask.dest]!.isSome =
        true by
    rw [hget0]; rfl) (And.intro hP3 (And.intro ha1
    (And.intro ha2 (And.intro ha3 (And.intro ha4 h5))))))
  generalize hB :
    JoinNetwork.baseTransitionAt args.codec (ProofBuilder.restrictTransition
    MultiviewImplementation.context args.crypto args.codec args.ctx0 args.qy
      args.tr.base) x = B
    at hC hBV
  rcases B with g | ⟨d', c', l'⟩
  · exact False.elim (hC hPre)
  have hBV' := hBV
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · rw [hb] at hBV'; simp [baseV] at hBV'
  have hd' : d' = dest := by
    rw [hb] at hBV'
    obtain ⟨c'', l'', e⟩ := mv_base_at_dest args.codec _ x d' c' l' hBV'
    injection e with e1
    exact e1.symm
  subst hd'
  have hP10 : d' < (ProofBuilder.nodesOverNat args.st.nodes x).length ∧
      (ProofBuilder.nodesOverNat args.st.nodes x)[d']!.isSome = true →
      AbstractView.ValidContextExtra (Dafny.IMap.get args.st.extra x hx)
        c'.pp.unseal_ ∧
      AbstractView.ValidContextNodes
        (args.pcall0 (JoinProgram.codecAt args.codec x))
        (Dafny.IMap.get args.st.extra x hx).priv
          (ProofBuilder.nodesOverNat args.st.nodes x)
        c'.pp.unseal_ c'.checkEarlierPrepareCertificate
        (Dafny.IMap.get args.st.extra x hx).params.view := by
    intro ⟨hl, hs⟩
    have hdl :
        d' < args.st.nodes.length := by rwa [mv_nodesOverNat_length] at hl
    have hds : args.st.nodes[d']!.isSome = true := by
      rw [mv_nodesOverNat_bang _ _ hn, Option.isSome_map] at hs; exact hs
    obtain ⟨q, hq⟩ := rn_query_some args h2 d' ctx l hb ⟨hdl, hds⟩
    have hz : x = 0 → ViewZeroContextOk args := fun _ =>
      viewZeroContextOk_from_abstract args h1 d' ctx l hb
        (tkCtx_gate args hCS d' ctx l hb ⟨hdl, hds⟩)
    obtain ⟨hh, hM⟩ :=
        viewContext_step args x h1 hpi.1 h2 d' ctx l hb hdl hds q hq hz
    have e :
        (transitionV args.crypto args.codec args.tr args.ctx0 args.qy x).base =
        .local_ d' c' l' := by rw [rn_transitionV_base]; exact hBV
    simp only [e] at hM
    rw [hpx]; exact hM
  have hconc := hC hPre
  rcases l' with _ | t | ⟨cr, src, msg, ps⟩
  · exact hconc.elim
  · exact hconc.elim
  obtain ⟨hdd, hcrt⟩ := hconc
  subst hdd
  obtain ⟨q, hq⟩ := rn_query_some args h2 atask.dest ctx l hb ⟨hd1, hd2⟩
  rw [hb, hq] at hBV
  cases l with
  | interrupt =>
    rw [rn_baseV_interrupt] at hBV
    split_ifs at hBV
    injection hBV with _ _ e; cases e
  | timeout t =>
    rw [rn_baseV_timeout] at hBV
    injection hBV with _ _ e; cases e
  | message cr0 src0 msg0 ps0 =>
  rcases hdc : args.codec.dec msg0 with _ | ⟨mv, vm⟩
  · rw [rn_baseV_message_none _ _ _ _ _ _ _ _ _ _ hdc] at hBV; cases hBV
  rw [rn_baseV_message _ _ _ _ _ _ _ _ _ _ mv vm hdc] at hBV
  split_ifs at hBV with hx1 hx2
  swap
  · injection hBV with _ _ e; cases e
  injection hBV with _ e2 e3
  injection e3 with e4 e5 e6 e7
  subst e2 e4 e5 e6 e7 hx1
  simp only
  refine ⟨trivial, ?_⟩
  have hqyp := h2.2.1
  simp only [QueryValidityHelper, hq, hb] at hqyp
  have hmatch := (match_commitReceiveTransitionOk ctx.unseal_ q args.pcall0
    args.crypto args.cparams
    args.codec args.st atask.dest _ h1 hqyp ⟨hd1, hd2⟩ msg0 _ rfl x
      vm hdc hx hpi).1
  have hevt : evt = EnumeratedNetwork.transitionEvent args.crypto
      (EnumeratedNetwork.Transition.local_ atask.dest ctx
        (EnumeratedNetwork.LocalTransition.message cr0 src0 msg0 ps0)) := by
    simp only [evt, hb]
  rw [hanode, hevt]
  apply hmatch
  rw [mv_proxy_eq _ args.crypto args.st x _ hx hm hn hpx]
  rw [hget0, Option.get!_some] at hcrt
  rw [mv_commit_receive_codec args.codec (JoinProgram.codecAt args.codec x)]
  · exact hcrt
  · intro msg sigs he
    injection he with he1
    subst he1
    simp [JoinProgram.codecAt, JoinProgram.decoderAt, hdc]
theorem reachable_task_aboutToCommit {M P Nonce : Type}
    (args : NextArgs M P Nonce) (atask : AbstractMultiview.Task)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (hP : PartialInvar args.pcall0 args.codec args.st) (hCS : TkCtx args)
    (h4 : match atask with | .terminationF _ => True)
    (h5 : args.st.stable = true)
    (h6 : pickFirstDormantView args.st.nodes 0
        (anyDormantView args.st.nodes) > 0)
    (h7 :
      let ast := ProofBuilder.semiInterpretStateExtra args.codec
        (interpretExtra args.pcall0) interpretNode args.st
      let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
          (AbstractMultiview.ExtraTransition (Private P)) :=
        { base := args.tr.base,
          abs := interpretTransition args.pcall0 args.cparams args.crypto
            args.codec args.st args.tr args.qy }
      AbstractMultiview.TerminationEnabled ast atr atask)
    (h8 :
      let st := args.st
      let bound : View := anyDormantView st.nodes
      let xview := pickFirstViewAboutToCommit st.extra 0 bound
      ∃ h : Dafny.IMap.Mem st.extra xview, ViewAboutToCommit
        (Dafny.IMap.get st.extra xview h)) :
    ReachableTaskGoal args atask := by
  have hdorm := tk_anyDormantView_dormant args.st.nodes h1.2.1
  have h0 : Dafny.IMap.Mem args.st.extra 0 := (h1.1 0).1
  have h7' := h7
  obtain ⟨hte1, hte2, hte3, hte4⟩ :=
      (AbstractMultiview.terminationEnabled_old _ _ _).1 h7
  have hpi : PartialInvar args.pcall0 args.codec args.st := hP
  have hM := rt_a_measure_about args.codec atask args.st h5
      (Nat.pos_iff_ne_zero.mp h6) h8
  have hst' : (next args).stable = true := by
    rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
    · rcases (rn_next_global_time args g hb).2.2 with e | e
      · rw [e]; exact h5
      · exact e
    · rw [(rn_next_local_time args dest ctx l hb).2.2]; exact h5
  have hdv' : pickFirstDormantView (next args).nodes 0
      (anyDormantView (next args).nodes) ≠ 0 := by
    have := next_firstDormantView args h1 h3 h2 hdorm
    simp only at this
    split_ifs at this
    · rw [this]; exact Nat.succ_ne_zero _
    · rw [this]; exact Nat.pos_iff_ne_zero.mp h6
  unfold ReachableTaskGoal
  dsimp only
  rw [hM]
  obtain ⟨hx, hab⟩ := h8
  by_cases hA :
      AbstractMultiview.Fair ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec atask
        (ProofBuilder.semiInterpretStateExtra args.codec
        (interpretExtra args.pcall0) interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
  · exact Or.inl hA
  by_cases hC : ProofBuilder.Fair TickOk
      (Fair args.pcall0 args.cparams args.ctx0 args.qy args.crypto args.codec)
      (.extraF (pickFirstViewAboutToCommit args.st.extra 0
        (anyDormantView args.st.nodes), .commitF atask.dest)) args.st
      { base := ProofBuilder.restrictTransition MultiviewImplementation.context
          args.crypto
          args.codec args.ctx0 args.qy args.tr.base, abs := args.tr.abs }
  · exfalso; apply hA
    exact rt_a_fair_about args atask h1 h2 h5 hpi hCS h7' _ hx hab hC
  obtain ⟨hx', hab'⟩ :=
      aboutToCommit_stable args atask _ h1 h2 h3 hP hCS hx hab hC hA
  have hlt' :=
      rt_a_sent_below_bound args.pcall0 args.codec (next args) h3 _ hx' hab'.1
  obtain ⟨hle, hab''⟩ := rt_a_pick_about (next args).extra _ _ hlt' ⟨hx', hab'⟩
  rw [rt_a_measure_about args.codec atask (next args) hst' hdv' hab'']
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Or.inr (Or.inl (Or.inr ⟨rfl, hlt⟩))
  · refine Or.inr (Or.inr ⟨hC, ?_, ?_⟩) <;> rw [heq]

theorem rt_b_pick_dormant (nodes : List (Option Node))
    (h : ExistsDormantView nodes) : DormantView nodes
      (pickFirstDormantView nodes 0 (anyDormantView nodes)) := by
  have hb := tk_anyDormantView_dormant nodes h
  have hs := pickFirstDormantView_spec nodes 0 (anyDormantView nodes)
  generalize anyDormantView nodes = bound at hs hb
  generalize pickFirstDormantView nodes 0 bound = res at hs ⊢
  unfold FirstDormantView at hs
  split_ifs at hs with g1 g2 g3
  · subst hs; unfold View at *
    exact tk_dormantView_mono nodes bound 0 (by omega) hb
  · subst hs; exact g2
  · exact hs.2.2.2
  · have : res = bound := by unfold View at *; omega
    subst this; exact hb

theorem rt_b_majoritySent_some (nodes : List (Option AbstractView.Node))
    (h : AbstractView.MajoritySent nodes) :
    ∃ id, id < nodes.length ∧ nodes[id]!.isSome = true ∧
      nodes[id]!.get!.vcsent = true := by
  unfold AbstractView.MajoritySent Quorum.majority at h
  have hc : Partition.count (AbstractView.nodesSent nodes) > 0 := by
    simp only [decide_eq_true_eq] at h; omega
  obtain ⟨i, hi, hs⟩ := (Partition.count1 _).1 hc
  have hi' : i < nodes.length := by simpa [AbstractView.nodesSent] using hi
  refine ⟨i, hi', ?_⟩
  simp only [AbstractView.nodesSent, Dafny.Seq.getElem_gen, Fin.getElem_fin,
    Bool.and_eq_true] at hs
  rw [getElem!_pos nodes i hi']
  exact hs

theorem rt_b_node_kept {M P Nonce : Type} (args : NextArgs M P Nonce)
    (id : NodeID)
    (h : ∀ dest ctx l q, args.tr.base = .local_ dest ctx l → args.qy = some q →
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true →
        id ≠ dest) : (next args).nodes[id]! = args.st.nodes[id]! := by
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · rw [gs_next_global_nodes args g hb]
  · by_cases hv : ∃ q, args.qy = some q ∧ dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · obtain ⟨q, hq, hd⟩ := hv
      rw [rn_next_local_nodes args dest ctx l hb hd q hq]
      have hne := h dest ctx l q hb hq hd
      by_cases hi : id < args.st.nodes.length
      · rw [getElem!_pos _ id (by simpa using hi), getElem!_pos _ id hi,
          List.getElem_set_ne (Ne.symm hne)]
      · rw [getElem!_neg _ id (by simpa using hi), getElem!_neg _ id hi]
    · have : args.qy = none ∨ ¬ (dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true) := by
        rcases hq : args.qy with _ | q
        · exact Or.inl rfl
        · exact Or.inr fun hd => hv ⟨q, hq, hd⟩
      rw [(rn_next_local_nodes_none args dest ctx l hb this).1]

theorem rt_b_next_params {M P Nonce : Type} (args : NextArgs M P Nonce)
    (view : View) (h : Dafny.IMap.Mem args.st.extra view)
    (h' : Dafny.IMap.Mem (next args).extra view) :
    (Dafny.IMap.get (next args).extra view h').params =
      (Dafny.IMap.get args.st.extra view h).params := by
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · obtain ⟨_, e⟩ := global_extra_stable_aux args view (by rw [hb]; trivial) h
    exact congrArg (·.params) e
  · by_cases hv : ∃ q, args.qy = some q ∧ dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · obtain ⟨q, hq, hd⟩ := hv
      obtain ⟨_, e⟩ := nextExtra_at args view h dest ctx l hb hd q hq
      rw [e, rn_nextExtraView_params]
    · have : args.qy = none ∨ ¬ (dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true) := by
        rcases hq : args.qy with _ | q
        · exact Or.inl rfl
        · exact Or.inr fun hd => hv ⟨q, hq, hd⟩
      have he := (rn_next_local_nodes_none args dest ctx l hb this).2
      unfold Dafny.IMap.get; simp only [he]

theorem rt_b_node_view_shape {M P Nonce : Type} (args : NextArgs M P Nonce)
    (extra : AbstractView.ExtraState P) (ctx : MultiviewAPI.Context)
    (qy : Query) (node : Node) (view : View) (hm : Dafny.IMap.Mem node view) :
    (node view).get!.time ≤ (nextNodeView args extra ctx qy node view).time ∧
    (nextNodeView args extra ctx qy node view).start =
      if (node view).get!.vproof.isNone = true ∧
        (nextNodeView args extra ctx qy node view).vproof.isSome = true
      then (node view).get!.time else (node view).get!.start := by
  refine ⟨rn_nextNodeView_time args extra ctx qy node view hm, ?_⟩
  rcases hb : (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
      view).base with
    g | ⟨d, vctx, l'⟩
  · rw [rn_nextNodeView_global args extra ctx qy node view g hb hm]
    have : ¬ ((node view).get!.vproof.isNone = true ∧
        (node view).get!.vproof.isSome = true) := by rintro ⟨a, b⟩; simp_all
    rw [ite_eq_right this]
  · rw [rn_nextNodeView_local args extra ctx qy node view d vctx l' hb]
    have e :=
      rn_proxy_node (args.pcall0 (JoinProgram.codecAt args.codec view)) args.st
      extra args.st.nodes node view hm
    cases l' with
    | timeout t =>
      obtain ⟨a, b, -⟩ := rn_nextNodeLocal_timeout_fields _ _ _ _ _ d vctx t hb
      rw [a, b, e]
      have : ¬ ((node view).get!.vproof.isNone = true ∧
          (node view).get!.vproof.isSome = true) := by rintro ⟨a, b⟩; simp_all
      rw [ite_eq_right this]
    | _ =>
      obtain ⟨a, b, -⟩ := rn_nextNodeLocal_fields _ _ _ _ _ d vctx _ hb
        (by intro t h; cases h)
      rw [a, b, e]

theorem view_changed_not_majoritySent {M P Nonce : Type}
    (args : NextArgs M P Nonce) (cview : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (h4 : PartialInvar args.pcall0 args.codec args.st)
    (h5 : PartialInvar args.pcall0 args.codec (next args)) (h6 :
      let st' := next args

      let bound : View := anyDormantView args.st.nodes
      let bound' : View := anyDormantView st'.nodes

      let dview : View := pickFirstDormantView args.st.nodes 0 bound
      let dview' : View := pickFirstDormantView st'.nodes 0 bound'

      dview' = dview+1 ∧
      dview = cview+1)
    (h7 : args.st.stable = true)
    (h8 : SyncOk args.st)
    (h9 : Dafny.IMap.Mem args.st.extra (cview+1))
    (h10 :
      let dview : View := cview+1
      let duration := ProtocolDefinitions.duration
        (duration0 := (Dafny.IMap.get args.st.extra dview h9).params.duration0)
        (size := args.st.nodes.length)
        (view := (Dafny.IMap.get args.st.extra dview h9).params.view)
      AbstractView.DelayOk args.st.delay duration) :
    let dview : View := cview+1
    ¬ AbstractView.MajoritySent
        (ProofBuilder.nodesOverNat (next args).nodes dview) := by
  show ¬ AbstractView.MajoritySent
      (ProofBuilder.nodesOverNat (next args).nodes (cview+1))
  intro hmaj
  simp only at h6 h10
  obtain ⟨-, hdc⟩ := h6
  have hdorm : DormantView args.st.nodes (cview+1) :=
      hdc ▸ rt_b_pick_dormant args.st.nodes h1.2.1
  obtain ⟨hm', hvn', -⟩ := h3.1 (cview+1)
  obtain ⟨-, hvn, -⟩ := h1.1 (cview+1)
  obtain ⟨id, hid, hs, hsent⟩ := rt_b_majoritySent_some _ hmaj
  have hpi := (h5.1 (cview+1) hm').2 id ⟨hid, hs⟩
  have hnt := hpi.2.2.2.2.2 hsent
  unfold AbstractView.NoNodesTimedOut at hnt
  simp only [not_forall, not_not, AbstractView.nodeTimedOut_iff] at hnt
  obtain ⟨id', hid', hs', hvp', hlt'⟩ := hnt
  rw [rt_b_next_params args (cview+1) h9 hm', mv_nodesOverNat_length] at hlt'
  have hb' := mv_nodesOverNat_bang (next args).nodes (cview+1) hvn' id'
  rw [mv_nodesOverNat_length] at hid'
  rw [hb', Option.isSome_map] at hs'
  have hn' :
      (ProofBuilder.nodesOverNat (next args).nodes (cview+1))[id']!.get! =
      ((next args).nodes[id']!.get! (cview+1)).get! := by
    rw [hb']; rcases hx : (next args).nodes[id']! with _ | m
    · rw [hx] at hs'; simp at hs'
    · rfl
  rw [hn'] at hvp' hlt'
  have hlen : (next args).nodes.length = args.st.nodes.length := by
    rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
    · rw [gs_next_global_nodes args g hb]
    · by_cases hv : ∃ q, args.qy = some q ∧ dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      · obtain ⟨q, hq, hd⟩ := hv
        rw [rn_next_local_nodes args dest ctx l hb hd q hq, List.length_set]
      · have : args.qy = none ∨ ¬ (dest < args.st.nodes.length ∧
            args.st.nodes[dest]!.isSome = true) := by
          rcases hq : args.qy with _ | q
          · exact Or.inl rfl
          · exact Or.inr fun hd => hv ⟨q, hq, hd⟩
        rw [(rn_next_local_nodes_none args dest ctx l hb this).1]
  rw [hlen] at hid' hlt'
  have hdv : NodeDormantInView args.st.nodes (cview+1) id' :=
      hdorm (cview+1) (Nat.le_refl _) id'
  by_cases hkept : (next args).nodes[id']! = args.st.nodes[id']!
  · rw [hkept] at hs' hvp'
    have hm := hvn id' ⟨hid', hs'⟩
    have := hdv ⟨hid', hs', hm⟩
    rw [Option.isNone_iff_eq_none] at this
    rw [this] at hvp'; exact absurd hvp' (by decide)
  have hex : ∃ dest ctx l q, args.tr.base = .local_ dest ctx l ∧
      args.qy = some q ∧
      (dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) ∧
        id' = dest := by
    by_contra hc
    apply hkept
    apply rt_b_node_kept args id'
    intro dest ctx l q hb hq hd he
    exact hc ⟨dest, ctx, l, q, hb, hq, hd, he⟩
  obtain ⟨dest, ctx, l, q, hb, hq, hd, rfl⟩ := hex
  have hm := hvn id' hd
  obtain ⟨-, e⟩ := nextNode_at args (cview+1) h9 id' ctx l hb hd q hq hm
  rw [e] at hvp' hlt'
  obtain ⟨-, hstart⟩ :=
    rt_b_node_view_shape args (Dafny.IMap.get args.st.extra (cview+1) h9) ctx q
    args.st.nodes[id']!.get! (cview+1) hm
  have hold := hdv ⟨hd.1, hd.2, hm⟩
  rw [hstart, ite_eq_left ⟨hold, hvp'⟩] at hlt'
  rw [(rn_next_local_time args id' ctx l hb).1] at hlt'
  have hsync := h8 h7 (cview+1) id' ⟨hd.1, hd.2, hm⟩
  unfold AbstractView.DelayOk AbstractView.delayLowerBound
    AbstractView.synchronizationTolerance at h10
  have hpv : (Dafny.IMap.get args.st.extra (cview+1) h9).params.view =
      (cview+1) := (h1.1 (cview+1)).2.2
  rw [hpv] at h10 hlt'
  unfold Time at *
  omega

theorem rt_b_vdeadline_local {P M Nonce : Type}
    (a : NextArgs' P M Nonce) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : a.ca.tr.base = .local_ dest ctx l)
    (hd : dest < a.stk.nodes.length) (hs : a.stk.nodes[dest]!.isSome = true)
    (d : Nat) (vctx : ViewAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (hb : baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy a.view =
        .local_ d vctx l') (hst : a.stk.stable = true)
    (hvs : a.stk.extra.vstable = true)
    (hnone : (nextExtraView' a).vdeadline = none) :
    let nodes' := a.stk.nodes.set dest (some (nextNodeView' a))
    AbstractView.AllNewViewDelivered nodes' ∨
    (¬ (AbstractView.MajoritySent a.stk.nodes ∧
     a.stk.extra.vdeadline.isSome = true) ∧
     ¬ (¬ AbstractView.MajoritySent a.stk.nodes ∧
         AbstractView.MajoritySent nodes')) := by
  intro nodes'
  have hn' : nextNodeView' a = AbstractView.nextNodeLocal
        (a.ca.pcall0 (JoinProgram.codecAt a.ca.codec a.view)) a.ca.crypto
        (JoinProgram.codecAt a.ca.codec a.view)
        (AbstractView.proxy
          (a.ca.pcall0 (JoinProgram.codecAt a.ca.codec a.view)) a.ca.crypto
          a.stk a.node)
        { base := EnumeratedNetwork.Transition.local_ d vctx l', abs :=
            a.ca.tr.abs a.view } := by
    unfold nextNodeView'
    simp only [hb]
  unfold nextExtraView' AbstractView.nextExtra at hnone
  simp only [hloc, hd, hs, and_self, ite_true] at hnone
  rw [hloc] at hb
  simp only [hb] at hnone
  rw [← hn'] at hnone
  simp only [AbstractView.proxy_old, AbstractView.NextViewProtocolStable, hvs,
    hst, true_or] at hnone
  unfold AbstractView.nextViewDeadline at hnone
  simp only [AbstractView.summarize, decide_eq_true_eq, true_or, true_and]
    at hnone
  by_cases hA : AbstractView.AllNewViewDelivered nodes'
  · exact Or.inl hA
  right
  simp only [nodes'] at hA
  simp only [hA, ↓reduceIte] at hnone
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · simp only [hc, and_self, ↓reduceIte, reduceCtorEq] at hnone
  · have hnc : ¬ (AbstractView.MajoritySent a.stk.nodes ∧
        a.stk.extra.vdeadline.isSome = true) := fun h => hc.1 h.1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnc), ite_eq_left_of_eq_true _ _
        (eq_true hc)] at hnone
    cases hnone

theorem rt_b_view_global {P M Nonce : Type} (a : NextArgs' P M Nonce)
    (g : EnumeratedNetwork.GlobalTransition)
    (hb : baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy
        a.view = .global g) :
    nextExtraView' a = a.stk.extra ∧ nextNodeView' a = a.node := by
  refine ⟨?_, ?_⟩
  · unfold nextExtraView' AbstractView.nextExtra
    simp only [hb]
    split <;> (try split_ifs) <;> rfl
  · unfold nextNodeView'
    simp only [hb]; rfl

theorem rt_b_not_allDelivered {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h1 : Invar' pcall0 codec st) (cview : View)
    (hdorm : DormantView st.nodes (cview+1)) :
    ¬ AbstractView.AllNewViewDelivered
      (ProofBuilder.nodesOverNat st.nodes cview) := by
  intro hall
  obtain ⟨hvs, -, hsup, hih⟩ := h1
  have hc : Partition.count (AbstractMultiview.seqHonest st.nodes) > 0 := hsup
  obtain ⟨i, hi, hhon⟩ := (Partition.count1 _).1 hc
  have hi' : i < st.nodes.length := by
    simpa [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes] using hi
  have hs : st.nodes[i]!.isSome = true := by
    simp only [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes,
        List.getElem_map] at hhon
    rw [getElem!_pos st.nodes i hi']; exact hhon
  obtain ⟨hx0, hvn0, -⟩ := hvs cview
  obtain ⟨hx1, hvn1, -⟩ := hvs (cview+1)
  have hb0 := mv_nodesOverNat_bang st.nodes cview hvn0 i
  have hb1 := mv_nodesOverNat_bang st.nodes (cview+1) hvn1 i
  have hs0 : (ProofBuilder.nodesOverNat st.nodes cview)[i]!.isSome = true := by
    rw [hb0, Option.isSome_map]; exact hs
  have hs1 :
      (ProofBuilder.nodesOverNat st.nodes (cview+1))[i]!.isSome = true := by
    rw [hb1, Option.isSome_map]; exact hs
  have hrecv := (AbstractView.allNewViewDelivered_iff _).1 hall i
    ⟨by rw [mv_nodesOverNat_length]; exact hi', hs0⟩
  have hn2 := (hih cview hx0 hx1).2.2.2.2.2.2 i
    ⟨by rw [mv_nodesOverNat_length]; exact hi', by
         rw [mv_nodesOverNat_length]; exact hi', hs0, hs1⟩
  have hvp := hn2.2.1 hrecv
  have hdv := hdorm (cview+1) (Nat.le_refl _) i ⟨hi', hs, hvn1 i ⟨hi', hs⟩⟩
  have e : (ProofBuilder.nodesOverNat st.nodes (cview+1))[i]!.get! =
      (st.nodes[i]!.get! (cview+1)).get! := by
    rw [hb1]; rcases hx : st.nodes[i]! with _ | m
    · rw [hx] at hs; cases hs
    · rfl
  rw [e] at hvp
  rw [Option.isNone_iff_eq_none] at hdv
  rw [hdv] at hvp
  exact absurd hvp (by decide)

theorem view_stable_not_majoritySent {M P Nonce : Type}
    (args : NextArgs M P Nonce) (cview : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (h4 : PartialInvar args.pcall0 args.codec args.st)
    (h5 : PartialInvar args.pcall0 args.codec (next args)) (h6 :
      let st' := next args

      let bound : View := anyDormantView args.st.nodes
      let bound' : View := anyDormantView st'.nodes

      let dview : View := pickFirstDormantView args.st.nodes 0 bound
      let dview' : View := pickFirstDormantView st'.nodes 0 bound'

      dview' = dview ∧
      dview = cview+1)
    (h7 : args.st.stable = true)
    (h8 : cview = 0 → ViewZeroContextOk args)
    (h9 : honestLeaderMeasure (next args) cview = 1)
    (h10 : Dafny.IMap.Mem args.st.extra cview)
    (h11 : (Dafny.IMap.get args.st.extra cview h10).vstable = true)
    (h12 : ((Dafny.IMap.get args.st.extra cview h10).vdeadline.isNone = true →
      ¬ AbstractView.MajoritySent
        (ProofBuilder.nodesOverNat args.st.nodes cview)))
    (h13 : ∀ h' : Dafny.IMap.Mem (next args).extra cview,
      (Dafny.IMap.get (next args).extra cview h').vdeadline.isNone = true) :
    ¬ AbstractView.MajoritySent
        (ProofBuilder.nodesOverNat (next args).nodes cview) := by
  simp only at h6
  obtain ⟨hd', hdc⟩ := h6
  have hN : next args = next' args := simplify_next' args h1.1 h2
  obtain ⟨hx0, hvnc, hpvc⟩ := h1.1 cview
  have hpv : (Dafny.IMap.get args.st.extra cview h10).params.view = cview :=
      hpvc
  obtain ⟨hm', -, -⟩ := h3.1 cview
  have hvd' := h13 hm'
  by_cases hloc : ∃ dest ctx l q, args.tr.base = .local_ dest ctx l ∧
      args.qy = some q ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨dest, ctx, l, q, hb, hq, hd, hs⟩ := hloc
    have hm : Dafny.IMap.Mem args.st.nodes[dest]!.get! cview :=
        hvnc dest ⟨hd, hs⟩
    obtain ⟨-, -, -, hex, hnodes⟩ :=
        pi_next_local_view args dest ctx l hb q hq hd hs cview h10 hm
    have hex' : (next args).extra cview = (next' args).extra cview := by rw [hN]
    rw [hex] at hex'
    have hget := Dafny.IMap.get_of_eq_some _ _ _ hex' hm'
    rw [hget, Option.isNone_iff_eq_none] at hvd'
    rw [hN, hnodes]
    have hbn := mv_nodesOverNat_bang args.st.nodes cview hvnc dest
    have hdl :
        dest < (ProofBuilder.nodesOverNat args.st.nodes cview).length := by
      rw [mv_nodesOverNat_length]; exact hd
    have hds : (ProofBuilder.nodesOverNat args.st.nodes cview)[dest]! =
        some (args.st.nodes[dest]!.get! cview).get! := by
      rw [hbn]; rcases hx : args.st.nodes[dest]! with _ | m
      · rw [hx] at hs; cases hs
      · rfl
    have hds' : (ProofBuilder.nodesOverNat args.st.nodes cview)[dest]!.isSome =
        true := by rw [hds]; rfl
    let a : NextArgs' P M Nonce :=
      { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
                 args.codec, tr := args.tr,
                qy := q },
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra cview h10,
          ProofBuilder.nodesOverNat args.st.nodes cview⟩,
        node := (args.st.nodes[dest]!.get! cview).get!,
        view := cview }
    rcases hbv : baseV' args.crypto args.codec args.tr.base q
        cview with g | ⟨d, vctx, l'⟩
    ·
      obtain ⟨he, hn⟩ := rt_b_view_global a g hbv
      rw [he] at hvd'
      rw [hn]
      have hset : (ProofBuilder.nodesOverNat args.st.nodes cview).set dest
          (some (args.st.nodes[dest]!.get! cview).get!) =
          ProofBuilder.nodesOverNat args.st.nodes cview := by
        rw [← hds, getElem!_pos _ dest hdl, List.set_getElem_self]
      rw [hset]
      exact h12 (by rw [hvd']; rfl)
    · have R := rt_b_vdeadline_local a dest ctx l hb hdl hds' d vctx l' hbv h7
        h11 hvd'
      simp only at R
      rcases R with hA | ⟨hR1, hR2⟩
      · exfalso
        apply rt_b_not_allDelivered args.pcall0 args.codec (next args) h3 cview
          (by rw [← hdc, ← hd']; exact rt_b_pick_dormant _ h3.2.1)
        rw [hN, hnodes]; exact hA
      · intro hM'
        by_cases hM : AbstractView.MajoritySent
            (ProofBuilder.nodesOverNat args.st.nodes cview)
        · by_cases hv :
              (Dafny.IMap.get args.st.extra cview h10).vdeadline.isSome = true
          · exact hR1 ⟨hM, hv⟩
          · exact h12 (by simpa using hv) hM
        · exact hR2 ⟨hM, hM'⟩
  ·
    have hsame : (next args).nodes = args.st.nodes ∧
        (Dafny.IMap.get (next args).extra cview hm').vdeadline =
          (Dafny.IMap.get args.st.extra cview h10).vdeadline := by
      rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
      · refine ⟨gs_next_global_nodes args g hb, ?_⟩
        obtain ⟨_, e⟩ :=
            global_extra_stable_aux args cview (by rw [hb]; trivial) h10
        exact congrArg (·.vdeadline) e
      · have : args.qy = none ∨ ¬ (dest < args.st.nodes.length ∧
            args.st.nodes[dest]!.isSome = true) := by
          rcases hq : args.qy with _ | q
          · exact Or.inl rfl
          · exact Or.inr fun hd => hloc ⟨dest, ctx, l, q, hb, hq, hd⟩
        obtain ⟨hn, he⟩ := rn_next_local_nodes_none args dest ctx l hb this
        refine ⟨hn, ?_⟩
        unfold Dafny.IMap.get; simp only [he]
    rw [hsame.1]
    rw [hsame.2] at hvd'
    exact h12 hvd'

theorem rt_c_measure_not_stable {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractMultiview.Task) (st : State P) (h : ¬ st.stable = true) :
    measure_ codec atask st = ((9, 0), .stabilizeF) := by
  unfold measure_; exact ite_eq_left h

private theorem rt_c_ite_le {q : Prop} [Decidable q] {a b n : Nat}
    (ha : a ≤ n) (hb : b ≤ n) : (if q then a else b) ≤ n := by
  split_ifs; exacts [ha, hb]

private theorem rt_c_dite_le {q : Prop} [Decidable q] {a : q → Nat}
    {b : ¬ q → Nat} {n : Nat}
    (ha : ∀ h, a h ≤ n) (hb : ∀ h, b h ≤ n) : (if h : q then a h else b h) ≤
      n := by
  split_ifs with h; exacts [ha h, hb h]

theorem rt_c_measure_stable_le {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractMultiview.Task) (st : State P) (h : st.stable = true) :
    (measure_ codec atask st).1.1 ≤ 8 := by
  unfold measure_
  simp only [h, not_true_eq_false, ↓reduceIte]
  simp only [apply_ite
    (fun p : (Nat × Nat) × ProofBuilder.AbstractTask Task => p.1.1),
    apply_dite (fun p : (Nat × Nat) × ProofBuilder.AbstractTask Task => p.1.1)]
  repeat' (first | decide | apply rt_c_ite_le | apply rt_c_dite_le | intro)

theorem rt_c_measure_sync_le {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractMultiview.Task) (st : State P) (h : st.stable = true)
    (hs : SyncOk st) : (measure_ codec atask st).1.1 ≤ 7 := by
  unfold measure_
  simp only [h, not_true_eq_false, ↓reduceIte, hs]
  simp only [apply_ite
    (fun p : (Nat × Nat) × ProofBuilder.AbstractTask Task => p.1.1),
    apply_dite (fun p : (Nat × Nat) × ProofBuilder.AbstractTask Task => p.1.1)]
  repeat' (first | decide | apply rt_c_ite_le | apply rt_c_dite_le | intro)

noncomputable def rtCdv {P : Type} (st : State P) : Nat :=
  pickFirstDormantView st.nodes 0 (anyDormantView st.nodes)

def RtCatc {P : Type} (st : State P) : Prop :=
  ∃ h : Dafny.IMap.Mem st.extra
    (pickFirstViewAboutToCommit st.extra 0 (anyDormantView st.nodes)),
    ViewAboutToCommit (Dafny.IMap.get st.extra
      (pickFirstViewAboutToCommit st.extra 0 (anyDormantView st.nodes)) h)

theorem rt_cm_low {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractMultiview.Task) (st : State P) (h : st.stable = true)
    (h1 : rtCdv st = 0 ∨ RtCatc st) : (measure_ codec atask st).1.1 ≤ 1 := by
  unfold measure_
  simp only [h, not_true_eq_false, ↓reduceIte]
  by_cases h0 : rtCdv st = 0
  · have h0' : pickFirstDormantView st.nodes 0 (anyDormantView st.nodes) = 0 :=
        h0
    simp [h0']
  · have h1' : RtCatc st := h1.resolve_left h0
    have h0' : ¬ pickFirstDormantView st.nodes 0 (anyDormantView st.nodes) =
        0 := h0
    have h1'' := h1'
    unfold RtCatc at h1''
    simp only [h0', ↓reduceIte, h1'']
    exact Nat.le_refl _

theorem rt_cm8 {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractMultiview.Task) (st : State P) (h : st.stable = true)
    (h0 : rtCdv st ≠ 0) (hx : ¬ RtCatc st) (hs : ¬ SyncOk st) :
    measure_ codec atask st = ((8, 0), .tickF) := by
  unfold measure_
  have h0' : ¬ pickFirstDormantView st.nodes 0 (anyDormantView st.nodes) = 0 :=
      h0
  unfold RtCatc at hx
  simp only [h, not_true_eq_false, ↓reduceIte, h0', hx, hs, not_false_eq_true]

theorem rt_cm7 {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractMultiview.Task) (st : State P) (h : st.stable = true)
    (h0 : rtCdv st ≠ 0) (hx : ¬ RtCatc st) (hs : SyncOk st)
    (h3 : rtCdv st < 3) :
    measure_ codec atask st = ((7, 4 - rtCdv st), .extraF (rtCdv st - 1,
        .terminateF
          (SeqUtil.find (AbstractMultiview.seqHonest st.nodes)))) := by
  unfold measure_
  have h0' : ¬ pickFirstDormantView st.nodes 0 (anyDormantView st.nodes) = 0 :=
      h0
  have h3' : pickFirstDormantView st.nodes 0 (anyDormantView st.nodes) < 3 := h3
  unfold RtCatc at hx
  simp only [h, not_true_eq_false, ↓reduceIte, h0', hx, hs, h3']
  rfl

theorem rt_cm_big {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractMultiview.Task) (st : State P) (h : st.stable = true)
    (h0 : rtCdv st ≠ 0) (hx : ¬ RtCatc st) (hs : SyncOk st)
    (h3 : ¬ rtCdv st < 3) (hc : Dafny.IMap.Mem st.extra (rtCdv st - 1)) :
    let cview := rtCdv st - 1
    let cextra := Dafny.IMap.get st.extra cview hc
    let first := SeqUtil.find (AbstractMultiview.seqHonest st.nodes)
    let duration := ProtocolDefinitions.duration cextra.params.duration0
      st.nodes.length cextra.params.view
    measure_ codec atask st =
      if cextra.vstable = true ∧ CommittingViewAboutToStart st cview then
        ((2, 0), .extraF (rtCdv st - 2, .terminateF
          (ProtocolDefinitions.leader cextra.params.leader0
              st.nodes.length cview)))
      else if cextra.vstable = true ∧
            AbstractView.DelayOk st.delay duration then
        ((3, if honestLeaderMeasure st cview ≤ 1 ∧
            ¬ ViewSynchronized st cview then
            st.nodes.length + st.nodes.length +
                4 else honestLeaderMeasure st cview),
          .extraF (cview, .terminateF first))
      else if cextra.vstable = true then
        ((5, delayOkMeasure st cview), .extraF (cview, .terminateF first))
      else
        ((6, 0), .extraF (cview, .terminateF first)) := by
  intro cview cextra first duration
  unfold measure_
  have h0' : ¬ pickFirstDormantView st.nodes 0 (anyDormantView st.nodes) = 0 :=
      h0
  have h3' : ¬ pickFirstDormantView st.nodes 0 (anyDormantView st.nodes) < 3 :=
      h3
  have hc' : ¬ ¬ Dafny.IMap.Mem st.extra
      (pickFirstDormantView st.nodes 0 (anyDormantView st.nodes) - 1) :=
        not_not.mpr hc
  unfold RtCatc at hx
  simp only [h, not_true_eq_false, ↓reduceIte, h0', hx, hs, h3', hc',
    ↓reduceDIte]
  rfl

theorem rt_cm_le6 {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractMultiview.Task) (st : State P) (h : st.stable = true)
    (h0 : rtCdv st ≠ 0) (hx : ¬ RtCatc st) (hs : SyncOk st)
    (h3 : ¬ rtCdv st < 3) : (measure_ codec atask st).1.1 ≤ 6 := by
  unfold measure_
  have h0' : ¬ pickFirstDormantView st.nodes 0 (anyDormantView st.nodes) = 0 :=
      h0
  have h3' : ¬ pickFirstDormantView st.nodes 0 (anyDormantView st.nodes) < 3 :=
      h3
  unfold RtCatc at hx
  simp only [h, not_true_eq_false, ↓reduceIte, h0', hx, hs, h3']
  split_ifs <;> simp

theorem rt_cm_le5 {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractMultiview.Task) (st : State P) (h : st.stable = true)
    (h0 : rtCdv st ≠ 0) (hx : ¬ RtCatc st) (hs : SyncOk st)
    (h3 : ¬ rtCdv st < 3) (hc : Dafny.IMap.Mem st.extra (rtCdv st - 1))
    (hv : (Dafny.IMap.get st.extra (rtCdv st - 1) hc).vstable = true) :
    (measure_ codec atask st).1.1 ≤ 5 := by
  rw [rt_cm_big codec atask st h h0 hx hs h3 hc]
  split_ifs <;> simp_all

noncomputable def RtCGoal {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) : Prop :=
  let m := measure_ args.codec atask args.st
  let m' := measure_ args.codec atask (next args)
  let ast := ProofBuilder.semiInterpretStateExtra args.codec
    (interpretExtra args.pcall0) interpretNode args.st
  let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
      (AbstractMultiview.ExtraTransition (Private P)) :=
    { base := args.tr.base,
      abs := interpretTransition args.pcall0 args.cparams args.crypto args.codec
        args.st args.tr args.qy }
  let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
    { base := ProofBuilder.restrictTransition MultiviewImplementation.context
        args.crypto
        args.codec args.ctx0 args.qy args.tr.base, abs := args.tr.abs }
  AbstractMultiview.Fair ((interpretPrivateCall args.pcall0) args.codec)
    args.crypto args.codec atask ast atr ∨
  (m'.1.1 < m.1.1 ∨ (m'.1.1 = m.1.1 ∧ m'.1.2 < m.1.2)) ∨
  (¬ ProofBuilder.Fair TickOk
      (Fair args.pcall0 args.cparams args.ctx0 args.qy args.crypto args.codec)
        m.2 args.st rtr ∧
    m.1 = m'.1 ∧ m.2 = m'.2)

theorem rtCGoal_task {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (h : ReachableTaskGoal args atask) :
      RtCGoal args atask := h

theorem rt_c_stable {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h : args.st.stable = true) : (next args).stable = true := by
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · rcases (rn_next_global_time args g hb).2.2 with e | e <;> rw [e]; exact h
  · rw [(rn_next_local_time args dest ctx l hb).2.2]; exact h

theorem rt_c_delay {M P Nonce : Type} (args : NextArgs M P Nonce) :
    (next args).delay = args.st.delay := by
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · exact (rn_next_global_time args g hb).2.1
  · exact (rn_next_local_time args dest ctx l hb).2.1

theorem rt_cNext_stabilize {M P Nonce : Type} (args : NextArgs M P Nonce)
    (hb : args.tr.base = .global .stabilize) : (next args).stable = true := by
  unfold next
  simp [hb]

theorem rt_c_honest {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args) :
    (next args).nodes.length = args.st.nodes.length ∧
    AbstractMultiview.seqHonest (next args).nodes =
      AbstractMultiview.seqHonest args.st.nodes := by
  rw [simplify_next' args h1.1 h2]
  exact mv_next'_honest args

theorem rt_c_params {M P Nonce : Type} (args : NextArgs M P Nonce)
    (v : View) (h : Dafny.IMap.Mem args.st.extra v)
    (h' : Dafny.IMap.Mem (next args).extra v) :
    (Dafny.IMap.get (next args).extra v h').params =
      (Dafny.IMap.get args.st.extra v h).params := by
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · obtain ⟨_, e⟩ := global_extra_stable_aux args v (by rw [hb]; trivial) h
    exact congrArg (·.params) e
  · by_cases hv : args.qy.isSome = true ∧ (dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true)
    · obtain ⟨qy, hqy⟩ := Option.isSome_iff_exists.mp hv.1
      obtain ⟨_, e⟩ := nextExtra_at args v h dest ctx l hb hv.2 qy hqy
      rw [e, rn_nextExtraView_params]
    · have hnone : args.qy = none ∨ ¬ (dest < args.st.nodes.length ∧
              args.st.nodes[dest]!.isSome = true) := by
        by_cases hq : args.qy.isSome = true
        · exact Or.inr (fun h => hv ⟨hq, h⟩)
        · left; simpa using hq
      obtain ⟨-, he⟩ := rn_next_local_nodes_none args dest ctx l hb hnone
      have : Dafny.IMap.get (next args).extra v h' =
          Dafny.IMap.get args.st.extra v h := by
        unfold Dafny.IMap.get; simp only [he]
      rw [this]

theorem rt_c_dv_dormant {P : Type} (st : State P)
    (h : ExistsDormantView st.nodes) : DormantView st.nodes (rtCdv st) := by
  have hb := tk_anyDormantView_dormant st.nodes h
  have hs := pickFirstDormantView_spec st.nodes 0 (anyDormantView st.nodes)
  unfold rtCdv
  generalize pickFirstDormantView st.nodes 0 (anyDormantView st.nodes) =
      res at hs ⊢
  generalize anyDormantView st.nodes = bound at hb hs
  unfold FirstDormantView at hs
  unfold View at *
  split_ifs at hs with g1 g2 g3
  · subst hs; exact tk_dormantView_mono st.nodes bound 0 g1 hb
  · subst hs; exact g2
  · exact hs.2.2.2
  · have : res = bound := by omega
    subst this; exact hb

theorem rt_c_dv_pos {M P : Type} (codec : Codec.Bytes (View × M))
    (pcall0 : PrePrivateCall M P) (st : State P)
    (h1 : Invar' pcall0 codec st) (dest : Nat)
    (hd : dest < st.nodes.length) (hs : st.nodes[dest]!.isSome = true)
    (ha : AbstractMultiview.AllNodesStarted
      (ProofBuilder.semiInterpretStateExtra codec
      (interpretExtra pcall0) interpretNode st).nodes) : rtCdv st ≠ 0 := by
  intro h0
  have hdv := rt_c_dv_dormant st h1.2.1
  rw [h0] at hdv
  have hn0 := hdv 0 (Nat.le_refl _) dest
  obtain ⟨-, hvn, -⟩ := h1.1 0
  have hm : Dafny.IMap.Mem st.nodes[dest]!.get! 0 := hvn dest ⟨hd, hs⟩
  have hv := hn0 ⟨hd, hs, hm⟩
  have hs' : (ProofBuilder.semiInterpretStateExtra codec
      (interpretExtra pcall0) interpretNode st).nodes[dest]!.isSome = true := by
    rw [rn_ast_nodes, rn_semi_nodes_get, Option.isSome_map]; exact hs
  have ha' := (AbstractMultiview.allNodesStarted_iff _).1 ha dest
    ⟨by rw [rn_ast_nodes, rn_semi_nodes_length]; exact hd, hs'⟩
  rw [rn_ast_nodes, rn_semi_nodes_get] at ha'
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  rw [hx] at ha' hm hv
  simp only [Option.map_some, Option.get!_some] at ha' hm hv
  rw [(rn_interpretNode_fields codec st dest x hm).2.2, Option.isSome_map]
      at ha'
  simp_all

theorem rt_c_partial_next {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (hp : PartialInvar args.pcall0 args.codec args.st) (hCS : TkCtx args) :
    PartialInvar args.pcall0 args.codec (next args) := by
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · exact interpretContextOk_global_stable_aux args h2 (by rw [hb]; trivial) hp
  · by_cases hd : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · have hg := tkCtx_gate args hCS dest ctx l hb hd
      exact partialInvar_next_local args h1 h2 h3 dest ctx l hb hp hg.1 hg.2
    · have hnone : args.qy = none ∨
          ¬ (dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome =
              true) := Or.inr hd
      obtain ⟨hn, he⟩ := rn_next_local_nodes_none args dest ctx l hb hnone
      exact gs_partialInvar_time args.pcall0 args.codec args.st
        (next args) he hn (by rw [(rn_next_local_time args dest ctx l hb).1]) hp

theorem rt_c_progress {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task)
    (h : (measure_ args.codec atask (next args)).1.1 <
        (measure_ args.codec atask args.st).1.1) :
    RtCGoal args atask := Or.inr (Or.inl (Or.inl h))

theorem rt_c_progress2 {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task)
    (h : (measure_ args.codec atask (next args)).1.1 =
        (measure_ args.codec atask args.st).1.1)
    (h' : (measure_ args.codec atask (next args)).1.2 <
        (measure_ args.codec atask args.st).1.2) :
    RtCGoal args atask := Or.inr (Or.inl (Or.inr ⟨h, h'⟩))

theorem rt_c_same {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task)
    (h : measure_ args.codec atask (next args) =
        measure_ args.codec atask args.st) (hf : ¬ ProofBuilder.Fair TickOk
      (Fair args.pcall0 args.cparams args.ctx0 args.qy args.crypto args.codec)
      (measure_ args.codec atask args.st).2 args.st
      { base := ProofBuilder.restrictTransition MultiviewImplementation.context
          args.crypto
          args.codec args.ctx0 args.qy args.tr.base, abs := args.tr.abs }) :
    RtCGoal args atask := Or.inr (Or.inr ⟨hf, by rw [h], by rw [h]⟩)

theorem rt_c_dv_cases {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args)) :
    (FirstDormantViewChanges args → rtCdv (next args) = rtCdv args.st + 1) ∧
    (¬ FirstDormantViewChanges args → rtCdv (next args) = rtCdv args.st) := by
  have :=
      next_firstDormantView args h1 h3 h2 (tk_anyDormantView_dormant _ h1.2.1)
  dsimp only at this
  split_ifs at this with hc
  · exact ⟨fun _ => this, fun h => absurd hc h⟩
  · exact ⟨fun h => absurd h hc, fun _ => this⟩

theorem rt_c_fair_changes {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (hP : PartialInvar args.pcall0 args.codec args.st) (hCS : TkCtx args)
    (hs : args.st.stable = true) (hte :
      let ast := ProofBuilder.semiInterpretStateExtra args.codec
        (interpretExtra args.pcall0) interpretNode args.st
      let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
          (AbstractMultiview.ExtraTransition (Private P)) :=
        { base := args.tr.base,
          abs := interpretTransition args.pcall0 args.cparams args.crypto
            args.codec args.st args.tr args.qy }
      AbstractMultiview.TerminationEnabled ast atr atask)
    (t : View) (x : NodeID)
    (hm : (measure_ args.codec atask args.st).2 = .extraF (t, .terminateF x))
    (ht : t + 1 = rtCdv args.st)
    (hf : ProofBuilder.Fair TickOk
      (Fair args.pcall0 args.cparams args.ctx0 args.qy args.crypto args.codec)
        (measure_ args.codec atask args.st).2 args.st
      { base := ProofBuilder.restrictTransition MultiviewImplementation.context
          args.crypto
          args.codec args.ctx0 args.qy args.tr.base, abs := args.tr.abs }) :
    rtCdv (next args) = rtCdv args.st + 1 := by
  apply (rt_c_dv_cases args h1 h2 h3).1
  refine task_changes_firstDormantView args atask h1 h2 h3 hP hCS
    (by cases atask; trivial) hs
    ⟨hte, ((AbstractMultiview.terminationEnabled_old _ _ _).1 hte).2.2.2⟩ ?_ hf
  dsimp only
  rw [hm]
  exact ⟨ht, trivial⟩

theorem rt_c_not_stable {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (hs : ¬ args.st.stable = true) :
      RtCGoal args atask := by
  have hm := rt_c_measure_not_stable args.codec atask args.st hs
  by_cases hs' : (next args).stable = true
  · right; left; left
    have := rt_c_measure_stable_le args.codec atask (next args) hs'
    rw [hm]; simp only; omega
  · right; right
    have hm' := rt_c_measure_not_stable args.codec atask (next args) hs'
    refine ⟨?_, by rw [hm, hm'], by rw [hm, hm']⟩
    rw [hm]
    intro hf
    apply hs'
    apply rt_cNext_stabilize
    revert hf
    simp only [ProofBuilder.Fair, ProofBuilder.restrictTransition]
    rcases args.tr.base with g | ⟨dest, ctx, l⟩
    · cases g <;> simp
    · simp

structure RtCCtx {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) : Prop where
  h1 : Invar' args.pcall0 args.codec args.st
  h2 : QueryValidity args
  h3 : Invar' args.pcall0 args.codec (next args)
  hs : args.st.stable = true
  hte : AbstractMultiview.TerminationEnabled
    (ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st)
    { base := args.tr.base,
      abs := interpretTransition args.pcall0 args.cparams args.crypto
        args.codec args.st args.tr args.qy } atask
  hnf : ¬ AbstractMultiview.Fair ((interpretPrivateCall args.pcall0) args.codec)
    args.crypto args.codec atask
    (ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st)
    { base := args.tr.base,
      abs := interpretTransition args.pcall0 args.cparams args.crypto
        args.codec args.st args.tr args.qy }
  hp : PartialInvar args.pcall0 args.codec args.st
  hp' : PartialInvar args.pcall0 args.codec (next args)
  hCS : TkCtx args
  hdv : rtCdv args.st ≠ 0
  hx : ¬ RtCatc args.st

theorem rt_c_dv_step {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (c : RtCCtx args atask) :
    rtCdv (next args) = rtCdv args.st ∨
      rtCdv (next args) = rtCdv args.st + 1 := by
  by_cases hc : FirstDormantViewChanges args
  · exact Or.inr ((rt_c_dv_cases args c.h1 c.h2 c.h3).1 hc)
  · exact Or.inl ((rt_c_dv_cases args c.h1 c.h2 c.h3).2 hc)

theorem rt_c_fair_term {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (c : RtCCtx args atask)
    (t : View) (x : NodeID)
    (hm : (measure_ args.codec atask args.st).2 = .extraF (t, .terminateF x))
    (ht : t + 1 = rtCdv args.st) (hf : ProofBuilder.Fair TickOk
      (Fair args.pcall0 args.cparams args.ctx0 args.qy args.crypto args.codec)
      (measure_ args.codec atask args.st).2 args.st
      { base := ProofBuilder.restrictTransition MultiviewImplementation.context
          args.crypto
          args.codec args.ctx0 args.qy args.tr.base, abs := args.tr.abs }) :
    rtCdv (next args) = rtCdv args.st + 1 :=
  rt_c_fair_changes args atask c.h1 c.h2 c.h3 c.hp c.hCS c.hs c.hte t x hm ht hf

theorem rt_c_vstable_next {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (c : RtCCtx args atask)
    (v : View) (hv : v ≠ 0) (hm : Dafny.IMap.Mem args.st.extra v)
    (hvs : (Dafny.IMap.get args.st.extra v hm).vstable = true) :
    ∃ h' : Dafny.IMap.Mem (next args).extra v,
      (Dafny.IMap.get (next args).extra v h').vstable = true :=
  view_protocolStable_next args v c.h1 c.h2 c.hp.1
    (fun h => absurd h hv) hm c.hs hvs

theorem rt_c_vstable_dv {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (c : RtCCtx args atask)
    (hm : Dafny.IMap.Mem args.st.extra (rtCdv args.st)) :
    (Dafny.IMap.get args.st.extra (rtCdv args.st) hm).vstable = true := by
  have hd := rt_c_dv_dormant args.st c.h1.2.1
  obtain ⟨-, hvn, -⟩ := c.h1.1 (rtCdv args.st)
  have hn : NoNodesStartedView args.st.nodes (rtCdv args.st) :=
      hd _ (Nat.le_refl _)
  have hn1 := (convert_noNodesStartedView args.st.nodes _ hvn).1 hn
  exact ((c.hp.1 (rtCdv args.st) hm).1 hn1).1

theorem rt_cdom {P : Type} (st : State P) (v : View)
    (hm : Dafny.IMap.Mem st.extra v) : delayOkMeasure st v =
      let d := ProtocolDefinitions.duration
        (Dafny.IMap.get st.extra v hm).params.duration0
        st.nodes.length (Dafny.IMap.get st.extra v hm).params.view
      if d < AbstractView.delayLowerBound st.delay then AbstractView.delayLowerBound st.delay - d
      else 0 := by
  unfold delayOkMeasure
  simp only [hm, not_true_eq_false, ↓reduceDIte]

theorem rt_c_params_at {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (c : RtCCtx args atask)
    (v w : View) (hv : Dafny.IMap.Mem args.st.extra v)
    (hw : Dafny.IMap.Mem (next args).extra w) :
    (Dafny.IMap.get (next args).extra w hw).params.view = w ∧
    (Dafny.IMap.get (next args).extra w hw).params.duration0 =
      (Dafny.IMap.get args.st.extra v hv).params.duration0 ∧
    (Dafny.IMap.get (next args).extra w hw).params.leader0 =
      (Dafny.IMap.get args.st.extra v hv).params.leader0 := by
  obtain ⟨hw0, -, hpw⟩ := c.h1.1 w
  obtain ⟨_, _, e1, e2⟩ := views_match_params args w v c.h1
  have hp := rt_c_params args w hw0 hw
  refine ⟨?_, ?_, ?_⟩
  · rw [hp]; exact hpw
  · rw [hp]; exact e2
  · rw [hp]; exact e1

theorem rt_c_dv_le_bound {P : Type} (st : State P) :
    rtCdv st ≤ anyDormantView st.nodes := by
  have hs := pickFirstDormantView_spec st.nodes 0 (anyDormantView st.nodes)
  unfold rtCdv
  generalize pickFirstDormantView st.nodes 0 (anyDormantView st.nodes) =
      res at hs ⊢
  generalize anyDormantView st.nodes = bound at hs ⊢
  unfold FirstDormantView at hs
  unfold View at *
  split_ifs at hs with g1 g2 <;> (try omega)

theorem rt_c_atc_of {P : Type} (st : State P) (v : View)
    (hv : v < anyDormantView st.nodes)
    (h : ∃ hm : Dafny.IMap.Mem st.extra v, ViewAboutToCommit
        (Dafny.IMap.get st.extra v hm)) : RtCatc st := by
  have hs :=
      pickFirstViewAboutToCommit_spec st.extra 0 (anyDormantView st.nodes)
  unfold RtCatc
  generalize pickFirstViewAboutToCommit st.extra 0 (anyDormantView st.nodes) =
      res at hs ⊢
  generalize anyDormantView st.nodes = bound at hs hv
  unfold FirstViewAboutToCommit at hs
  unfold View at *
  split_ifs at hs with g1 g2 g3
  · omega
  · subst hs; exact g2
  · exact hs.2.2.2
  · exfalso
    have hr : res = bound := by omega
    obtain ⟨hm, hc⟩ := h
    exact hs.2.2.1 v ⟨Nat.zero_le _, hr ▸ hv⟩ hm hc

theorem rt_chlm {P : Type} (st : State P) (v : View)
    (hm : Dafny.IMap.Mem st.extra v) : honestLeaderMeasure st v =
      let L :=
        ProtocolDefinitions.leader (Dafny.IMap.get st.extra v hm).params.leader0
        st.nodes.length v
      let first := SeqUtil.find (AbstractMultiview.seqHonest st.nodes)
      if L < first then first - L
      else 1 + (if L < st.nodes.length then st.nodes.length - 1 - L else 0) +
                         first := by
  unfold honestLeaderMeasure
  simp only [hm, not_true_eq_false, ↓reduceDIte]

theorem rt_chlm_pos {P : Type} (st : State P) (v : View)
    (hm : Dafny.IMap.Mem st.extra v) : honestLeaderMeasure st v ≥ 1 := by
  rw [rt_chlm st v hm]
  dsimp only
  unfold NodeID
  split_ifs <;> omega

theorem rt_chlm_eq {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (c : RtCCtx args atask) (v : View) :
    honestLeaderMeasure (next args) v = honestLeaderMeasure args.st v := by
  obtain ⟨hm, -⟩ := c.h1.1 v
  obtain ⟨hm', -⟩ := c.h3.1 v
  rw [rt_chlm _ _ hm, rt_chlm _ _ hm', rt_c_params args v hm hm',
    (rt_c_honest args c.h1 c.h2).1, (rt_c_honest args c.h1 c.h2).2]

theorem rt_c_first_lt {T : Type} (nodes : List (Option T)) (d : Nat)
    (hd : d < nodes.length) (hs : nodes[d]!.isSome = true) :
    SeqUtil.find (AbstractMultiview.seqHonest nodes) < nodes.length := by
  have hl : (AbstractMultiview.seqHonest nodes).length = nodes.length :=
    (AbstractMultiview.seqHonest_spec nodes).symm
  by_contra hc
  have hlt : d < SeqUtil.find (AbstractMultiview.seqHonest nodes) := by omega
  have := SeqUtil.find_at _ d hlt
  simp only [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes, List.getElem_map]
      at this
  rw [getElem!_pos nodes d hd] at hs
  simp_all

theorem rt_c_case_tick {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (c : RtCCtx args atask)
    (hsync : ¬ SyncOk args.st) : RtCGoal args atask := by
  have hm := rt_cm8 args.codec atask args.st c.hs c.hdv c.hx hsync
  have hs' := rt_c_stable args c.hs
  by_cases hsync' : SyncOk (next args)
  · apply rt_c_progress
    have := rt_c_measure_sync_le args.codec atask (next args) hs' hsync'
    rw [hm]; simp only; omega
  by_cases hlow : rtCdv (next args) = 0 ∨ RtCatc (next args)
  · apply rt_c_progress
    have := rt_cm_low args.codec atask (next args) hs' hlow
    rw [hm]; simp only; omega
  rw [not_or] at hlow
  have hm' := rt_cm8 args.codec atask (next args) hs' hlow.1 hlow.2 hsync'
  apply rt_c_same args atask (by rw [hm, hm'])
  intro hf
  apply hsync'
  refine syncOk_step args atask c.h1 c.h2 c.h3 ?_ c.hs hsync
  dsimp only
  rw [hm] at hf ⊢
  exact ⟨trivial, hf⟩

theorem rt_c_case7 {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (c : RtCCtx args atask)
    (hsync : SyncOk args.st)
    (h3v : rtCdv args.st < 3) : RtCGoal args atask := by
  have hm := rt_cm7 args.codec atask args.st c.hs c.hdv c.hx hsync h3v
  have hs' := rt_c_stable args c.hs
  have hsync' := syncOk_stable args c.h1 c.h2 c.h3 c.hs hsync
  by_cases hlow : rtCdv (next args) = 0 ∨ RtCatc (next args)
  · apply rt_c_progress
    have := rt_cm_low args.codec atask (next args) hs' hlow
    rw [hm]; simp only; omega
  rw [not_or] at hlow
  have hcases : rtCdv (next args) = rtCdv args.st ∨
      rtCdv (next args) = rtCdv args.st + 1 := by
    by_cases hc : FirstDormantViewChanges args
    · exact Or.inr ((rt_c_dv_cases args c.h1 c.h2 c.h3).1 hc)
    · exact Or.inl ((rt_c_dv_cases args c.h1 c.h2 c.h3).2 hc)
  have hfair : ProofBuilder.Fair TickOk
      (Fair args.pcall0 args.cparams args.ctx0 args.qy args.crypto args.codec)
        (measure_ args.codec atask args.st).2 args.st
      { base := ProofBuilder.restrictTransition MultiviewImplementation.context
          args.crypto
          args.codec args.ctx0 args.qy args.tr.base, abs := args.tr.abs } →
      rtCdv (next args) = rtCdv args.st + 1 := fun hf =>
    rt_c_fair_changes args atask c.h1 c.h2 c.h3 c.hp c.hCS c.hs c.hte
      _ _ (by rw [hm])
      (by have := c.hdv; unfold View at *; omega) hf
  by_cases h3v' : rtCdv (next args) < 3
  · have hm' :=
        rt_cm7 args.codec atask (next args) hs' hlow.1 hlow.2 hsync' h3v'
    rcases hcases with e | e
    · apply rt_c_same args atask
      · rw [hm, hm', e, (rt_c_honest args c.h1 c.h2).2]
      · intro hf; have := hfair hf; omega
    · apply rt_c_progress2 args atask
      · rw [hm, hm']
      · rw [hm, hm', e]; simp only; omega
  · apply rt_c_progress
    have := rt_cm_le6 args.codec atask (next args) hs' hlow.1 hlow.2 hsync' h3v'
    rw [hm]; simp only; omega

theorem rt_c_case6 {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (c : RtCCtx args atask)
    (hsync : SyncOk args.st) (h3v : ¬ rtCdv args.st < 3)
    (hc : Dafny.IMap.Mem args.st.extra (rtCdv args.st - 1))
    (hnv : ¬ (Dafny.IMap.get args.st.extra (rtCdv args.st - 1) hc).vstable =
        true) : RtCGoal args atask := by
  have hm := rt_cm_big args.codec atask args.st c.hs c.hdv c.hx hsync h3v hc
  dsimp only at hm
  simp only [hnv, Bool.false_eq_true, false_and, ↓reduceIte] at hm
  have hs' := rt_c_stable args c.hs
  have hsync' := syncOk_stable args c.h1 c.h2 c.h3 c.hs hsync
  by_cases hlow : rtCdv (next args) = 0 ∨ RtCatc (next args)
  · apply rt_c_progress
    have := rt_cm_low args.codec atask (next args) hs' hlow
    rw [hm]; simp only; omega
  rw [not_or] at hlow
  have hcases := rt_c_dv_step args atask c
  have h3v' : ¬ rtCdv (next args) < 3 := by omega
  obtain ⟨hc', -⟩ := c.h3.1 (rtCdv (next args) - 1)
  by_cases hv' :
      (Dafny.IMap.get (next args).extra (rtCdv (next args) - 1) hc').vstable =
      true
  · apply rt_c_progress
    have := rt_cm_le5 args.codec atask (next args) hs' hlow.1 hlow.2
        hsync' h3v' hc' hv'
    rw [hm]; simp only; omega
  rcases hcases with e | e
  · have hm' :=
        rt_cm_big args.codec atask (next args) hs' hlow.1 hlow.2 hsync' h3v' hc'
    dsimp only at hm'
    simp only [hv', Bool.false_eq_true, false_and, ↓reduceIte] at hm'
    apply rt_c_same args atask
    · rw [hm, hm', e, (rt_c_honest args c.h1 c.h2).2]
    · intro hf
      have := rt_c_fair_term args atask c (rtCdv args.st - 1) _ (by rw [hm])
        (by have := c.hdv; unfold View; omega) hf
      omega
  · exfalso; apply hv'
    obtain ⟨hd, -⟩ := c.h1.1 (rtCdv args.st)
    obtain ⟨h', hv⟩ := rt_c_vstable_next args atask c _ c.hdv hd
        (rt_c_vstable_dv args atask c hd)
    have e' : rtCdv (next args) - 1 = rtCdv args.st := by omega
    have key : ∀ (v : Nat) (hh : Dafny.IMap.Mem (next args).extra v), v =
        rtCdv args.st →
        (Dafny.IMap.get (next args).extra v hh).vstable = true := by
      rintro v hh rfl; exact hv
    exact key _ hc' e'

theorem rt_c_case5 {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (c : RtCCtx args atask)
    (hsync : SyncOk args.st) (h3v : ¬ rtCdv args.st < 3)
    (hc : Dafny.IMap.Mem args.st.extra (rtCdv args.st - 1))
    (hv : (Dafny.IMap.get args.st.extra (rtCdv args.st - 1) hc).vstable = true)
    (hcv : ¬ CommittingViewAboutToStart args.st (rtCdv args.st - 1))
    (hdo : ¬ AbstractView.DelayOk args.st.delay (ProtocolDefinitions.duration
      (Dafny.IMap.get args.st.extra (rtCdv args.st - 1) hc).params.duration0
        args.st.nodes.length
      (Dafny.IMap.get args.st.extra (rtCdv args.st - 1) hc).params.view)) :
    RtCGoal args atask := by
  have hm := rt_cm_big args.codec atask args.st c.hs c.hdv c.hx hsync h3v hc
  dsimp only at hm
  simp only [hv, hcv, hdo, and_false, ↓reduceIte] at hm
  have hs' := rt_c_stable args c.hs
  have hsync' := syncOk_stable args c.h1 c.h2 c.h3 c.hs hsync
  by_cases hlow : rtCdv (next args) = 0 ∨ RtCatc (next args)
  · apply rt_c_progress
    have := rt_cm_low args.codec atask (next args) hs' hlow
    rw [hm]; simp only; omega
  rw [not_or] at hlow
  have hcases := rt_c_dv_step args atask c
  have h3v' : ¬ rtCdv (next args) < 3 := by omega
  obtain ⟨hc', -⟩ := c.h3.1 (rtCdv (next args) - 1)
  obtain ⟨p1, p2, -⟩ := rt_c_params_at args atask c (rtCdv args.st - 1)
      (rtCdv (next args) - 1) hc hc'
  have hpv : (Dafny.IMap.get args.st.extra (rtCdv args.st - 1) hc).params.view =
      rtCdv args.st - 1 := (c.h1.1 _).2.2
  have hlen := (rt_c_honest args c.h1 c.h2).1
  have hdel := rt_c_delay args
  have hm' :=
      rt_cm_big args.codec atask (next args) hs' hlow.1 hlow.2 hsync' h3v' hc'
  dsimp only at hm'
  have hv' :
      (Dafny.IMap.get (next args).extra (rtCdv (next args) - 1) hc').vstable =
      true := by
    have key : ∀ (v : Nat) (hh : Dafny.IMap.Mem (next args).extra v),
        (∃ h' : Dafny.IMap.Mem (next args).extra v,
          (Dafny.IMap.get (next args).extra v h').vstable = true) →
        (Dafny.IMap.get (next args).extra v hh).vstable = true := by
      rintro v hh ⟨_, h⟩; exact h
    apply key
    rcases hcases with e | e
    · rw [e]
      exact rt_c_vstable_next args atask c _ (by unfold View; omega) hc hv
    · have e' : rtCdv (next args) - 1 = rtCdv args.st := by omega
      rw [e']
      obtain ⟨hd, -⟩ := c.h1.1 (rtCdv args.st)
      exact rt_c_vstable_next args atask c _ c.hdv hd
          (rt_c_vstable_dv args atask c hd)
  simp only [hv', true_and] at hm'
  by_cases g1 : CommittingViewAboutToStart (next args) (rtCdv (next args) - 1)
  · simp only [g1, ↓reduceIte] at hm'
    apply rt_c_progress; rw [hm, hm']; simp
  by_cases g2 :
      AbstractView.DelayOk (next args).delay (ProtocolDefinitions.duration
      (Dafny.IMap.get (next args).extra (rtCdv (next args) - 1)
          hc').params.duration0
      (next args).nodes.length
      (Dafny.IMap.get (next args).extra (rtCdv (next args) - 1)
          hc').params.view)
  · simp only [g1, g2, ↓reduceIte] at hm'
    apply rt_c_progress; rw [hm, hm']; simp
  simp only [g1, g2, ↓reduceIte] at hm'
  rw [p1, p2, hlen, hdel] at g2
  have hdm' : delayOkMeasure (next args) (rtCdv (next args) - 1) =
      let d := ProtocolDefinitions.duration
        (Dafny.IMap.get args.st.extra (rtCdv args.st - 1) hc).params.duration0
        args.st.nodes.length (rtCdv (next args) - 1)
      if d < AbstractView.delayLowerBound args.st.delay then
        AbstractView.delayLowerBound args.st.delay - d else 0 := by
    rw [rt_cdom _ _ hc', p1, p2, hlen, hdel]
  have hdm : delayOkMeasure args.st (rtCdv args.st - 1) =
      let d := ProtocolDefinitions.duration
        (Dafny.IMap.get args.st.extra (rtCdv args.st - 1) hc).params.duration0
        args.st.nodes.length (rtCdv args.st - 1)
      if d < AbstractView.delayLowerBound args.st.delay then
        AbstractView.delayLowerBound args.st.delay - d else 0 := by
    rw [rt_cdom _ _ hc, hpv]
  rw [hpv] at hdo
  unfold AbstractView.DelayOk at hdo g2
  rcases hcases with e | e
  · rw [e] at hm' hdm'
    apply rt_c_same args atask
    · rw [hm, hm', hdm', hdm, (rt_c_honest args c.h1 c.h2).2]
    · intro hf
      have := rt_c_fair_term args atask c (rtCdv args.st - 1) _ (by rw [hm])
        (by have := c.hdv; unfold View; omega) hf
      omega
  · rw [e] at hm' hdm' g2
    apply rt_c_progress2 args atask
    · rw [hm, hm']
    · rw [hm, hm', hdm', hdm]
      simp only [Nat.add_sub_cancel]
      have hds := ProtocolDefinitions.duration_succ
        (Dafny.IMap.get args.st.extra (rtCdv args.st - 1) hc).params.duration0
        args.st.nodes.length (rtCdv args.st - 1)
      have e2 : rtCdv args.st - 1 + 1 = rtCdv args.st := by have := c.hdv; omega
      rw [e2] at hds
      simp only [Nat.add_sub_cancel] at g2
      rw [hds] at g2 ⊢
      unfold Time at *
      split_ifs <;> omega

theorem rt_c_case2 {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (c : RtCCtx args atask)
    (hsync : SyncOk args.st) (h3v : ¬ rtCdv args.st < 3)
    (hc : Dafny.IMap.Mem args.st.extra (rtCdv args.st - 1))
    (hv : (Dafny.IMap.get args.st.extra (rtCdv args.st - 1) hc).vstable = true)
    (hcv : CommittingViewAboutToStart args.st (rtCdv args.st - 1)) :
    RtCGoal args atask := by
  have hm := rt_cm_big args.codec atask args.st c.hs c.hdv c.hx hsync h3v hc
  dsimp only at hm
  simp only [hv, hcv, and_self, ↓reduceIte] at hm
  have hs' := rt_c_stable args c.hs
  have hsync' := syncOk_stable args c.h1 c.h2 c.h3 c.hs hsync
  have e : rtCdv (next args) = rtCdv args.st :=
    committingViewAboutToStart_dormant_stable args atask _ c.h1 c.h2 c.h3
      c.hp c.hp' c.hs hcv hsync'
        (by show rtCdv args.st - 1 + 1 = rtCdv args.st; have := c.hdv; omega)
  have hdvd := rt_c_dv_dormant args.st c.h1.2.1
  have hlen := (rt_c_honest args c.h1 c.h2).1
  obtain ⟨p, hp⟩ : ∃ p, rtCdv args.st = p + 2 := ⟨rtCdv args.st - 2, by omega⟩
  have e1 : rtCdv args.st - 1 = p + 1 := by omega
  have e2 : rtCdv args.st - 2 = p := by omega
  rw [e2] at hm
  generalize hcvv : rtCdv args.st - 1 = cv at hc hv hcv hm
  have ecv : cv = p + 1 := hcvv ▸ e1
  subst ecv
  obtain ⟨hc'', -⟩ := c.h3.1 (p + 1)
  have hpp : p > 0 := by omega
  have hdvd' : DormantView args.st.nodes (p + 2) := hp ▸ hdvd
  have hcv0 := hcv
  obtain ⟨hcx, hposx, hpm, hrest⟩ := hcv
  dsimp only at hrest
  obtain ⟨hdel, hcst, hpvs, hsn, hlok, hnto, hvd, hnsb⟩ := hrest
  simp only [Nat.add_sub_cancel] at hpm
  have hte' := c.hte
  by_cases hsend :
      (Dafny.IMap.get (next args).extra (p + 1) hc'').send.isSome = true
  ·
    obtain ⟨h', hatc⟩ :=
      leader_starts_committing_view args atask p c.h1 c.h2 c.h3 c.hp c.hCS
      c.hs
      (by cases atask; trivial) hpp hc hc'' hsend hcst hsn hlok hnto hdel
        hpm (Or.inl hvd)
      (fun _ => hnsb) ⟨c.hte, c.hnf⟩
    apply rt_c_progress
    have hb : p + 1 < anyDormantView (next args).nodes := by
      have := rt_c_dv_le_bound (next args); omega
    have := rt_cm_low args.codec atask (next args) hs'
      (Or.inr (rt_c_atc_of (next args) (p + 1) hb ⟨h', hatc⟩))
    rw [hm]; simp only; omega
  · have hcv' := committing_view_stable args atask p c.h1 c.h2 c.h3 c.hp c.hCS
      c.hs
      (by cases atask; trivial) hdvd' hpp hc hcv0
      hsync hc'' (by simpa using hsend) ⟨e, hp⟩ c.hnf
    by_cases hlow : RtCatc (next args)
    · apply rt_c_progress
      have := rt_cm_low args.codec atask (next args) hs' (Or.inr hlow)
      rw [hm]; simp only; omega
    have hdv' : rtCdv (next args) ≠ 0 := by omega
    have h3v' : ¬ rtCdv (next args) < 3 := by omega
    obtain ⟨hc', -⟩ := c.h3.1 (rtCdv (next args) - 1)
    have hm' :=
        rt_cm_big args.codec atask (next args) hs' hdv' hlow hsync' h3v' hc'
    dsimp only at hm'
    obtain ⟨_, hv'⟩ :=
        rt_c_vstable_next args atask c (p + 1) (Nat.succ_ne_zero p) hc hv
    obtain ⟨-, -, pl⟩ := rt_c_params_at args atask c (p + 1) (p + 1) hc hc''
    have e3 : rtCdv (next args) - 1 = p + 1 := by omega
    have e4 : rtCdv (next args) - 2 = p := by omega
    have key : ∀ (v : Nat) (hh : Dafny.IMap.Mem (next args).extra v), v =
        p + 1 → (Dafny.IMap.get (next args).extra v hh).vstable = true ∧
        (Dafny.IMap.get (next args).extra v hh).params.leader0 =
          (Dafny.IMap.get args.st.extra (p + 1) hc).params.leader0 := by
      rintro v hh rfl; exact ⟨hv', pl⟩
    obtain ⟨kv, kl⟩ := key _ hc' e3
    simp only [kv, true_and] at hm'
    generalize hcv2 : rtCdv (next args) - 1 = cv2 at hc' hm' kv kl
    have ecv2 : cv2 = p + 1 := hcv2 ▸ e3
    subst ecv2
    simp only [hcv', ↓reduceIte, e4] at hm'
    apply rt_c_same args atask
    · rw [hm, hm', hlen, kl]
    · intro hf
      apply hsend
      obtain ⟨h', hs2⟩ :=
        leader_send_next_view args atask p c.h1 c.h2 c.h3 c.hp c.hCS
        c.hs
        (by cases atask; trivial) hpp hc hcv0
        (by rw [hm] at hf; exact hf) ⟨e, hp⟩ ⟨c.hte, c.hnf⟩
      exact hs2

theorem rt_c_case3 {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (c : RtCCtx args atask)
    (hsync : SyncOk args.st) (h3v : ¬ rtCdv args.st < 3)
    (hc : Dafny.IMap.Mem args.st.extra (rtCdv args.st - 1))
    (hv : (Dafny.IMap.get args.st.extra (rtCdv args.st - 1) hc).vstable = true)
    (hcv : ¬ CommittingViewAboutToStart args.st (rtCdv args.st - 1))
    (hdo : AbstractView.DelayOk args.st.delay (ProtocolDefinitions.duration
      (Dafny.IMap.get args.st.extra (rtCdv args.st - 1) hc).params.duration0
        args.st.nodes.length
      (Dafny.IMap.get args.st.extra (rtCdv args.st - 1) hc).params.view)) :
    RtCGoal args atask := by
  have hm := rt_cm_big args.codec atask args.st c.hs c.hdv c.hx hsync h3v hc
  dsimp only at hm
  simp only [hv, hcv, hdo, and_self, and_false, ↓reduceIte] at hm
  have hs' := rt_c_stable args c.hs
  have hsync' := syncOk_stable args c.h1 c.h2 c.h3 c.hs hsync
  have hlen := (rt_c_honest args c.h1 c.h2).1
  have hhon := (rt_c_honest args c.h1 c.h2).2
  have hdel := rt_c_delay args
  by_cases hlow : rtCdv (MultiviewRestriction.next args) = 0 ∨
      RtCatc (MultiviewRestriction.next args)
  · apply rt_c_progress
    have := rt_cm_low args.codec atask (MultiviewRestriction.next args) hs' hlow
    rw [hm]; simp only; omega
  rw [not_or] at hlow
  have hdest : atask.dest < args.st.nodes.length ∧
      args.st.nodes[atask.dest]!.isSome = true := by
    obtain ⟨a, b, -⟩ := (AbstractMultiview.terminationEnabled_old _ _ _).1 c.hte
    rw [rn_ast_nodes, rn_semi_nodes_length] at a
    rw [rn_ast_nodes, rn_semi_nodes_get, Option.isSome_map] at b
    exact ⟨a, b⟩
  have hfirst := rt_c_first_lt args.st.nodes atask.dest hdest.1 hdest.2
  have hdvd := rt_c_dv_dormant args.st c.h1.2.1
  have hcases := rt_c_dv_step args atask c
  have hfair :=
    fun hf => rt_c_fair_term args atask c (rtCdv args.st - 1) _ (by rw [hm])
    (by have := c.hdv; unfold View; omega) hf
  obtain ⟨p, hp⟩ : ∃ p, rtCdv args.st = p + 2 := ⟨rtCdv args.st - 2, by omega⟩
  have e1 : rtCdv args.st - 1 = p + 1 := by omega
  generalize hcvv : rtCdv args.st - 1 = cv at hc hv hcv hdo hm hfair
  have ecv : cv = p + 1 := hcvv ▸ e1
  subst ecv
  have hpp : p > 0 := by omega
  have hpv : (Dafny.IMap.get args.st.extra (p + 1) hc).params.view = p + 1 :=
      (c.h1.1 (p + 1)).2.2
  have hdo0 := hdo
  rw [hpv] at hdo
  have hLn := protocol_leader_valid
    (Dafny.IMap.get args.st.extra (p + 1) hc).params.leader0
    args.st.nodes.length p (by unfold NodeID; omega)
  have hH := rt_chlm_pos args.st (p + 1) hc
  rcases hcases with e | e
  ·
    obtain ⟨hc', -⟩ := c.h3.1 (p + 1)
    obtain ⟨_, hv'⟩ :=
        rt_c_vstable_next args atask c (p + 1) (Nat.succ_ne_zero p) hc hv
    obtain ⟨q1, q2, q3⟩ := rt_c_params_at args atask c (p + 1) (p + 1) hc hc'
    have hdv' : rtCdv (MultiviewRestriction.next args) - 1 = p + 1 := by omega
    have h3v' : ¬ rtCdv (MultiviewRestriction.next args) < 3 := by omega
    obtain ⟨hc'', -⟩ := c.h3.1 (rtCdv (MultiviewRestriction.next args) - 1)
    have hm' :=
        rt_cm_big args.codec atask (MultiviewRestriction.next args) hs' hlow.1
        hlow.2 hsync' h3v' hc''
    dsimp only at hm'
    generalize hcv2 : rtCdv (MultiviewRestriction.next args) - 1 =
        cv2 at hc'' hm'
    have ecv2 : cv2 = p + 1 := hcv2 ▸ hdv'
    subst ecv2
    have kv : (Dafny.IMap.get (MultiviewRestriction.next args).extra (p + 1)
        hc'').vstable = true := hv'
    have kdo : AbstractView.DelayOk (MultiviewRestriction.next args).delay
        (ProtocolDefinitions.duration
        (Dafny.IMap.get (MultiviewRestriction.next args).extra (p + 1)
            hc'').params.duration0 (MultiviewRestriction.next args).nodes.length
        (Dafny.IMap.get (MultiviewRestriction.next args).extra (p + 1)
            hc'').params.view) := by
      have e5 :
          (Dafny.IMap.get (MultiviewRestriction.next args).extra (p + 1) hc'') =
          (Dafny.IMap.get (MultiviewRestriction.next args).extra (p + 1) hc') :=
            rfl
      rw [e5, q1, q2, hdel, hlen]; exact hdo
    by_cases g1 :
        CommittingViewAboutToStart (MultiviewRestriction.next args) (p + 1)
    · simp only [kv, g1, and_self, ↓reduceIte] at hm'
      apply rt_c_progress; rw [hm, hm']; simp
    simp only [kv, g1, kdo, and_self, and_false, ↓reduceIte] at hm'
    rw [rt_chlm_eq args atask c, hlen, hhon] at hm'
    have e4 : rtCdv (MultiviewRestriction.next args) - 2 = p := by omega
    have hvs : honestLeaderMeasure args.st (p + 1) = 1 →
        ViewSynchronized args.st (p + 1) →
        ViewSynchronized (MultiviewRestriction.next args) (p + 1) := by
      intro h1' ⟨_, hvs⟩
      refine ⟨hc'', fun hn => ?_⟩
      exact view_stable_not_majoritySent args (p + 1) c.h1 c.h2 c.h3 c.hp c.hp'
        ⟨e, by show rtCdv args.st = p + 1 + 1; omega⟩ c.hs
        (fun h => absurd h (Nat.succ_ne_zero p))
          (by rw [rt_chlm_eq args atask c]; exact h1') hc hv
        hvs (fun h' => hn)
    by_cases hA : honestLeaderMeasure args.st (p + 1) ≤ 1 ∧
        ¬ ViewSynchronized args.st (p + 1)
    · by_cases hB : ViewSynchronized (MultiviewRestriction.next args) (p + 1)
      · apply rt_c_progress2 args atask
        · rw [hm, hm']
        · rw [hm, hm']
          simp only [hA, hB, not_true_eq_false, and_false,
            not_false_eq_true, and_self, ↓reduceIte]
          have := hA.1
          unfold NodeID at *
          omega
      · apply rt_c_same args atask
        · rw [hm, hm']; simp
              only [hA, hB, not_false_eq_true, and_self, ↓reduceIte]
        · intro hf; have := hfair hf; omega
    · have hB : ¬ (honestLeaderMeasure args.st (p + 1) ≤ 1 ∧
          ¬ ViewSynchronized (MultiviewRestriction.next args) (p + 1)) := by
        rintro ⟨a, b⟩
        apply hA
        refine ⟨a, fun hv0 => b (hvs (by unfold NodeID at *; omega) hv0)⟩
      apply rt_c_same args atask
      · rw [hm, hm']; simp only [hA, hB, ↓reduceIte]
      · intro hf; have := hfair hf; omega
  ·
    obtain ⟨hm2, -, hpv2⟩ := c.h1.1 (p + 2)
    obtain ⟨hd, -⟩ := c.h1.1 (rtCdv args.st)
    have hvn := rt_c_vstable_next args atask c _ c.hdv hd
        (rt_c_vstable_dv args atask c hd)
    revert hvn; rw [hp]; rintro ⟨hc', hv'⟩
    obtain ⟨q1, q2, q3⟩ := rt_c_params_at args atask c (p + 1) (p + 2) hc hc'
    have hdv' : rtCdv (MultiviewRestriction.next args) - 1 = p + 2 := by omega
    have h3v' : ¬ rtCdv (MultiviewRestriction.next args) < 3 := by omega
    obtain ⟨hc'', -⟩ := c.h3.1 (rtCdv (MultiviewRestriction.next args) - 1)
    have hm' :=
        rt_cm_big args.codec atask (MultiviewRestriction.next args) hs' hlow.1
        hlow.2 hsync' h3v' hc''
    dsimp only at hm'
    generalize hcv2 : rtCdv (MultiviewRestriction.next args) - 1 =
        cv2 at hc'' hm'
    have ecv2 : cv2 = p + 2 := hcv2 ▸ hdv'
    subst ecv2
    have hds := ProtocolDefinitions.duration_succ
      (Dafny.IMap.get args.st.extra (p + 1) hc).params.duration0
        args.st.nodes.length (p + 1)
    have kv : (Dafny.IMap.get (MultiviewRestriction.next args).extra (p + 2)
        hc'').vstable = true := hv'
    have kdo : AbstractView.DelayOk (MultiviewRestriction.next args).delay
        (ProtocolDefinitions.duration
        (Dafny.IMap.get (MultiviewRestriction.next args).extra (p + 2)
            hc'').params.duration0 (MultiviewRestriction.next args).nodes.length
        (Dafny.IMap.get (MultiviewRestriction.next args).extra (p + 2)
            hc'').params.view) := by
      have e5 :
          (Dafny.IMap.get (MultiviewRestriction.next args).extra (p + 2) hc'') =
          (Dafny.IMap.get (MultiviewRestriction.next args).extra (p + 2) hc') :=
            rfl
      rw [e5, q1, q2, hdel, hlen, hds]
      unfold AbstractView.DelayOk at hdo ⊢
      unfold Time at *
      omega
    by_cases g1 :
        CommittingViewAboutToStart (MultiviewRestriction.next args) (p + 2)
    · simp only [kv, g1, and_self, ↓reduceIte] at hm'
      apply rt_c_progress; rw [hm, hm']; simp
    simp only [kv, g1, kdo, and_self, and_false, ↓reduceIte] at hm'
    have hdo2 : AbstractView.DelayOk args.st.delay (ProtocolDefinitions.duration
        (Dafny.IMap.get args.st.extra (p + 1 + 1) hm2).params.duration0
          args.st.nodes.length
        (Dafny.IMap.get args.st.extra (p + 1 + 1) hm2).params.view) := by
      obtain ⟨_, _, -, e6⟩ := views_match_params args (p + 2) (p + 1) c.h1
      have hpv2' : (Dafny.IMap.get args.st.extra (p + 1 + 1) hm2).params.view =
          p + 1 + 1 := hpv2
      rw [hpv2', e6, hds]
      unfold AbstractView.DelayOk at hdo ⊢
      unfold Time at *
      omega
    have hnms :=
      view_changed_not_majoritySent args (p + 1) c.h1 c.h2 c.h3 c.hp c.hp'
      ⟨by show rtCdv (MultiviewRestriction.next args) =
           rtCdv args.st + 1; omega,
        by show rtCdv args.st = p + 1 + 1; omega⟩ c.hs hsync hm2 hdo2
    have hvs' : ViewSynchronized (MultiviewRestriction.next args) (p + 2) :=
        ⟨hc'', fun _ => hnms⟩
    simp only [hvs', not_true_eq_false, and_false, ↓reduceIte] at hm'
    by_cases hX : honestLeaderMeasure args.st (p + 1) ≤ 1 ∧
        ViewSynchronized args.st (p + 1)
    · exfalso
      obtain ⟨_, hvx⟩ := hX.2
      rcases any_starts_committing_view args atask p c.h1 c.h2 c.h3 c.hp c.hCS
          c.hp c.hp'
          (hp ▸ hdvd) hpp hc c.hs
          hdo0 (by have := hX.1; unfold NodeID at *; omega)
            hsync hc hv hvx
          ⟨c.hte, c.hnf⟩
          ⟨by show rtCdv (MultiviewRestriction.next args) =
               rtCdv args.st + 1; omega,
            by show p + 2 = rtCdv args.st; omega⟩ with h | ⟨h', hatc⟩
      · exact g1 h
      · apply hlow.2
        have hb :
            p + 2 < anyDormantView (MultiviewRestriction.next args).nodes := by
          have := rt_c_dv_le_bound (MultiviewRestriction.next args); omega
        exact rt_c_atc_of (MultiviewRestriction.next args) (p + 2) hb ⟨h', hatc⟩
    apply rt_c_progress2 args atask
    · rw [hm, hm']
    rw [hm, hm']
    simp only
    rw [rt_chlm _ _ hc'', q3, hlen, hhon]
    have hL := ProtocolDefinitions.leader_succ
      (Dafny.IMap.get args.st.extra (p + 1) hc).params.leader0
        args.st.nodes.length (p + 1)
    rw [hL]
    have hH' := rt_chlm args.st (p + 1) hc
    dsimp only at hH' ⊢
    rw [hH'] at hX ⊢
    by_cases hv0 : ViewSynchronized args.st (p + 1)
    · simp only [hv0, not_true_eq_false, and_false, ↓reduceIte, and_true]
          at hX ⊢
      unfold NodeID at *
      split_ifs at hX ⊢ <;> omega
    · simp only [hv0, not_false_eq_true, and_true]
      unfold NodeID at *
      split_ifs <;> omega

theorem rt_c_case_big {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (c : RtCCtx args atask)
    (hsync : SyncOk args.st)
    (h3v : ¬ rtCdv args.st < 3) : RtCGoal args atask := by
  obtain ⟨hc, -⟩ := c.h1.1 (rtCdv args.st - 1)
  by_cases hv :
      (Dafny.IMap.get args.st.extra (rtCdv args.st - 1) hc).vstable = true
  swap
  · exact rt_c_case6 args atask c hsync h3v hc hv
  by_cases hcv : CommittingViewAboutToStart args.st (rtCdv args.st - 1)
  · exact rt_c_case2 args atask c hsync h3v hc hv hcv
  by_cases hdo :
      AbstractView.DelayOk args.st.delay (ProtocolDefinitions.duration
      (Dafny.IMap.get args.st.extra (rtCdv args.st - 1) hc).params.duration0
        args.st.nodes.length
      (Dafny.IMap.get args.st.extra (rtCdv args.st - 1) hc).params.view)
  · exact rt_c_case3 args atask c hsync h3v hc hv hcv hdo
  · exact rt_c_case5 args atask c hsync h3v hc hv hcv hdo

theorem rt_c_main {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (hP : PartialInvar args.pcall0 args.codec args.st) (hCS : TkCtx args) :
    RtCGoal args atask := by
  by_cases hs : args.st.stable = true
  swap
  · exact rt_c_not_stable args atask hs
  by_cases hte : AbstractMultiview.TerminationEnabled
      (ProofBuilder.semiInterpretStateExtra args.codec
        (interpretExtra args.pcall0) interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy } atask
  swap
  · left; intro node _ h; exact absurd h hte
  by_cases hf :
      AbstractMultiview.Fair ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec atask
        (ProofBuilder.semiInterpretStateExtra args.codec
        (interpretExtra args.pcall0) interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
  · left; exact hf
  have hteO := (AbstractMultiview.terminationEnabled_old _ _ _).1 hte
  have hp := hP
  have hp' := rt_c_partial_next args h1 h2 h3 hp hCS
  have hdest : atask.dest < args.st.nodes.length ∧
      args.st.nodes[atask.dest]!.isSome = true := by
    obtain ⟨a, b, -⟩ := hteO
    rw [rn_ast_nodes, rn_semi_nodes_length] at a
    rw [rn_ast_nodes, rn_semi_nodes_get, Option.isSome_map] at b
    exact ⟨a, b⟩
  have hdv := rt_c_dv_pos args.codec args.pcall0 args.st h1 atask.dest hdest.1
      hdest.2 hteO.2.2.2
  by_cases hx : RtCatc args.st
  · exact rtCGoal_task args atask
      (reachable_task_aboutToCommit args atask h1 h2 h3 hP hCS
      (by cases atask; trivial) hs (Nat.pos_of_ne_zero hdv) hte hx)
  have c : RtCCtx args atask := ⟨h1, h2, h3, hs, hte, hf, hp, hp', hCS, hdv, hx⟩
  by_cases hsync : SyncOk args.st
  swap
  · exact rt_c_case_tick args atask c hsync
  by_cases h3v : rtCdv args.st < 3
  · exact rt_c_case7 args atask c hsync h3v
  · exact rt_c_case_big args atask c hsync h3v

theorem reachable_task {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (hP : PartialInvar args.pcall0 args.codec args.st) (hCS : TkCtx args) :
    let apcall := interpretPrivateCall args.pcall0
    let st' := next args
    let (amu, ctask) := measure_ args.codec atask args.st
    let (amu', ctask') := measure_ args.codec atask st'

    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st
    let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
        (AbstractMultiview.ExtraTransition (Private P)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }

    let brtr := ProofBuilder.restrictTransition MultiviewImplementation.context
      args.crypto args.codec args.ctx0 args.qy args.tr.base
    let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
      { base := brtr, abs := args.tr.abs }

    AbstractMultiview.Fair (apcall args.codec) args.crypto args.codec
        atask ast atr ∨
    (amu'.1 < amu.1 ∨ (amu'.1 = amu.1 ∧ amu'.2 < amu.2)) ∨
    (¬ ProofBuilder.Fair TickOk
        (Fair args.pcall0 args.cparams args.ctx0 args.qy args.crypto args.codec)
          ctask args.st rtr ∧
      amu = amu' ∧ ctask = ctask') :=
  rt_c_main args atask h1 h2 h3 hP hCS

theorem rt_b_queryValidity {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : args.ctx0 = ProofBuilder.treeOverNatContext0
        (@AbstractView.spec P M Nonce))
    (h : ProofBuilder.QueryValidity args.crypto args.codec
      (ProofBuilder.TreeOverNatQueryValid (@AbstractView.spec P M Nonce)
          args.crypto args.codec args.pcall0) args.st
          args.tr.base args.qy) : QueryValidity args := by
  obtain ⟨h1', h2⟩ := h
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  refine ⟨?_, ?_, h1⟩
  · revert h1'; cases base <;> exact id
  · unfold QueryValidityHelper
    dsimp only
    rcases qy with _ | q
    · trivial
    · have := h2 q rfl
      revert this
      cases base <;> simp

theorem rt_b_wrap_restrict {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h2 : QueryValidity args) (c0 : Context) (hc0 : c0 = args.ctx0) :
    ProofBuilder.wrapTransition args.crypto args.codec c0 args.st
        (ProofBuilder.restrictTransition MultiviewImplementation.context
          args.crypto args.codec args.ctx0 args.qy args.tr.base) =
      ProofBuilder.restrictTransition MultiviewImplementation.context
          args.crypto args.codec args.ctx0 args.qy args.tr.base := by
  subst hc0
  obtain ⟨hq, _, _⟩ := h2
  rcases hb : args.tr.base with g | ⟨dest, c, l⟩
  · simp only [ProofBuilder.restrictTransition, ProofBuilder.wrapTransition]
  · rw [hb] at hq
    simp only [ProofBuilder.restrictTransition]
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · unfold ProofBuilder.wrapTransition
      dsimp only
      have hs := hv.2
      rw [getElem!_pos args.st.nodes dest hv.1] at hs
      simp only [hv.1, dite_true, hs, ite_true]
      cases l <;> rfl
    · have hqn : args.qy = none := by
        cases h : args.qy with
        | none => rfl
        | some q => exact absurd (hq.2 (by rw [h]; rfl)) hv
      rw [hqn]
      unfold ProofBuilder.wrapTransition
      dsimp only
      by_cases hd : dest < args.st.nodes.length
      · have hs : ¬ (args.st.nodes[dest]'hd).isSome = true := by
          intro hs; apply hv; refine ⟨hd, ?_⟩; rw
              [getElem!_pos args.st.nodes dest hd]; exact hs
        simp only [hd, dite_true, hs, ite_false, Bool.false_eq_true]
        cases l <;> rfl
      · simp only [hd, dite_false]
        cases l <;> rfl

theorem rt_b_fair_iff {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (h2 : QueryValidity args)
    (view : View) (t : AbstractView.Task) :
    ProofBuilder.TreeOverNatVertexFair (@AbstractView.spec P M Nonce)
        args.crypto args.codec args.pcall0 (view, t) args.st
        { base := ProofBuilder.restrictTransition
            MultiviewImplementation.context args.crypto
            args.codec args.ctx0 args.qy args.tr.base, abs := args.tr.abs } ↔
      Fair args.pcall0 args.cparams args.ctx0 args.qy args.crypto args.codec
        (view, t) args.st
        { base := ProofBuilder.restrictTransition
            MultiviewImplementation.context args.crypto
            args.codec args.ctx0 args.qy args.tr.base, abs :=
              args.tr.abs } := by
  obtain ⟨hm, -, -⟩ := h1 view
  have hc : args.ctx0 = ProofBuilder.treeOverNatContext0
        (@AbstractView.spec P M Nonce) := h2.2.2
  have hw := rt_b_wrap_restrict args h2
    ({ iter := [], kctx :=
        (ProofBuilder.overNatContext0 (@AbstractView.spec P M Nonce)) } :
          Context) hc.symm
  unfold ProofBuilder.TreeOverNatVertexFair Fair FairHelper
  simp only [hm, dite_true]
  rw [hw]
  exact ⟨fun k => k trivial, fun k _ => k⟩

theorem reachable_task_top {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (h1 :
      let spec := @AbstractView.spec P M Nonce
      args.ctx0 = ProofBuilder.treeOverNatContext0 spec) :
    let apcall := interpretPrivateCall args.pcall0
    let pcall0 := args.pcall0

    let spec := @AbstractView.spec P M Nonce

    let tickp := ProofBuilder.TreeOverNatQueryTickOk spec
    let qyp :=
        ProofBuilder.TreeOverNatQueryValid spec args.crypto args.codec pcall0

    let extra' :=
        ProofBuilder.treeOverNatVertexExtra spec args.crypto args.codec pcall0
    let node' :=
        ProofBuilder.treeOverNatVertexNode spec args.crypto args.codec pcall0
    let fair :=
        ProofBuilder.TreeOverNatVertexFair spec args.crypto args.codec pcall0

    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      args.crypto args.codec
      args.ctx0 MultiviewImplementation.context (Invar pcall0) Orders.NatNat
      (interpretExtra args.pcall0) interpretNode
        (interpretTransition args.pcall0 args.cparams)
      measure_ extra' node' tickp qyp fair
        (AbstractMultiview.Fair (apcall args.codec) args.crypto args.codec)
        AbstractMultiview.ContextStep atask args.st args.tr
      args.qy := by
  intro apcall pcall0 spec tickp qyp extra' node' fair
  rintro ⟨hinv, hq, hcs⟩
  intro brtr rtr ast atr st'
  have hinv' : Invar' args.pcall0 args.codec args.st := hinv.1
  have hCS : TkCtx args := hcs
  have hqv : QueryValidity args := rt_b_queryValidity args h1 hq
  have hst' : st' = next args := (simplify_next args hinv'.1 hqv).2
  have h3 : Invar' args.pcall0 args.codec (next args) := by
    rw [simplify_next' args hinv'.1 hqv]; exact simple_invar_next args hinv' hqv
  show AbstractMultiview.Fair (apcall args.codec) args.crypto args.codec
    atask ast atr ∨ Orders.NatNat (measure_ args.codec atask st').1
      (measure_ args.codec atask args.st).1 ∨
    (¬ ProofBuilder.Fair tickp fair (measure_ args.codec atask args.st).2
        args.st rtr ∧
      (measure_ args.codec atask args.st).1 =
        (measure_ args.codec atask st').1 ∧
      (measure_ args.codec atask args.st).2 = (measure_ args.codec atask st').2)
  rw [hst']
  have hfeq : ∀ t, ProofBuilder.Fair tickp fair t args.st rtr ↔
      ProofBuilder.Fair TickOk
        (Fair args.pcall0 args.cparams args.ctx0 args.qy args.crypto args.codec)
          t args.st rtr := by
    intro t
    rcases t with _ | _ | ⟨view, t⟩
    · exact Iff.rfl
    · exact and_congr_right fun _ => simplify_next_tickOk args hinv'.1 hqv
    · exact rt_b_fair_iff args hinv'.1 hqv view t
  have hr := reachable_task args atask hinv' hqv h3 hinv.2 hCS
  simp only at hr
  rcases hr with hr | hr | ⟨hr1, hr2, hr3⟩
  · exact Or.inl hr
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr ⟨fun h => hr1 ((hfeq _).1 h), hr2, hr3⟩)

end MultiviewRestriction
