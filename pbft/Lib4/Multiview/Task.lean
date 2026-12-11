import Lib4.Multiview.ReachableNode

open Runtime (NodeID Time)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace MultiviewRestriction

theorem gs_next_global_extra {M P Nonce : Type} (args : NextArgs M P Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hg : args.tr.base = .global g) :
    (next args).extra = args.st.extra ∨
      (next args).extra = nextExtraGlobal args := by
  unfold next
  split_ifs with hc
  · exact Or.inl rfl
  · simp only [hg]
    cases g with
    | stabilize => right; simp [nextExtra, hg]
    | tick => right; simp [nextExtra, hg]
    | noop => left; rfl

theorem gs_next_global_nodes {M P Nonce : Type} (args : NextArgs M P Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hg : args.tr.base = .global g) :
    (next args).nodes = args.st.nodes := by
  unfold next
  split_ifs with hc
  · rfl
  · simp only [hg]
    cases g <;> rfl

theorem gs_next_global_time {M P Nonce : Type} (args : NextArgs M P Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hg : args.tr.base = .global g) :
    args.st.time ≤ (next args).time := by
  unfold next
  split_ifs with hc
  · exact Nat.le_refl _
  · simp only [hg]
    cases g <;> simp

theorem global_extra_stable_aux {M P Nonce : Type} (args : NextArgs M P Nonce)
    (view : View)
    (h1 : match args.tr.base with | .global _ => True | .local_ .. => False)
    (h2 : Dafny.IMap.Mem args.st.extra view) :
    ∃ h' : Dafny.IMap.Mem (next args).extra view,
      Dafny.IMap.get (next args).extra view h' =
        Dafny.IMap.get args.st.extra view h2 := by
  obtain ⟨g, hg⟩ : ∃ g, args.tr.base = .global g := by
    revert h1; cases args.tr.base <;> simp
  rcases gs_next_global_extra args g hg with he | he
  · have hm : Dafny.IMap.Mem (next args).extra view := by rw [he]; exact h2
    refine ⟨hm, ?_⟩
    unfold Dafny.IMap.get; simp only [he]
  · have hm : Dafny.IMap.Mem (next args).extra view := by
      show ((next args).extra view).isSome = true
      rw [he]; unfold nextExtraGlobal; simp only [h2, ↓reduceDIte]; rfl
    refine ⟨hm, ?_⟩
    unfold Dafny.IMap.get
    simp only [he]; unfold nextExtraGlobal; simp only [h2, ↓reduceDIte]; rfl

theorem global_extra_unchanged_aux {M P Nonce : Type}
    (args : NextArgs M P Nonce)
    (h1 : match args.tr.base with | .global _ => True | .local_ .. => False)
    :
    (next args).extra = args.st.extra ∧
    (next args).nodes = args.st.nodes := by
  obtain ⟨g, hg⟩ : ∃ g, args.tr.base = .global g := by
    revert h1; cases args.tr.base <;> simp
  refine ⟨?_, gs_next_global_nodes args g hg⟩
  rcases gs_next_global_extra args g hg with he | he
  · exact he
  · rw [he]
    funext view
    unfold nextExtraGlobal
    by_cases hv : Dafny.IMap.Mem args.st.extra view
    · simp only [hv, ↓reduceDIte]
      rw [Dafny.IMap.get_eq args.st.extra view hv]
    · simp only [hv, ↓reduceDIte]
      simp only [Dafny.IMap.Mem, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none, Bool.not_eq_true] at hv
      exact hv.symm

theorem gs_partialInvar_time {P M : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st st' : State P)
    (he : st'.extra = st.extra) (hn : st'.nodes = st.nodes)
    (ht : st.time ≤ st'.time)
    (h : PartialInvar pcall0 codec st) : PartialInvar pcall0 codec st' := by
  obtain ⟨s', d', t', e', n'⟩ := st'
  simp only at he hn ht
  subst he hn
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h2, h3⟩
  intro view hm
  obtain ⟨b, c⟩ := h1 view hm
  refine ⟨b, fun id hid => ?_⟩
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := c id hid
  refine ⟨x1, x2, x3, x4, x5, fun hv hno => x6 hv (fun i hi => hno i ?_)⟩
  obtain ⟨y1, y2, y3, y4⟩ := hi
  exact ⟨y1, y2, y3, Nat.lt_of_lt_of_le y4 ht⟩

theorem interpretContextOk_global_stable_aux {M P Nonce : Type}
    (args : NextArgs M P Nonce) (h2 : QueryValidity args)
    (h4 : match args.tr.base with | .global _ => True | .local_ .. => False) :
    InterpretContextOk args.codec args.pcall0 args.st →
      InterpretContextOk args.codec args.pcall0 (next args) := by
  intro hctx
  obtain ⟨g, hg⟩ : ∃ g, args.tr.base = .global g := by
    revert h4; cases args.tr.base <;> simp
  obtain ⟨he, hn⟩ := global_extra_unchanged_aux args h4
  exact gs_partialInvar_time args.pcall0 args.codec args.st (next args) he hn
    (gs_next_global_time args g hg) hctx

theorem tk_dormantView_mono (nodes : List (Option Node)) (a b : View)
    (hab : a ≤ b) (h : DormantView nodes a) : DormantView nodes b :=
  fun v hv => h v (Nat.le_trans hab hv)

theorem tk_anyDormantView_dormant (nodes : List (Option Node))
    (h : ExistsDormantView nodes) :
    DormantView nodes (anyDormantView nodes) := by
  unfold anyDormantView
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

theorem convert_noNodesTimedOut {P : Type} (time : Time)
    (extra : AbstractView.ExtraState P) (nodes : List (Option Node))
    (view : View) (h1 : ViewsInNodes nodes view) :
    (NoNodesTimedOut time extra nodes view ↔
      AbstractView.NoNodesTimedOut time extra.params
        (ProofBuilder.nodesOverNat nodes view)) := by
  unfold NoNodesTimedOut AbstractView.NoNodesTimedOut
  refine forall_congr' (fun id => not_congr ?_)
  unfold NodeTimedOut
  rw [AbstractView.nodeTimedOut_iff]
  have := mv_node_cond_and nodes view h1 id (fun n => n.vproof.isSome = true ∧
    n.start + ProtocolDefinitions.duration extra.params.duration0 nodes.length
      extra.params.view < time)
  simp only [mv_nodesOverNat_length] at this ⊢
  simpa only [and_assoc] using this

theorem commit_protocolStable_next_start {M P Nonce : Type}
    (args : NextArgs M P Nonce) (view : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h5 : PartialInvarViews args.pcall0 args.codec args.st)
    (h6 : Dafny.IMap.Mem args.st.extra view)
    (h7 : NoNodesTimedOut args.st.time (Dafny.IMap.get args.st.extra view h6)
        args.st.nodes view) (h8 : view > 0) (h9 : args.st.stable = true) :
    (Dafny.IMap.get args.st.extra view h6).cstable = true →
      ∃ h' : Dafny.IMap.Mem (next args).extra view,
        (Dafny.IMap.get (next args).extra view h').cstable = true := by
  intro hc
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · obtain ⟨h', e⟩ := global_extra_stable_aux args view (by rw [hb]; trivial) h6
    exact ⟨h', by rw [e]; exact hc⟩
  by_cases hd : args.qy.isSome = true ∧
      (dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
  swap
  · have hn : args.qy = none ∨
        ¬ (dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :=
        by
      by_cases hq : args.qy.isSome = true
      · exact Or.inr (fun h => hd ⟨hq, h⟩)
      · left; simpa using hq
    have he := (rn_next_local_nodes_none args dest ctx l hb hn).2
    have hm : Dafny.IMap.Mem (next args).extra view := by rw [he]; exact h6
    refine ⟨hm, ?_⟩
    have : Dafny.IMap.get (next args).extra view hm =
        Dafny.IMap.get args.st.extra view h6 := by
      unfold Dafny.IMap.get; simp only [he]
    rw [this]; exact hc
  obtain ⟨qy, hqy⟩ := Option.isSome_iff_exists.mp hd.1
  obtain ⟨h', hex⟩ := rn_nextExtra_at args view h6 dest ctx l hb hd.2 qy hqy
  refine ⟨h', ?_⟩
  rw [hex]
  rcases htrv : (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
      view).base with
    g | ⟨d, vctx, l'⟩
  · rw [rn_nextExtraView_global args ctx qy _ _ _ view g htrv]; exact hc
  rw [rn_nextExtraView_cstable_local args ctx qy _ _ view d vctx l' htrv]
  set pr := proxy (args.pcall0 (JoinProgram.codecAt args.codec view)) args.st
      (Dafny.IMap.get args.st.extra view h6) args.st.nodes
        args.st.nodes[dest]!.get! view with hpr
  have hcond : pr.extra.cstable = true ∧
      (pr.xz.active || (!pr.xz.committed && pr.extra.committing)) = true := by
    refine ⟨hc, ?_⟩
    simp only [pr, proxy, summarize, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl h7
  simp only [decide_eq_true_iff]
  unfold AbstractView.NextCommitProtocolStable
  simp only [htrv]
  rw [ite_eq_left hcond]
  left; exact h9

theorem tk_aNext_extra_view_local {M P Nonce : Type} (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (node : Node)
    (extra : AbstractView.ExtraState P)
    (view : View) (d : Nat) (vctx : ViewAPI.Context)
    (l' : EnumeratedNetwork.LocalTransition Nonce) (hb :
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy view).base =
      .local_ d vctx l') :
    let pcall := args.pcall0 (JoinProgram.codecAt args.codec view)
    let pr := proxy pcall args.st extra args.st.nodes node view
    let trv := transitionV args.crypto args.codec args.tr args.ctx0 args.qy view
    let vproof := AbstractView.nextNodeViewProof pcall args.crypto
      (JoinProgram.codecAt args.codec view) pr trv
    let send := if (pr.node.vproof.isNone = true → vproof.isSome = true) then
      AbstractView.nextSend pr trv else extra.send
    let duration :=
      ProtocolDefinitions.duration extra.params.duration0 args.st.nodes.length
      extra.params.view
    (nextExtraView args ctx qy args.st.nodes node extra view).send = send ∧
    ((args.st.stable = true ∧ extra.cstable = true ∧
        AbstractView.NextCommitProtocolStable pr trv ∧
        (extra.send.isNone = true ∧ send.isSome = true ∧
            send.get!.2.isSome = true) ∧
        AbstractView.DelayOk args.st.delay duration ∧ pr.xz.sync = true ∧
        pr.xz.active = true) →
      (nextExtraView args ctx qy args.st.nodes node extra view).committing =
        true) := by
  intro pcall pr trv vproof send duration
  constructor
  · unfold nextExtraView AbstractView.nextExtra
    simp only [hb]
    rfl
  · intro h
    unfold nextExtraView AbstractView.nextExtra
    simp only [hb, decide_eq_true_iff]
    left
    exact h

theorem tk_aNext_send_sealed {Private Nonce : Type}
    (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) (hl : st.leaderok = true)
    (hn : st.extra.send = none)
    (hs : (AbstractView.nextSend st tr).isSome = true) :
    (AbstractView.nextSend st tr).get!.2.isSome = true := by
  unfold AbstractView.nextSend at hs ⊢
  simp only [hn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hs ⊢
  by_cases hh : AbstractView.HonestSendTransitionOk st tr
  · simp only [hh, ↓reduceIte] at hs ⊢
    rcases hb : tr.base with g | ⟨d, ctx, l⟩
    · simp only [hb] at hs; simp at hs
    · simp only [hb] at hs ⊢
      rcases hi : ctx.pp.interrupt () with ⟨val, pay, c⟩ | _
      · simp
      · simp only [hi] at hs; simp at hs
  · simp only [hh, ↓reduceIte] at hs ⊢
    by_cases hm : AbstractView.MaliciousSendTransitionOk st tr
    · exfalso
      unfold AbstractView.MaliciousSendTransitionOk at hm
      split at hm
      · exact hm.1 hl
      · exact hm
    · simp only [hm, ↓reduceIte] at hs; simp at hs

def TkCtx {M P Nonce : Type} (args : NextArgs M P Nonce) : Prop :=
  AbstractMultiview.ContextStep (ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st)
    { base := args.tr.base,
      abs := interpretTransition args.pcall0 args.cparams args.crypto args.codec
        args.st args.tr args.qy }

theorem tkCtx_gate {M P Nonce : Type} (args : NextArgs M P Nonce)
    (hCS : TkCtx args) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (hd : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    RnAGate args ctx := by
  unfold TkCtx AbstractMultiview.ContextStep at hCS
  simp only [hloc] at hCS
  apply hCS
  refine ⟨_, honestNode_iff_get!.2 ⟨?_, ?_, rfl⟩⟩
  · rw [rn_ast_nodes, rn_semi_nodes_length]; exact hd.1
  · rw [rn_ast_nodes, rn_semi_nodes_get, Option.isSome_map]; exact hd.2

theorem tk_a_not_fair_facts {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar' args.pcall0 args.codec args.st)
    (hP : PartialInvar args.pcall0 args.codec args.st) (hCS : TkCtx args) :
    PartialInvarViews args.pcall0 args.codec args.st ∧
    (∀ dest ctx l, args.tr.base = .local_ dest ctx l →
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true →
        ViewZeroContextOk args) := by
  refine ⟨hP.1, fun dest ctx l hloc hd => ?_⟩
  exact viewZeroContextOk_from_abstract args h1 dest ctx l hloc
    (tkCtx_gate args hCS dest ctx l hloc hd)

theorem leader_starts_committing_view {M P Nonce : Type}
    (args : NextArgs M P Nonce) (atask : AbstractMultiview.Task) (pview : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (hP : PartialInvar args.pcall0 args.codec args.st) (hCS : TkCtx args)
    (h6 : args.st.stable = true)
    (h7 : match atask with | .terminationF _ => True)
    (h8 : pview > 0)
    (h9 : Dafny.IMap.Mem args.st.extra (pview+1))
    (h10 : Dafny.IMap.Mem (next args).extra (pview+1))
    (h11 : (Dafny.IMap.get (next args).extra (pview+1) h10).send.isSome = true)
    (h12 : (Dafny.IMap.get args.st.extra (pview+1) h9).cstable = true)
    (h13 : (Dafny.IMap.get args.st.extra (pview+1) h9).send.isNone = true)
    (h14 :
      let cview : View := pview+1
      let cleader := ProtocolDefinitions.leader
        (Dafny.IMap.get args.st.extra cview h9).params.leader0
          args.st.nodes.length cview
      cleader < args.st.nodes.length ∧ args.st.nodes[cleader]!.isSome = true)
    (h15 : NoNodesTimedOut args.st.time
      (Dafny.IMap.get args.st.extra (pview+1) h9) args.st.nodes (pview+1))
    (h16 :
      let duration := ProtocolDefinitions.duration (duration0 :=
            (Dafny.IMap.get args.st.extra (pview+1) h9).params.duration0)
        (size := args.st.nodes.length)
        (view := (Dafny.IMap.get args.st.extra (pview+1) h9).params.view)
      AbstractView.DelayOk args.st.delay duration)
    (h17 : Dafny.IMap.Mem args.st.extra pview)
    (h18 :
      let cview : View := pview+1
      (Dafny.IMap.get args.st.extra pview h17).vdeadline.isSome = true ∨
        AbstractView.NodesSynchronized args.st.time args.st.delay
          (ProofBuilder.nodesOverNat args.st.nodes cview))
    (h19 : (Dafny.IMap.get args.st.extra pview h17).vdeadline.isSome = true →
      NodeStartDeadlineBound args.st.nodes (pview+1)
        (Dafny.IMap.get args.st.extra pview h17).vdeadline.get! args.st.delay)
    (h20 :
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
    ∃ h : Dafny.IMap.Mem (next args).extra (pview+1),
      ViewAboutToCommit (Dafny.IMap.get (next args).extra (pview+1) h) := by
  have hs13 : (Dafny.IMap.get args.st.extra (pview+1) h9).send = none :=
    Option.isNone_iff_eq_none.mp h13
  have hpi : PartialInvarViews args.pcall0 args.codec args.st := hP.1
  obtain ⟨hm', hcs'⟩ :=
    commit_protocolStable_next_start args (pview+1) h1 h2 hpi h9 h15
    (Nat.succ_pos _) h6 h12
  have hcs'' :
      (Dafny.IMap.get (next args).extra (pview+1) h10).cstable = true := hcs'
  refine ⟨h10, ?_⟩
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · exfalso
    obtain ⟨_, e⟩ :=
        global_extra_stable_aux args (pview+1) (by rw [hb]; trivial) h9
    have hs : (Dafny.IMap.get (next args).extra (pview+1) h10).send =
        (Dafny.IMap.get args.st.extra (pview+1) h9).send := congrArg (·.send) e
    rw [hs, hs13] at h11; simp at h11
  by_cases hd : args.qy.isSome = true ∧
      (dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
  swap
  · exfalso
    have hn : args.qy = none ∨ ¬ (dest < args.st.nodes.length ∧
            args.st.nodes[dest]!.isSome = true) := by
      by_cases hq : args.qy.isSome = true
      · exact Or.inr (fun h => hd ⟨hq, h⟩)
      · left; simpa using hq
    have he := (rn_next_local_nodes_none args dest ctx l hb hn).2
    have hs : (Dafny.IMap.get (next args).extra (pview+1) h10).send =
        (Dafny.IMap.get args.st.extra (pview+1) h9).send := by
      unfold Dafny.IMap.get; simp only [he]
    rw [hs, hs13] at h11; simp at h11
  obtain ⟨qy, hqy⟩ := Option.isSome_iff_exists.mp hd.1
  obtain ⟨hx', hex⟩ :=
      rn_nextExtra_at args (pview+1) h9 dest ctx l hb hd.2 qy hqy
  have hex' : Dafny.IMap.get (next args).extra (pview+1) h10 = _ := hex
  rw [hex'] at h11 hcs'' ⊢
  rcases htrv : (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
      (pview+1)).base with
    g | ⟨d, vctx, l'⟩
  · exfalso
    rw [rn_nextExtraView_global args ctx qy _ _ _ _ g htrv, hs13]
        at h11; simp at h11
  obtain ⟨hdd, hvctx⟩ :=
    rn_baseV_local_ctx args.crypto args.codec args.ctx0 qy dest
    ctx l (pview+1) d
    vctx l' (by rw [rn_transitionV_base, hb, hqy] at htrv; exact htrv)
  subst d
  unfold ViewAboutToCommit
  have hloc := tk_aNext_extra_view_local args ctx qy args.st.nodes[dest]!.get!
    (Dafny.IMap.get args.st.extra (pview+1) h9) (pview+1) dest vctx l' htrv
  set pr :=
      proxy (args.pcall0 (JoinProgram.codecAt args.codec (pview+1))) args.st
      (Dafny.IMap.get args.st.extra (pview+1) h9) args.st.nodes
        args.st.nodes[dest]!.get!
      (pview+1) with hpr
  have hlead : pr.leaderok = true := by
    simp only [pr, proxy, Bool.and_eq_true, decide_eq_true_eq]
    exact h14
  dsimp only at hloc
  obtain ⟨hsend, hcomm⟩ := hloc
  have hsend2 :
      (nextExtraView args ctx qy args.st.nodes args.st.nodes[dest]!.get!
      (Dafny.IMap.get args.st.extra (pview+1) h9)
        (pview+1)).send.get!.2.isSome = true := by
    rw [hsend] at h11 ⊢
    split_ifs at h11 ⊢ with hvp
    · exact tk_aNext_send_sealed pr _ hlead hs13 h11
    · rw [hs13] at h11; simp at h11
  refine ⟨h11, hsend2, ?_, hcs''⟩
  have hactive : pr.xz.active = true := by
    simp only [pr, proxy, summarize, decide_eq_true_eq]; exact h15
  have hncps : AbstractView.NextCommitProtocolStable pr
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
        (pview+1)) := by
    unfold AbstractView.NextCommitProtocolStable
    simp only [htrv]
    have hcond : pr.extra.cstable = true ∧
        (pr.xz.active || (!pr.xz.committed && pr.extra.committing)) = true :=
      ⟨h12, by rw [hactive]; rfl⟩
    rw [ite_eq_left hcond]
    left; exact h6
  have hvn : ViewsInNodes args.st.nodes (pview+1) := (h1.1 (pview+1)).2.1
  have hsync : pr.xz.sync = true := by
    rcases h18 with hvd | hns
    · have hb19 := h19 hvd
      obtain ⟨-, -, -, -, -, hvi, -⟩ := (h1.2.2.2 pview h17 h9).1
      have hdl := (hvi hvd).2.2
      dsimp only at hdl
      simp only [pr, proxy, summarize, decide_eq_true_eq]
      intro id hid
      have hbd := hb19 id hid
      simp only [AbstractView.synchronizationTolerance]
      split_ifs at hbd ⊢ <;> (unfold Time at *; omega)
    · have e := congrArg AbstractView.Summary.sync
        (simplify_next_summarize args.st
          (Dafny.IMap.get args.st.extra (pview+1) h9) args.st.nodes
          (pview+1) hvn)
      simp only [pr, proxy]
      rw [e]
      simp only [AbstractView.summarize, decide_eq_true_eq]
      exact hns
  exact hcomm ⟨h6, h12, hncps,
    ⟨h13, by rw [← hsend]; exact h11, by rw [← hsend]; exact hsend2⟩,
    h16, hsync, hactive⟩

theorem tk_a_view_step' {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (hpi : PartialInvarViews args.pcall0 args.codec args.st)
    (hstab : args.st.stable = true) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) (q : Query) (hq : args.qy = some q)
    (hd : dest < args.st.nodes.length)
    (hds : args.st.nodes[dest]!.isSome = true) (v : View) (hv0 : 0 < v)
    (hv : Dafny.IMap.Mem args.st.extra v) :
    let e := Dafny.IMap.get args.st.extra v hv
    let e' := nextExtraView' (mvArgsAt args q args.st.nodes[dest]!.get! v hv)
    (e.vstable = true → e'.vstable = true) ∧
    (e.vstable = true → e.vdeadline.isSome = true →
      AbstractView.MajoritySent (ProofBuilder.nodesOverNat args.st.nodes v) →
      ¬ AbstractView.AllNewViewDelivered
        (ProofBuilder.nodesOverNat (next' args).nodes v) →
      e'.vdeadline.isSome = true ∧ e'.vdeadline.get! ≤ e.vdeadline.get!) := by
  intro e e'
  obtain ⟨_, hn, hpv⟩ := h1.1 v
  have hNd := (mv_next'_step args h1.1 dest ctx l q hb hq hd hds).2.2.2.2 v hv
  obtain ⟨hh0, hstep⟩ :=
    viewContext_step args v h1 hpi h2 dest ctx l hb hd hds q hq
    (fun e => absurd e (Nat.pos_iff_ne_zero.mp hv0))
  have hbase := mv_baseV_eq' args dest ctx l hb q hq v
  have hvn : (ProofBuilder.nodesOverNat args.st.nodes v)[dest]! =
      some (args.st.nodes[dest]!.get! v).get! := by
    rw [mv_nodesOverNat_bang args.st.nodes v hn]
    rcases hnd : args.st.nodes[dest]! with _ | m
    · rw [hnd] at hds; cases hds
    · rfl
  simp only [transitionV, hbase] at hstep
  simp only [e', nextExtraView', nextNodeView', mvArgsAt] at hNd ⊢
  simp only [hb] at hNd ⊢
  simp only [mv_nodesOverNat_length, hd, hvn, Option.isSome_some,
      and_self, ite_true]
  rcases hb2 :
      baseV' args.crypto args.codec (EnumeratedNetwork.Transition.local_ dest ctx l) q
      v with
    g | ⟨d, vctx, l'⟩
  · simp only [AbstractView.nextExtra]
    exact ⟨id, fun _ h _ _ => ⟨h, le_refl _⟩⟩
  · simp only [hb2] at hNd ⊢
    rw [hb, hb2] at hstep
    obtain ⟨hvce, hvcn⟩ := hstep
    unfold AbstractView.nextExtra
    rw [← hNd]
    have hnvps : e.vstable = true → AbstractView.NextViewProtocolStable
        (AbstractView.proxy (args.pcall0 (JoinProgram.codecAt args.codec v))
          args.crypto
          { stable := args.st.stable, delay := args.st.delay,
              time := args.st.time,
            extra := Dafny.IMap.get args.st.extra v hv, nodes :=
              ProofBuilder.nodesOverNat args.st.nodes v }
          (args.st.nodes[dest]!.get! v).get!)
        { base := EnumeratedNetwork.Transition.local_ d vctx l', abs :=
            args.tr.abs v } := by
      intro hvs
      unfold AbstractView.NextViewProtocolStable
      left
      exact ⟨hvs, Or.inl hstab⟩
    refine ⟨fun hvs => decide_eq_true (hnvps hvs), fun hvs hvd hms hnd => ?_⟩
    unfold AbstractView.nextViewDeadline
    have hnd' : decide (AbstractView.AllNewViewDelivered
        (ProofBuilder.nodesOverNat (next' args).nodes v)) = false :=
          decide_eq_false hnd
    simp only [AbstractView.summarize, hnd', Bool.false_eq_true, ↓reduceIte]
    have hc : args.st.stable = true ∧
        decide (AbstractView.NextViewProtocolStable
        (AbstractView.proxy (args.pcall0 (JoinProgram.codecAt args.codec v))
          args.crypto
          { stable := args.st.stable, delay := args.st.delay,
              time := args.st.time,
            extra := Dafny.IMap.get args.st.extra v hv, nodes :=
              ProofBuilder.nodesOverNat args.st.nodes v }
          (args.st.nodes[dest]!.get! v).get!)
        { base := EnumeratedNetwork.Transition.local_ d vctx l', abs := args.tr.abs v }) =
          true ∧
        (AbstractView.proxy (args.pcall0 (JoinProgram.codecAt args.codec v))
          args.crypto
          { stable := args.st.stable, delay := args.st.delay,
              time := args.st.time,
            extra := Dafny.IMap.get args.st.extra v hv, nodes :=
              ProofBuilder.nodesOverNat args.st.nodes v }
          (args.st.nodes[dest]!.get! v).get!).xz.msent = true ∧
        (Dafny.IMap.get args.st.extra v hv).vdeadline.isSome = true := by
      refine ⟨hstab, decide_eq_true (hnvps hvs), ?_, hvd⟩
      simp only [AbstractView.proxy_old, AbstractView.summarize,
          decide_eq_true_eq]
      exact hms
    rw [ite_eq_left (by exact hc)]
    simp only [Option.isSome_some, Option.get!_some, true_and]
    split
    · rename_i hh; exact hh.2.2
    · exact le_refl _

theorem tk_a_node_view'_shape {P M Nonce : Type} (a : NextArgs' P M Nonce) :
    a.node.time ≤ (nextNodeView' a).time ∧ (nextNodeView' a).start =
      (if a.node.vproof.isNone = true ∧ (nextNodeView' a).vproof.isSome = true then a.node.time
        else a.node.start) ∧
    (a.node.vproof.isSome = true → (nextNodeView' a).vproof =
        a.node.vproof) := by
  have e :
      (AbstractView.proxy (a.ca.pcall0 (JoinProgram.codecAt a.ca.codec a.view))
      a.ca.crypto a.stk a.node).node = a.node := rfl
  rcases hb : baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy
      a.view with g | ⟨d, c, l⟩
  · have hn :
        nextNodeView' a = a.node := by unfold nextNodeView'; simp only [hb]; rfl
    rw [hn]
    refine ⟨le_refl _, ?_, fun _ => rfl⟩
    have : ¬ (a.node.vproof.isNone = true ∧ a.node.vproof.isSome = true) := by
      rintro ⟨x, y⟩; simp_all
    rw [ite_eq_right this]
  · have hb' : (⟨baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy a.view,
        a.ca.tr.abs a.view⟩ : AbstractView.Transition P Nonce).base =
          .local_ d c l := hb
    have hn : nextNodeView' a = AbstractView.nextNodeLocal
        (a.ca.pcall0 (JoinProgram.codecAt a.ca.codec a.view)) a.ca.crypto
        (JoinProgram.codecAt a.ca.codec a.view)
        (AbstractView.proxy
          (a.ca.pcall0 (JoinProgram.codecAt a.ca.codec a.view)) a.ca.crypto
          a.stk a.node)
        { base := baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy a.view,
          abs := a.ca.tr.abs a.view } := by
      unfold nextNodeView'; simp only [hb]
    rw [hn]
    cases l with
    | timeout t =>
      obtain ⟨h1, h2, h3⟩ := rn_nextNodeLocal_timeout_fields _ _ _ _ _ d c t hb'
      rw [h1, h2, h3, e]
      refine ⟨?_, ?_, fun _ => rfl⟩
      · split_ifs with h
        · exact Nat.le_of_lt h.1
        · exact le_refl _
      · have :
            ¬ (a.node.vproof.isNone = true ∧ a.node.vproof.isSome = true) := by
          rintro ⟨x, y⟩; simp_all
        rw [ite_eq_right this]
    | _ =>
      obtain ⟨h1, h2, h3⟩ :=
          rn_nextNodeLocal_fields _ _ _ _ _ d c _ hb' (by intro t h; cases h)
      rw [h1, h2, h3, e]
      refine ⟨le_refl _, rfl, fun hs => ?_⟩
      unfold AbstractView.nextNodeViewProof
      rw [e]; simp only [hs, ↓reduceIte]

theorem tk_a_deadline_step (vn : List (Option AbstractView.Node)) (dest : Nat)
    (n n' : AbstractView.Node) (hd : vn[dest]! = some n) (vd vd' d : Nat)
    (hle : vd' ≤ vd) (ht : n.time ≤ n'.time)
    (hstart : n'.start = if n.vproof.isNone = true ∧ n'.vproof.isSome = true then n.time
      else n.start) (hvp : n.vproof.isSome = true → n'.vproof = n.vproof)
    (h : ∀ id, id < vn.length ∧ vn[id]!.isSome = true →
      if vn[id]!.get!.vproof.isSome = true then vd ≤
                                                 vn[id]!.get!.start + d + d +
                                                 d + 3
      else vd ≤ vn[id]!.get!.time + d + d + d + 3) :
    ∀ id, id < (vn.set dest (some n')).length ∧
      (vn.set dest (some n'))[id]!.isSome = true →
      if (vn.set dest (some n'))[id]!.get!.vproof.isSome = true then
        vd' ≤ (vn.set dest (some n'))[id]!.get!.start + d + d + d + 3
      else vd' ≤ (vn.set dest (some n'))[id]!.get!.time + d + d + d + 3 := by
  intro id ⟨hid, hs⟩
  rw [List.length_set] at hid
  have hdl : dest < vn.length := by
    by_contra hc; rw [getElem!_neg vn dest hc] at hd; cases hd
  by_cases hi : id = dest
  · subst hi
    rw [getElem!_pos _ id (by simpa using hid), List.getElem_set_self,
        Option.get!_some]
    have hn := h id ⟨hid, by rw [hd]; rfl⟩
    rw [hd, Option.get!_some] at hn
    by_cases hv : n.vproof.isSome = true
    · have hv2 : n'.vproof.isSome = true := by rw [hvp hv]; exact hv
      simp only [hv, hv2, ↓reduceIte] at hn ⊢
      have hs' : n'.start = n.start := by
        rw [hstart, ite_eq_right (fun x => by simp_all)]
      unfold Time at *
      omega
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hn
      split_ifs with hv'
      · rw [hstart, ite_eq_left ⟨by simpa using hv, hv'⟩]; unfold
            Time at *; omega
      · unfold Time at *; omega
  · rw
      [getElem!_pos _ id (by simpa using hid), List.getElem_set_ne (Ne.symm hi),
      ← getElem!_pos vn id hid] at hs ⊢
    have hn := h id ⟨hid, hs⟩
    unfold Time at *
    split_ifs at hn ⊢ <;> omega

theorem tk_a_no_timeout {P M : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (s : State P)
    (hinv : Invar' pcall0 codec s) (pview : View)
    (hp : Dafny.IMap.Mem s.extra pview) (hc : Dafny.IMap.Mem s.extra (pview+1))
    (hdel : AbstractView.DelayOk s.delay (ProtocolDefinitions.duration
      (Dafny.IMap.get s.extra (pview+1) hc).params.duration0 s.nodes.length
      (Dafny.IMap.get s.extra (pview+1) hc).params.view))
    (hvd : (Dafny.IMap.get s.extra pview hp).vdeadline.isSome = true)
    (hb : NodeStartDeadlineBound s.nodes (pview+1)
      (Dafny.IMap.get s.extra pview hp).vdeadline.get! s.delay) :
    NoNodesTimedOut s.time (Dafny.IMap.get s.extra (pview+1) hc) s.nodes
      (pview+1) := by
  obtain ⟨-, -, -, -, -, hvi, -⟩ := (hinv.2.2.2 pview hp hc).1
  have ht := (hvi hvd).2.2
  dsimp only at ht
  intro id ⟨hid, hs, hm, hvp, hlt⟩
  have hbd := hb id ⟨hid, hs, hm⟩
  dsimp only at hbd
  simp only [hvp, ↓reduceIte] at hbd
  unfold AbstractView.DelayOk AbstractView.delayLowerBound
    AbstractView.synchronizationTolerance at hdel
  unfold Time at *
  omega

theorem tk_aNext'_nodes {M P Nonce : Type} (args : NextArgs M P Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (q : Query)
    (hb : args.tr.base = .local_ dest ctx l) (hq : args.qy = some q)
    (hd : dest < args.st.nodes.length)
    (hds : args.st.nodes[dest]!.isSome = true) :
    (next' args).nodes = args.st.nodes.set dest
      (some (nextNodesHelper' args ctx q args.st.nodes[dest]!.get!)) := by
  have hN : next' args =
      { args.st with extra := nextExtra' args, nodes := nextNodes' args } := by
    unfold next'
    simp only [hb, false_and, ite_false]
  rw [hN]
  simp only [nextNodes', hb, hq, hd, hds, and_self, ite_true]

theorem tk_a_set_some {α : Type} (xs : List (Option α)) (dest : Nat) (x : α)
    (hds : xs[dest]!.isSome = true) (i : Nat) :
    (xs.set dest (some x)).length = xs.length ∧
    (xs.set dest (some x))[i]!.isSome = xs[i]!.isSome := by
  refine ⟨List.length_set .., ?_⟩
  by_cases hi : i < xs.length
  · rw [getElem!_pos _ i (by simpa using hi), getElem!_pos xs i hi]
    by_cases he : i = dest
    · subst he; rw [List.getElem_set_self]
      rw [getElem!_pos xs i hi] at hds; exact hds.symm
    · rw [List.getElem_set_ne (Ne.symm he)]
  · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg xs i hi]

theorem committing_view_stable {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (pview : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (hP : PartialInvar args.pcall0 args.codec args.st) (hCS : TkCtx args)
    (h6 : args.st.stable = true)
    (h7 : match atask with | .terminationF _ => True)
    (h8 : DormantView args.st.nodes (pview+2))
    (h9 : pview > 0)
    (h10 : Dafny.IMap.Mem args.st.extra (pview+1))
    (h11 : CommittingViewAboutToStart args.st (pview+1))
    (h12 : SyncOk args.st)
    (h13 : Dafny.IMap.Mem (next args).extra (pview+1))
    (h14 : (Dafny.IMap.get (next args).extra (pview+1) h13).send.isNone = true)
    (h15 :
      let st' := next args

      let bound : View := anyDormantView args.st.nodes
      let bound' : View := anyDormantView st'.nodes

      let dview : View := pickFirstDormantView args.st.nodes 0 bound
      let dview' : View := pickFirstDormantView st'.nodes 0 bound'

      dview' = dview ∧
      dview = pview+2)
    (h16 :
      let apcall := interpretPrivateCall args.pcall0
      let ast := ProofBuilder.semiInterpretStateExtra args.codec
        (interpretExtra args.pcall0) interpretNode args.st
      let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
          (AbstractMultiview.ExtraTransition (Private P)) :=
        { base := args.tr.base,
          abs := interpretTransition args.pcall0 args.cparams args.crypto
            args.codec args.st args.tr args.qy }

      ¬ AbstractMultiview.Fair (apcall args.codec) args.crypto args.codec
          atask ast atr) :
    CommittingViewAboutToStart (next args) (pview+1) := by
  obtain ⟨hpi, hz⟩ := tk_a_not_fair_facts args h1 hP hCS
  obtain ⟨hc, -, hp, hdel, hcs, hvs, hsn, hlead, hnto, hvd, hbd⟩ := h11
  have hp0 : Dafny.IMap.Mem args.st.extra pview := hp
  have hvs0 : (Dafny.IMap.get args.st.extra pview hp0).vstable = true := hvs
  have hvd0 :
      (Dafny.IMap.get args.st.extra pview hp0).vdeadline.isSome = true := hvd
  have hbd0 : NodeStartDeadlineBound args.st.nodes (pview + 1)
      (Dafny.IMap.get args.st.extra pview hp0).vdeadline.get! args.st.delay :=
        hbd
  have hN : next args = next' args := simplify_next' args h1.1 h2
  have h3' : Invar' args.pcall0 args.codec (next' args) := hN ▸ h3
  have h14' :
      ∀ hh, (Dafny.IMap.get (next' args).extra (pview+1) hh).send.isNone =
      true := by rw [← hN]; intro hh; exact h14
  obtain ⟨hcs', hcs''⟩ :=
    commit_protocolStable_next_start args (pview+1) h1 h2 hpi hc hnto
    (Nat.succ_pos _) h6 hcs
  have hcsN : ∀ hh, (Dafny.IMap.get (next' args).extra (pview+1) hh).cstable =
      true := by rw [← hN]; intro hh; exact hcs''
  rw [hN]
  obtain ⟨-, -, -, -, -, hvi, -⟩ := (h1.2.2.2 pview hp0 hc).1
  have hms : AbstractView.MajoritySent
      (ProofBuilder.nodesOverNat args.st.nodes pview) := (hvi hvd0).1
  by_cases hstep : ∃ dest ctx l q, args.tr.base = .local_ dest ctx l ∧
      args.qy = some q ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨dest, ctx, l, q, hb, hq, hd, hds⟩ := hstep
    obtain ⟨-, hdl', -, hEx, hNd⟩ :=
        mv_next'_step args h1.1 dest ctx l q hb hq hd hds
    obtain ⟨hc', ec⟩ := hEx (pview+1) hc
    obtain ⟨hp', ep⟩ := hEx pview hp0
    have hnodes := tk_aNext'_nodes args dest ctx l q hb hq hd hds
    have hlen : (next' args).nodes.length = args.st.nodes.length := by
      rw [hnodes]; exact List.length_set ..
    have hpar : (Dafny.IMap.get (next' args).extra (pview+1) hc').params =
        (Dafny.IMap.get args.st.extra (pview+1) hc).params := by
      rw [ec, mv_nextExtraView'_params]; rfl
    have hdel' :
        AbstractView.DelayOk (next' args).delay (ProtocolDefinitions.duration
        (Dafny.IMap.get (next' args).extra (pview+1) hc').params.duration0
          (next' args).nodes.length
        (Dafny.IMap.get (next' args).extra (pview+1) hc').params.view) := by
      rw [hpar, hlen, hdl']; exact hdel
    have hvstep := tk_a_view_step' args h1 h2 hpi h6 dest ctx l hb q hq hd
        hds pview h9 hp0
    dsimp only at hvstep
    have hvs' :
        (Dafny.IMap.get (next' args).extra pview hp').vstable = true := by
      rw [ep]; exact hvstep.1 hvs0
    have hnd : ¬ AbstractView.AllNewViewDelivered
        (ProofBuilder.nodesOverNat (next' args).nodes pview) := by
      intro hall
      obtain ⟨-, hvn', -⟩ := h3'.1 pview
      have hi2 := (h3'.2.2.2 pview hp' hc').2.2.2.2.2.1
      dsimp only at hi2
      rw [hpar, mv_nodesOverNat_length, hlen] at hi2
      have hl := hlead
      obtain ⟨hl1, hl2⟩ := hl
      have hb' := mv_nodesOverNat_bang (next' args).nodes pview hvn'
        (ProtocolDefinitions.leader
          (Dafny.IMap.get args.st.extra (pview + 1) hc).params.leader0
          args.st.nodes.length (pview + 1))
      have hs' : ((next' args).nodes)[ProtocolDefinitions.leader
          (Dafny.IMap.get args.st.extra (pview + 1) hc).params.leader0
          args.st.nodes.length (pview + 1)]!.isSome = true := by
        rw [hnodes, (tk_a_set_some _ _ _ hds _).2]; exact hl2
      have hsv : (ProofBuilder.nodesOverNat (next' args).nodes
          pview)[ProtocolDefinitions.leader
          (Dafny.IMap.get args.st.extra (pview + 1) hc).params.leader0
          args.st.nodes.length (pview + 1)]!.isSome = true := by
        rw [hb', Option.isSome_map]; exact hs'
      exact hi2 ⟨by rw [mv_nodesOverNat_length, hlen]; exact hl1, hsv, h14' hc'⟩
        ((AbstractView.allNewViewDelivered_iff _).1 hall _
          ⟨by rw [mv_nodesOverNat_length, hlen]; exact hl1, hsv⟩)
    obtain ⟨hvd', hle⟩ := hvstep.2 hvs0 hvd0 hms hnd
    rw [← ep] at hvd' hle
    have hbd' : NodeStartDeadlineBound (next' args).nodes (pview + 1)
        (Dafny.IMap.get (next' args).extra pview hp').vdeadline.get!
          (next' args).delay := by
      obtain ⟨-, hvnc, -⟩ := h1.1 (pview+1)
      obtain ⟨-, hvnc', -⟩ := h3'.1 (pview+1)
      have hvn : (ProofBuilder.nodesOverNat args.st.nodes (pview+1))[dest]! =
          some (args.st.nodes[dest]!.get! (pview+1)).get! := by
        rw [mv_nodesOverNat_bang args.st.nodes (pview+1) hvnc]
        rcases hnd : args.st.nodes[dest]! with _ | m
        · rw [hnd] at hds; cases hds
        · rfl
      have hold : ∀ id, id <
          (ProofBuilder.nodesOverNat args.st.nodes (pview+1)).length ∧
          (ProofBuilder.nodesOverNat args.st.nodes (pview+1))[id]!.isSome =
            true →
          if
            (ProofBuilder.nodesOverNat args.st.nodes
              (pview+1))[id]!.get!.vproof.isSome = true
          then (Dafny.IMap.get args.st.extra pview hp0).vdeadline.get! ≤
            (ProofBuilder.nodesOverNat args.st.nodes
                (pview+1))[id]!.get!.start + args.st.delay +
              args.st.delay + args.st.delay + 3
          else (Dafny.IMap.get args.st.extra pview hp0).vdeadline.get! ≤
            (ProofBuilder.nodesOverNat args.st.nodes (pview+1))[id]!.get!.time +
                args.st.delay + args.st.delay + args.st.delay + 3 := by
        intro id
        exact (mv_node_cond_iff args.st.nodes (pview+1) hvnc id (fun n =>
          if n.vproof.isSome = true then
            (Dafny.IMap.get args.st.extra pview hp0).vdeadline.get! ≤
              n.start + args.st.delay + args.st.delay + args.st.delay + 3
          else (Dafny.IMap.get args.st.extra pview hp0).vdeadline.get! ≤
              n.time + args.st.delay + args.st.delay + args.st.delay +
                3)).1 (hbd0 id)
      have hsh := tk_a_node_view'_shape
          (mvArgsAt args q args.st.nodes[dest]!.get! (pview+1) hc)
      have hnew := tk_a_deadline_step _ dest _ _ hvn _ _ args.st.delay hle hsh.1
          hsh.2.1 hsh.2.2 hold
      rw [← hNd (pview+1) hc] at hnew
      intro id
      rw [hdl']
      exact (mv_node_cond_iff (next' args).nodes (pview+1) hvnc' id (fun n =>
          if n.vproof.isSome = true then
            (Dafny.IMap.get (next' args).extra pview hp').vdeadline.get! ≤
              n.start + args.st.delay + args.st.delay + args.st.delay + 3
          else (Dafny.IMap.get (next' args).extra pview hp').vdeadline.get! ≤
              n.time + args.st.delay + args.st.delay + args.st.delay +
                3)).2 (hnew id)
    have hnto' :=
        tk_a_no_timeout args.pcall0 args.codec (next' args) h3' pview hp' hc'
        hdel' hvd' hbd'
    refine ⟨hc', Nat.succ_pos _, hp', hdel', hcsN hc', hvs', h14' hc', ?_,
        hnto', hvd', hbd'⟩
    rw [hpar, hlen, hnodes, (tk_a_set_some _ _ _ hds _).2]
    exact hlead
  · obtain ⟨hn', hdl', -, -, -, hEx⟩ := mv_next'_frame args hstep
    obtain ⟨hc', ec⟩ := hEx (pview+1) hc
    obtain ⟨hp', ep⟩ := hEx pview hp0
    have hpar : (Dafny.IMap.get (next' args).extra (pview+1) hc').params =
        (Dafny.IMap.get args.st.extra (pview+1) hc).params := by rw [ec]
    have hdel' :
        AbstractView.DelayOk (next' args).delay (ProtocolDefinitions.duration
        (Dafny.IMap.get (next' args).extra (pview+1) hc').params.duration0
          (next' args).nodes.length
        (Dafny.IMap.get (next' args).extra (pview+1) hc').params.view) := by
      rw [hpar, hn', hdl']; exact hdel
    have hvd' : (Dafny.IMap.get (next' args).extra pview hp').vdeadline.isSome =
        true := by rw [ep]; exact hvd0
    have hbd' : NodeStartDeadlineBound (next' args).nodes (pview + 1)
        (Dafny.IMap.get (next' args).extra pview hp').vdeadline.get!
          (next' args).delay := by
      rw [ep, hn', hdl']; exact hbd0
    have hnto' :=
        tk_a_no_timeout args.pcall0 args.codec (next' args) h3' pview hp' hc'
        hdel' hvd' hbd'
    have hvs' :
        (Dafny.IMap.get (next' args).extra pview hp').vstable = true := by
      rw [ep]; exact hvs0
    refine ⟨hc', Nat.succ_pos _, hp', hdel', hcsN hc', hvs', h14' hc', ?_,
        hnto', hvd', hbd'⟩
    rw [hpar, hn']
    exact hlead

theorem tk_aNext_extra_view_committing2 {M P Nonce : Type}
    (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (node : Node)
    (extra : AbstractView.ExtraState P)
    (view : View) (d : Nat) (vctx : ViewAPI.Context)
    (l' : EnumeratedNetwork.LocalTransition Nonce) (hb :
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy view).base =
      .local_ d vctx l') (h : args.st.stable = true ∧ extra.committing = true) :
    (nextExtraView args ctx qy args.st.nodes node extra view).committing =
      true := by
  unfold nextExtraView AbstractView.nextExtra
  simp only [hb, decide_eq_true_iff]
  right; left
  exact h

theorem aboutToCommit_stable {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task) (cview : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (hP : PartialInvar args.pcall0 args.codec args.st) (hCS : TkCtx args)
    (h6 : Dafny.IMap.Mem args.st.extra cview)
    (h7 : ViewAboutToCommit (Dafny.IMap.get args.st.extra cview h6)) (h8 :
      let brtr :=
        ProofBuilder.restrictTransition MultiviewImplementation.context
        args.crypto args.codec args.ctx0 args.qy args.tr.base
      let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
        { base := brtr, abs := args.tr.abs }

      ¬ ProofBuilder.Fair TickOk
        (Fair args.pcall0 args.cparams args.ctx0 args.qy args.crypto args.codec)
        (.extraF (cview, .commitF atask.dest)) args.st rtr)
    (h9 :
      let apcall := interpretPrivateCall args.pcall0
      let ast := ProofBuilder.semiInterpretStateExtra args.codec
        (interpretExtra args.pcall0) interpretNode args.st
      let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
          (AbstractMultiview.ExtraTransition (Private P)) :=
        { base := args.tr.base,
          abs := interpretTransition args.pcall0 args.cparams args.crypto
            args.codec args.st args.tr args.qy }

      ¬ AbstractMultiview.Fair (apcall args.codec) args.crypto args.codec
          atask ast atr) :
    ∃ h : Dafny.IMap.Mem (next args).extra cview,
      ViewAboutToCommit (Dafny.IMap.get (next args).extra cview h) := by
  obtain ⟨hpi, hz⟩ := tk_a_not_fair_facts args h1 hP hCS
  simp only [ProofBuilder.Fair, Fair, FairHelper, h6, ↓reduceDIte,
    AbstractView.spec,
    AbstractView.Fair, AbstractView.fairHelper_old, not_imp] at h8
  obtain ⟨hdl, hds, hcc, -, -, -, -, hst⟩ := h8.1
  obtain ⟨hs7, hs7', hc7, hcs7⟩ := h7
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · obtain ⟨h', he⟩ :=
        global_extra_stable_aux args cview (by rw [hb]; trivial) h6
    exact ⟨h', by rw [he]; exact ⟨hs7, hs7', hc7, hcs7⟩⟩
  by_cases hd : args.qy.isSome = true ∧
      (dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
  swap
  · have hn : args.qy = none ∨ ¬ (dest < args.st.nodes.length ∧
            args.st.nodes[dest]!.isSome = true) := by
      by_cases hq : args.qy.isSome = true
      · exact Or.inr (fun h => hd ⟨hq, h⟩)
      · left; simpa using hq
    have he := (rn_next_local_nodes_none args dest ctx l hb hn).2
    have hm : Dafny.IMap.Mem (next args).extra cview := by rw [he]; exact h6
    refine ⟨hm, ?_⟩
    have : Dafny.IMap.get (next args).extra cview hm =
        Dafny.IMap.get args.st.extra cview h6 := by
      unfold Dafny.IMap.get; simp only [he]
    rw [this]; exact ⟨hs7, hs7', hc7, hcs7⟩
  obtain ⟨qy, hqy⟩ := Option.isSome_iff_exists.mp hd.1
  obtain ⟨h', hex⟩ := rn_nextExtra_at args cview h6 dest ctx l hb hd.2 qy hqy
  refine ⟨h', ?_⟩
  rw [hex]
  rcases htrv : (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
      cview).base with
    g | ⟨d, vctx, l'⟩
  · rw [rn_nextExtraView_global args ctx qy _ _ _ cview g htrv]
    exact ⟨hs7, hs7', hc7, hcs7⟩
  have hloc := tk_aNext_extra_view_local args ctx qy args.st.nodes[dest]!.get!
    (Dafny.IMap.get args.st.extra cview h6) cview d vctx l' htrv
  dsimp only at hloc
  obtain ⟨hsend, -⟩ := hloc
  set pr := proxy (args.pcall0 (JoinProgram.codecAt args.codec cview)) args.st
      (Dafny.IMap.get args.st.extra cview h6) args.st.nodes
        args.st.nodes[dest]!.get!
      cview with hpr
  have hsend' :
      (nextExtraView args ctx qy args.st.nodes args.st.nodes[dest]!.get!
      (Dafny.IMap.get args.st.extra cview h6) cview).send =
      (Dafny.IMap.get args.st.extra cview h6).send := by
    rw [hsend]
    split_ifs
    · unfold AbstractView.nextSend
      have : pr.extra.send.isSome = true := hs7
      simp only [this, ↓reduceIte]; rfl
    · rfl
  have hvn : ViewsInNodes args.st.nodes cview := (h1.1 cview).2.1
  have hncomm : pr.xz.committed = false := by
    simp only [pr, proxy, summarize, decide_eq_false_iff_not]
    intro hall
    have hdl' : atask.dest < args.st.nodes.length := by
      rwa [mv_nodesOverNat_length] at hdl
    have hbang := mv_nodesOverNat_bang args.st.nodes cview hvn atask.dest
    rw [hbang] at hds hcc
    have hds' : args.st.nodes[atask.dest]!.isSome = true := by
      rw [Option.isSome_map] at hds; exact hds
    obtain ⟨-, hcs⟩ := hall atask.dest ⟨hdl', hds'⟩
    revert hcc hcs hds'
    rcases args.st.nodes[atask.dest]! with _ | m
    · simp
    · simp
  refine ⟨by rw [hsend']; exact hs7, by rw [hsend']; exact hs7', ?_, ?_⟩
  · exact tk_aNext_extra_view_committing2 args ctx qy _ _ cview d vctx l' htrv
      ⟨hst, hc7⟩
  · rw [rn_nextExtraView_cstable_local args ctx qy _ _ cview d vctx l' htrv]
    have hcond : pr.extra.cstable = true ∧
        (pr.xz.active || (!pr.xz.committed && pr.extra.committing)) = true := by
      refine ⟨hcs7, ?_⟩
      rw [hncomm]
      have : pr.extra.committing = true := hc7
      simp [this]
    simp only [decide_eq_true_iff]
    unfold AbstractView.NextCommitProtocolStable
    simp only [htrv]
    rw [ite_eq_left hcond]
    left; exact hst

theorem tk_b_nextExtra_at {M P Nonce : Type} (args : NextArgs M P Nonce)
    (view : View) (h1 : Dafny.IMap.Mem args.st.extra view)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h3 : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy) :
    ∃ h' : Dafny.IMap.Mem (next args).extra view,
      Dafny.IMap.get (next args).extra view h' =
        nextExtraView args ctx qy args.st.nodes args.st.nodes[dest]!.get!
          (Dafny.IMap.get args.st.extra view h1) view := by
  have he := rn_next_local_extra args dest ctx l hloc h3 qy hqy
  have hm : Dafny.IMap.Mem (next args).extra view := by
    show ((next args).extra view).isSome = true
    rw [he]; unfold nextExtraHelper; simp only [h1, ↓reduceDIte]; rfl
  refine ⟨hm, ?_⟩
  unfold Dafny.IMap.get
  simp only [he]; unfold nextExtraHelper; simp only [h1, ↓reduceDIte]; rfl

theorem tk_b_set_same {α : Type} (l : List (Option α)) (i : Nat) (x : α)
    (h : l[i]! = some x) : l.set i (some x) = l := by
  by_cases hi : i < l.length
  · rw [getElem!_pos l i hi] at h
    rw [← h]; exact List.set_getElem_self hi
  · exact List.set_eq_of_length_le (by omega)

theorem tk_b_deadline_some {Private Nonce : Type}
    (st : AbstractView.StateProxy Private) (xz' : AbstractView.Summary)
    (tr : AbstractView.Transition Private Nonce) (pstable' : Bool)
    (h0 : xz'.nvdelivered = false)
    (h1 : st.stable = true) (h2 : pstable' = true)
    (h4 : (st.xz.msent = true ∧ st.extra.vdeadline.isSome = true) ∨
      (st.xz.msent = false ∧ xz'.msent = true)) :
    (AbstractView.nextViewDeadline st xz' tr pstable').isSome = true := by
  unfold AbstractView.nextViewDeadline
  rcases h4 with ⟨a, b⟩ | ⟨a, b⟩
  · simp [h0, h1, h2, a, b]
  · simp [h0, h1, h2, a, b]

theorem tk_b_nextNodes_some {M P Nonce : Type} (args : NextArgs M P Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h3 : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy) (i : Nat) :
    (next args).nodes.length = args.st.nodes.length ∧
    ((next args).nodes[i]!.isSome = args.st.nodes[i]!.isSome) := by
  rw [rn_next_local_nodes args dest ctx l hloc h3 qy hqy]
  refine ⟨List.length_set .., ?_⟩
  by_cases hi : i < args.st.nodes.length
  · rw [getElem!_pos _ i (by simpa using hi), List.getElem_set]
    split_ifs with h
    · subst h; rw [h3.2]; rfl
    · rw [getElem!_pos _ i hi]
  · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i hi]

theorem nextViewDeadline_some {M P Nonce : Type} (args : NextArgs M P Nonce)
    (cview : View) (id : NodeID)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (MultiviewRestriction.next args))
    (h4 : PartialInvar args.pcall0 args.codec args.st)
    (h5 : PartialInvar args.pcall0 args.codec (MultiviewRestriction.next args))
    (h6 : args.qy.isSome = true) (h7 : args.st.stable = true)
    (h8 : DormantView args.st.nodes (cview+1))
    (h9 : ¬ DormantView (MultiviewRestriction.next args).nodes (cview+1))
    (h10 : DormantView (MultiviewRestriction.next args).nodes (cview+2))
    (h11 : id < args.st.nodes.length) (h12 : args.st.nodes[id]!.isSome = true)
    (h13 : cview = 0 → ViewZeroContextOk args)
    (h14 : Dafny.IMap.Mem args.st.extra cview)
    (h15 : (Dafny.IMap.get args.st.extra cview h14).vstable = true)
    (h16 : (Dafny.IMap.get args.st.extra cview h14).vdeadline.isNone = true →
      ¬ AbstractView.MajoritySent
        (ProofBuilder.nodesOverNat args.st.nodes cview))
    (h17 : Dafny.IMap.Mem args.st.extra (cview+1)) (h18 :
      let cleader := ProtocolDefinitions.leader
        (Dafny.IMap.get args.st.extra (cview+1) h17).params.leader0
          args.st.nodes.length (cview+1)
      cleader < args.st.nodes.length ∧ args.st.nodes[cleader]!.isSome = true)
    (h19 : Dafny.IMap.Mem (MultiviewRestriction.next args).extra (cview+1))
    (h20 : (Dafny.IMap.get (MultiviewRestriction.next args).extra (cview+1)
        h19).send.isNone = true)
    (h21 : (MultiviewRestriction.next args).nodes[id]!.isSome = true)
    (h22 : Dafny.IMap.Mem (MultiviewRestriction.next args).nodes[id]!.get!
        (cview+1))
    (h23 : ((MultiviewRestriction.next args).nodes[id]!.get!
        (cview+1)).get!.vproof.isSome = true) :
    ∃ h : Dafny.IMap.Mem (MultiviewRestriction.next args).extra cview,
      (Dafny.IMap.get (MultiviewRestriction.next args).extra cview
          h).vdeadline.isSome = true := by
  obtain ⟨qy, hqy⟩ := Option.isSome_iff_exists.mp h6
  have hm := h2.1.2 h6
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · rw [hb] at hm; exact hm.elim
  rw [hb] at hm
  have hN : MultiviewRestriction.next args = next' args :=
      simplify_next' args h1.1 h2
  obtain ⟨_, hvin, hpv⟩ := h1.1 cview
  have hpv' : (Dafny.IMap.get args.st.extra cview h14).params.view = cview :=
      hpv
  have hmd : Dafny.IMap.Mem args.st.nodes[dest]!.get! cview := hvin dest hm
  obtain ⟨-, -, -, hex, hnodes⟩ :=
    pi_next_local_view args dest ctx l hb qy hqy hm.1 hm.2 cview h14 hmd
  let argsv : NextArgs' P M Nonce :=
    { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
               args.codec, tr := args.tr,
              qy := qy },
      stk := ⟨args.st.stable, args.st.delay, args.st.time,
        Dafny.IMap.get args.st.extra cview h14,
        ProofBuilder.nodesOverNat args.st.nodes cview⟩,
      node := (args.st.nodes[dest]!.get! cview).get!,
      view := cview }
  have hex' : (MultiviewRestriction.next args).extra cview =
      some (nextExtraView' argsv) := by rw [hN]; exact hex
  have hnodes' :
      ProofBuilder.nodesOverNat (MultiviewRestriction.next args).nodes cview =
      (ProofBuilder.nodesOverNat args.st.nodes cview).set dest
        (some (nextNodeView' argsv)) := by
    rw [hN]; exact hnodes
  obtain ⟨hmem', hget⟩ := mv_imap_some _ _ _ hex'
  refine ⟨hmem', ?_⟩
  rw [hget]
  have hlen := (tk_b_nextNodes_some args dest ctx l hb hm qy hqy 0).1
  have hnd : ¬ AbstractView.AllNewViewDelivered
      (ProofBuilder.nodesOverNat (MultiviewRestriction.next args).nodes
          cview) := by
    intro hall
    obtain ⟨hx0', hvin', -⟩ := h3.1 cview
    obtain ⟨hx1', -⟩ := h3.1 (cview+1)
    have hv2 := (h3.2.2.2 cview hx0' hx1').2
    have hlead := hv2.2.2.2.2.1
    obtain ⟨hl1, hl2⟩ := h18
    obtain ⟨hy, hye⟩ :=
        tk_b_nextExtra_at args (cview+1) h17 dest ctx l hb hm qy hqy
    have hpar : (Dafny.IMap.get (MultiviewRestriction.next args).extra
        (cview+1) hx1').params =
        (Dafny.IMap.get args.st.extra (cview+1) h17).params := by
      rw [show Dafny.IMap.get (MultiviewRestriction.next args).extra
           (cview+1) hx1' =
        Dafny.IMap.get (MultiviewRestriction.next args).extra (cview+1) hy from
           rfl, hye, rn_nextExtraView_params]
    simp only [mv_nodesOverNat_length, hpar, hlen] at hlead
    have hls : (MultiviewRestriction.next args).nodes[ProtocolDefinitions.leader
        (Dafny.IMap.get args.st.extra (cview + 1) h17).params.leader0
          args.st.nodes.length
        (cview + 1)]!.isSome = true := by
      rw [(tk_b_nextNodes_some args dest ctx l hb hm qy hqy _).2]; exact hl2
    have hls' :
        (ProofBuilder.nodesOverNat (MultiviewRestriction.next args).nodes
        cview)[ProtocolDefinitions.leader
        (Dafny.IMap.get args.st.extra (cview + 1) h17).params.leader0
          args.st.nodes.length
        (cview + 1)]!.isSome = true := by
      rw [mv_nodesOverNat_bang _ _ hvin', Option.isSome_map]; exact hls
    apply hlead ⟨hl1, hls', h20⟩
    exact (AbstractView.allNewViewDelivered_iff _).1 hall _
      ⟨by rw [mv_nodesOverNat_length, hlen]; exact hl1, hls'⟩
  have hms' : AbstractView.MajoritySent
      (ProofBuilder.nodesOverNat (MultiviewRestriction.next args).nodes
      cview) := by
    obtain ⟨hx0', hvin', -⟩ := h3.1 cview
    obtain ⟨hx1', hvin1', -⟩ := h3.1 (cview+1)
    have hv2 := (h3.2.2.2 cview hx0' hx1').2
    have hid' : id < (MultiviewRestriction.next args).nodes.length := by
      rw [hlen]; exact h11
    have hb0 := mv_nodesOverNat_bang _ _ hvin' id
    have hb1 := mv_nodesOverNat_bang _ _ hvin1' id
    have hn2 := hv2.2.2.2.2.2 id ⟨by rw [mv_nodesOverNat_length]; exact hid',
      by rw [mv_nodesOverNat_length]; exact hid',
      by rw [hb0, Option.isSome_map]; exact h21, by
          rw [hb1, Option.isSome_map]; exact h21⟩
    apply (hn2.2.2.1 ?_).2.2.1
    rw [hb1]
    revert h21 h23
    rcases (MultiviewRestriction.next args).nodes[id]! with _ | n
    · simp
    · intro _ h; exact h
  obtain ⟨hx2, hvc⟩ :=
      viewContext_step args cview h1 h4.1 h2 dest ctx l hb hm.1 hm.2 qy hqy h13
  have hdl : dest < (ProofBuilder.nodesOverNat args.st.nodes cview).length := by
    rw [mv_nodesOverNat_length]; exact hm.1
  have hdn : (ProofBuilder.nodesOverNat args.st.nodes cview)[dest]! =
      some (args.st.nodes[dest]!.get! cview).get! := by
    rw [mv_nodesOverNat_bang _ _ hvin]
    have := hm.2
    revert this
    rcases args.st.nodes[dest]! with _ | n
    · simp
    · intro _; rfl
  rw [hnodes'] at hnd hms'
  simp only [rn_transitionV_base] at hvc
  rw [mv_baseV_eq' args dest ctx l hb qy hqy cview] at hvc
  simp only [nextExtraView', nextNodeView', argsv, hb, hdl, hdn,
    Option.isSome_some, and_self, ↓reduceIte] at hnd hms' ⊢
  rw [hb] at hvc
  revert hvc hnd hms'
  rcases htb : baseV' args.crypto args.codec (.local_ dest ctx l) qy
      cview with g | ⟨d, c, l'⟩
  · intro _ hnd hms'
    simp only [AbstractView.nextExtra, AbstractView.proxy_old] at hnd hms' ⊢
    rw [tk_b_set_same _ _ _ hdn] at hms'
    by_contra hn
    exact h16 (by simpa using hn) hms'
  · intro hvc hnd hms'
    simp only at hvc hnd hms'
    simp only [AbstractView.nextExtra]
    obtain ⟨hve, hvn⟩ := hvc
    apply tk_b_deadline_some
    · simp only [AbstractView.summarize, decide_eq_false_iff_not]; exact hnd
    · simp [AbstractView.proxy_old, h7]
    · rw [decide_eq_true_eq]
      simp only [AbstractView.NextViewProtocolStable]
      exact Or.inl ⟨h15, Or.inl h7⟩
    · by_cases hv :
          (Dafny.IMap.get args.st.extra cview h14).vdeadline.isSome = true
      · left
        have hms := ((h1.2.2.2 cview h14 h17).1.2.2.2.2.2.1 hv).1
        simp only [AbstractView.proxy_old, AbstractView.summarize,
            decide_eq_true_eq]
        exact ⟨hms, hv⟩
      · right
        have hno := h16 (by simpa using hv)
        refine ⟨?_, decide_eq_true hms'⟩
        simp only [AbstractView.proxy_old, AbstractView.summarize,
            decide_eq_false_iff_not]
        exact hno

theorem deadline_synchronousViewChange {M P : Type}
    (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (view : View) (h1 : Invar' pcall0 codec st)
    (h2 : st.stable = true) (h3 : SyncOk st) (h4 : Dafny.IMap.Mem st.extra view)
    (h5 : (Dafny.IMap.get st.extra view h4).vdeadline.isSome = true) :
    SynchronousViewChange st.delay
      (Dafny.IMap.get st.extra view h4).vdeadline.get!
      (ProofBuilder.nodesOverNat st.nodes view) := by
  obtain ⟨hvs, -, -, hih⟩ := h1
  obtain ⟨-, hvin, -⟩ := hvs view
  obtain ⟨h1', -⟩ := hvs (view+1)
  have hi := (hih view h4 h1').1
  obtain ⟨-, -, -, -, -, hdl, -⟩ := hi
  have hdl' := (hdl h5).2.1
  intro id
  have hc := (mv_node_cond_iff st.nodes view hvin id (fun n =>
    (Dafny.IMap.get st.extra view h4).vdeadline.get! ≤ n.time + st.delay +
        st.delay + st.delay + 3)).mp
  apply hc
  intro ⟨hid, hsome, hmem⟩
  have := h3 h2 view id ⟨hid, hsome, hmem⟩
  simp only at hdl'
  unfold Time at *; omega

theorem tk_b_view_protocolStable_next_aux {M P Nonce : Type}
    (args : NextArgs M P Nonce) (view : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h5 : PartialInvarViews args.pcall0 args.codec args.st)
    (h6 : view = 0 → ViewZeroContextOk args)
    (h7 : Dafny.IMap.Mem args.st.extra view) (h8 : args.st.stable = true) :
    (Dafny.IMap.get args.st.extra view h7).vstable = true →
      ∃ h' : Dafny.IMap.Mem (next args).extra view,
        (Dafny.IMap.get (next args).extra view h').vstable = true := by
  intro h9
  obtain ⟨_, hvin, hpv⟩ := h1.1 view
  have hpv' : (Dafny.IMap.get args.st.extra view h7).params.view = view := hpv
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · obtain ⟨h', e1⟩ :=
        global_extra_stable_aux args view (by rw [hb]; trivial) h7
    refine ⟨h', ?_⟩
    rw [e1]; exact h9
  · by_cases hd : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · obtain ⟨qy, hqy⟩ := rn_query_some args h2 dest ctx l hb hd
      obtain ⟨h', he⟩ := tk_b_nextExtra_at args view h7 dest ctx l hb hd qy hqy
      refine ⟨h', ?_⟩
      rw [he]
      obtain ⟨hx2, hvc⟩ :=
          viewContext_step args view h1 h5 h2 dest ctx l hb hd.1 hd.2 qy hqy h6
      have hm : Dafny.IMap.Mem args.st.nodes[dest]!.get! view := hvin dest hd
      simp only [nextExtraView, mv_proxy_eq _ args.crypto args.st view _
          h7 hm hvin hpv']
      revert hvc
      rcases htb : (transitionV args.crypto args.codec args.tr args.ctx0 args.qy
          view).base with
        g | ⟨d, c, l'⟩
      · intro _
        simp only [AbstractView.nextExtra, htb]
        exact h9
      · intro _
        simp only [AbstractView.nextExtra, htb]
        rw [decide_eq_true_eq]
        simp only [AbstractView.NextViewProtocolStable]
        exact Or.inl ⟨h9, Or.inl h8⟩
    · obtain ⟨-, he⟩ := rn_next_local_nodes_none args dest ctx l hb (Or.inr hd)
      have hm : Dafny.IMap.Mem (next args).extra view := by
        show ((next args).extra view).isSome = true
        rw [he]; exact h7
      refine ⟨hm, ?_⟩
      have : Dafny.IMap.get (next args).extra view hm =
          Dafny.IMap.get args.st.extra view h7 := by
        unfold Dafny.IMap.get; simp only [he]
      rw [this]; exact h9

theorem tk_b_leader_next {P : Type} (st : State P)
    (v : View) (hmem : Dafny.IMap.Mem st.extra v)
    (hsm : 0 < Partition.count (AbstractMultiview.seqHonest st.nodes))
    (h : honestLeaderMeasure st v = 1) :
    ProtocolDefinitions.leader (Dafny.IMap.get st.extra v hmem).params.leader0
        st.nodes.length (v+1) < st.nodes.length ∧
    st.nodes[ProtocolDefinitions.leader
      (Dafny.IMap.get st.extra v hmem).params.leader0
      st.nodes.length (v+1)]!.isSome = true := by
  set honest := AbstractMultiview.seqHonest st.nodes with hhon
  have hlen : honest.length = st.nodes.length := by
    simp [hhon, AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes]
  have hpos : Partition.count honest > 0 := hsm
  have hfl : SeqUtil.find honest < honest.length := by
    rcases Nat.lt_or_ge (SeqUtil.find honest) honest.length with h' | h'
    · exact h'
    · exfalso
      obtain ⟨i, hi, hv⟩ := (Partition.count1 honest).1 hpos
      have := SeqUtil.find_at honest i (by omega)
      rw [this] at hv; exact absurd hv (by decide)
  have hft := (SeqUtil.find_spec honest).2 hfl
  have hfs : st.nodes[SeqUtil.find honest]!.isSome = true := by
    have hl' : SeqUtil.find honest < st.nodes.length := by omega
    simp only [hhon, AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes,
        List.getElem_map] at hft
    rw [getElem!_pos st.nodes (SeqUtil.find honest) hl']; exact hft
  simp only [honestLeaderMeasure, hmem, not_true_eq_false, ↓reduceDIte] at h
  rw [ProtocolDefinitions.leader_succ]
  have hfl' : SeqUtil.find honest < st.nodes.length := by omega
  generalize ProtocolDefinitions.leader
    (Dafny.IMap.get st.extra v hmem).params.leader0
    st.nodes.length v = ld at h ⊢
  rw [← hhon] at h
  generalize hF : SeqUtil.find honest = F at h hfs hfl'
  unfold NodeID at *
  by_cases hlt : ld < F
  · simp only [hlt, ↓reduceIte] at h
    have hF1 : F = ld + 1 := by omega
    have hn : ¬ ld + 1 ≥ st.nodes.length := by omega
    simp only [hn, ↓reduceIte]
    rw [← hF1]; exact ⟨hfl', hfs⟩
  · simp only [hlt, ↓reduceIte] at h
    have hF0 : F = 0 := by split_ifs at h <;> omega
    have hn : ld + 1 ≥ st.nodes.length := by split_ifs at h with h3 <;> omega
    simp only [hn, ↓reduceIte]
    rw [← hF0]; exact ⟨hfl', hfs⟩

theorem tk_b_destNode {P M Nonce : Type} (a : NextArgs' P M Nonce)
    (hv : a.node.vproof.isNone = true) : a.node.time ≤ (nextNodeView' a).time ∧
    ((nextNodeView' a).vproof.isSome = true → (nextNodeView' a).start =
        a.node.time) := by
  unfold nextNodeView'
  dsimp only
  rcases mv_baseV_shape a with ⟨g, hb⟩ | ⟨d, c, l, hb⟩
  · simp only [hb, AbstractView.proxy_old]
    refine ⟨Nat.le_refl _, fun h => ?_⟩
    rw [Option.isNone_iff_eq_none.mp hv] at h; exact absurd h (by decide)
  · simp only [hb]
    rcases l with _ | t | ⟨cr, src, msg, ps⟩
    · obtain ⟨e1, e2, e3⟩ := rn_nextNodeLocal_fields _ a.ca.crypto _ _
        ({ base := .local_ d c .interrupt, abs := a.ca.tr.abs a.view } :
            AbstractView.Transition P Nonce)
        d c .interrupt rfl (fun t h => by cases h)
      refine ⟨by rw [e3]; exact Nat.le_refl _, fun h => ?_⟩
      rw [e2]; rw [e1] at h
      split_ifs with hc
      · rfl
      · exact absurd ⟨hv, h⟩ hc
    · obtain ⟨e1, -, e3⟩ := rn_nextNodeLocal_timeout_fields _ a.ca.crypto _ _
        ({ base := .local_ d c (.timeout t), abs := a.ca.tr.abs a.view } :
          AbstractView.Transition P Nonce) d c t rfl
      refine ⟨?_, fun h => ?_⟩
      · rw [e3]; split_ifs with hh
        · simp only [AbstractView.proxy_old] at hh ⊢; unfold Time at *; omega
        · exact Nat.le_refl _
      · rw [e1] at h
        simp only [AbstractView.proxy_old] at h
        rw [Option.isNone_iff_eq_none.mp hv] at h; exact absurd h (by decide)
    · obtain ⟨e1, e2, e3⟩ := rn_nextNodeLocal_fields _ a.ca.crypto _ _
        ({ base := .local_ d c (.message cr src msg ps), abs :=
            a.ca.tr.abs a.view } :
          AbstractView.Transition P Nonce)
        d c (.message cr src msg ps) rfl (fun t h => by cases h)
      refine ⟨by rw [e3]; exact Nat.le_refl _, fun h => ?_⟩
      rw [e2]; rw [e1] at h
      split_ifs with hc
      · rfl
      · exact absurd ⟨hv, h⟩ hc

theorem tk_b_first_dormant (nodes : List (Option Node))
    (hex : ExistsDormantView nodes) :
    DormantView nodes (pickFirstDormantView nodes 0 (anyDormantView nodes)) ∧
    ∀ v, v < pickFirstDormantView nodes 0 (anyDormantView nodes) →
      ¬ DormantView nodes v := by
  have hb := tk_anyDormantView_dormant nodes hex
  have hs := pickFirstDormantView_spec nodes 0 (anyDormantView nodes)
  generalize pickFirstDormantView nodes 0 (anyDormantView nodes) = res at hs ⊢
  generalize anyDormantView nodes = bound at hs hb
  unfold FirstDormantView at hs
  split_ifs at hs with g1 g2 g3
  · subst hs
    have : bound = 0 := by unfold View at *; omega
    subst this; exact ⟨hb, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
  · subst hs; exact ⟨g2, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
  · obtain ⟨-, b, c, d⟩ := hs
    exact ⟨d, fun v hv => c v ⟨Nat.zero_le _, hv⟩⟩
  · obtain ⟨-, b, c, -⟩ := hs
    refine ⟨?_, fun v hv => c v ⟨Nat.zero_le _, hv⟩⟩
    have : res = bound := by unfold View at *; omega
    rw [this]; exact hb

theorem tk_b_time_eq {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h1 : Invar' pcall0 codec st) (v : View) (id : NodeID)
    (hid : id < st.nodes.length) (hs : st.nodes[id]!.isSome = true) :
    ((st.nodes[id]!.get! v).get!).time =
      ((st.nodes[id]!.get! (v+1)).get!).time := by
  obtain ⟨h0, hvin0, -⟩ := h1.1 v
  obtain ⟨h0', hvin1, -⟩ := h1.1 (v+1)
  have hb0 := mv_nodesOverNat_bang _ _ hvin0 id
  have hb1 := mv_nodesOverNat_bang _ _ hvin1 id
  have hn2 := (h1.2.2.2 v h0 h0').2.2.2.2.2.2 id ⟨by rw
                                                      [mv_nodesOverNat_length];
                                                      exact hid,
    by rw [mv_nodesOverNat_length]; exact hid,
    by rw [hb0, Option.isSome_map]; exact hs, by
        rw [hb1, Option.isSome_map]; exact hs⟩
  have e := hn2.1
  rw [hb0, hb1] at e
  revert e hs
  rcases st.nodes[id]! with _ | n
  · simp
  · intro _ e; exact e

theorem any_starts_committing_view {M P Nonce : Type}
    (args : NextArgs M P Nonce) (atask : AbstractMultiview.Task) (pview : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (hP : PartialInvar args.pcall0 args.codec args.st) (hCS : TkCtx args)
    (h4 : PartialInvar args.pcall0 args.codec args.st)
    (h5 : PartialInvar args.pcall0 args.codec (next args))
    (h6 : DormantView args.st.nodes (pview+2)) (h7 : pview > 0)
    (h8 : Dafny.IMap.Mem args.st.extra (pview+1)) (h9 : args.st.stable = true)
    (h10 : AbstractView.DelayOk args.st.delay (ProtocolDefinitions.duration
        (duration0 :=
            (Dafny.IMap.get args.st.extra (pview+1) h8).params.duration0)
        (size := args.st.nodes.length)
        (view := (Dafny.IMap.get args.st.extra (pview+1) h8).params.view)))
    (h11 : honestLeaderMeasure args.st (pview+1) = 1)
    (h12 : SyncOk args.st)
    (h13 : Dafny.IMap.Mem args.st.extra (pview+1))
    (h14 : (Dafny.IMap.get args.st.extra (pview+1) h13).vstable = true)
    (h15 :
      let cview : View := pview+1
      (Dafny.IMap.get args.st.extra cview h13).vdeadline.isNone = true →
        ¬ AbstractView.MajoritySent
          (ProofBuilder.nodesOverNat args.st.nodes cview))
    (h16 :
      let apcall := interpretPrivateCall args.pcall0
      let ast := ProofBuilder.semiInterpretStateExtra args.codec
        (interpretExtra args.pcall0) interpretNode args.st
      let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
          (AbstractMultiview.ExtraTransition (Private P)) :=
        { base := args.tr.base,
          abs := interpretTransition args.pcall0 args.cparams args.crypto
            args.codec args.st args.tr args.qy }

      AbstractMultiview.TerminationEnabled ast atr atask ∧
      ¬ AbstractMultiview.Fair (apcall args.codec) args.crypto
          args.codec atask ast atr)
    (h17 :
      let st' := next args

      let bound : View := anyDormantView args.st.nodes
      let bound' : View := anyDormantView st'.nodes

      let dview : View := pickFirstDormantView args.st.nodes 0 bound
      let dview' : View := pickFirstDormantView st'.nodes 0 bound'

      dview' = dview+1 ∧
      pview+2 = dview) :
    CommittingViewAboutToStart (next args) (pview+2) ∨
    (∃ h : Dafny.IMap.Mem (next args).extra (pview+2),
      ViewAboutToCommit (Dafny.IMap.get (next args).extra (pview+2) h)) := by
  obtain ⟨hdv1, hdv2⟩ := h17
  have hfd := tk_b_first_dormant _ h1.2.1
  have hfd' := tk_b_first_dormant _ h3.2.1
  have hnodes_ne : (next args).nodes ≠ args.st.nodes := by
    intro e; rw [e] at hdv1; exact absurd hdv1 (by simp)
  obtain ⟨dest, ctx, l, hb, hd, qy, hqy⟩ : ∃ dest ctx l, args.tr.base =
      .local_ dest ctx l ∧
      (dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) ∧
      ∃ qy, args.qy = some qy := by
    rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
    · exact absurd (gs_next_global_nodes args g hb) hnodes_ne
    · by_cases hd : dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      · obtain ⟨qy, hqy⟩ := rn_query_some args h2 dest ctx l hb hd
        exact ⟨dest, ctx, l, rfl, hd, qy, hqy⟩
      · exact absurd (rn_next_local_nodes_none args dest ctx l hb (Or.inr hd)).1
            hnodes_ne
  obtain ⟨hc1, hvin1, hpv1⟩ := h1.1 (pview+2)
  have hpv1' : (Dafny.IMap.get args.st.extra (pview+2) hc1).params.view =
      pview+2 := hpv1
  obtain ⟨hc2, -⟩ := h1.1 (pview+3)
  obtain ⟨hc1', hvin1', -⟩ := h3.1 (pview+2)
  obtain ⟨hc0', -⟩ := h3.1 (pview+1)
  have hpv0 : (Dafny.IMap.get args.st.extra (pview+1) h8).params.view =
      pview+1 := (h1.1 (pview+1)).2.2
  have hlen := (tk_b_nextNodes_some args dest ctx l hb hd qy hqy 0).1
  have hpres := fun i => (tk_b_nextNodes_some args dest ctx l hb hd qy hqy i).2
  obtain ⟨htm, hdl, -⟩ := rn_next_local_time args dest ctx l hb
  obtain ⟨hl0, hd0, -⟩ := (h1.2.2.2 (pview+1) h8 hc1).2
  have hl0' : (Dafny.IMap.get args.st.extra (pview+1) h8).params.leader0 =
      (Dafny.IMap.get args.st.extra (pview+2) hc1).params.leader0 := hl0
  have hd0' : (Dafny.IMap.get args.st.extra (pview+1) h8).params.duration0 =
      (Dafny.IMap.get args.st.extra (pview+2) hc1).params.duration0 := hd0
  have hns : NoNodesStartedView args.st.nodes (pview+2) :=
      h6 (pview+2) (Nat.le_refl _)
  have hns1 := (convert_noNodesStartedView _ _ hvin1).mp hns
  obtain ⟨hy2, hye2⟩ :=
      tk_b_nextExtra_at args (pview+2) hc1 dest ctx l hb hd qy hqy
  have hpar2 : (Dafny.IMap.get (next args).extra (pview+2) hc1').params =
      (Dafny.IMap.get args.st.extra (pview+2) hc1).params := by
    rw [show Dafny.IMap.get (next args).extra (pview+2) hc1' =
      Dafny.IMap.get (next args).extra (pview+2) hy2 from rfl, hye2,
         rn_nextExtraView_params]
  have hlead := tk_b_leader_next args.st (pview+1) h8 h1.2.2.1 h11
  rw [hl0'] at hlead
  have hdel : AbstractView.DelayOk args.st.delay (ProtocolDefinitions.duration
      (Dafny.IMap.get args.st.extra (pview+2) hc1).params.duration0
        args.st.nodes.length
      (Dafny.IMap.get args.st.extra (pview+2) hc1).params.view) := by
    rw [hpv1', ← hd0']
    rw [hpv0] at h10
    unfold AbstractView.DelayOk at *
    exact Nat.lt_of_lt_of_le h10
        (ProtocolDefinitions.duration_grows _ _ _ _ (Nat.le_succ _))
  have hcst : (Dafny.IMap.get args.st.extra (pview+2) hc1).cstable = true := by
    have hpi := (h4.1 (pview+2) hc1).1 hns1
    apply hpi.2
    simp only [mv_nodesOverNat_length, hpv1']
    refine ⟨hlead.1, ?_⟩
    rw [mv_nodesOverNat_bang _ _ hvin1, Option.isSome_map]; exact hlead.2
  have hsn :
      (Dafny.IMap.get args.st.extra (pview+2) hc1).send.isNone = true := by
    have hv1 := (h1.2.2.2 (pview+2) hc1 hc2).1.2.2.2.1
    cases hx : (Dafny.IMap.get args.st.extra (pview+2) hc1).send with
    | none => rfl
    | some x => exact absurd hns1 (hv1 (by rw [hx]; rfl))
  have hnto :
      NoNodesTimedOut args.st.time (Dafny.IMap.get args.st.extra (pview+2) hc1)
      args.st.nodes (pview+2) := by
    rintro id ⟨hid, hs, hm, hvp, -⟩
    have := hns id ⟨hid, hs, hm⟩
    simp only [Option.isNone_iff_eq_none] at this
    rw [this] at hvp; exact absurd hvp (by decide)
  have hnode1 : ∀ id, id < args.st.nodes.length →
      args.st.nodes[id]!.isSome = true →
      ((args.st.nodes[id]!.get! (pview+2)).get!).vproof.isNone = true ∧
      args.st.time ≤ ((args.st.nodes[id]!.get! (pview+2)).get!).time +
        args.st.delay + 1 ∧
      ((Dafny.IMap.get args.st.extra (pview+1) h8).vdeadline.isSome = true →
        (Dafny.IMap.get args.st.extra (pview+1) h8).vdeadline.get! ≤
          ((args.st.nodes[id]!.get! (pview+2)).get!).time + args.st.delay +
            args.st.delay + args.st.delay + 3) := by
    intro id hid hs
    have hm : Dafny.IMap.Mem args.st.nodes[id]!.get! (pview+2) :=
        hvin1 id ⟨hid, hs⟩
    refine
        ⟨hns id ⟨hid, hs, hm⟩, h12 h9 (pview+2) id ⟨hid, hs, hm⟩, fun hv => ?_⟩
    have hsv :=
        deadline_synchronousViewChange _ _ _ (pview+1) h1 h9 h12 h8 hv id
    obtain ⟨_, hvin0, -⟩ := h1.1 (pview+1)
    have hb0 := mv_nodesOverNat_bang _ _ hvin0 id
    rw [← tk_b_time_eq _ _ _ h1 (pview+1) id hid hs]
    have := hsv
        ⟨by rw [mv_nodesOverNat_length]; exact hid, by
             rw [hb0, Option.isSome_map]; exact hs⟩
    rw [hb0] at this
    revert this hs
    rcases args.st.nodes[id]! with _ | n
    · simp
    · intro _ e; exact e
  by_cases hs' :
      (Dafny.IMap.get (next args).extra (pview+2) hc1').send.isSome = true
  ·
    right
    refine leader_starts_committing_view args atask (pview+1) h1 h2 h3 hP hCS h9
      (by cases atask; trivial) (Nat.succ_pos _) hc1 hc1' hs' hcst hsn hlead
        hnto hdel h8 ?_ ?_ h16
    · by_cases hv :
          (Dafny.IMap.get args.st.extra (pview+1) h8).vdeadline.isSome = true
      · exact Or.inl hv
      · right
        intro id
        rw [AbstractView.nodeSynchronizedAt_iff]
        rintro ⟨hid, hs⟩
        rw [mv_nodesOverNat_length] at hid
        rw [mv_nodesOverNat_bang _ _ hvin1, Option.isSome_map] at hs
        obtain ⟨hn1, hn2, -⟩ := hnode1 id hid hs
        rw [mv_nodesOverNat_bang _ _ hvin1]
        revert hn1 hn2 hs
        rcases args.st.nodes[id]! with _ | n
        · simp
        · intro _ hn1 hn2
          simp only [Option.map_some, Option.get!_some,
              Option.isNone_iff_eq_none] at hn1 hn2 ⊢
          simp only [hn1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            AbstractView.synchronizationTolerance]
          unfold Time at *; omega
    · intro hv
      rintro id ⟨hid, hs, hm⟩
      obtain ⟨hn1, -, hn3⟩ := hnode1 id hid hs
      have e : ((args.st.nodes[id]!.get! (pview+2)).get!).vproof = none :=
        Option.isNone_iff_eq_none.mp hn1
      simp only [e, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact hn3 hv
  left
  have hsn' : (Dafny.IMap.get (next args).extra (pview+2) hc1').send.isNone =
      true := by
    cases hx : (Dafny.IMap.get (next args).extra (pview+2) hc1').send with
    | none => rfl
    | some x => exact absurd (by rw [hx]; rfl) hs'
  have hstep : ∀ id, id < args.st.nodes.length →
      args.st.nodes[id]!.isSome = true →
      Dafny.IMap.Mem (next args).nodes[id]!.get! (pview+2) ∧
      ((args.st.nodes[id]!.get! (pview+2)).get!).time ≤
        (((next args).nodes[id]!.get! (pview+2)).get!).time ∧
      ((((next args).nodes[id]!.get! (pview+2)).get!).vproof.isSome = true →
        (((next args).nodes[id]!.get! (pview+2)).get!).start =
          ((args.st.nodes[id]!.get! (pview+2)).get!).time) := by
    intro id hid hs
    have hm : Dafny.IMap.Mem args.st.nodes[id]!.get! (pview+2) :=
        hvin1 id ⟨hid, hs⟩
    have hn0 := hns id ⟨hid, hs, hm⟩
    by_cases hi : id = dest
    · subst hi
      obtain ⟨-, hm', he⟩ :=
          rn_nextNode_at args (pview+2) hc1 id ctx l hb hd qy hqy hm
      rw [mv_node_view_eq' args h1.1 id ctx l hb qy hqy _ (pview+2) hc1 hm]
          at he
      have hdn :=
          tk_b_destNode (mvArgsAt args qy args.st.nodes[id]!.get! (pview+2) hc1)
          hn0
      rw [he]
      exact ⟨hm', hdn.1, hdn.2⟩
    · obtain ⟨-, hget⟩ := rn_nextNodes_get args dest ctx l hb hd qy hqy id
      simp only [hi, ↓reduceIte] at hget
      rw [hget]
      refine ⟨hm, Nat.le_refl _, fun h => ?_⟩
      rw [Option.isNone_iff_eq_none.mp hn0] at h; exact absurd h (by decide)
  have hsync : ∀ id, id < args.st.nodes.length →
      args.st.nodes[id]!.isSome = true →
      args.st.time ≤ ((args.st.nodes[id]!.get! (pview+2)).get!).time +
        args.st.delay + 1 :=
    fun id hid hs => (hnode1 id hid hs).2.1
  have hnto' : NoNodesTimedOut (next args).time
      (Dafny.IMap.get (next args).extra (pview+2) hc1')
      (next args).nodes (pview+2) := by
    rintro id ⟨hid', hs', hm', hvp', hlt⟩
    have hid : id < args.st.nodes.length := by rw [← hlen]; exact hid'
    have hs : args.st.nodes[id]!.isSome = true := by rw [← hpres]; exact hs'
    obtain ⟨-, -, hst⟩ := hstep id hid hs
    have hy := hsync id hid hs
    rw [hst hvp', hpar2, hlen, hpv1', htm] at hlt
    rw [hpv1'] at hdel
    unfold AbstractView.DelayOk AbstractView.delayLowerBound
      AbstractView.synchronizationTolerance at hdel
    unfold Time at *
    omega
  have hdorm' : DormantView (next args).nodes (pview+3) := by
    have := hfd'.1; rw [hdv1, ← hdv2] at this; exact this
  have hndorm' : ¬ DormantView (next args).nodes (pview+2) :=
    hfd'.2 (pview+2) (by rw [hdv1, ← hdv2]; exact Nat.lt_succ_self _)
  have hstarted : ¬ NoNodesStartedView (next args).nodes (pview+2) := by
    intro hno; apply hndorm'
    intro v hv
    rcases Nat.eq_or_lt_of_le hv with e | e
    · rw [← e]; exact hno
    · exact hdorm' v e
  obtain ⟨id, hid', hs', hm', hvp'⟩ : ∃ id, id < (next args).nodes.length ∧
      (next args).nodes[id]!.isSome = true ∧
        Dafny.IMap.Mem (next args).nodes[id]!.get! (pview+2) ∧
      (((next args).nodes[id]!.get! (pview+2)).get!).vproof.isSome = true := by
    by_contra hc
    apply hstarted
    intro id ⟨a, b, c⟩
    cases hx : (((next args).nodes[id]!.get! (pview+2)).get!).vproof with
    | none => rfl
    | some x => exact absurd ⟨id, a, b, c, by rw [hx]; rfl⟩ hc
  have hid : id < args.st.nodes.length := by rw [← hlen]; exact hid'
  have hs : args.st.nodes[id]!.isSome = true := by rw [← hpres]; exact hs'
  obtain ⟨hvd', hvdv'⟩ := nextViewDeadline_some args (pview+1) id h1 h2 h3 h4 h5
    (by rw [hqy]; rfl) h9 h6 hndorm' hdorm' hid hs
      (fun h => absurd h (Nat.succ_ne_zero _)) h8 h14 h15
    hc1 hlead hc1' hsn' hs' hm' hvp'
  have hvdb := ((h3.2.2.2 (pview+1) hvd' hc1').1.2.2.2.2.2.1 hvdv').2.1
  refine ⟨hc1', Nat.succ_pos _, hvd', ?_, ?_, ?_, hsn', ?_, hnto', hvdv', ?_⟩
  · simp only [hdl, hlen, hpar2]; exact hdel
  · obtain ⟨h', hc'⟩ :=
      commit_protocolStable_next_start args (pview+2) h1 h2 h4.1 hc1
      hnto (Nat.succ_pos _) h9 hcst
    exact hc'
  · obtain ⟨h', hv'⟩ :=
      tk_b_view_protocolStable_next_aux args (pview+1) h1 h2 h4.1
      (fun h => absurd h (Nat.succ_ne_zero _)) h8 h9 h14
    exact hv'
  · simp only [hpar2, hlen]
    exact ⟨hlead.1, by rw [hpres]; exact hlead.2⟩
  · rintro id ⟨hid', hs', hm'⟩
    have hid : id < args.st.nodes.length := by rw [← hlen]; exact hid'
    have hs : args.st.nodes[id]!.isSome = true := by rw [← hpres]; exact hs'
    obtain ⟨-, hti, hst⟩ := hstep id hid hs
    have hy := hsync id hid hs
    have hvdb' :
        (Dafny.IMap.get (next args).extra (pview + 2 - 1) hvd').vdeadline.get! ≤
        (next args).time + (next args).delay + (next args).delay + 2 := hvdb
    simp only [htm, hdl] at hvdb' ⊢
    split_ifs with hv
    · rw [hst hv]; unfold Time at *; omega
    · unfold Time at *; omega

theorem protocol_leader_valid (leader0 size : NodeID)
    (view : View) (h1 : size > 0) :
    ProtocolDefinitions.leader leader0 size (view+1) < size := by
  rw [ProtocolDefinitions.leader]
  simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
  split_ifs with h
  · exact h1
  · unfold NodeID at *; omega

theorem nextExtra_at {M P Nonce : Type} (args : NextArgs M P Nonce)
    (view : View) (h1 : Dafny.IMap.Mem args.st.extra view)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h3 : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy) :
    let st := args.st
    let st' := next args
    ∃ h' : Dafny.IMap.Mem st'.extra view, Dafny.IMap.get st'.extra view h' =
        nextExtraView args ctx qy st.nodes st.nodes[dest]!.get!
          (Dafny.IMap.get st.extra view h1) view := by
  intro st st'
  have he := rn_next_local_extra args dest ctx l hloc h3 qy hqy
  have hm : Dafny.IMap.Mem st'.extra view := by
    show ((next args).extra view).isSome = true
    rw [he]; unfold nextExtraHelper; simp only [h1, ↓reduceDIte]; rfl
  refine ⟨hm, ?_⟩
  unfold Dafny.IMap.get
  simp only [st', he]; unfold nextExtraHelper; simp only [h1, ↓reduceDIte]; rfl

theorem nextNode_at {M P Nonce : Type} (args : NextArgs M P Nonce)
    (view : View) (h1 : Dafny.IMap.Mem args.st.extra view)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h3 : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy)
    (h5 : Dafny.IMap.Mem args.st.nodes[dest]!.get! view) :
    let st := args.st
    let st' := next args
    Dafny.IMap.Mem st'.nodes[dest]!.get! view ∧
    (st'.nodes[dest]!.get! view).get! =
      nextNodeView args (Dafny.IMap.get st.extra view h1) ctx qy
        st.nodes[dest]!.get! view := by
  have hn := rn_next_local_nodes args dest ctx l hloc h3 qy hqy
  have hd : (next args).nodes[dest]! =
      some (nextNode args ctx qy args.st.nodes[dest]!.get!) := by
    rw [hn, getElem!_pos _ dest (by simpa using h3.1), List.getElem_set_self]
  show Dafny.IMap.Mem (next args).nodes[dest]!.get! view ∧
    ((next args).nodes[dest]!.get! view).get! =
      nextNodeView args (Dafny.IMap.get args.st.extra view h1) ctx qy
        args.st.nodes[dest]!.get! view
  rw [hd]
  simp only [Option.get!_some]
  have hm : Dafny.IMap.Mem args.st.extra view ∧
      Dafny.IMap.Mem args.st.nodes[dest]!.get! view := ⟨h1, h5⟩
  have e : nextNode args ctx qy args.st.nodes[dest]!.get! view =
      some (nextNodeView args (Dafny.IMap.get args.st.extra view h1) ctx qy
        args.st.nodes[dest]!.get! view) := by
    unfold nextNode; simp only [hm, and_self, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · show (nextNode args ctx qy args.st.nodes[dest]!.get! view).isSome = true
    rw [e]; rfl
  · rw [e]; rfl

theorem firstDormantView_between {P : Type} (st : State P)
    (view : View) (h1 : ¬ DormantView st.nodes view)
    (h2 : DormantView st.nodes (view+1)) :
    let bound : View := anyDormantView st.nodes
    pickFirstDormantView st.nodes 0 bound = view+1 := by
  intro bound
  have hb : DormantView st.nodes bound :=
      tk_anyDormantView_dormant st.nodes ⟨_, h2⟩
  have hs := pickFirstDormantView_spec st.nodes 0 bound
  generalize pickFirstDormantView st.nodes 0 bound = res at hs ⊢
  unfold FirstDormantView at hs
  have hnd : ∀ v, v ≤ view → ¬ DormantView st.nodes v := fun v hv hd =>
    h1 (tk_dormantView_mono st.nodes v view hv hd)
  unfold View at *
  by_cases g1 : 0 ≥ bound
  · exact absurd hb (hnd bound (by omega))
  simp only [g1, ite_false] at hs
  by_cases g2 : DormantView st.nodes 0
  · exact absurd g2 (hnd 0 (Nat.zero_le _))
  simp only [g2, ite_false] at hs
  obtain ⟨a, b, c, d⟩ := hs
  by_cases e1 : res < view + 1
  · by_cases g3 : res < bound
    · simp only [g3, ite_true] at d; exact absurd d (hnd res (by omega))
    · exact absurd hb (hnd bound (by omega))
  · by_cases e2 : res > view + 1
    · exact absurd h2 (c (view+1) ⟨Nat.zero_le _, e2⟩)
    · omega

theorem tk_b_started_of_sent {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (view : View) (h1 : Invar' pcall0 codec st) (id : NodeID)
    (hid : id < (ProofBuilder.nodesOverNat st.nodes view).length)
    (hs : (ProofBuilder.nodesOverNat st.nodes view)[id]!.isSome = true)
    (hv : (ProofBuilder.nodesOverNat st.nodes view)[id]!.get!.vcsent = true) :
    ¬ NoNodesStartedView st.nodes view := by
  obtain ⟨h0, hvin, -⟩ := h1.1 view
  obtain ⟨h0', -⟩ := h1.1 (view+1)
  have hi := (h1.2.2.2 view h0 h0').1
  have hn := hi.2.2.2.2.2.2 id ⟨hid, hs⟩
  have hvp := hn.2.1 hv
  rw [convert_noNodesStartedView _ _ hvin]
  intro hno
  have := hno id ⟨hid, hs⟩
  simp only [Option.isNone_iff_eq_none] at this
  rw [this] at hvp
  exact absurd hvp (by decide)

theorem tk_b_sendFresh_witness (nodes : List (Option AbstractView.Node))
    (pcert : Option ValueCertificate) (n : Nat) (h : Quorum.majority n
        (Partition.count (AbstractView.sendFreshPartition nodes pcert)) =
        true) :
    ∃ id, id < nodes.length ∧ nodes[id]!.isSome = true ∧
      nodes[id]!.get!.vcsent = true := by
  simp only [Quorum.majority, decide_eq_true_eq] at h
  obtain ⟨i, hi, hv⟩ :=
    (Partition.count1 (AbstractView.sendFreshPartition nodes pcert)).1
    (by omega)
  have hil :
      i < nodes.length := by simpa [AbstractView.sendFreshPartition] using hi
  simp only [AbstractView.sendFreshPartition, Dafny.Seq.getElem_gen,
    Fin.getElem_fin, Bool.and_eq_true] at hv
  refine ⟨i, hil, ?_, ?_⟩
  · rw [getElem!_pos nodes i hil]; exact hv.1.1
  · rw [getElem!_pos nodes i hil]; exact hv.1.2

theorem tk_b_sent_witness (nodes : List (Option AbstractView.Node)) (n : Nat)
    (h : Quorum.majority n (Partition.count (AbstractView.nodesSent nodes)) =
        true) :
    ∃ id, id < nodes.length ∧ nodes[id]!.isSome = true ∧
      nodes[id]!.get!.vcsent = true := by
  simp only [Quorum.majority, decide_eq_true_eq] at h
  obtain ⟨i, hi, hv⟩ :=
      (Partition.count1 (AbstractView.nodesSent nodes)).1 (by omega)
  have hil : i < nodes.length := by simpa [AbstractView.nodesSent] using hi
  simp only [AbstractView.nodesSent, Dafny.Seq.getElem_gen, Fin.getElem_fin,
    Bool.and_eq_true] at hv
  refine ⟨i, hil, ?_, ?_⟩
  · rw [getElem!_pos nodes i hil]; exact hv.1
  · rw [getElem!_pos nodes i hil]; exact hv.2

theorem unseal_node_started_view {M P Nonce : Type} (args : NextArgs M P Nonce)
    (view : View) (vproof : ViewProof)
    (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : Invar' args.pcall0 args.codec (next args)) (h3 : QueryValidity args)
    (qy : Query) (hqy : args.qy = some qy)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h6 : (MultiviewImplementation.unsealImpl qy (view+1) ctx.unseal_ vproof
        ()).isSome = true) : ¬ NoNodesStartedView args.st.nodes view := by
  have hres : ((qy.fn view).checkReceivedNewViewMessage
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy (view+1))
        vproof ()).isSome = true := by
    simp only [MultiviewImplementation.unsealImpl,
      Nat.add_one_ne_zero, ↓reduceIte,
      MultiviewImplementation.unsealImplNonzero, Nat.add_sub_cancel,
      MultiviewImplementation.unsealImplHelper,
        MultiviewImplementation.unsealHelper2] at h6
    revert h6
    generalize ((qy.fn view).checkReceivedNewViewMessage
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy (view+1))
        vproof ()) = r
    cases r <;> simp
  obtain ⟨hx, hl1, hl2⟩ :=
      viewProof_localization_args args view vproof h1 h3 qy hqy
  have hpc := ((hl2 hl1).1).mpr hres
  have hq := h3.2.1
  unfold QueryValidityHelper at hq
  rw [hqy, hloc] at hq
  obtain ⟨hx', hqv⟩ := hq view
  simp only [AbstractView.spec, AbstractView.QueryValid,
      AbstractView.QueryValidHelper] at hqv
  have hsec := hqv.2.1.2 vproof _ hpc
  obtain ⟨id, hid, hs, hv⟩ := tk_b_sendFresh_witness _ _ _ hsec
  exact tk_b_started_of_sent args.pcall0 args.codec args.st view h1 id hid hs hv

theorem interrupt_node_started_view {M P Nonce : Type}
    (args : NextArgs M P Nonce) (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : Invar' args.pcall0 args.codec (next args)) (h3 : QueryValidity args)
    (qy : Query) (hqy : args.qy = some qy)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (created : Time) (src : NodeID) (msg : Runtime.Message)
    (presigs : List (Runtime.Message × Nonce))
    (hl : l = .message created src msg presigs) (mview : View) (vmsg : M)
    (hdec : args.codec.dec msg = some (mview, vmsg))
    (h8 : match MultiviewImplementation.interruptImpl qy (mview + 1) ctx () with
      | .send .. => True
      | .noop => False)
    (h9 : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    ¬ NoNodesStartedView args.st.nodes mview := by
  have hres : ((qy.fn mview).checkSendableNewViewMessage
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy mview)
      (MultiviewImplementation.checkViewProofImpl qy mview ctx.unseal_)
        ()).isSome = true := by
    revert h8
    simp only [MultiviewImplementation.interruptImpl,
      Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    split_ifs with hc
    · intro _; exact hc
    · intro h; exact h.elim
  obtain ⟨_, hvin, -⟩ := h1.1 mview
  have hq := h3.2.1
  unfold QueryValidityHelper at hq
  rw [hqy, hloc] at hq
  obtain ⟨hx', hqv⟩ := hq mview
  simp only [AbstractView.spec, AbstractView.QueryValid,
      AbstractView.QueryValidHelper] at hqv
  have hdl : dest < (ProofBuilder.nodesOverNat args.st.nodes mview).length := by
    rw [mv_nodesOverNat_length]; exact h9.1
  have hds : (ProofBuilder.nodesOverNat args.st.nodes mview)[dest]!.isSome =
      true := by
    rw [mv_nodesOverNat_bang _ _ hvin, Option.isSome_map]; exact h9.2
  have hok := (hqv.1 _ (honestNode_iff_get!.2 ⟨hdl, hds, rfl⟩)).2.2.2
    (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy mview)
    (MultiviewImplementation.unsealImpl qy mview ctx.unseal_) (fun _ => none)
  have hnv := hok.1.mp hres
  have hms : AbstractView.MajoritySent
      (ProofBuilder.nodesOverNat args.st.nodes mview) := by
    unfold AbstractView.NewViewReceiveTransitionOk at hnv
    split at hnv
    · have := hnv.2.2.2.1
      simpa [AbstractView.proxy_old, AbstractView.summarize] using this
    · exact hnv.elim
  obtain ⟨id, hid, hs, hv⟩ := tk_b_sent_witness _ _ hms
  exact tk_b_started_of_sent args.pcall0 args.codec args.st mview
      h1 id hid hs hv

theorem tk_cnvp_interrupt {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) (d : Nat) (c : ViewAPI.Context)
    (hb : tr.base = .local_ d c .interrupt) (hn : st.node.vproof = none)
    (hs : (AbstractView.nextNodeViewProof pcall crypto codec st tr).isSome =
        true) : ∃ val pay oc, c.pp.interrupt () = .send val pay oc := by
  revert hs
  unfold AbstractView.nextNodeViewProof
  simp only [hn, Option.isSome_none, Bool.false_eq_true, ite_false, hb]
  split_ifs with h1
  · rcases hi : c.pp.interrupt () with ⟨val, pay, oc⟩ | _
    · intro _; exact ⟨val, pay, oc, rfl⟩
    · intro hs; simp at hs
  all_goals intro hs; simp_all
      [AbstractView.CheckViewProof, EnumeratedNetwork.transitionEvent]

theorem tk_cnvp_message {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) (d : Nat) (c : ViewAPI.Context)
    (cr : Time) (src : NodeID) (msg : Runtime.Message)
    (ps : List (Runtime.Message × Nonce))
    (hb : tr.base = .local_ d c (.message cr src msg ps))
    (hn : st.node.vproof = none)
    (hs : (AbstractView.nextNodeViewProof pcall crypto codec st tr).isSome =
        true) : ∃ vp, (c.pp.unseal_ vp ()).isSome = true := by
  revert hs
  unfold AbstractView.nextNodeViewProof
  have hw : ¬ AbstractView.InterruptWakeTransitionOk st tr := by
    simp [AbstractView.InterruptWakeTransitionOk, hb]
  simp only [hn, Option.isSome_none, Bool.false_eq_true, ite_false, hb, hw]
  split_ifs with h1 h2
  · intro _
    revert h1
    generalize EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d c
      (.message cr src msg ps)) = evt
    rcases evt with _ | _ | ⟨m, sigs⟩
    · simp [AbstractView.CheckViewProof]
    · simp [AbstractView.CheckViewProof]
    · simp only [AbstractView.CheckViewProof, hn,
          Option.isNone_none, true_implies]
      exact fun h => ⟨_, h.2⟩
  all_goals first
    | (intro _; exact ⟨_, h2.2.2⟩)
    | (intro hs; simp at hs)

theorem tk_cNext_node_view_keep {M P Nonce : Type} (args : NextArgs M P Nonce)
    (extra : AbstractView.ExtraState P) (ctx : MultiviewAPI.Context)
    (qy : Query) (node : Node) (v : View) (hm : Dafny.IMap.Mem node v)
    (h : (node v).get!.vproof.isSome = true) :
    (nextNodeView args extra ctx qy node v).vproof = (node v).get!.vproof := by
  unfold nextNodeView
  dsimp only
  split
  · rw [mv_nextNodeLocal_vproof_some _ _ _ _ _ (by simp [proxy, hm, h])]
    simp [proxy, hm]
  · simp [proxy, hm]

theorem tk_cNext_node_view_new {M P Nonce : Type} (args : NextArgs M P Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) (qy : Query)
    (hqy : args.qy = some qy) (extra : AbstractView.ExtraState P) (node : Node)
    (v : View) (hm : Dafny.IMap.Mem node v) (hn : (node v).get!.vproof = none)
    (hs : (nextNodeView args extra ctx qy node v).vproof.isSome = true) :
    (l = .interrupt ∧ v = 0 ∧
      ∃ val pay oc, MultiviewImplementation.interruptImpl qy v ctx () =
        .send val pay oc) ∨
    (∃ cr src msg ps mview vmsg, l = .message cr src msg ps ∧
      args.codec.dec msg = some (mview, vmsg) ∧ ((v = mview ∧ ∃ vp,
       (MultiviewImplementation.unsealImpl qy v ctx.unseal_ vp ()).isSome =
       true) ∨ (v = mview+1 ∧
         ∃ val pay oc, MultiviewImplementation.interruptImpl qy v ctx () =
           .send val pay oc))) := by
  have hbv :
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy v).base =
      baseV args.crypto args.codec (.local_ dest ctx l) args.ctx0
        (some qy) v := by
    rw [rn_transitionV_base, hloc, hqy]
  have hpn : (proxy (args.pcall0 (JoinProgram.codecAt args.codec v)) args.st
      extra args.st.nodes node v).node.vproof = none := by simp [proxy, hm, hn]
  have hglob : ∀ g,
      (transitionV args.crypto args.codec args.tr args.ctx0 args.qy v).base =
      .global g → False := by
    intro g hg
    rw [rn_nextNodeView_global args extra ctx qy node v g hg hm, hn] at hs
    simp at hs
  cases l with
  | interrupt =>
    rw [rn_baseV_interrupt] at hbv
    by_cases h0 : v = 0
    · simp only [h0, ↓reduceIte] at hbv
      subst h0
      rw [rn_nextNodeView_local args extra ctx qy node 0 _ _ _ hbv,
        mvf3_node_local_vproof_eq _ _ _ _ _ dest _ _ hbv (by simp)] at hs
      obtain ⟨val, pay, oc, e⟩ := tk_cnvp_interrupt _ _ _ _ _ dest _ hbv hpn hs
      exact .inl ⟨rfl, rfl, val, pay, oc, e⟩
    · simp only [h0, ↓reduceIte] at hbv
      exact (hglob _ hbv).elim
  | timeout t =>
    rw [rn_baseV_timeout] at hbv
    rw [rn_nextNodeView_local args extra ctx qy node v _ _ _ hbv,
      mv_nextNodeLocal_timeout_vproof _ _ _ _ _ dest _ t hbv, hpn] at hs
    simp at hs
  | message cr src msg ps =>
    rcases hd : args.codec.dec msg with _ | ⟨mview, vmsg⟩
    · rw [rn_baseV_message_none _ _ _ _ _ _ _ _ _ _ hd] at hbv
      exact (hglob _ hbv).elim
    · rw [rn_baseV_message _ _ _ _ _ _ _ _ _ _ mview vmsg hd] at hbv
      split_ifs at hbv with e1 e2
      · rw [rn_nextNodeView_local args extra ctx qy node v _ _ _ hbv,
          mvf3_node_local_vproof_eq _ _ _ _ _ dest _ _ hbv (by simp)] at hs
        obtain ⟨vp, h⟩ := tk_cnvp_message _ _ _ _ _ dest _ _ _ _ _ hbv hpn hs
        exact .inr ⟨cr, src, msg, ps, mview, vmsg, rfl, hd, .inl ⟨e1, vp, h⟩⟩
      · rw [rn_nextNodeView_local args extra ctx qy node v _ _ _ hbv,
          mvf3_node_local_vproof_eq _ _ _ _ _ dest _ _ hbv (by simp)] at hs
        obtain ⟨val, pay, oc, e⟩ :=
            tk_cnvp_interrupt _ _ _ _ _ dest _ hbv hpn hs
        exact .inr
            ⟨cr, src, msg, ps, mview, vmsg, rfl, hd, .inr ⟨e2, val, pay, oc, e⟩⟩
      · exact (hglob _ hbv).elim

theorem tk_c_started_next {M P Nonce : Type} (args : NextArgs M P Nonce)
    (id : Nat) (v : View) (hid : id < (next args).nodes.length)
    (hs : (next args).nodes[id]!.isSome = true)
    (hm : Dafny.IMap.Mem (next args).nodes[id]!.get! v)
    (hvp : (((next args).nodes[id]!.get! v).get!).vproof.isSome = true) :
    (id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem args.st.nodes[id]!.get! v ∧
      ((args.st.nodes[id]!.get! v).get!).vproof.isSome = true) ∨
    (∃ ctx l qy, args.tr.base = .local_ id ctx l ∧ args.qy = some qy ∧
      id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem args.st.nodes[id]!.get! v ∧
      ((args.st.nodes[id]!.get! v).get!).vproof = none ∧
      ((l = .interrupt ∧ v = 0 ∧
        ∃ val pay oc, MultiviewImplementation.interruptImpl qy v ctx () =
          .send val pay oc) ∨
      (∃ cr src msg ps mview vmsg, l = .message cr src msg ps ∧
        args.codec.dec msg = some (mview, vmsg) ∧ ((v = mview ∧
          ∃ vp,
            (MultiviewImplementation.unsealImpl qy v ctx.unseal_ vp ()).isSome =
            true) ∨ (v = mview+1 ∧
           ∃ val pay oc, MultiviewImplementation.interruptImpl qy v ctx () =
             .send val pay oc))))) := by
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · have hn := gs_next_global_nodes args g hb
    rw [hn] at hid hs hm hvp
    exact .inl ⟨hid, hs, hm, hvp⟩
  · by_cases hv : args.qy.isSome = true ∧ (dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true)
    · obtain ⟨qy, hqy⟩ := Option.isSome_iff_exists.mp hv.1
      obtain ⟨hlen, hget⟩ := rn_nextNodes_get args dest ctx l hb hv.2 qy hqy id
      rw [hget] at hs hm hvp
      split_ifs at hs hm hvp with hi
      · subst hi
        simp only [Option.get!_some] at hm hvp
        obtain ⟨he, hnm, e⟩ := rn_nextNode_mem args ctx qy _ v hm
        rw [e, Option.get!_some] at hvp
        by_cases hold : ((args.st.nodes[id]!.get! v).get!).vproof.isSome = true
        · exact .inl ⟨hv.2.1, hv.2.2, hnm, hold⟩
        · have hn : ((args.st.nodes[id]!.get! v).get!).vproof = none := by
            simpa using hold
          exact .inr ⟨ctx, l, qy, rfl, hqy, hv.2.1, hv.2.2, hnm, hn,
            tk_cNext_node_view_new args id ctx l hb qy hqy _ _ v hnm hn hvp⟩
      · exact .inl ⟨hlen ▸ hid, hs, hm, hvp⟩
    · have hnone : args.qy = none ∨ ¬ (dest < args.st.nodes.length ∧
              args.st.nodes[dest]!.isSome = true) := by
        by_cases hq : args.qy.isSome = true
        · exact Or.inr (fun h => hv ⟨hq, h⟩)
        · left; simpa using hq
      obtain ⟨hn, -⟩ := rn_next_local_nodes_none args dest ctx l hb hnone
      rw [hn] at hid hs hm hvp
      exact .inl ⟨hid, hs, hm, hvp⟩

theorem tk_c_keep_next {M P Nonce : Type} (args : NextArgs M P Nonce)
    (hvs : ViewsInState args.st) (id : Nat) (v : View)
    (hid : id < args.st.nodes.length) (hs : args.st.nodes[id]!.isSome = true)
    (hm : Dafny.IMap.Mem args.st.nodes[id]!.get! v)
    (hvp : ((args.st.nodes[id]!.get! v).get!).vproof.isSome = true) :
    id < (next args).nodes.length ∧ (next args).nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem (next args).nodes[id]!.get! v ∧
      (((next args).nodes[id]!.get! v).get!).vproof.isSome = true := by
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · have hn := gs_next_global_nodes args g hb
    rw [hn]
    exact ⟨hid, hs, hm, hvp⟩
  · by_cases hv : args.qy.isSome = true ∧ (dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true)
    · obtain ⟨qy, hqy⟩ := Option.isSome_iff_exists.mp hv.1
      obtain ⟨hlen, hget⟩ := rn_nextNodes_get args dest ctx l hb hv.2 qy hqy id
      rw [hget, hlen]
      split_ifs with hi
      · subst hi
        simp only [Option.get!_some, Option.isSome_some]
        obtain ⟨he, -, -⟩ := hvs v
        have e := rn_nextNode_mem_of args ctx qy args.st.nodes[id]!.get! v he hm
        refine ⟨hid, trivial, Dafny.IMap.mem_of_eq_some _ _ _ e, ?_⟩
        rw [e, Option.get!_some, tk_cNext_node_view_keep args _
            ctx qy _ v hm hvp]
        exact hvp
      · exact ⟨hid, hs, hm, hvp⟩
    · have hnone : args.qy = none ∨ ¬ (dest < args.st.nodes.length ∧
              args.st.nodes[dest]!.isSome = true) := by
        by_cases hq : args.qy.isSome = true
        · exact Or.inr (fun h => hv ⟨hq, h⟩)
        · left; simpa using hq
      obtain ⟨hn, -⟩ := rn_next_local_nodes_none args dest ctx l hb hnone
      rw [hn]
      exact ⟨hid, hs, hm, hvp⟩

theorem tk_c_dview_dormant (nodes : List (Option Node))
    (h : DormantView nodes (anyDormantView nodes)) : DormantView nodes
      (pickFirstDormantView nodes 0 (anyDormantView nodes)) := by
  have hs := pickFirstDormantView_spec nodes 0 (anyDormantView nodes)
  generalize pickFirstDormantView nodes 0 (anyDormantView nodes) = res at hs ⊢
  generalize anyDormantView nodes = b at hs h
  unfold FirstDormantView at hs
  unfold View at *
  split_ifs at hs with g1 g2 g3
  · subst hs; have : b = 0 := by omega
    subst this; exact h
  · subst hs; exact g2
  · exact hs.2.2.2
  · have : res = b := by omega
    subst this; exact h

theorem tk_c_dview_min (nodes : List (Option Node))
    (hd : pickFirstDormantView nodes 0 (anyDormantView nodes) > 0) :
    ¬ DormantView nodes
      (pickFirstDormantView nodes 0 (anyDormantView nodes) - 1) := by
  have hs := pickFirstDormantView_spec nodes 0 (anyDormantView nodes)
  generalize pickFirstDormantView nodes 0 (anyDormantView nodes) =
      res at hs hd ⊢
  generalize anyDormantView nodes = b at hs
  unfold FirstDormantView at hs
  unfold View at *
  split_ifs at hs with g1 g2 g3
  · omega
  · omega
  all_goals
    obtain ⟨-, -, b3, -⟩ := hs
    exact b3 (res - 1) ⟨Nat.zero_le _, Nat.sub_lt hd Nat.one_pos⟩

theorem tk_c_pick_zero (nodes : List (Option Node)) (b : View)
    (h : DormantView nodes 0) : pickFirstDormantView nodes 0 b = 0 := by
  rw [pickFirstDormantView]
  split_ifs <;> rfl

theorem tk_cfdvc_iff {M P Nonce : Type} (args : NextArgs M P Nonce) :
    FirstDormantViewChanges args ↔
    ∃ dest ctx l, args.tr.base = .local_ dest ctx l ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true ∧
      Dafny.IMap.Mem args.st.nodes[dest]!.get!
        (pickFirstDormantView args.st.nodes 0 (anyDormantView args.st.nodes)) ∧
      Dafny.IMap.Mem (next args).nodes[dest]!.get!
        (pickFirstDormantView args.st.nodes 0 (anyDormantView args.st.nodes)) ∧
      ((args.st.nodes[dest]!.get! (pickFirstDormantView args.st.nodes 0
          (anyDormantView args.st.nodes))).get!).vproof.isNone
          = true ∧ (((next args).nodes[dest]!.get!
        (pickFirstDormantView args.st.nodes 0
          (anyDormantView args.st.nodes))).get!).vproof.isSome = true ∧
      ((l = .interrupt ∧ pickFirstDormantView args.st.nodes 0
       (anyDormantView args.st.nodes) = 0) ∨
       (∃ cr src msg ps mview vmsg, l = .message cr src msg ps ∧
         args.codec.dec msg = some (mview, vmsg) ∧
         (mview = pickFirstDormantView args.st.nodes 0
          (anyDormantView args.st.nodes) ∨
          mview + 1 = pickFirstDormantView args.st.nodes 0
            (anyDormantView args.st.nodes)))) := by
  unfold FirstDormantViewChanges
  dsimp only
  generalize pickFirstDormantView args.st.nodes 0
      (anyDormantView args.st.nodes) = dview
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · simp
  · constructor
    · rintro ⟨a1, a2, a3, a4, a5, a6, a7⟩
      refine ⟨dest, ctx, l, rfl, a1, a2, a3, a4, a5, a6, ?_⟩
      revert a7
      rcases l with _ | t | ⟨cr, src, msg, ps⟩
      · exact fun h => .inl ⟨rfl, h⟩
      · exact False.elim
      · rcases hd : args.codec.dec msg with _ | ⟨mview, vmsg⟩
        · simp [hd]
        · intro h; simp only [hd] at h
          exact .inr ⟨cr, src, msg, ps, mview, vmsg, rfl, hd, h⟩
    · rintro ⟨dest', ctx', l', he, a1, a2, a3, a4, a5, a6, a7⟩
      injection he with e1 e2 e3
      subst e1 e2 e3
      refine ⟨a1, a2, a3, a4, a5, a6, ?_⟩
      rcases a7 with ⟨rfl, h⟩ | ⟨cr, src, msg, ps, mview, vmsg, rfl, hd, h⟩
      · exact h
      · simp only [hd]; exact h

theorem next_firstDormantView_stable_dormant {M P Nonce : Type}
    (args : NextArgs M P Nonce) (view' : View)
    (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : Invar' args.pcall0 args.codec (next args)) (h3 : QueryValidity args)
    (h4 : DormantView args.st.nodes (anyDormantView args.st.nodes))
    (h5 : ¬ FirstDormantViewChanges args)
    (h6 : view' ≥ pickFirstDormantView args.st.nodes 0
        (anyDormantView args.st.nodes)) :
    let st' := next args
    NoNodesStartedView st'.nodes view' := by
  intro st'
  have hdd := tk_c_dview_dormant _ h4
  generalize hdv :
    pickFirstDormantView args.st.nodes 0 (anyDormantView args.st.nodes) = dview
    at h6 hdd
  have hold : NoNodesStartedView args.st.nodes view' := hdd view' h6
  intro id ⟨hid, hs, hm⟩
  rcases hx : (((next args).nodes[id]!.get! view').get!).vproof with _ | p
  · rfl
  exfalso
  have hvp : (((next args).nodes[id]!.get! view').get!).vproof.isSome =
      true := by rw [hx]; rfl
  rcases tk_c_started_next args id view' hid hs hm hvp with
    ⟨a, b, c, d⟩ | ⟨ctx, l, qy, hloc, hqy, a, b, c, hn, hcase⟩
  · have := hold id ⟨a, b, c⟩
    rw [Option.isNone_iff_eq_none] at this; rw [this] at d; simp at d
  have hfd : view' = dview →
      ((l = .interrupt ∧ dview = 0) ∨
       (∃ cr src msg ps mview vmsg, l = .message cr src msg ps ∧
         args.codec.dec msg = some (mview, vmsg) ∧
           (mview = dview ∨ mview + 1 = dview))) →
      False := by
    intro he hl
    subst he
    apply h5
    rw [tk_cfdvc_iff, hdv]
    exact ⟨id, ctx, l, hloc, a, b, c, hm, by rw [hn]; rfl, hvp, hl⟩
  unfold View at *
  rcases hcase with ⟨hl, hv0, -⟩ |
    ⟨cr, src, msg, ps, mview, vmsg, hl, hd,
        (⟨hv, vp, hu⟩ | ⟨hv, val, pay, oc, hi⟩)⟩
  · exact hfd (by omega) (.inl ⟨hl, by omega⟩)
  · by_cases he : view' = dview
    · exact hfd he
          (.inr ⟨cr, src, msg, ps, mview, vmsg, hl, hd, .inl (hv ▸ he)⟩)
    · have hu' : (MultiviewImplementation.unsealImpl qy (view' - 1 + 1)
          ctx.unseal_ vp ()).isSome = true := by
        rwa [Nat.sub_add_cancel (by (try unfold View at *); omega)]
      exact unseal_node_started_view args (view' - 1) vp h1 h2 h3 qy hqy
        id ctx l hloc hu'
        (hdd (view' - 1) (by (try unfold View at *); omega))
  · by_cases he : view' = dview
    · exact hfd he
          (.inr ⟨cr, src, msg, ps, mview, vmsg, hl, hd, .inr (hv ▸ he)⟩)
    · have h8 :
          match MultiviewImplementation.interruptImpl qy (mview + 1) ctx () with
          | .send .. => True
          | .noop => False := by
        rw [← hv, hi]; trivial
      exact interrupt_node_started_view args h1 h2 h3 qy hqy id ctx l hloc cr
        src msg ps hl mview vmsg hd h8 ⟨a, b⟩
          (hdd mview (by (try unfold View at *); omega))

theorem tk_cnnvp_check {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) (d : Nat) (c : ViewAPI.Context)
    (cr : Time) (src : NodeID) (msg : Runtime.Message)
    (ps : List (Runtime.Message × Nonce))
    (hb : tr.base = .local_ d c (.message cr src msg ps))
    (hc : AbstractView.CheckViewProof pcall c.pp.unseal_ st.extra.priv st.node d
      (EnumeratedNetwork.transitionEvent crypto tr.base)) :
    (AbstractView.nextNodeViewProof pcall crypto codec st tr).isSome =
      true := by
  unfold AbstractView.nextNodeViewProof
  by_cases hn : st.node.vproof.isSome = true
  · simp only [hn, ↓reduceIte]
  have hw : ¬ AbstractView.InterruptWakeTransitionOk st tr := by
    simp [AbstractView.InterruptWakeTransitionOk, hb]
  rw [hb] at hc
  simp only [hn, Bool.false_eq_true, ↓reduceIte, hb, hw, hc]
  revert hc
  generalize EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d c
    (.message cr src msg ps)) = evt
  rcases evt with _ | _ | ⟨m, sigs⟩
  · simp [AbstractView.CheckViewProof]
  · simp [AbstractView.CheckViewProof]
  · intro _; rfl

theorem tk_c_not_dormant_next {M P Nonce : Type} (args : NextArgs M P Nonce)
    (hvs : ViewsInState args.st) (v : View)
    (h : ¬ DormantView args.st.nodes v) :
      ¬ DormantView (next args).nodes v := by
  intro hd'
  apply h
  intro v' hv' id ⟨hid, hs, hm⟩
  rcases hx : ((args.st.nodes[id]!.get! v').get!).vproof with _ | p
  · rfl
  exfalso
  obtain ⟨a, b, c, d⟩ :=
      tk_c_keep_next args hvs id v' hid hs hm (by rw [hx]; rfl)
  have := hd' v' hv' id ⟨a, b, c⟩
  rw [Option.isNone_iff_eq_none] at this; rw [this] at d; simp at d

theorem next_firstDormantView_stable {M P Nonce : Type}
    (args : NextArgs M P Nonce) (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : Invar' args.pcall0 args.codec (next args)) (h3 : QueryValidity args)
    (h4 : DormantView args.st.nodes (anyDormantView args.st.nodes))
    (h5 : ¬ FirstDormantViewChanges args) :
    let st := args.st
    let st' := next args

    let bound : View := anyDormantView st.nodes
    let dview : View := pickFirstDormantView st.nodes 0 bound
    let bound' : View := anyDormantView st'.nodes
    let dview' : View := pickFirstDormantView st'.nodes 0 bound'

    dview' = dview := by
  intro st st' bound dview bound' dview'
  have hdd := tk_c_dview_dormant _ h4
  have hd' : DormantView (next args).nodes dview := fun v hv =>
    next_firstDormantView_stable_dormant args v h1 h2 h3 h4 h5 hv
  by_cases hz : dview = 0
  · rw [hz] at hd'
    show pickFirstDormantView (next args).nodes 0
        (anyDormantView (next args).nodes) = dview
    rw [tk_c_pick_zero _ _ hd', hz]
  · have hpos : dview > 0 := Nat.pos_of_ne_zero hz
    have hmin := tk_c_dview_min _ hpos
    have hn' := tk_c_not_dormant_next args h1.1 _ hmin
    have e := firstDormantView_between (next args) (dview - 1) hn'
      (by rw [Nat.sub_add_cancel hpos]; exact hd')
    show pickFirstDormantView (next args).nodes 0
        (anyDormantView (next args).nodes) = dview
    rw [e]; exact Nat.sub_add_cancel hpos

theorem next_firstDormantViewChanges {M P Nonce : Type}
    (args : NextArgs M P Nonce) (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : Invar' args.pcall0 args.codec (next args)) (h3 : QueryValidity args)
    (h4 : DormantView args.st.nodes (anyDormantView args.st.nodes))
    (h5 : FirstDormantViewChanges args) :
    let st := args.st
    let st' := next args

    let bound : View := anyDormantView st.nodes
    let dview : View := pickFirstDormantView st.nodes 0 bound
    let bound' : View := anyDormantView st'.nodes
    let dview' : View := pickFirstDormantView st'.nodes 0 bound'

    dview' = dview+1 := by
  show pickFirstDormantView (next args).nodes 0
    (anyDormantView (next args).nodes) =
    pickFirstDormantView args.st.nodes 0 (anyDormantView args.st.nodes) + 1
  have hdd := tk_c_dview_dormant _ h4
  obtain ⟨dest, ctx, l, hloc, a, b, c, c', hn, hs', hl⟩ :=
      (tk_cfdvc_iff args).1 h5
  generalize pickFirstDormantView args.st.nodes 0
    (anyDormantView args.st.nodes) = dview at hdd c c' hn hs' hl ⊢
  obtain ⟨qy, hqy⟩ := rn_query_some args h3 dest ctx l hloc ⟨a, b⟩
  obtain ⟨hlen, hget⟩ :=
      rn_nextNodes_get args dest ctx l hloc ⟨a, b⟩ qy hqy dest
  simp only [↓reduceIte] at hget
  have hnot : ¬ DormantView (next args).nodes dview := by
    intro hd'
    have := hd' dview (Nat.le_refl _) dest
        ⟨by rw [hlen]; exact a, by rw [hget]; rfl, c'⟩
    rw [Option.isNone_iff_eq_none] at this; rw [this] at hs'; simp at hs'
  have hdorm : DormantView (next args).nodes (dview + 1) := by
    intro v hv id ⟨hid, hs, hm⟩
    rcases hx : (((next args).nodes[id]!.get! v).get!).vproof with _ | p
    · rfl
    exfalso
    have hvp : (((next args).nodes[id]!.get! v).get!).vproof.isSome =
        true := by rw [hx]; rfl
    rcases tk_c_started_next args id v hid hs hm hvp with
      ⟨a2, b2, c2, d2⟩ | ⟨ctx2, l2, qy2, hloc2, hqy2, a2, b2, c2, hn2, hcase⟩
    · have := hdd v (by unfold View at *; omega) id ⟨a2, b2, c2⟩
      rw [Option.isNone_iff_eq_none] at this; rw [this] at d2; simp at d2
    rw [hloc] at hloc2
    injection hloc2 with e1 e2 e3
    subst e1 e2 e3
    rw [hqy] at hqy2
    injection hqy2 with e4
    subst e4
    rcases hcase with ⟨-, hv0, -⟩ |
      ⟨cr, src, msg, ps, mview, vmsg, hl2, hd,
          (⟨hv2, -⟩ | ⟨hv2, val, pay, oc, hi⟩)⟩
    · unfold View at *; omega
    · rcases
          hl with ⟨hl1, -⟩
                   | ⟨cr', src', msg', ps', mview', vmsg', hl1, hd', hm'⟩
      · rw [hl1] at hl2; cases hl2
      · rw [hl1] at hl2
        injection hl2 with _ _ e5 _
        subst e5
        rw [hd] at hd'
        injection hd' with e6
        injection e6 with e7
        subst e7
        unfold View at *; omega
    · rcases
          hl with ⟨hl1, -⟩
                   | ⟨cr', src', msg', ps', mview', vmsg', hl1, hd', hm'⟩
      · rw [hl1] at hl2; cases hl2
      · rw [hl1] at hl2
        injection hl2 with _ _ e5 _
        subst e5
        rw [hd] at hd'
        injection hd' with e6
        injection e6 with e7
        subst e7
        have hmv : mview = dview := by
          unfold View at *; omega
        have h8 :
            match MultiviewImplementation.interruptImpl qy
            (mview + 1) ctx () with
            | .send .. => True
            | .noop => False := by
          rw [← hv2, hi]; trivial
        exact interrupt_node_started_view args h1 h2 h3 qy hqy dest ctx l hloc
          cr' src' msg' ps' hl1
          mview vmsg hd h8 ⟨a, b⟩ (hdd mview (by rw [hmv]))
  exact firstDormantView_between (next args) dview hnot hdorm

theorem next_firstDormantView {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : Invar' args.pcall0 args.codec (next args)) (h3 : QueryValidity args)
    (h4 : DormantView args.st.nodes (anyDormantView args.st.nodes)) :
    let st := args.st
    let st' := next args

    let bound : View := anyDormantView st.nodes
    let dview : View := pickFirstDormantView st.nodes 0 bound
    let bound' : View := anyDormantView st'.nodes
    let dview' : View := pickFirstDormantView st'.nodes 0 bound'

    if FirstDormantViewChanges args then
      dview' = dview+1
    else
      dview' = dview := by
  intro st st' bound dview bound' dview'
  split_ifs with h
  · exact next_firstDormantViewChanges args h1 h2 h3 h4 h
  · exact next_firstDormantView_stable args h1 h2 h3 h4 h

theorem syncOk_stable {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (h4 : args.st.stable = true) : SyncOk args.st → SyncOk (next args) := by
  intro hs hst' view id ⟨hid, hsome, hmem⟩
  have hvs := h1.1
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · have hn := gs_next_global_nodes args g hb
    obtain ⟨ht, hd, -⟩ := rn_next_global_time args g hb
    rw [hn] at hid hsome hmem ⊢
    rw [hd]
    have h0 := hs h4 view id ⟨hid, hsome, hmem⟩
    rcases ht with ht | ⟨-, htick, ht⟩
    · rw [ht]; exact h0
    · rw [ht]
      obtain ⟨hev, -⟩ := hvs view
      have := (htick.2 h4 id view ⟨hid, hsome, hmem⟩ hev).1
      unfold Time at *; omega
  · obtain ⟨ht, hd, -⟩ := rn_next_local_time args dest ctx l hb
    rw [ht, hd]
    by_cases hv : args.qy.isSome = true ∧ (dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true)
    · obtain ⟨qy, hqy⟩ := Option.isSome_iff_exists.mp hv.1
      obtain ⟨hlen, hget⟩ := rn_nextNodes_get args dest ctx l hb hv.2 qy hqy id
      rw [hget] at hsome hmem ⊢
      split_ifs at hsome hmem ⊢ with hi
      · subst hi
        simp only [Option.get!_some] at hmem ⊢
        obtain ⟨he, hnm, e⟩ := rn_nextNode_mem args ctx qy _ view hmem
        rw [e, Option.get!_some]
        have h0 := hs h4 view id ⟨hv.2.1, hv.2.2, hnm⟩
        have := rn_nextNodeView_time args (Dafny.IMap.get args.st.extra view he)
            ctx qy _ view hnm
        unfold Time at *; omega
      · exact hs h4 view id ⟨hlen ▸ hid, hsome, hmem⟩
    · have hnone : args.qy = none ∨ ¬ (dest < args.st.nodes.length ∧
              args.st.nodes[dest]!.isSome = true) := by
        by_cases hq : args.qy.isSome = true
        · exact Or.inr (fun h => hv ⟨hq, h⟩)
        · left; simpa using hq
      obtain ⟨hn, -⟩ := rn_next_local_nodes_none args dest ctx l hb hnone
      rw [hn] at hid hsome hmem ⊢
      exact hs h4 view id ⟨hid, hsome, hmem⟩

theorem syncOk_step {M P Nonce : Type} (args : NextArgs M P Nonce)
    (atask : AbstractMultiview.Task)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args)) (h4 :
      let ctask := (measure_ args.codec atask args.st).2
      let brtr :=
        ProofBuilder.restrictTransition MultiviewImplementation.context
        args.crypto args.codec args.ctx0 args.qy args.tr.base
      let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
        { base := brtr, abs := args.tr.abs }

      (match ctask with | .tickF => True | _ => False) ∧
      ProofBuilder.Fair TickOk
        (Fair args.pcall0 args.cparams args.ctx0 args.qy args.crypto args.codec)
          ctask args.st rtr)
    (h5 : args.st.stable = true)
    (h6 : ¬ SyncOk args.st) :
    SyncOk (next args) := by
  obtain ⟨hm, hf⟩ := h4
  have htick : TickOk args.st := by
    revert hm hf
    generalize (measure_ args.codec atask args.st).2 = ct
    intro hm hf
    cases ct with
    | tickF => exact hf.2
    | _ => exact hm.elim
  intro hst' view id ⟨hid, hsome, hmem⟩
  have hvs := h1.1
  have hg : ∃ g, args.tr.base = .global g := by
    revert hm hf
    generalize (measure_ args.codec atask args.st).2 = ct
    intro hm hf
    cases ct with
    | tickF =>
      obtain ⟨hf1, -⟩ := hf
      revert hf1
      simp only [ProofBuilder.restrictTransition]
      rcases args.tr.base with g | ⟨dest, ctx, l⟩
      · exact fun _ => ⟨g, rfl⟩
      · simp
    | _ => exact hm.elim
  obtain ⟨g, hb⟩ := hg
  have hn := gs_next_global_nodes args g hb
  obtain ⟨ht, hd, -⟩ := rn_next_global_time args g hb
  rw [hn] at hid hsome hmem ⊢
  rw [hd]
  obtain ⟨hev, -⟩ := hvs view
  have := (htick.2 h5 id view ⟨hid, hsome, hmem⟩ hev).1
  rcases ht with ht | ⟨-, -, ht⟩ <;> rw [ht] <;> (unfold Time at *; omega)

theorem tk_c_measure_terminate {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractMultiview.Task) (st : State P) (v : View) (t : NodeID)
    (h : (measure_ codec atask st).2 = .extraF (v, .terminateF t))
    (hv : v + 1 = pickFirstDormantView st.nodes 0 (anyDormantView st.nodes)) :
    t = SeqUtil.find (AbstractMultiview.seqHonest st.nodes) := by
  revert h hv
  let R : (Nat × Nat) × ProofBuilder.AbstractTask Task → Prop := fun p =>
    p.2 = .extraF (v, .terminateF t) →
    v + 1 = pickFirstDormantView st.nodes 0 (anyDormantView st.nodes) →
    t = SeqUtil.find (AbstractMultiview.seqHonest st.nodes)
  show R _
  have key : ∀ {q : Prop} [Decidable q] {x y}, (q → R x) → (¬ q → R y) →
      R (if q then x else y) := by
    intro q _ x y hx hy; split_ifs with h; exacts [hx h, hy h]
  have dkey : ∀ {q : Prop} [Decidable q] {x : q → _} {y : ¬ q → _},
      (∀ h, R (x h)) → (∀ h, R (y h)) → R (if h : q then x h else y h) := by
    intro q _ x y hx hy; split_ifs with h; exacts [hx h, hy h]
  have first : ∀ n, R (n,
      .extraF (pickFirstDormantView st.nodes 0 (anyDormantView st.nodes) - 1,
      .terminateF (SeqUtil.find (AbstractMultiview.seqHonest st.nodes)))) := by
    intro n h _; cases h; rfl
  unfold measure_
  dsimp only
  refine key (fun _ h => by simp at h)
      (fun _ => key (fun _ h => by simp at h) (fun h0 => ?_))
  refine key (fun _ h => by simp at h)
      (fun _ => key (fun _ h => by simp at h) (fun _ => ?_))
  refine key (fun _ => first _)
      (fun h3 => dkey (fun _ h => by simp at h) (fun _ => ?_))
  refine key (fun _ h hv => ?_) (fun _ => key (fun _ => first _)
    (fun _ => key (fun _ => first _) (fun _ => first _)))
  simp only [ProofBuilder.AbstractTask.extraF.injEq, Prod.mk.injEq] at h
  unfold View at *
  omega

theorem tk_c_first_honest {P : Type} (st : State P) (id : NodeID)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    SeqUtil.find (AbstractMultiview.seqHonest st.nodes) < st.nodes.length ∧
    st.nodes[SeqUtil.find (AbstractMultiview.seqHonest st.nodes)]!.isSome =
      true := by
  obtain ⟨hl, hs⟩ := h1
  have hlen : (AbstractMultiview.seqHonest st.nodes).length =
      st.nodes.length := by
    simp [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes]
  have hat : ∀ i (hi : i < (AbstractMultiview.seqHonest st.nodes).length),
      (AbstractMultiview.seqHonest st.nodes)[i] = st.nodes[i]!.isSome := by
    intro i hi
    simp only [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes,
        List.getElem_map]
    rw [getElem!_pos st.nodes i (by rw [← hlen]; exact hi)]
  have hle : SeqUtil.find (AbstractMultiview.seqHonest st.nodes) ≤ id := by
    by_contra hc
    have := SeqUtil.find_at (AbstractMultiview.seqHonest st.nodes) id (by omega)
    rw [hat, hs] at this
    cases this
  have hlt : SeqUtil.find (AbstractMultiview.seqHonest st.nodes) <
      st.nodes.length := by
    have : @LT.lt Nat _ id st.nodes.length := hl
    omega
  refine ⟨hlt, ?_⟩
  have :=
      (SeqUtil.find_spec (AbstractMultiview.seqHonest st.nodes)).2 (by omega)
  rw [hat] at this
  exact this

theorem tk_c_nvrecv_set {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) (d : Nat)
    (c : ViewAPI.Context) (cr : Time) (src : NodeID) (msg : Runtime.Message)
    (ps : List (Runtime.Message × Nonce))
    (hb : tr.base = .local_ d c (.message cr src msg ps))
    (hnv : AbstractView.NewViewReceiveTransitionOk codec pcall st d
      (EnumeratedNetwork.transitionEvent crypto tr.base) c.pp.unseal_
        c.checkEarlierPrepareCertificate) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).nvrecv = true := by
  have hnv' := hnv
  rw [hb] at hnv'
  have hparts :
      AbstractView.CheckViewProof pcall c.pp.unseal_ st.extra.priv st.node d
      (EnumeratedNetwork.transitionEvent crypto (.local_ d c (.message cr src msg ps))) ∧
      ¬ AbstractView.CommitReceiveTransitionOk codec pcall st d
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c (.message cr src msg ps)))
          c.pp.unseal_ := by
    revert hnv'
    generalize EnumeratedNetwork.transitionEvent crypto
        (.local_ d c (.message cr src msg ps)) = evt
    rcases evt with _ | _ | ⟨m, sigs⟩
    · simp [AbstractView.NewViewReceiveTransitionOk]
    · simp [AbstractView.NewViewReceiveTransitionOk]
    · intro h; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hvp := tk_cnnvp_check pcall crypto codec st tr d c cr src msg ps hb
      (by rw [hb]; exact hparts.1)
  revert hvp
  unfold AbstractView.nextNodeLocal
  generalize AbstractView.nextNodeViewProof pcall crypto codec st tr = vproof
  generalize (if AbstractView.NextCheckCertificateValid pcall st.extra.priv
      tr.abs.priv then
    tr.abs.priv else st.extra.priv) = priv
  rw [hb] at hnv ⊢
  intro hB
  simp only [hparts.2, ite_false, true_and, hB, ite_true]
  have hC : ¬ (tr.abs.prepare.isSome = true ∧
      ¬ AbstractView.NewViewReceiveTransitionOk codec pcall st d
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c (.message cr src msg ps)))
        c.pp.unseal_ c.checkEarlierPrepareCertificate) := fun h => h.2 hnv
  simp only [hC, ite_false, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr hnv

theorem task_changes_firstDormantView {M P Nonce : Type}
    (args : NextArgs M P Nonce) (atask : AbstractMultiview.Task)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (hP : PartialInvar args.pcall0 args.codec args.st) (hCS : TkCtx args)
    (h6 : match atask with | .terminationF _ => True)
    (h7 : args.st.stable = true)
    (h8 :
      let ast := ProofBuilder.semiInterpretStateExtra args.codec
        (interpretExtra args.pcall0) interpretNode args.st
      let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
          (AbstractMultiview.ExtraTransition (Private P)) :=
        { base := args.tr.base,
          abs := interpretTransition args.pcall0 args.cparams args.crypto
            args.codec args.st args.tr args.qy }
      AbstractMultiview.TerminationEnabled ast atr atask ∧
      AbstractMultiview.AllNodesStarted ast.nodes)
    (h9 :
      let ctask := (measure_ args.codec atask args.st).2
      let bound : View := anyDormantView args.st.nodes
      let dview : View := pickFirstDormantView args.st.nodes 0 bound

      match ctask with
      | .extraF task =>
        task.1+1 = dview ∧
        (match task.2 with | .terminateF _ => True | _ => False)
      | _ => False)
    (h10 :
      let ctask := (measure_ args.codec atask args.st).2
      let brtr :=
        ProofBuilder.restrictTransition MultiviewImplementation.context
        args.crypto args.codec args.ctx0 args.qy args.tr.base
      let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
        { base := brtr, abs := args.tr.abs }

      ProofBuilder.Fair TickOk
        (Fair args.pcall0 args.cparams args.ctx0 args.qy args.crypto args.codec)
          ctask args.st rtr) :
    FirstDormantViewChanges args := by
  dsimp only at h8 h9 h10
  obtain ⟨hte0, -⟩ := h8
  have hte := (AbstractMultiview.terminationEnabled_old _ _ _).1 hte0
  have hvs := h1.1
  have hvs' := h3.1
  have h0 : Dafny.IMap.Mem args.st.extra 0 := (hvs 0).1
  have hdd := tk_c_dview_dormant _ (tk_anyDormantView_dormant _ h1.2.1)
  generalize hct : (measure_ args.codec atask args.st).2 = ctask at h9 h10
  cases ctask with
  | extraF tk =>
    obtain ⟨v, task⟩ := tk
    cases task with
    | terminateF tdest =>
      obtain ⟨hv, -⟩ := h9
      have htd := tk_c_measure_terminate args.codec atask args.st v tdest hct hv
      obtain ⟨ha1, ha2, -, -⟩ := hte
      have hadv : atask.dest < args.st.nodes.length ∧
          args.st.nodes[atask.dest]!.isSome = true := by
        simp only [rn_ast_nodes, rn_semi_nodes_length, rn_semi_nodes_get]
            at ha1 ha2
        refine ⟨ha1, ?_⟩
        rcases h : args.st.nodes[atask.dest]! with _ | n
        · rw [h] at ha2; simp at ha2
        · rfl
      obtain ⟨htl, hts⟩ := tk_c_first_honest args.st atask.dest hadv
      rw [← htd] at htl hts
      have hpi : PartialInvar args.pcall0 args.codec args.st := hP
      obtain ⟨hev, hvn, hpv⟩ := hvs v
      obtain ⟨hev1, hvn1, hpv1⟩ := hvs (v + 1)
      simp only [ProofBuilder.Fair, Fair, FairHelper, hev, dite_true,
        AbstractView.spec,
        AbstractView.Fair, AbstractView.fairHelper_old] at h10
      simp only at hv
      rw [← hv] at hdd
      have hbase : JoinNetwork.baseTransitionAt args.codec
          (ProofBuilder.restrictTransition MultiviewImplementation.context
            args.crypto args.codec args.ctx0 args.qy args.tr.base) v =
          baseV args.crypto args.codec args.tr.base args.ctx0 args.qy v := by
        unfold baseV ProofBuilder.restrictTransition
        rcases args.tr.base with g | ⟨d, c, l⟩
        · rfl
        · rcases args.qy <;> rfl
      rw [hbase] at h10
      have hnn := rn_over_nat_get args.st.nodes v hvn tdest ⟨htl, hts⟩
      have hP3 :
          ¬ (ProofBuilder.nodesOverNat args.st.nodes v)[tdest]!.get!.nvrecv =
          true := by
        rw [hnn.2, Option.get!_some]
        intro hnr
        have hnn1 := rn_over_nat_get args.st.nodes (v + 1) hvn1 tdest ⟨htl, hts⟩
        have hi2 := ((h1.2.2.2 v hev hev1).2).2.2.2.2.2 tdest
          ⟨hnn.1, hnn1.1, by rw [hnn.2]; rfl, by rw [hnn1.2]; rfl⟩
        have hvp1 := hi2.2.1 (by rw [hnn.2, Option.get!_some]; exact hnr)
        rw [hnn1.2, Option.get!_some] at hvp1
        have :=
            hdd (v + 1) (Nat.le_refl _) tdest ⟨htl, hts, hvn1 tdest ⟨htl, hts⟩⟩
        rw [Option.isNone_iff_eq_none] at this; rw [this] at hvp1; simp at hvp1
      have hP4 : AbstractView.SomeNodeStarted
          (ProofBuilder.nodesOverNat args.st.nodes v) := by
        have hmin :=
            tk_c_dview_min args.st.nodes (by rw [← hv]; exact Nat.succ_pos v)
        rw [← hv, Nat.add_sub_cancel] at hmin
        unfold DormantView at hmin
        obtain ⟨v', hv'⟩ := not_forall.mp hmin
        obtain ⟨hge, hns⟩ := not_imp.mp hv'
        have hv'v : v' = v := by
          by_contra hne
          exact hns (hdd v' (by unfold View at *; omega))
        subst hv'v
        unfold NoNodesStartedView NodeDormantInView at hns
        obtain ⟨id, hid⟩ := not_forall.mp hns
        obtain ⟨⟨a, b, c⟩, hvp⟩ := not_imp.mp hid
        have hg := rn_over_nat_get args.st.nodes v' hvn id ⟨a, b⟩
        refine (AbstractView.someNodeStarted_iff _).2
            ⟨id, hg.1, by rw [hg.2]; rfl, ?_⟩
        rw [hg.2, Option.get!_some]
        revert hvp
        generalize ((args.st.nodes[id]!.get! v').get!).vproof = o
        cases o <;> simp
      rcases hb : args.tr.base with g | ⟨d, ctx, l⟩
      ·
        exfalso
        have hg :
            baseV args.crypto args.codec args.tr.base args.ctx0 args.qy v =
            .global g := by rw [hb]; rfl
        rw [hg] at h10
        exact h10 ⟨hnn.1, by rw [hnn.2]; rfl, hP3, hP4, h7⟩
      have hdvalid : ∀ d' c' l', baseV args.crypto args.codec args.tr.base
          args.ctx0 args.qy v = .local_ d' c' l' →
          d' < (ProofBuilder.nodesOverNat args.st.nodes v).length ∧
            (ProofBuilder.nodesOverNat args.st.nodes v)[d']!.isSome = true →
          d' = d ∧ d < args.st.nodes.length ∧
            args.st.nodes[d]!.isSome = true := by
        intro d' c' l' he hdv
        unfold baseV at he
        rw [hb] at he
        obtain ⟨c'', l'', e⟩ := mv_base_at_dest _ _ _ _ _ _ he
        injection e with e1
        subst e1
        refine ⟨rfl, by rw [mv_nodesOverNat_length] at hdv; exact hdv.1, ?_⟩
        have := hdv.2
        rw [mv_nodesOverNat_bang args.st.nodes v hvn] at this
        revert this; cases args.st.nodes[d]! <;> simp
      rcases htb :
          baseV args.crypto args.codec args.tr.base args.ctx0 args.qy v with
        g | ⟨d', vctx, l'⟩
      · exfalso
        rw [htb] at h10
        exact h10 ⟨hnn.1, by rw [hnn.2]; rfl, hP3, hP4, h7⟩
      have hP7 : d' < (ProofBuilder.nodesOverNat args.st.nodes v).length ∧
          (ProofBuilder.nodesOverNat args.st.nodes v)[d']!.isSome = true →
          AbstractView.ValidContextExtra (Dafny.IMap.get args.st.extra v hev)
            vctx.pp.unseal_ ∧
          AbstractView.ValidContextNodes
            (args.pcall0 (JoinProgram.codecAt args.codec v))
            (Dafny.IMap.get args.st.extra v hev).priv
              (ProofBuilder.nodesOverNat args.st.nodes v)
            vctx.pp.unseal_ vctx.checkEarlierPrepareCertificate
            (Dafny.IMap.get args.st.extra v hev).params.view := by
        intro hdv
        obtain ⟨rfl, hdv0⟩ := hdvalid d' vctx l' htb hdv
        obtain ⟨qy, hqy⟩ := rn_query_some args h2 d' ctx l hb hdv0
        have hav : AbstractMultiview.ValidContextExtra
              (ProofBuilder.semiInterpretStateExtra args.codec
                (interpretExtra args.pcall0)
                interpretNode args.st).extra ctx.unseal_ ∧
            AbstractMultiview.ValidContextNodes
              (ProofBuilder.semiInterpretStateExtra args.codec
                (interpretExtra args.pcall0)
                interpretNode args.st).nodes ctx.unseal_ := by
          exact ⟨(tkCtx_gate args hCS d' ctx l hb hdv0).2,
            (tkCtx_gate args hCS d' ctx l hb hdv0).1⟩
        have hz :=
            viewZeroContextOk_from_abstract args h1 d' ctx l hb ⟨hav.2, hav.1⟩
        obtain ⟨hh, hstep⟩ :=
          viewContext_step args v h1 hpi.1 h2 d' ctx l hb hdv0.1 hdv0.2 qy hqy
          (fun _ => hz)
        simp only [rn_transitionV_base, htb] at hstep
        rw [hpv]
        exact hstep
      rw [htb] at h10
      have hcon := h10 ⟨hnn.1, by rw [hnn.2]; rfl, hP3, hP4, h7⟩
      rcases l' with _ | t | ⟨cr, src, msg, ps⟩
      · exact hcon.elim
      · exact hcon.elim
      obtain ⟨hdt, hnvr⟩ := hcon
      subst hdt
      have hdv0 : d' < args.st.nodes.length ∧ args.st.nodes[d']!.isSome =
          true := ⟨htl, hts⟩
      obtain ⟨hdd', -⟩ := hdvalid d' vctx _ htb ⟨hnn.1, by rw [hnn.2]; rfl⟩
      subst hdd'
      obtain ⟨qy, hqy⟩ := rn_query_some args h2 d' ctx l hb hdv0
      have hshape : ∃ vmsg, l = .message cr src msg ps ∧
          args.codec.dec msg = some (v, vmsg) ∧ vctx = rnKctx qy ctx v := by
        have htb' := htb
        rw [hb, hqy] at htb'
        cases l with
        | interrupt =>
          rw [rn_baseV_interrupt] at htb'
          split_ifs at htb'
          cases htb'
        | timeout t => rw [rn_baseV_timeout] at htb'; cases htb'
        | message cr' src' msg' ps' =>
          rcases hd : args.codec.dec msg' with _ | ⟨mview, vmsg⟩
          · rw [rn_baseV_message_none _ _ _ _ _ _ _ _ _ _ hd]
                at htb'; cases htb'
          · rw [rn_baseV_message _ _ _ _ _ _ _ _ _ _ mview vmsg hd] at htb'
            split_ifs at htb' with e1 e2
            · injection htb' with _ e3 e4
              injection e4 with e5 e6 e7 e8
              subst e1 e5 e6 e7 e8
              exact ⟨vmsg, rfl, hd, e3.symm⟩
            all_goals cases htb'
      obtain ⟨vmsg, hl, hdec, hvc⟩ := hshape
      subst hl hvc
      obtain ⟨hdn', hmem', heq'⟩ :=
          rn_nextNode_at args v hev d' ctx _ hb hdv0 qy hqy (hvn d' hdv0)
      have hbv : (transitionV args.crypto args.codec args.tr args.ctx0
          args.qy v).base =
          .local_ d' (rnKctx qy ctx v) (.message cr src msg ps) := by
        rw [rn_transitionV_base]; exact htb
      have hnr' : (((next args).nodes[d']!.get! v).get!).nvrecv = true := by
        rw [heq', rn_nextNodeView_local args _ ctx qy _ v _ _ _ hbv]
        apply tk_c_nvrecv_set _ _ _ _ _ d' _ cr src msg ps hbv
        rw [mv_proxy_eq _ args.crypto args.st v _ hev (hvn d' hdv0) hvn hpv,
            hbv]
        rw [hnn.2, Option.get!_some] at hnvr
        exact hnvr
      obtain ⟨hev', hvn', -⟩ := hvs' v
      obtain ⟨hev1', hvn1', -⟩ := hvs' (v + 1)
      obtain ⟨hlen', -⟩ := rn_nextNodes_get args d' ctx _ hb hdv0 qy hqy d'
      have hdv' : d' < (next args).nodes.length ∧
          (next args).nodes[d']!.isSome = true :=
        ⟨by rw [hlen']; exact htl, by rw [hdn']; rfl⟩
      have hg' := rn_over_nat_get (next args).nodes v hvn' d' hdv'
      have hg1' := rn_over_nat_get (next args).nodes (v + 1) hvn1' d' hdv'
      have hi2 := ((h3.2.2.2 v hev' hev1').2).2.2.2.2.2 d'
        ⟨hg'.1, hg1'.1, by rw [hg'.2]; rfl, by rw [hg1'.2]; rfl⟩
      have hvp1 := hi2.2.1 (by rw [hg'.2, Option.get!_some]; exact hnr')
      rw [hg1'.2, Option.get!_some] at hvp1
      rw [tk_cfdvc_iff, ← hv]
      refine ⟨d', ctx, _, hb, htl, hts, hvn1 d' hdv0, hvn1' d' hdv', ?_, hvp1,
        .inr ⟨cr, src, msg, ps, v, vmsg, rfl, hdec, .inr rfl⟩⟩
      exact hdd (v + 1) (Nat.le_refl _) d' ⟨htl, hts, hvn1 d' hdv0⟩
    | _ => exact h9.2.elim
  | _ => exact h9.elim

theorem views_match_params_zero {M P Nonce : Type} (args : NextArgs M P Nonce)
    (view : View) (h1 : Invar' args.pcall0 args.codec args.st) :
    ∃ h : Dafny.IMap.Mem args.st.extra view,
    ∃ h0 : Dafny.IMap.Mem args.st.extra 0,
      (Dafny.IMap.get args.st.extra view h).params.leader0 =
        (Dafny.IMap.get args.st.extra 0 h0).params.leader0 ∧
      (Dafny.IMap.get args.st.extra view h).params.duration0 =
        (Dafny.IMap.get args.st.extra 0 h0).params.duration0 := by
  obtain ⟨hvs, -, -, hih⟩ := h1
  induction view with
  | zero => obtain ⟨h0, -⟩ := hvs 0; exact ⟨h0, h0, rfl, rfl⟩
  | succ v ih =>
    obtain ⟨hv, h0, e1, e2⟩ := ih
    obtain ⟨hv1, -⟩ := hvs (v+1)
    obtain ⟨a, b, -⟩ := (hih v hv hv1).2
    exact ⟨hv1, h0, a.symm.trans e1, b.symm.trans e2⟩

theorem views_match_params {M P Nonce : Type} (args : NextArgs M P Nonce)
    (view view' : View) (h1 : Invar' args.pcall0 args.codec args.st) :
    ∃ h : Dafny.IMap.Mem args.st.extra view,
    ∃ h' : Dafny.IMap.Mem args.st.extra view',
      (Dafny.IMap.get args.st.extra view h).params.leader0 =
        (Dafny.IMap.get args.st.extra view' h').params.leader0 ∧
      (Dafny.IMap.get args.st.extra view h).params.duration0 =
        (Dafny.IMap.get args.st.extra view' h').params.duration0 := by
  obtain ⟨h, h0, e1, e2⟩ := views_match_params_zero args view h1
  obtain ⟨h', h0', e1', e2'⟩ := views_match_params_zero args view' h1
  exact ⟨h, h', e1.trans e1'.symm, e2.trans e2'.symm⟩

end MultiviewRestriction
