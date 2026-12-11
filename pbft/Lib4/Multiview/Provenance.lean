import Lib4.Multiview.InvarNext
import Lib4.Multiview.Refinement

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace MultiviewRestriction

theorem convert_committableView (nodes : List (Option Node))
    (view : View) (h1 : ViewsInNodes nodes view) :
    (CommittableView nodes view ↔ CommittableView1
        (ProofBuilder.nodesOverNat nodes view)) := by
  have hs : AbstractMultiview.seqHonest (ProofBuilder.nodesOverNat nodes view) =
      AbstractMultiview.seqHonest nodes := mv_seqHonest_over_nat nodes view h1
  unfold CommittableView CommittableView1
  rw [hs, mv_nodesCommitSends_over_nat nodes view h1]
  exact mv_node_cond_and nodes view h1 _
      (fun n => n.pcert.isSome = true ∧ n.pcommit = true)

theorem convert_noNodesStartedView (nodes : List (Option Node))
    (view : View) (h1 : ViewsInNodes nodes view) :
    (NoNodesStartedView nodes view ↔
      NoNodesStartedView1 (ProofBuilder.nodesOverNat nodes view)) := by
  unfold NoNodesStartedView NoNodesStartedView1 NodeDormantInView
  refine forall_congr' fun id => ?_
  have := mv_node_cond_iff nodes view h1 id (fun n => n.vproof.isNone = true)
  simpa only [and_assoc] using this

theorem pv_commit_sends_bang (nodes : List (Option AbstractView.Node))
    (i : Nat) : (AbstractView.nodesCommitSends nodes)[i]! =
      if i < nodes.length ∧ nodes[i]!.isSome = true ∧
          nodes[i]!.get!.pcert.isSome = true ∧ nodes[i]!.get!.pcommit = true
      then some nodes[i]!.get!.pcert.get!.2 else none := by
  by_cases hi : i < nodes.length
  · rw [getElem!_pos _ i (by simpa [AbstractView.nodesCommitSends] using hi),
      getElem!_pos nodes i hi]
    simp [AbstractView.nodesCommitSends, hi]
  · rw [getElem!_neg _ i (by simpa [AbstractView.nodesCommitSends] using hi)]
    simp [hi]; rfl

theorem pv_honestMajorities_mono {V : Type} (honest : Nat)
    (sends sends' : List (Option V)) (hlen : sends'.length = sends.length)
    (hkeep : ∀ i, i < sends.length → sends[i]!.isSome = true →
        sends'[i]! = sends[i]!) (i : Nat) (hi : i < sends.length)
    (h : (SpecLibrary.honestMajorities honest sends)[i]! = true) :
    (SpecLibrary.honestMajorities honest sends')[i]! = true := by
  have hi' : i < sends'.length := by omega
  rw [getElem!_pos _ i (by simpa [SpecLibrary.honestMajorities] using hi)] at h
  rw [getElem!_pos _ i (by simpa [SpecLibrary.honestMajorities] using hi')]
  simp only [SpecLibrary.honestMajorities, Dafny.Seq.getElem_gen,
    Fin.getElem_fin, Bool.and_eq_true] at h ⊢
  have hs :
      sends[i]!.isSome = true := by rw [getElem!_pos sends i hi]; exact h.1
  have he : sends'[i] = sends[i] := by
    rw [← getElem!_pos sends' i hi', ← getElem!_pos sends i hi];
        exact hkeep i hi hs
  refine ⟨by rw [he]; exact h.1, ?_⟩
  refine Quorum.majority_monotonic _ _ _ (Partition.less_eq _ _ ?_) h.2
  rw [Partition.sub_iff]
  refine ⟨by simp [SpecLibrary.seqMatch, hlen], fun j hj hj' hm => ?_⟩
  have hjl : j < sends.length := by simpa [SpecLibrary.seqMatch] using hj
  have hjl' : j < sends'.length := by omega
  simp only [SpecLibrary.seqMatch, Dafny.Seq.getElem_gen, Fin.getElem_fin,
    decide_eq_true_eq] at hm ⊢
  have hsj :
      sends[j]!.isSome = true := by rw [getElem!_pos sends j hjl, hm]; exact h.1
  have := hkeep j hjl hsj
  rw [getElem!_pos sends' j hjl', getElem!_pos sends j hjl] at this
  exact this.trans (hm.trans he.symm)

theorem pv_honestMajorities_unpack {V : Type} (honest : Nat)
    (sends : List (Option V)) (i : Nat) (hi : i < sends.length)
    (h : (SpecLibrary.honestMajorities honest sends)[i]! = true) :
    sends[i]!.isSome = true ∧ Quorum.majority honest
        (Partition.count (SpecLibrary.seqMatch sends sends[i]!)) = true := by
  rw [getElem!_pos _ i (by simpa [SpecLibrary.honestMajorities] using hi)] at h
  rw [getElem!_pos sends i hi]
  simpa [SpecLibrary.honestMajorities] using h

theorem pv_committableView1_iff (nodes : List (Option AbstractView.Node)) :
    CommittableView1 nodes ↔
      ∃ i, i < nodes.length ∧ (SpecLibrary.honestMajorities
          (Partition.count (AbstractMultiview.seqHonest nodes))
          (AbstractView.nodesCommitSends nodes))[i]! = true := by
  have hlen : (SpecLibrary.honestMajorities
      (Partition.count (AbstractMultiview.seqHonest nodes))
      (AbstractView.nodesCommitSends nodes)).length = nodes.length := by
    simp [SpecLibrary.honestMajorities, AbstractView.nodesCommitSends]
  unfold CommittableView1
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨_, h1, ?_⟩
    rw [getElem!_pos _ _ (by omega)]
    exact (SeqUtil.find_spec _).2 (by omega)
  · rintro ⟨i, hi, hm⟩
    have hf : SeqUtil.find (SpecLibrary.honestMajorities
        (Partition.count (AbstractMultiview.seqHonest nodes))
        (AbstractView.nodesCommitSends nodes)) < nodes.length := by
      by_contra hc
      have hle : i < SeqUtil.find (SpecLibrary.honestMajorities
          (Partition.count (AbstractMultiview.seqHonest nodes))
          (AbstractView.nodesCommitSends nodes)) := by omega
      have := SeqUtil.find_at _ i hle
      rw [getElem!_pos _ i (by omega)] at hm
      simp [hm] at this
    refine ⟨hf, ?_⟩
    have hm2 := (SeqUtil.find_spec (SpecLibrary.honestMajorities
        (Partition.count (AbstractMultiview.seqHonest nodes))
        (AbstractView.nodesCommitSends nodes))).2 (by omega)
    rw [← getElem!_pos _ _ (by omega)] at hm2
    have hl2 : (AbstractView.nodesCommitSends nodes).length = nodes.length := by
      simp [AbstractView.nodesCommitSends]
    have hs :=
        (pv_honestMajorities_unpack _ _ _ (lt_of_lt_of_eq hf hl2.symm) hm2).1
    rw [pv_commit_sends_bang] at hs
    split_ifs at hs with hc
    · exact hc.2
    · simp at hs

theorem pv_committableView1_stable
    (nodes nodes' : List (Option AbstractView.Node))
    (hlen : nodes'.length = nodes.length)
    (hsome : ∀ i : Nat, (nodes'[i]! : Option AbstractView.Node).isSome =
      (nodes[i]! : Option AbstractView.Node).isSome)
    (hkeep : ∀ i, i < nodes.length → nodes[i]!.isSome = true →
      nodes[i]!.get!.pcert.isSome = true → nodes[i]!.get!.pcommit = true →
      nodes'[i]!.get!.pcert = nodes[i]!.get!.pcert ∧
        nodes'[i]!.get!.pcommit = true)
    (h : CommittableView1 nodes) : CommittableView1 nodes' := by
  have hh : AbstractMultiview.seqHonest nodes' =
      AbstractMultiview.seqHonest nodes := by
    apply List.ext_getElem
    · simp [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes, hlen]
    · intro i h1 h2
      have hi : i < nodes.length := by
        simpa [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes] using h2
      have := hsome i
      rw [getElem!_pos nodes' i (by omega), getElem!_pos nodes i hi] at this
      simp [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes, this]
  rw [pv_committableView1_iff] at h ⊢
  obtain ⟨i, hi, hm⟩ := h
  refine ⟨i, by omega, ?_⟩
  rw [hh]
  refine pv_honestMajorities_mono _ _ _
    (by simp [AbstractView.nodesCommitSends, hlen])
    (fun j hj hs => ?_) i (by simpa [AbstractView.nodesCommitSends] using hi) hm
  have hj' :
      j < nodes.length := by simpa [AbstractView.nodesCommitSends] using hj
  rw [pv_commit_sends_bang] at hs
  rw [pv_commit_sends_bang nodes', pv_commit_sends_bang nodes]
  split_ifs at hs with hc
  · obtain ⟨k1, k2⟩ := hkeep j hj' hc.2.1 hc.2.2.1 hc.2.2.2
    rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨by omega, by rw [hsome]; exact
                                                             hc.2.1,
      by rw [k1]; exact hc.2.2.1, k2⟩ hn), ite_eq_left_iff.mpr (fun hn =>
                                                             absurd hc hn), k1]
  · simp at hs
theorem pv_nextNodeLocal_pcommit_keep {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (h1 : st.node.pcert.isSome = true) (h2 : st.node.pcommit = true) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).pcert =
      st.node.pcert ∧
    (AbstractView.nextNodeLocal pcall crypto codec st tr).pcommit = true := by
  have hn : st.node.pcert ≠ none := by cases h : st.node.pcert <;> simp_all
  obtain ⟨base, abs⟩ := tr
  cases base with
  | local_ d c l =>
    cases l <;> simp [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      apply_ite AbstractView.Node.pcert, apply_ite AbstractView.Node.pcommit,
        hn, h2]
  | global g =>
    simp [AbstractView.nextNodeLocal, apply_ite AbstractView.Node.pcert,
      apply_ite AbstractView.Node.pcommit, h2]

theorem pv_nextNodeView_pcommit_keep {P M Nonce : Type}
    (args : NextArgs' P M Nonce)
    (h1 : args.node.pcert.isSome = true) (h2 : args.node.pcommit = true) :
    (nextNodeView' args).pcert = args.node.pcert ∧
      (nextNodeView' args).pcommit = true := by
  simp only [nextNodeView']
  split
  · exact pv_nextNodeLocal_pcommit_keep _ _ _ _ _ h1 h2
  · exact ⟨rfl, h2⟩

theorem pv_committableView_stable {P M Nonce : Type}
    (args : NextArgs' P M Nonce) (h1 : CommittableView1 args.stk.nodes)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h3 : dest < args.stk.nodes.length)
    (h4 : args.stk.nodes[dest]!.isSome = true)
    (h5 : args.node = args.stk.nodes[dest]!.get!) :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let stk' := { args.stk with extra := nextExtraView' args, nodes := nodes' }
    CommittableView1 stk'.nodes := by
  have _ := hloc; have _ := h3
  intro nodes' stk'
  refine pv_committableView1_stable args.stk.nodes nodes'
    (by simp [nodes']) (fun i => ?_) (fun i hi hs hp hc => ?_) h1
  · simp only [nodes', List.getElem!_set_option]
    split_ifs with h
    · rw [← h.1, h4]; rfl
    · rfl
  · simp only [nodes', List.getElem!_set_option]
    split_ifs with h
    · rw [← h.1, ← h5] at hp hc ⊢
      exact pv_nextNodeView_pcommit_keep args hp hc
    · exact ⟨rfl, hc⟩

theorem pv_nextNodeViewProof_keep {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (h : st.node.vproof.isSome = true) :
    AbstractView.nextNodeViewProof pcall crypto codec st tr =
      st.node.vproof := by
  simp [AbstractView.nextNodeViewProof, h]

theorem pv_nextNodeLocal_vproof_keep {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (h : st.node.vproof.isSome = true) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).vproof =
      st.node.vproof ∧
    (AbstractView.nextNodeLocal pcall crypto codec st tr).start =
      st.node.start := by
  have hv := pv_nextNodeViewProof_keep pcall crypto codec st tr h
  have hn : st.node.vproof ≠ none := by cases e : st.node.vproof <;> simp_all
  obtain ⟨base, abs⟩ := tr
  cases base with
  | local_ d c l =>
    cases l <;> simp [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      apply_ite AbstractView.Node.vproof, apply_ite AbstractView.Node.start, hv,
        hn]
  | global g => simp [AbstractView.nextNodeLocal, hv, hn]

theorem pv_nextNodeLocal_vproof {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).vproof =
      AbstractView.nextNodeViewProof pcall crypto codec st tr := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | local_ d c l =>
    cases l <;> simp [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      apply_ite AbstractView.Node.vproof,
        AbstractView.CommitReceiveTransitionOk,
      AbstractView.TimeoutOk, AbstractView.nextNodeViewProof]
  | global g =>
    simp [AbstractView.nextNodeLocal, AbstractView.TimeoutOk,
        AbstractView.nextNodeViewProof]

theorem pv_set_cert_is_some (x : Option (ValueCertificate × ViewValue))
    (v : View) (hx : x.isSome = true) :
    (AbstractView.setCertificateView x v).isSome = true := by
  simp [AbstractView.setCertificateView, hx]

theorem pv_set_cert_view (x : Option (ValueCertificate × ViewValue))
    (v : View) (hx : x.isSome = true) :
    (AbstractView.setCertificateView x v).get!.1.view = v := by
  simp [AbstractView.setCertificateView, hx]

theorem pv_nextNodeLocal_pcert {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) :
    let n' := AbstractView.nextNodeLocal pcall crypto codec st tr
    let priv :=
      if AbstractView.NextCheckCertificateValid pcall st.extra.priv tr.abs.priv
      then tr.abs.priv else st.extra.priv
    let vp := AbstractView.nextNodeViewProof pcall crypto codec st tr
    n'.pcert = st.node.pcert ∨
    (n'.pcert.isSome = true ∧ n'.pcert.get!.1.view = st.extra.params.view ∧
      pcall.pcertx priv n'.pcert.get!.1 = some n'.pcert.get!.2) ∨
    (vp.isSome = true ∧ vp.get!.2.2.isSome = true ∧
      n'.pcert = some (vp.get!.2.2.get!, vp.get!.2.1)) := by
  intro n' priv vp
  obtain ⟨base, abs⟩ := tr
  let R : Option (ValueCertificate × ViewValue) →
      Prop := fun p => p = st.node.pcert ∨
      (p.isSome = true ∧ p.get!.1.view = st.extra.params.view ∧
        pcall.pcertx priv p.get!.1 = some p.get!.2) ∨
      (vp.isSome = true ∧ vp.get!.2.2.isSome = true ∧
          p = some (vp.get!.2.2.get!, vp.get!.2.1))
  show R n'.pcert
  have key : ∀ {q : Prop} [Decidable q] {x y}, (q → R x) → (¬ q → R y) →
      R (if q then x else y) := by
    intro q _ x y hx hy; split_ifs with h; exacts [hx h, hy h]
  have hvpc : ∀ (v : Option (ViewProof × ViewValue ×
      Option ValueCertificate)), v = vp → vp.isSome = true →
      st.node.pcert.isNone = true →
      R
        (if v.get!.2.2.isSome =
          true then some (v.get!.2.2.get!, v.get!.2.1) else none) := by
    intro v hv hs hn; subst hv
    split_ifs with h
    · exact .inr (.inr ⟨hs, h, rfl⟩)
    · exact .inl (Option.isNone_iff_eq_none.mp hn).symm
  cases base with
  | local_ d c l =>
    cases l with
    | message cr src msg ps =>
      have hT : ¬ AbstractView.TimeoutOk st.node st.time
          (⟨.local_ d c (.message cr src msg ps), abs⟩ : AbstractView.Transition
              Private Nonce) := by
        simp [AbstractView.TimeoutOk]
      simp only [n', AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
        hT, ite_false, true_and, apply_ite AbstractView.Node.pcert]
      refine key (fun _ => .inl rfl)
          (fun _ => key (fun hvs => ?_) (fun _ => .inl rfl))
      refine key (fun hP => key (fun hc => ?_) (fun _ => .inl rfl))
          (fun _ => ?_)
      · have hs : (if st.extra.send.isSome = true then
            some (abs.prepare.get!.1, st.extra.send.get!.1) else
              abs.prepare).isSome = true := by
          split_ifs; exacts [rfl, hP.1]
        exact .inr (.inl
          ⟨pv_set_cert_is_some _ _ hs, pv_set_cert_view _ _ hs, hc.2.2.2.1⟩)
      · exact key (fun hE => hvpc _ rfl hvs hE.1) (fun _ => .inl rfl)
    | timeout t =>
      have hvp : vp = st.node.vproof :=
        mv_perf_nextNodeViewProof_timeout pcall crypto codec st _ d c t rfl
      simp only [n', AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
        AbstractView.CommitReceiveTransitionOk, false_and, ite_false,
        apply_ite AbstractView.Node.pcert]
      refine key (fun _ => key (fun hv => ?_) (fun _ => .inl rfl))
          (fun _ => .inl rfl)
      by_cases hFF : st.node.pcert.isNone = true ∧
          AbstractView.NodeFirstSendOk st
          (⟨.local_ d c (.timeout t), abs⟩ :
              AbstractView.Transition Private Nonce)
      · simp only [hFF, and_self, ite_true]
        exact hvpc _ hvp.symm (hvp ▸ hv) hFF.1
      · simp only [hFF, ite_false]
        exact .inl rfl
    | interrupt =>
      left
      simp [n', AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
        AbstractView.CommitReceiveTransitionOk, AbstractView.TimeoutOk]
  | global g =>
    left
    simp [n', AbstractView.nextNodeLocal, AbstractView.TimeoutOk]

theorem pv_nextNodeLocal_vcsent {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (h : (AbstractView.nextNodeLocal pcall crypto codec st tr).vcsent =
        true) : st.node.vcsent = true ∨ (AbstractView.NodeEarlySendOk st tr ∧
      (AbstractView.nextNodeViewProof pcall crypto codec st tr).isSome = true) ∨
    AbstractView.NodeFirstSendOk st tr := by
  revert h
  let R : Bool → Prop := fun b => b = true → st.node.vcsent = true ∨
    (AbstractView.NodeEarlySendOk st tr ∧
      (AbstractView.nextNodeViewProof pcall crypto codec st tr).isSome = true) ∨
    AbstractView.NodeFirstSendOk st tr
  show R _
  have key : ∀ {q : Prop} [Decidable q] {x y}, (q → R x) → (¬ q → R y) →
      R (if q then x else y) := by
    intro q _ x y hx hy; split_ifs with h; exacts [hx h, hy h]
  have keep : R st.node.vcsent := .inl
  obtain ⟨base, abs⟩ := tr
  cases base with
  | local_ d c l =>
    cases l with
    | message cr src msg ps =>
      simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
        apply_ite AbstractView.Node.vcsent]
      refine key (fun _ => keep)
        (fun _ => key (fun _ => ?_) (fun _ => key (fun _ => keep)
        (fun _ => keep)))
      refine key (fun _ => key (fun _ => keep) (fun _ => keep)) (fun _ => ?_)
      intro h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      exact h.elim .inl (fun h => .inr (.inl h))
    | timeout t =>
      simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
        AbstractView.CommitReceiveTransitionOk, false_and, ite_false,
        apply_ite AbstractView.Node.vcsent]
      refine key (fun _ => key (fun _ => ?_) (fun _ => keep)) (fun _ => keep)
      intro h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      exact h.elim .inl (fun h => .inr (.inr h))
    | interrupt =>
      intro h; left
      simpa [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
        apply_ite AbstractView.Node.vcsent,
          AbstractView.CommitReceiveTransitionOk,
        AbstractView.TimeoutOk] using h
  | global g =>
    intro h; left
    simpa [AbstractView.nextNodeLocal, apply_ite AbstractView.Node.vcsent,
      AbstractView.TimeoutOk] using h

theorem pv_nextNodeLocal_ccert {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (abs : AbstractView.ExtraTransition Private)
    (d : Nat) (c : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce) :
    let tr : AbstractView.Transition Private Nonce :=
      { base := .local_ d c l, abs := abs }
    let n' := AbstractView.nextNodeLocal pcall crypto codec st tr
    n'.ccert = st.node.ccert ∨
    ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs ∧
      AbstractView.CommitReceiveTransitionOk codec pcall st d
        (.message msg sigs) c.pp.unseal_ ∧
      n'.ccert = some (pcall.commit (ViewAPI.checkViewProof c.pp.unseal_) st.extra.priv d msg
             sigs).get!.2 := by
  intro tr n'
  cases l with
  | message cr src msg ps =>
    simp only [n', tr, AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      apply_ite AbstractView.Node.ccert, ite_self]
    by_cases hA : AbstractView.CommitReceiveTransitionOk codec pcall st d
        (.message msg (EnumeratedNetwork.signMessages crypto ps src)) c.pp.unseal_
    · rw [ite_eq_left hA]
      exact .inr ⟨_, _, rfl, hA, rfl⟩
    · rw [ite_eq_right hA]
      exact .inl rfl
  | timeout t =>
    left
    simp only [n', tr, AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      AbstractView.CommitReceiveTransitionOk, false_and, ite_false,

      apply_ite AbstractView.Node.ccert, ite_self]
  | interrupt =>
    left
    simp only [n', tr, AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      AbstractView.CommitReceiveTransitionOk, false_and, ite_false,

      apply_ite AbstractView.Node.ccert, ite_self]

theorem pv_viewProof_of_commit {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (abs : AbstractView.ExtraTransition Private)
    (d : Nat) (c : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : AbstractView.CommitReceiveTransitionOk codec pcall st d
      (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) c.pp.unseal_) :
    (AbstractView.nextNodeViewProof pcall crypto codec st
      { base := .local_ d c l, abs := abs }).isSome = true := by
  cases l with
  | message cr src msg ps =>
    simp only [EnumeratedNetwork.transitionEvent, AbstractView.CommitReceiveTransitionOk]
        at h
    have hc := h.2.2.2.2.2.2
    by_cases hv : st.node.vproof.isSome = true
    · simp [AbstractView.nextNodeViewProof, hv]
    · simp [AbstractView.nextNodeViewProof, hv,
        AbstractView.InterruptWakeTransitionOk, EnumeratedNetwork.transitionEvent, hc]
  | timeout t =>
     simp [EnumeratedNetwork.transitionEvent, AbstractView.CommitReceiveTransitionOk] at h
  | interrupt =>
     simp [EnumeratedNetwork.transitionEvent, AbstractView.CommitReceiveTransitionOk] at h

theorem pv_nextExtra_fields {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) (xz : AbstractView.Summary) :
    let ex' := AbstractView.nextExtra pcall crypto codec st tr xz
    ex'.params = st.extra.params ∧
    (st.extra.send.isSome = true → ex'.send = st.extra.send) ∧
    (ex'.priv = st.extra.priv ∨
      (AbstractView.NextCheckCertificateValid pcall st.extra.priv tr.abs.priv ∧
        ex'.priv = tr.abs.priv)) := by
  intro ex'
  obtain ⟨base, abs⟩ := tr
  cases base with
  | local_ d c l =>
    refine ⟨rfl, fun h => ?_, ?_⟩
    · simp [ex', AbstractView.nextExtra, AbstractView.nextSend, h]
    · simp only [ex', AbstractView.nextExtra]
      split_ifs with h
      · exact Or.inr ⟨h, rfl⟩
      · exact Or.inl rfl
  | global g => exact ⟨rfl, fun _ => rfl, Or.inl rfl⟩

theorem pv_view_local {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (d : Nat) (c : ViewAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (hb : baseV' args.ca.crypto args.ca.codec args.ca.tr.base
      args.ca.qy args.view = .local_ d c l') :
    let vcodec := JoinProgram.codecAt args.ca.codec args.view
    let pcall := args.ca.pcall0 vcodec
    let stv := AbstractView.proxy pcall args.ca.crypto args.stk args.node
    let trv : AbstractView.Transition P Nonce :=
      { base := .local_ d c l', abs := args.ca.tr.abs args.view }
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    d = dest ∧
    nextNodeView' args = AbstractView.nextNodeLocal pcall args.ca.crypto
      vcodec stv trv ∧
    nextExtraView' args =
      AbstractView.nextExtra pcall args.ca.crypto vcodec stv trv
      (AbstractView.summarize stv.time stv.delay stv.extra.params nodes') := by
  intro vcodec pcall stv trv nodes'
  have hd : d = dest := by
    rw [hloc] at hb
    simp only [baseV'] at hb
    obtain ⟨c', l'', e⟩ := mv_base_at_dest _ _ _ _ _ _ hb
    cases e; rfl
  refine ⟨hd, ?_, ?_⟩
  · simp only [nextNodeView', hb]; rfl
  · have hb' := hb
    rw [hloc] at hb'
    simp only [nextExtraView', hloc, h2, h3, and_self, ite_true, hb']
    have e :
        nextNodeView' args = AbstractView.nextNodeLocal pcall args.ca.crypto
        vcodec stv trv := by
      simp only [nextNodeView', hb]; rfl
    simp only [nodes', e]
    rfl

theorem pv_view_global {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true) (g : EnumeratedNetwork.GlobalTransition)
    (hb : baseV' args.ca.crypto args.ca.codec args.ca.tr.base args.ca.qy
        args.view = .global g) :
    nextNodeView' args = args.node ∧ nextExtraView' args = args.stk.extra := by
  refine ⟨?_, ?_⟩
  · simp only [nextNodeView', hb]; rfl
  · have hb' := hb
    rw [hloc] at hb'
    simp only [nextExtraView', hloc, h2, h3, and_self, ite_true, hb']
    rfl

theorem pv_view_extra_facts {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true) :
    let pcall := args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view)
    let ex' := nextExtraView' args
    ex'.params = args.stk.extra.params ∧
    (args.stk.extra.send.isSome = true → ex'.send = args.stk.extra.send) ∧
    (∀ cert, (pcall.pcertx args.stk.extra.priv cert).isSome = true →
      pcall.pcertx ex'.priv cert = pcall.pcertx args.stk.extra.priv cert) := by
  intro pcall ex'
  rcases hb : baseV' args.ca.crypto args.ca.codec args.ca.tr.base
      args.ca.qy args.view with
    g | ⟨d, c, l'⟩
  · obtain ⟨-, he⟩ := pv_view_global args dest ctx l hloc h2 h3 g hb
    simp [ex', he]
  · obtain ⟨-, -, he⟩ := pv_view_local args dest ctx l hloc h2 h3 d c l' hb
    have hf := pv_nextExtra_fields pcall args.ca.crypto
      (JoinProgram.codecAt args.ca.codec args.view)
      (AbstractView.proxy pcall args.ca.crypto args.stk args.node)
      { base := .local_ d c l', abs := args.ca.tr.abs args.view }
        (AbstractView.summarize
        (AbstractView.proxy pcall args.ca.crypto args.stk args.node).time
        (AbstractView.proxy pcall args.ca.crypto args.stk args.node).delay
        (AbstractView.proxy pcall args.ca.crypto args.stk
            args.node).extra.params
        (args.stk.nodes.set dest (some (nextNodeView' args))))
    simp only [ex', he]
    refine ⟨hf.1, hf.2.1, fun cert hc => ?_⟩
    rcases hf.2.2 with e | ⟨hv, e⟩
    · rw [e]; rfl
    · rw [e]
      exact (hv.1 cert hc).symm

theorem pv_computeCommittable_iff (nodes : List (Option AbstractView.Node)) :
    AbstractView.ComputeCommittable nodes ↔ CommittableView1 nodes :=
  (AbstractView.computeCommittable_iff _).trans Iff.rfl

theorem pv_view_node_facts {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (htime : args.node.time ≤ args.stk.time) :
    let pcall := args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view)
    let n := args.node
    let n'' := nextNodeView' args
    let ex' := nextExtraView' args
    let S := args.stk
    let duration :=
      ProtocolDefinitions.duration (duration0 := S.extra.params.duration0)
      (size := S.nodes.length) (view := S.extra.params.view)
    (n.vproof.isSome = true → n''.vproof = n.vproof ∧ n''.start = n.start) ∧
    (n''.pcert = n.pcert ∨
      (n''.pcert.isSome = true ∧ n''.pcert.get!.1.view = S.extra.params.view ∧
        pcall.pcertx ex'.priv n''.pcert.get!.1 = some n''.pcert.get!.2) ∨
      (n''.vproof.isSome = true ∧ n''.vproof.get!.2.2.isSome = true ∧
        n''.pcert = some (n''.vproof.get!.2.2.get!, n''.vproof.get!.2.1))) ∧
    (n''.ccert = n.ccert ∨ (n''.ccert.isSome = true ∧ CommittableView1 S.nodes ∧
        S.extra.send.isSome = true ∧
        n''.ccert.get! = S.extra.send.get!.1 ∧ n''.vproof.isSome = true)) ∧
    (n''.vcsent = true → n.vcsent = true ∨ AbstractView.ExistsSent S.nodes ∨
      (n''.vproof.isSome = true ∧ n''.start + duration < S.time)) := by
  dsimp only
  rcases hb : baseV' args.ca.crypto args.ca.codec args.ca.tr.base
      args.ca.qy args.view with
    g | ⟨d, c, l'⟩
  · obtain ⟨hn, -⟩ := pv_view_global args dest ctx l hloc h2 h3 g hb
    rw [hn]
    exact ⟨fun _ => ⟨rfl, rfl⟩, Or.inl rfl, Or.inl rfl, fun h => Or.inl h⟩
  · obtain ⟨-, hn, he⟩ := pv_view_local args dest ctx l hloc h2 h3 d c l' hb
    rw [hn]
    rw [he]
    set vcodec := JoinProgram.codecAt args.ca.codec args.view with hvcodec
    set pcall := args.ca.pcall0 vcodec with hpcall
    set stv :=
        AbstractView.proxy pcall args.ca.crypto args.stk args.node with hstv
    set trv : AbstractView.Transition P Nonce :=
      { base := .local_ d c l', abs := args.ca.tr.abs args.view } with htrv
    have hvp := pv_nextNodeLocal_vproof pcall args.ca.crypto vcodec stv trv
    refine ⟨fun hv => ?_, ?_, ?_, fun hs => ?_⟩
    · exact pv_nextNodeLocal_vproof_keep pcall args.ca.crypto vcodec stv trv hv
    · have hp := pv_nextNodeLocal_pcert pcall args.ca.crypto vcodec stv trv
      rw [hvp]
      exact hp
    · rcases pv_nextNodeLocal_ccert pcall args.ca.crypto vcodec stv
        (args.ca.tr.abs args.view)
        d c l' with e | ⟨msg, sigs, hev, hcr, e⟩
      · exact Or.inl e
      · right
        have hcr' := hcr
        simp only [AbstractView.CommitReceiveTransitionOk] at hcr'
        obtain ⟨-, hsend, hcomm, -, hval, -, -⟩ := hcr'
        rw [e]
        refine ⟨rfl, ?_, hsend, ?_, ?_⟩
        · exact (pv_computeCommittable_iff _).1
            (by simpa [stv, AbstractView.proxy_old, AbstractView.summarize]
                 using hcomm)
        · simp only [Option.get!_some]; exact hval
        · rw [hvp]
          exact pv_viewProof_of_commit pcall args.ca.crypto vcodec stv _ d c l'
              (by rw [hev]; exact hcr)
    · rcases pv_nextNodeLocal_vcsent pcall args.ca.crypto vcodec stv trv
          hs with h | ⟨h, -⟩ | h
      · exact Or.inl h
      · right; left
        cases l' with
        | message cr src msg ps =>
          simp only [AbstractView.NodeEarlySendOk, trv] at h
          simpa [stv, AbstractView.proxy_old, AbstractView.summarize]
              using h.2.1
        | timeout t => simp [AbstractView.NodeEarlySendOk, trv] at h
        | interrupt => simp [AbstractView.NodeEarlySendOk, trv] at h
      · right; right
        cases l' with
        | timeout t =>
          simp only [AbstractView.NodeFirstSendOk, AbstractView.TimeoutOk, trv]
              at h
          obtain ⟨⟨-, ht⟩, -, hlt, hv⟩ := h
          have hk := pv_nextNodeLocal_vproof_keep pcall args.ca.crypto
              vcodec stv trv hv
          rw [hk.1, hk.2]
          refine ⟨hv, ?_⟩
          have hvn : ¬ (stv.node.vproof.isNone = true) := by
            cases e : stv.node.vproof <;> simp_all
          simp only [hvn] at hlt
          have ht' : t ≤ args.stk.time := ht
          have htm : args.node.time ≤ args.stk.time := htime
          have : (if t > stv.node.time then t else stv.node.time) ≤
              args.stk.time := by split_ifs <;> assumption
          exact lt_of_lt_of_le hlt this
        | message cr src msg ps =>
          simp [AbstractView.NodeFirstSendOk, AbstractView.TimeoutOk, trv] at h
        | interrupt =>
           simp [AbstractView.NodeFirstSendOk, AbstractView.TimeoutOk, trv] at h

theorem pv_baseTransitionAt_ctx {K M C NN : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (dest : Nat) (c : JoinProgram.MapContext K C)
    (l : EnumeratedNetwork.LocalTransition NN) (k : K)
    (d' : Nat) (c' : C) (l' : EnumeratedNetwork.LocalTransition NN)
    (h : JoinNetwork.baseTransitionAt codec (.local_ dest c l) k =
        .local_ d' c' l') : d' = dest ∧ c' = c.kctx k := by
  unfold JoinNetwork.baseTransitionAt at h
  cases l <;> simp only at h <;> (repeat' split at h) <;>
                            (try simp only [reduceCtorEq] at h) <;>
    (injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩)

theorem pv_impl_context_kctx {M : Type} (codec : Codec.Bytes (View × M))
    (evt : Event) (qy : Query) (ctx : MultiviewAPI.Context) (view : View) :
    (MultiviewImplementation.context codec evt qy ctx).kctx view =
      { pp := MultiviewImplementation.preprepareContext qy view ctx,
        checkEarlierPrepareCertificate :=
          MultiviewImplementation.checkEarlierPrepareCertificateImpl
            qy view } := by
  unfold MultiviewImplementation.context
  cases evt
  all_goals (simp only; try split)
  all_goals rfl

theorem pv_baseV_ctx {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (dest : Nat)
    (ctx : MultiviewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (qy : Query) (view : View) (d : Nat) (c : ViewAPI.Context)
    (l' : EnumeratedNetwork.LocalTransition Nonce)
    (h : baseV' crypto codec (.local_ dest ctx l) qy view = .local_ d c l') :
    d = dest ∧
    c.pp.unseal_ = MultiviewImplementation.unsealImpl qy view ctx.unseal_ ∧
    c.pp.interrupt = MultiviewImplementation.interruptImpl qy view ctx ∧
    c.checkEarlierPrepareCertificate =
      MultiviewImplementation.checkEarlierPrepareCertificateImpl qy view := by
  simp only [baseV'] at h
  obtain ⟨hd, hc⟩ := pv_baseTransitionAt_ctx _ _ _ _ _ _ _ _ h
  rw [pv_impl_context_kctx] at hc
  subst hc
  exact ⟨hd, rfl, rfl, rfl⟩

theorem pv_composite_certificate_localization_view {P : Type}
    (pcall : AbstractView.PrivateCall P) (priv : P) (qy : Query)
    (epcertx : ValueCertificate → Option ViewValue) (view : View)
    (h1 : AbstractView.CheckCurrentPrepareCertificateLocalizes priv
      (qy.fn view).checkCurrentPrepareCertificate pcall.pcertx)
    (h2 : AbstractView.CheckPrepareCertificateLocalizes
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy view)
        epcertx) : AbstractView.CheckPrepareCertificateLocalizes
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy (view+1))
      (AbstractView.privateCertificateValue pcall.pcertx epcertx
          priv view) := by
  intro cert
  have e2 := h2 cert
  simp only [MultiviewImplementation.checkEarlierPrepareCertificateImpl,
    MultiviewImplementation.checkEarlierPrepareCertificateHelper] at e2 ⊢
  simp only [AbstractView.privateCertificateValue,
      AbstractView.privateCertificateValueHelper]
  rcases Nat.lt_trichotomy cert.view view with hv | hv | hv
  · have a1 : ¬ (cert.view ≥ view + 1) := Nat.not_le.mpr (Nat.lt_succ_of_lt hv)
    have a2 : ¬ (cert.view ≥ view) := Nat.not_le.mpr hv
    have a3 : ¬ (cert.view = view) := Nat.ne_of_lt hv
    simp only [a1, a2, a3, ite_false] at e2 ⊢
    exact e2
  · have a1 : ¬ (view ≥ view + 1) := Nat.not_succ_le_self view
    simp only [hv, ite_true]
    simp only [a1, ite_false]
    exact h1 cert
  · have a1 : cert.view ≥ view + 1 := hv
    have a2 : cert.view ≥ view := Nat.le_of_lt hv
    have a3 : ¬ (cert.view = view) := Nat.ne_of_gt hv
    simp only [a1, a2, a3, ite_false, ite_true] at e2 ⊢
    exact e2

theorem pv_unsealHelper2_facts (vres : Option (Option
        (ViewValue × ValueCertificate)))
    (pcert : Option (Option ValueCertificate)) (apc : ValueCertificate →
        Option ViewValue)
    (h : (pcert.isSome = true ↔ vres.isSome = true) ∧ (pcert.isSome = true →
        (pcert.get!.isNone = true → vres.get!.isNone = true) ∧
        (pcert.get!.isSome = true → vres.get!.isSome = true ∧
          vres.get!.get!.2 = pcert.get!.get! ∧
          (let ovres := if vres.get!.isNone = true then none else some
                                                                   vres.get!.get!.1
           ovres = apc pcert.get!.get!)))) :
    ((MultiviewImplementation.unsealHelper2 vres).isSome = true ↔
        pcert.isSome = true) ∧
    (pcert.isSome = true → pcert.get!.isNone = true →
      (MultiviewImplementation.unsealHelper2 vres).get!.1 = none) ∧
    (pcert.isSome = true → pcert.get!.isSome = true →
      some (MultiviewImplementation.unsealHelper2 vres).get!.1 =
        apc pcert.get!.get!) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun hs hn => ?_, fun hs hn => ?_⟩
  · rw [h1]; cases vres <;> simp [MultiviewImplementation.unsealHelper2]
  · have hv := h1.1 hs
    have hvn := (h2 hs).1 hn
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 hv
    simp only [Option.get!_some] at hvn
    simp [MultiviewImplementation.unsealHelper2, hvn]
  · have hv := h1.1 hs
    obtain ⟨hx, -, he⟩ := (h2 hs).2 hn
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 hv
    simp only [Option.get!_some] at hx he
    have hx' : x.isNone = false := by cases x <;> simp_all
    simp only [hx', Bool.false_eq_true, ite_false] at he
    rw [← he]
    simp [MultiviewImplementation.unsealHelper2, hx']

theorem pv_proxy_at {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (ex : ExtraState P) (view : View)
    (pcert : ValueCertificate) (h : Dafny.IMap.Mem ex pcert.view) :
    checkEarlierPrepareCertificateProxy pcall0 codec ex view pcert =
      if pcert.view ≥ view then none
      else (pcall0 (JoinProgram.codecAt codec pcert.view)).pcertx
        (Dafny.IMap.get ex pcert.view h).priv pcert := by
  have h' : (ex pcert.view).isSome = true := h
  have hm : Dafny.IMap.Mem (extraPrivs ex) pcert.view := by
    simp [Dafny.IMap.Mem, extraPrivs, h']
  simp only [checkEarlierPrepareCertificateProxy, hm,
      not_true_eq_false, dite_false]
  simp only [checkEarlierPrepareCertificateProxyPriv]
  congr 3
  simp [Dafny.IMap.get, extraPrivs]

theorem pv_checkPrepareCertificate_localization {M P Nonce : Type}
    (args : NextArgs M P Nonce) (view : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (qy : Query) (hqy : args.qy = some qy) :
    AbstractView.CheckPrepareCertificateLocalizes
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy view)
      (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
          args.st.extra view) := by
  intro cert
  obtain ⟨hm, -, -⟩ := h1.1 cert.view
  rw [pv_proxy_at _ _ _ _ _ hm]
  simp only [MultiviewImplementation.checkEarlierPrepareCertificateImpl,
    MultiviewImplementation.checkEarlierPrepareCertificateHelper]
  by_cases hv : cert.view ≥ view
  · simp only [hv, ite_true]; rfl
  · simp only [hv, ite_false]
    rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
    · have := h2.1; rw [hb, hqy] at this; simp at this
    · have hq := h2.2.1
      simp only [QueryValidityHelper, hb, hqy] at hq
      obtain ⟨h, hv'⟩ := hq cert.view
      exact hv'.2.2.2.1 cert

theorem pv_stk_dest (nodes : List (Option Node)) (dest : Nat) (view : View)
    (hd : dest < nodes.length) (hs : nodes[dest]!.isSome = true)
    (hv : ViewsInNodes nodes view) :
    dest < (ProofBuilder.nodesOverNat nodes view).length ∧
    (ProofBuilder.nodesOverNat nodes view)[dest]!.isSome = true ∧
    (ProofBuilder.nodesOverNat nodes view)[dest]!.get! =
      (nodes[dest]!.get! view).get! := by
  rw [mv_nodesOverNat_bang nodes view hv, mv_nodesOverNat_length]
  refine ⟨hd, ?_, ?_⟩
  · rcases e : nodes[dest]! with _ | m
    · rw [e] at hs; cases hs
    · rfl
  · rcases e : nodes[dest]! with _ | m
    · rw [e] at hs; cases hs
    · rfl

theorem pv_nextExtra_local_at {M P Nonce : Type} (args : NextArgs M P Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) (qy : Query)
    (hqy : args.qy = some qy)
    (hd : dest < args.st.nodes.length) (hs : args.st.nodes[dest]!.isSome = true)
    (view : View) (h0 : Dafny.IMap.Mem args.st.extra view)
    (hn : Dafny.IMap.Mem args.st.nodes[dest]!.get! view) :
    (next' args).extra view = some (nextExtraView'
      { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
                 args.codec, tr := args.tr,
                qy := qy },
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra view h0,
          ProofBuilder.nodesOverNat args.st.nodes view⟩,
        node := (args.st.nodes[dest]!.get! view).get!,
        view := view }) := by
  simp only [next', nextExtra', nextExtraHelper', hloc, hqy, hd, hs,
    and_self, ite_true, false_and, ite_false]
  rw [dite_eq_left_of_eq_true (eq_true ⟨h0, hn⟩)]

theorem pv_nextNodes_local {M P Nonce : Type} (args : NextArgs M P Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) (qy : Query)
    (hqy : args.qy = some qy) (hd : dest < args.st.nodes.length)
    (hs : args.st.nodes[dest]!.isSome = true) :
    (next' args).nodes = args.st.nodes.set dest
      (some (nextNodesHelper' args ctx qy args.st.nodes[dest]!.get!)) := by
  simp only [next', nextNodes', hloc, hqy, hd, hs, and_self, ite_true,
      false_and, ite_false]

theorem pv_nextNodes_helper_at {M P Nonce : Type} (args : NextArgs M P Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) (qy : Query)
    (hqy : args.qy = some qy)
    (hd : dest < args.st.nodes.length) (hs : args.st.nodes[dest]!.isSome = true)
    (view : View) (h0 : Dafny.IMap.Mem args.st.extra view)
    (hn : Dafny.IMap.Mem args.st.nodes[dest]!.get! view) :
    nextNodesHelper' args ctx qy args.st.nodes[dest]!.get! view =
      some (nextNodeView'
      { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
                 args.codec, tr := args.tr,
                qy := qy },
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra view h0,
          ProofBuilder.nodesOverNat args.st.nodes view⟩,
        node := (args.st.nodes[dest]!.get! view).get!,
        view := view }) := by
  simp only [nextNodesHelper', hloc, hqy, hd, hs, and_self, ite_true]
  rw [dite_eq_left_of_eq_true (eq_true ⟨h0, hn⟩)]

theorem pv_nodesOverNat_set (nodes : List (Option Node)) (dest : Nat) (x : Node)
    (view : View) (y : AbstractView.Node) (hx : x view = some y) :
    ProofBuilder.nodesOverNat (nodes.set dest (some x)) view =
      (ProofBuilder.nodesOverNat nodes view).set dest (some y) := by
  apply List.ext_getElem
  · simp [ProofBuilder.nodesOverNat]
  · intro i h1 h2
    simp only [ProofBuilder.nodesOverNat, Dafny.Seq.getElem_gen,
      Fin.getElem_fin, List.getElem_set]
    split_ifs with h
    · have hm : Dafny.IMap.Mem x view := by simp [Dafny.IMap.Mem, hx]
      simp only [hm, dite_true]
      rw [← Option.some_inj, ← Dafny.IMap.get_eq x view hm, hx]
    · rfl

theorem pv_next_local_view {M P Nonce : Type} (args : NextArgs M P Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) (qy : Query)
    (hqy : args.qy = some qy)
    (hd : dest < args.st.nodes.length) (hs : args.st.nodes[dest]!.isSome = true)
    (view : View) (h0 : Dafny.IMap.Mem args.st.extra view)
    (hn : Dafny.IMap.Mem args.st.nodes[dest]!.get! view) :
    let argsv : NextArgs' P M Nonce :=
      { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
                 args.codec, tr := args.tr,
                qy := qy },
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra view h0,
          ProofBuilder.nodesOverNat args.st.nodes view⟩,
        node := (args.st.nodes[dest]!.get! view).get!,
        view := view }
    (next' args).stable = args.st.stable ∧ (next' args).delay = args.st.delay ∧
    (next' args).time = args.st.time ∧
    (next' args).extra view = some (nextExtraView' argsv) ∧
    ProofBuilder.nodesOverNat (next' args).nodes view =
      (ProofBuilder.nodesOverNat args.st.nodes view).set dest
        (some (nextNodeView' argsv)) := by
  intro argsv
  have hst : next' args =
      { args.st with extra := nextExtra' args, nodes := nextNodes' args } := by
    simp only [next', hloc]; rfl
  refine ⟨by rw [hst], by rw [hst], by rw [hst], pv_nextExtra_local_at args dest
                                        ctx l hloc qy hqy hd hs
    view h0 hn, ?_⟩
  rw [pv_nextNodes_local args dest ctx l hloc qy hqy hd hs]
  exact pv_nodesOverNat_set _ _ _ _ _
      (pv_nextNodes_helper_at args dest ctx l hloc qy hqy hd hs view h0 hn)

theorem pv_next_other {M P Nonce : Type} (args : NextArgs M P Nonce)
    (hnl : ¬ ∃ (dest : Nat) (ctx : MultiviewAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
      (qy : Query), args.tr.base = .local_ dest ctx l ∧ args.qy = some qy ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    (next' args).nodes = args.st.nodes ∧ (next' args).delay = args.st.delay ∧
    args.st.time ≤ (next' args).time ∧
    ((next' args).extra = args.st.extra ∨ (next' args).extra =
        nextExtraGlobal args) := by
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · unfold next'
    rw [hb]
    split_ifs
    · exact ⟨rfl, rfl, le_refl _, Or.inl rfl⟩
    · cases g with
      | noop => exact ⟨rfl, rfl, le_refl _, Or.inl rfl⟩
      | stabilize => simp [nextExtra', hb]
      | tick => simp [nextExtra', hb]
  · have hst : next' args =
        { args.st with extra := nextExtra' args, nodes := nextNodes' args } :=
        by simp only [next', hb]; rfl
    have hc : nextExtra' args = args.st.extra ∧
        nextNodes' args = args.st.nodes := by
      rcases hq : args.qy with _ | q
      · simp [nextExtra', nextNodes', hb, hq]
      · have : ¬ (dest < args.st.nodes.length ∧
            args.st.nodes[dest]!.isSome = true) :=
          fun h => hnl ⟨dest, ctx, l, q, hb, hq, h⟩
        simp only [nextExtra', nextNodes', hb, hq, this, ite_false, and_self]
    rw [hst, hc.1, hc.2]
    exact ⟨rfl, rfl, le_refl _, Or.inl rfl⟩

theorem pv_extra_global_get {M P Nonce : Type} (args : NextArgs M P Nonce)
    (v : View) (hv : Dafny.IMap.Mem args.st.extra v) :
    ∃ hv' : Dafny.IMap.Mem (nextExtraGlobal args) v,
      Dafny.IMap.get (nextExtraGlobal args) v hv' =
        Dafny.IMap.get args.st.extra v hv := by
  have e :
      nextExtraGlobal args v = some (Dafny.IMap.get args.st.extra v hv) := by
    simp only [nextExtraGlobal]
    rw [dite_eq_left_of_eq_true (eq_true hv)]
  have hv' :
      Dafny.IMap.Mem (nextExtraGlobal args) v := by simp [Dafny.IMap.Mem, e]
  refine ⟨hv', ?_⟩
  have := Dafny.IMap.get_eq _ v hv'
  rw [e] at this
  exact (Option.some_inj.mp this).symm

theorem pv_priv_mono {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st)
    (v : View) (hv : Dafny.IMap.Mem args.st.extra v) :
    ∃ hv' : Dafny.IMap.Mem (next' args).extra v,
      ∀ cert, ((args.pcall0 (JoinProgram.codecAt args.codec v)).pcertx
          (Dafny.IMap.get args.st.extra v hv).priv cert).isSome = true →
        (args.pcall0 (JoinProgram.codecAt args.codec v)).pcertx
          (Dafny.IMap.get (next' args).extra v hv').priv cert =
        (args.pcall0 (JoinProgram.codecAt args.codec v)).pcertx
          (Dafny.IMap.get args.st.extra v hv).priv cert := by
  by_cases hL : ∃ (dest : Nat) (ctx : MultiviewAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
      (qy : Query), args.tr.base = .local_ dest ctx l ∧ args.qy = some qy ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨dest, ctx, l, qy, hloc, hqy, hd, hs⟩ := hL
    obtain ⟨-, hnv, -⟩ := h1 v
    have hn := hnv dest ⟨hd, hs⟩
    have e := pv_nextExtra_local_at args dest ctx l hloc qy hqy hd hs v hv hn
    have hv' :
        Dafny.IMap.Mem (next' args).extra v := by simp [Dafny.IMap.Mem, e]
    refine ⟨hv', fun cert hc => ?_⟩
    have hget := Dafny.IMap.get_eq _ v hv'
    rw [e] at hget
    rw [← Option.some_inj.mp hget]
    obtain ⟨d0, s0, -⟩ := pv_stk_dest args.st.nodes dest v hd hs hnv
    exact (pv_view_extra_facts
      { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
                 args.codec, tr := args.tr,
                qy := qy },
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra v hv,
          ProofBuilder.nodesOverNat args.st.nodes v⟩,
        node := (args.st.nodes[dest]!.get! v).get!,
        view := v } dest ctx l hloc d0 s0).2.2 cert hc
  · obtain ⟨-, -, -, he⟩ := pv_next_other args hL
    rcases he with he | he
    · have hv' : Dafny.IMap.Mem (next' args).extra v := by rw [he]; exact hv
      refine ⟨hv', fun cert _ => ?_⟩
      rw [Dafny.IMap.get_congr _ _ he v hv' hv]
    · obtain ⟨hg, eg⟩ := pv_extra_global_get args v hv
      have hv' : Dafny.IMap.Mem (next' args).extra v := by rw [he]; exact hg
      refine ⟨hv', fun cert _ => ?_⟩
      rw [Dafny.IMap.get_congr _ _ he v hv' hg, eg]

theorem pv_proxy_privs {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (ex ex' : ExtraState P)
    (view : View) (h : extraPrivs ex = extraPrivs ex') :
    checkEarlierPrepareCertificateProxy pcall0 codec ex view =
      checkEarlierPrepareCertificateProxy pcall0 codec ex' view :=
  congrArg (fun privs => fun (pcert : ValueCertificate) =>
    if h : ¬ Dafny.IMap.Mem privs pcert.view then none
    else checkEarlierPrepareCertificateProxyPriv pcall0 codec
      (Dafny.IMap.get privs pcert.view (not_not.mp h)) view pcert) h

theorem pv_semi_nodes_bang {M P : Type} (codec : Codec.Bytes (View × M))
    (st : State P) (i : Nat) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]! =
      st.nodes[i]!.map (interpretNode codec st i) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.semiInterpretNodes] using hi),
      getElem!_pos st.nodes i hi]
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    rcases st.nodes[i] with _ | m <;> rfl
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.semiInterpretNodes] using hi),
      getElem!_neg st.nodes i hi]
    rfl

theorem committableView_stable_alternate {P M Nonce : Type}
    (args : NextArgs M P Nonce) (cview : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (h4 : CommittableView args.st.nodes cview) (h5 : args.qy.isSome = true) :
    CommittableView (next args).nodes cview := by
  rw [simplify_next' args h1.1 h2] at h3 ⊢
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h5
  have hv := h2.1.2 h5
  rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩
  · rw [hb] at hv; exact hv.elim
  · rw [hb] at hv
    obtain ⟨hd, hs⟩ := hv
    obtain ⟨h0, hn0, -⟩ := h1.1 cview
    have hm0 := hn0 dest ⟨hd, hs⟩
    rw [convert_committableView _ _ hn0] at h4
    rw [convert_committableView _ _ (h3.1 cview).2.1]
    obtain ⟨-, -, -, -, eno⟩ :=
        pv_next_local_view args dest ctx l hb q hq hd hs cview h0 hm0
    rw [eno]
    obtain ⟨d0, s0, n0⟩ := pv_stk_dest args.st.nodes dest cview hd hs hn0
    exact pv_committableView_stable
      { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
                 args.codec, tr := args.tr,
                qy := q },
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra cview h0,
          ProofBuilder.nodesOverNat args.st.nodes cview⟩,
        node := (args.st.nodes[dest]!.get! cview).get!,
        view := cview } h4 dest ctx l hb d0 s0 n0.symm

theorem pv_nodeAt_view (nodes : List (Option Node)) (view : View)
    (hv : ViewsInNodes nodes view) (i : Nat) (hs : nodes[i]!.isSome = true) :
    (ProofBuilder.nodesOverNat nodes view)[i]! =
      some ((nodes[i]!.get! view).get!) := by
  rw [mv_nodesOverNat_bang nodes view hv]
  rcases e : nodes[i]! with _ | m
  · rw [e] at hs; cases hs
  · rfl

theorem pv_nextNodes_shape {M P Nonce : Type} (args : NextArgs M P Nonce) :
    (next' args).nodes.length = args.st.nodes.length ∧
    ∀ i : Nat, ((next' args).nodes[i]! : Option Node).isSome =
      (args.st.nodes[i]! : Option Node).isSome := by
  by_cases hL : ∃ (dest : Nat) (ctx : MultiviewAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
      (qy : Query), args.tr.base = .local_ dest ctx l ∧ args.qy = some qy ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨dest, ctx, l, qy, hloc, hqy, hd, hs⟩ := hL
    rw [pv_nextNodes_local args dest ctx l hloc qy hqy hd hs]
    refine ⟨by simp, fun i => ?_⟩
    simp only [List.getElem!_set_option]
    split_ifs with h
    · rw [← h.1, hs]; rfl
    · rfl
  · obtain ⟨eno, -⟩ := pv_next_other args hL
    rw [eno]
    exact ⟨rfl, fun _ => rfl⟩

theorem all_nodes_next_committed {M P Nonce : Type} (args : NextArgs M P Nonce)
    (view : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (h6 : AllNodesCommitted args.st.nodes view) :
    AllNodesCommitted (next args).nodes view := by
  rw [simplify_next' args h1.1 h2] at h3 ⊢
  intro id ⟨hid, hs⟩
  obtain ⟨h0', hn0', -⟩ := h3.1 view
  refine ⟨hn0' id ⟨hid, hs⟩, ?_⟩
  have e' := pv_nodeAt_view _ view hn0' id hs
  obtain ⟨h0, hn0, -⟩ := h1.1 view
  have hlen : id < args.st.nodes.length := by
    rw [← (pv_nextNodes_shape args).1]; exact hid
  have hsS : args.st.nodes[id]!.isSome = true := by
    rw [← (pv_nextNodes_shape args).2 id]; exact hs
  have hold := h6 id ⟨hlen, hsS⟩
  by_cases hL : ∃ (dest : Nat) (ctx : MultiviewAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
      (qy : Query), args.tr.base = .local_ dest ctx l ∧ args.qy = some qy ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨dest, ctx, l, qy, hloc, hqy, hd, hs0⟩ := hL
    have hm0 := hn0 dest ⟨hd, hs0⟩
    obtain ⟨-, -, -, eex, eno⟩ :=
        pv_next_local_view args dest ctx l hloc qy hqy hd hs0 view h0 hm0
    set argsv : NextArgs' P M Nonce :=
      { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
                 args.codec, tr := args.tr,
                qy := qy },
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra view h0,
          ProofBuilder.nodesOverNat args.st.nodes view⟩,
        node := (args.st.nodes[dest]!.get! view).get!,
        view := view } with hargsv
    obtain ⟨d0, s0, n0⟩ := pv_stk_dest args.st.nodes dest view hd hs0 hn0
    rw [eno, List.getElem!_set_option] at e'
    split_ifs at e' with hdi
    · obtain ⟨rfl, -⟩ := hdi
      rw [← Option.some_inj.mp e']
      have htime : argsv.node.time ≤ argsv.stk.time := by
        have := ((h1.2.2.2 view h0 (h1.1 (view+1)).1).1.2.2.2.2.2.2 dest
            ⟨d0, s0⟩).2.2.1
        rwa [n0] at this
      obtain ⟨-, -, hcc, -⟩ :=
          pv_view_node_facts argsv dest ctx l hloc d0 s0 htime
      rcases hcc with e | ⟨hc, -⟩
      · rw [e]; exact hold.2
      · exact hc
    · rw [pv_nodeAt_view _ view hn0 id hsS] at e'
      rw [← Option.some_inj.mp e']
      exact hold.2
  · obtain ⟨eno, -⟩ := pv_next_other args hL
    have := hold.2
    simpa [eno] using this

theorem view_checkEarlierPrepareCertificateMonotonic {M P Nonce : Type}
    (args : NextArgs M P Nonce) (view : View)
    (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : Invar' args.pcall0 args.codec (next' args)) :
    let st := args.st
    let pcall0 := args.pcall0
    let codec := args.codec
    let epcertx :=
      checkEarlierPrepareCertificateProxy pcall0 codec st.extra view
    let epcertx' := checkEarlierPrepareCertificateProxy pcall0 codec
      (next' args).extra view
    AbstractView.CheckEarlierPrepareCertificateMonotonic epcertx epcertx' := by
  have _ := h2
  dsimp only
  intro pcert hs
  obtain ⟨hm, -, -⟩ := h1.1 pcert.view
  obtain ⟨hm', hmono⟩ := pv_priv_mono args h1.1 pcert.view hm
  simp only [pv_proxy_at _ _ _ _ _ hm, pv_proxy_at _ _ _ _ _ hm'] at hs ⊢
  split_ifs at hs ⊢ with hv
  · rfl
  · exact hmono pcert hs

theorem pv_view_extra_priv_rel {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true) :
    (nextExtraView' args).priv = args.stk.extra.priv ∨
    AbstractView.CheckCertificateMonotonic
      (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec
      args.view)) args.stk.extra.priv (nextExtraView' args).priv := by
  rcases hb : baseV' args.ca.crypto args.ca.codec args.ca.tr.base
      args.ca.qy args.view with
    g | ⟨d, c, l'⟩
  · left; rw [(pv_view_global args dest ctx l hloc h2 h3 g hb).2]
  · obtain ⟨-, -, he⟩ := pv_view_local args dest ctx l hloc h2 h3 d c l' hb
    rw [he]
    rcases (pv_nextExtra_fields _ _ _ _ _ _).2.2 with e | ⟨hv, e⟩
    · exact Or.inl e
    · right; rw [e]; exact hv

theorem pv_priv_rel {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st)
    (v : View) (hv : Dafny.IMap.Mem args.st.extra v) :
    ∃ hv' : Dafny.IMap.Mem (next' args).extra v,
      (Dafny.IMap.get (next' args).extra v hv').priv =
        (Dafny.IMap.get args.st.extra v hv).priv ∨
      AbstractView.CheckCertificateMonotonic
        (args.pcall0 (JoinProgram.codecAt args.codec v))
        (Dafny.IMap.get args.st.extra v hv).priv
          (Dafny.IMap.get (next' args).extra v hv').priv := by
  by_cases hL : ∃ (dest : Nat) (ctx : MultiviewAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
      (qy : Query), args.tr.base = .local_ dest ctx l ∧ args.qy = some qy ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨dest, ctx, l, qy, hloc, hqy, hd, hs⟩ := hL
    obtain ⟨-, hnv, -⟩ := h1 v
    have hn := hnv dest ⟨hd, hs⟩
    have e := pv_nextExtra_local_at args dest ctx l hloc qy hqy hd hs v hv hn
    have hv' :
        Dafny.IMap.Mem (next' args).extra v := by simp [Dafny.IMap.Mem, e]
    refine ⟨hv', ?_⟩
    have hget := Dafny.IMap.get_eq _ v hv'
    rw [e] at hget
    rw [← Option.some_inj.mp hget]
    obtain ⟨d0, s0, -⟩ := pv_stk_dest args.st.nodes dest v hd hs hnv
    exact pv_view_extra_priv_rel
      { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
                 args.codec, tr := args.tr,
                qy := qy },
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra v hv,
          ProofBuilder.nodesOverNat args.st.nodes v⟩,
        node := (args.st.nodes[dest]!.get! v).get!,
        view := v } dest ctx l hloc d0 s0
  · obtain ⟨-, -, -, he⟩ := pv_next_other args hL
    rcases he with he | he
    · have hv' : Dafny.IMap.Mem (next' args).extra v := by rw [he]; exact hv
      exact ⟨hv', Or.inl (by rw [Dafny.IMap.get_congr _ _ he v hv' hv])⟩
    · obtain ⟨hg, eg⟩ := pv_extra_global_get args v hv
      have hv' : Dafny.IMap.Mem (next' args).extra v := by rw [he]; exact hg
      exact ⟨hv', Or.inl (by rw [Dafny.IMap.get_congr _ _ he v hv' hg, eg])⟩

theorem pv_queryValid_at {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h2 : QueryValidity args) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) (qy : Query)
    (hqy : args.qy = some qy)
    (view : View) (h : Dafny.IMap.Mem args.st.extra view) :
    AbstractView.QueryValidHelper
      (args.pcall0 (JoinProgram.codecAt args.codec view)) args.crypto
      (JoinProgram.codecAt args.codec view)
      ⟨args.st.stable, args.st.delay, args.st.time,
        Dafny.IMap.get args.st.extra view h,
        ProofBuilder.nodesOverNat args.st.nodes view⟩ dest
      (JoinProgram.eventFor view args.codec.dec
          (EnumeratedNetwork.transitionEvent args.crypto args.tr.base)) (qy.fn view) := by
  have hq := h2.2.1
  simp only [QueryValidityHelper, hloc, hqy] at hq
  obtain ⟨h', hv⟩ := hq view
  rw [hloc]
  exact hv

theorem view_checkViewChangeCertificateMonotonic {M P Nonce : Type}
    (args : NextArgs M P Nonce) (view : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next' args))
    (h4 : match args.tr.base, args.qy with
      | .local_ dest _ _, some _ =>
        dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
      | _, _ => False) :
    let pcall0 := args.pcall0
    let codec := args.codec
    let st := args.st
    let st' := next' args
    let vcodec0 := JoinProgram.codecAt codec view
    ∃ h : Dafny.IMap.Mem st.extra view,
    ∃ h' : Dafny.IMap.Mem st'.extra view,
      AbstractView.CheckViewChangeCertificateMonotonic (pcall0 vcodec0).vcertx
        (Dafny.IMap.get st.extra view h).priv
          (Dafny.IMap.get st'.extra view h').priv := by
  have _ := h3
  dsimp only
  obtain ⟨h, -, -⟩ := h1.1 view
  obtain ⟨h', hrel⟩ := pv_priv_rel args h1.1 view h
  refine ⟨h, h', fun epc epc' vproof ⟨hm, hs⟩ => ?_⟩
  rcases hrel with e | hcm
  · rw [e]
    rcases hb : args.tr.base with g | ⟨dest, ctx, l⟩ <;> rcases hq : args.qy with _ | q <;>
      simp only [hb, hq] at h4
    exact ((pv_queryValid_at args h2 dest ctx l hb q hq view h).2.2.2.2.1 epc
      epc' _ vproof hm hs).symm
  · exact hcm.2 epc epc' vproof ⟨hm, hs⟩

theorem view_checkPrepareCertificateMonotonic {M P Nonce : Type}
    (args : NextArgs M P Nonce) (pview : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next' args))
    (h4 : match args.tr.base, args.qy with
      | .local_ dest _ _, some _ =>
        dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
      | _, _ => False) :
    let st := args.st
    let vcodecp := JoinProgram.codecAt args.codec pview
    ∃ hp : Dafny.IMap.Mem st.extra pview,
    ∃ hp' : Dafny.IMap.Mem (next' args).extra pview,
      AbstractView.CheckPrepareCertificateMonotonic (args.pcall0 vcodecp).pcertx
        (Dafny.IMap.get st.extra pview hp).priv
          (Dafny.IMap.get (next' args).extra pview hp').priv := by
  have _ := h2; have _ := h3; have _ := h4
  dsimp only
  obtain ⟨h, -, -⟩ := h1.1 pview
  obtain ⟨h', hrel⟩ := pv_priv_rel args h1.1 pview h
  refine ⟨h, h', fun cert _ => ?_⟩
  rcases hrel with e | hcm
  · rw [e]
  · exact hcm.1 cert ‹_›

theorem pv_nextNodeLocal_vcsent_keep {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) (h : st.node.vcsent = true) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).vcsent = true ∧
    (AbstractView.nextNodeLocal pcall crypto codec st tr).pcert =
      st.node.pcert := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | local_ d c l =>
    cases l <;> simp [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      apply_ite AbstractView.Node.vcsent, apply_ite AbstractView.Node.pcert, h,
      AbstractView.NodeEarlySendOk, AbstractView.NodeFirstSendOk]
  | global g => simp [AbstractView.nextNodeLocal, h, AbstractView.TimeoutOk]

theorem pv_view_vcsent_keep {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (h : args.node.vcsent = true) : (nextNodeView' args).vcsent = true ∧
      (nextNodeView' args).pcert = args.node.pcert := by
  simp only [nextNodeView']
  split
  · exact pv_nextNodeLocal_vcsent_keep _ _ _ _ _ h
  · exact ⟨h, rfl⟩

theorem pv_sendFresh_bang (nodes : List (Option AbstractView.Node))
    (pcert : Option ValueCertificate) (i : Nat) (hi : i < nodes.length) :
    (AbstractView.sendFreshPartition nodes pcert)[i]! =
      (nodes[i]!.isSome && nodes[i]!.get!.vcsent &&
        decide (AbstractView.SendFresh nodes[i]!.get!.pcert pcert)) := by
  rw [getElem!_pos _ i (by simpa [AbstractView.sendFreshPartition] using hi),
    getElem!_pos nodes i hi]
  simp [AbstractView.sendFreshPartition]

theorem view_sendFreshPartition_monotonic {M P Nonce : Type}
    (args : NextArgs M P Nonce) (view : View) (pcert : Option ValueCertificate)
    (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : Invar' args.pcall0 args.codec (next' args)) :
    let nodes0 := ProofBuilder.nodesOverNat args.st.nodes view
    let nodes0' := ProofBuilder.nodesOverNat (next' args).nodes view
    let fpart := AbstractView.sendFreshPartition nodes0 pcert
    let fpart' := AbstractView.sendFreshPartition nodes0' pcert
    Partition.sub_ fpart fpart' = true := by
  have _ := h2
  dsimp only
  have hlen := (pv_nextNodes_shape args).1
  rw [Partition.sub_iff]
  refine ⟨by simp
              [AbstractView.sendFreshPartition, mv_nodesOverNat_length, hlen],
    fun i hi hi' hf => ?_⟩
  have hil : i < args.st.nodes.length := by
    simpa [AbstractView.sendFreshPartition, mv_nodesOverNat_length] using hi
  rw [← getElem!_pos _ i hi] at hf
  rw [← getElem!_pos _ i hi']
  rw [pv_sendFresh_bang _ _ i (by rw [mv_nodesOverNat_length]; exact hil)] at hf
  rw [pv_sendFresh_bang _ _ i (by rw [mv_nodesOverNat_length, hlen]; exact hil)]
  by_cases hL : ∃ (dest : Nat) (ctx : MultiviewAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
      (qy : Query), args.tr.base = .local_ dest ctx l ∧ args.qy = some qy ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨dest, ctx, l, qy, hloc, hqy, hd, hs0⟩ := hL
    obtain ⟨h0, hn0, -⟩ := h1.1 view
    have hm0 := hn0 dest ⟨hd, hs0⟩
    obtain ⟨-, -, -, -, eno⟩ :=
        pv_next_local_view args dest ctx l hloc qy hqy hd hs0 view h0 hm0
    obtain ⟨d0, s0, n0⟩ := pv_stk_dest args.st.nodes dest view hd hs0 hn0
    rw [eno, List.getElem!_set_option]
    split_ifs with hdi
    · obtain ⟨rfl, -⟩ := hdi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf ⊢
      rw [n0] at hf
      obtain ⟨⟨-, hv⟩, hsf⟩ := hf
      obtain ⟨k1, k2⟩ := pv_view_vcsent_keep
        { ca := { pcall0 := args.pcall0, crypto := args.crypto,
                   codec := args.codec,
                  tr := args.tr, qy := qy },
          stk := ⟨args.st.stable, args.st.delay, args.st.time,
            Dafny.IMap.get args.st.extra view h0,
            ProofBuilder.nodesOverNat args.st.nodes view⟩,
          node := (args.st.nodes[dest]!.get! view).get!,
          view := view } hv
      simp only [Option.isSome_some, Option.get!_some, true_and]
      exact ⟨k1, by rw [k2]; exact hsf⟩
    · exact hf
  · obtain ⟨eno, -⟩ := pv_next_other args hL
    rw [eno]; exact hf

theorem pv_composite_certificate_transport {P : Type}
    (pcall : AbstractView.PrivateCall P) (priv priv' : P) (epcertx epcertx' :
      ValueCertificate → Option ViewValue) (view : View) (vproof : ViewProof)
    (h1 : AbstractView.PrivateViewProofCheckMonotonic pcall.vcertx)
    (h2 : epcertx = epcertx' ∨
      AbstractView.CheckEarlierPrepareCertificateMonotonic epcertx epcertx')
    (h3 : priv = priv' ∨ AbstractView.CheckCertificateMonotonic
        pcall priv priv') :
    let apc := AbstractView.privateCertificateValue pcall.pcertx
      epcertx priv view
    let apc' := AbstractView.privateCertificateValue pcall.pcertx
      epcertx' priv' view
    AbstractView.CheckEarlierPrepareCertificateMonotonic apc apc' ∧
    ((pcall.vcertx priv apc vproof).isSome = true →
      pcall.vcertx priv apc vproof = pcall.vcertx priv' apc' vproof) := by
  intro apc apc'
  have hm : AbstractView.CheckEarlierPrepareCertificateMonotonic apc apc' := by
    intro cert hc
    simp only [apc, apc', AbstractView.privateCertificateValue,
      AbstractView.privateCertificateValueHelper] at hc ⊢
    split_ifs at hc ⊢
    · rcases h3 with e | hcm
      · rw [e]
      · exact (hcm.1 cert hc).symm
    · rcases h2 with e | hmo
      · rw [e]
      · exact hmo cert hc
  refine ⟨hm, fun hs => ?_⟩
  have e1 := h1 apc apc' priv vproof hm hs
  rw [← e1]
  rcases h3 with e | hcm
  · rw [e]
  · exact hcm.2 apc' apc' vproof ⟨fun _ _ => rfl, by rw [e1]; exact hs⟩

theorem pv_send_keep {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (v : View) (hv : Dafny.IMap.Mem args.st.extra v)
    (hs : (Dafny.IMap.get args.st.extra v hv).send.isSome = true) :
    ∃ hv' : Dafny.IMap.Mem (next' args).extra v,
      (Dafny.IMap.get (next' args).extra v hv').send =
        (Dafny.IMap.get args.st.extra v hv).send := by
  by_cases hL : ∃ (dest : Nat) (ctx : MultiviewAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
      (qy : Query), args.tr.base = .local_ dest ctx l ∧ args.qy = some qy ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨dest, ctx, l, qy, hloc, hqy, hd, hs0⟩ := hL
    obtain ⟨-, hnv, -⟩ := h1 v
    have hn := hnv dest ⟨hd, hs0⟩
    have e := pv_nextExtra_local_at args dest ctx l hloc qy hqy hd hs0 v hv hn
    have hv' :
        Dafny.IMap.Mem (next' args).extra v := by simp [Dafny.IMap.Mem, e]
    refine ⟨hv', ?_⟩
    have hget := Dafny.IMap.get_eq _ v hv'
    rw [e] at hget
    rw [← Option.some_inj.mp hget]
    obtain ⟨d0, s0, -⟩ := pv_stk_dest args.st.nodes dest v hd hs0 hnv
    exact (pv_view_extra_facts
      { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
                 args.codec, tr := args.tr,
                qy := qy },
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra v hv,
          ProofBuilder.nodesOverNat args.st.nodes v⟩,
        node := (args.st.nodes[dest]!.get! v).get!,
        view := v } dest ctx l hloc d0 s0).2.1 hs
  · obtain ⟨-, -, -, he⟩ := pv_next_other args hL
    rcases he with he | he
    · have hv' : Dafny.IMap.Mem (next' args).extra v := by rw [he]; exact hv
      exact ⟨hv', by rw [Dafny.IMap.get_congr _ _ he v hv' hv]⟩
    · obtain ⟨hg, eg⟩ := pv_extra_global_get args v hv
      have hv' : Dafny.IMap.Mem (next' args).extra v := by rw [he]; exact hg
      exact ⟨hv', by rw [Dafny.IMap.get_congr _ _ he v hv' hg, eg]⟩

theorem pv_priv_of_extraPrivs {P : Type} (ex ex' : ExtraState P)
    (h : extraPrivs ex = extraPrivs ex') (v : View) (hv : Dafny.IMap.Mem ex v)
    (hv' : Dafny.IMap.Mem ex' v) :
    (Dafny.IMap.get ex v hv).priv = (Dafny.IMap.get ex' v hv').priv := by
  have := congrFun h v
  unfold extraPrivs at this
  rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true
      (eq_true hv')] at this
  exact Option.some_inj.mp this

theorem pv_extraPrivs_global {M P Nonce : Type} (args : NextArgs M P Nonce) :
    extraPrivs (nextExtraGlobal args) = extraPrivs args.st.extra := by
  funext v
  unfold extraPrivs
  by_cases hv : Dafny.IMap.Mem args.st.extra v
  · obtain ⟨hg, eg⟩ := pv_extra_global_get args v hv
    rw [dite_eq_left_of_eq_true (eq_true hg), dite_eq_left_of_eq_true
        (eq_true hv), eg]
  · have hg : ¬ Dafny.IMap.Mem (nextExtraGlobal args) v := by
      simp only [Dafny.IMap.Mem, nextExtraGlobal] at hv ⊢
      simp [hv]
    simp only [hv, hg, dite_false]

theorem pv_spi_step {P M : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (ex ex' : ExtraState P) (nodes nodes' : List (Option Node))
    (v0 : View) (vproof : ViewProof) (hall' : ∀ v, Dafny.IMap.Mem ex' v)
    (hpriv : ∀ v (hv : Dafny.IMap.Mem ex v) (hv' : Dafny.IMap.Mem ex' v) cert,
      ((pcall0 (JoinProgram.codecAt codec v)).pcertx
        (Dafny.IMap.get ex v hv).priv cert).isSome = true →
      (pcall0 (JoinProgram.codecAt codec v)).pcertx
        (Dafny.IMap.get ex' v hv').priv cert =
        (pcall0 (JoinProgram.codecAt codec v)).pcertx
          (Dafny.IMap.get ex v hv).priv cert)
    (hsend : ∀ v (hv : Dafny.IMap.Mem ex v) (hv' : Dafny.IMap.Mem ex' v),
      (Dafny.IMap.get ex v hv).send.isSome = true →
      (Dafny.IMap.get ex' v hv').send = (Dafny.IMap.get ex v hv).send)
    (hres : ∀ (h0 : Dafny.IMap.Mem ex v0) (h0' : Dafny.IMap.Mem ex' v0),
      ((pcall0 (JoinProgram.codecAt codec v0)).vcertx
        (Dafny.IMap.get ex v0 h0).priv (AbstractView.privateCertificateValue
          (pcall0 (JoinProgram.codecAt codec v0)).pcertx
          (checkEarlierPrepareCertificateProxy pcall0 codec ex v0)
          (Dafny.IMap.get ex v0 h0).priv v0) vproof).isSome = true →
      (pcall0 (JoinProgram.codecAt codec v0)).vcertx
        (Dafny.IMap.get ex' v0 h0').priv (AbstractView.privateCertificateValue
          (pcall0 (JoinProgram.codecAt codec v0)).pcertx
          (checkEarlierPrepareCertificateProxy pcall0 codec ex' v0)
          (Dafny.IMap.get ex' v0 h0').priv v0) vproof =
      (pcall0 (JoinProgram.codecAt codec v0)).vcertx
        (Dafny.IMap.get ex v0 h0).priv (AbstractView.privateCertificateValue
          (pcall0 (JoinProgram.codecAt codec v0)).pcertx
          (checkEarlierPrepareCertificateProxy pcall0 codec ex v0)
          (Dafny.IMap.get ex v0 h0).priv v0) vproof)
    (hfresh : ∀ pc, AbstractView.NodesSendsFresh
      (ProofBuilder.nodesOverNat nodes v0) pc →
      AbstractView.NodesSendsFresh (ProofBuilder.nodesOverNat nodes' v0) pc)
    (h : SendProvenanceInvar pcall0 codec ex nodes v0 vproof) :
    SendProvenanceInvar pcall0 codec ex' nodes' v0 vproof := by
  obtain ⟨h0, h1, hp, hS⟩ := h
  refine ⟨hall' v0, hall' (v0+1), ?_⟩
  dsimp only [SendProvenanceInvarViewState] at hp hS ⊢
  have hr := hres h0 (hall' v0) hS.2.1
  rw [hr]
  revert hp hS
  generalize (pcall0 (JoinProgram.codecAt codec v0)).vcertx
    (Dafny.IMap.get ex v0 h0).priv
    (AbstractView.privateCertificateValue
      (pcall0 (JoinProgram.codecAt codec v0)).pcertx
      (checkEarlierPrepareCertificateProxy pcall0 codec ex v0)
        (Dafny.IMap.get ex v0 h0).priv
      v0) vproof = r
  intro hp hS
  obtain ⟨hs1, hrs, hfr, hsm, hnn⟩ := hS
  have e1 := hsend (v0+1) h1 (hall' (v0+1)) hs1
  rw [e1]
  rcases r with _ | _ | pc
  · simp at hrs
  · refine ⟨hall' v0, hs1, rfl, hfresh _ hfr, fun hc => by simp at hc, hnn⟩
  · simp only [Option.isSome_some, Option.get!_some, true_and, ite_true]
        at hp hsm ⊢
    refine ⟨hall' pc.view, hs1, hfresh _ hfr, fun _ => ?_,
        fun hc => by simp at hc⟩
    obtain ⟨a, b, c, d, e⟩ := hsm trivial
    have ev := hpriv pc.view hp (hall' pc.view) pc a
    have es := hsend pc.view hp (hall' pc.view) d
    refine
        ⟨by rw [ev]; exact a,
             b, by rw [ev]; exact c, by rw [es]; exact d, by rw [es]; exact e⟩

theorem nextSend_provenance_invar_already_sent {M P Nonce : Type}
    (args : NextArgs M P Nonce) (view : View)
    (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : Invar' args.pcall0 args.codec (next' args)) (h3 : QueryValidity args)
    (h4 : AllSendProvenanceInvar args.pcall0 args.codec args.st) (h6 : view > 0)
    (h7 : Dafny.IMap.Mem args.st.extra view)
    (h8 : Dafny.IMap.Mem (next' args).extra view)
    (h9 : (Dafny.IMap.get args.st.extra view h7).send.isSome = true)
    (h10 : (Dafny.IMap.get (next' args).extra view h8).send.isSome = true) :
    let view_1 : View := view-1
    ∃ vproof : ViewProof,
      SendProvenanceInvar args.pcall0 args.codec (next' args).extra
        (next' args).nodes view_1 vproof := by
  have _ := h8; have _ := h10
  obtain ⟨vproof, hpi⟩ := h4 view h6 h7 h9
  refine ⟨vproof, pv_spi_step _ _ _ _ _ _ _ _ (fun v => (h2.1 v).1)
    (fun v hv _ cert hc => (pv_priv_mono args h1.1 v hv).2 cert hc)
    (fun v hv _ hs => (pv_send_keep args h1.1 v hv hs).2)
      (fun h0 h0' hres => ?_)
    (fun pc hfr => ?_) hpi⟩
  · have hmono :=
        view_checkEarlierPrepareCertificateMonotonic args (view - 1) h1 h2
    obtain ⟨_, hrel⟩ := pv_priv_rel args h1.1 (view - 1) h0
    by_cases hL : ∃ (dest : Nat) (ctx : MultiviewAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce)
        (qy : Query), args.tr.base = .local_ dest ctx l ∧ args.qy = some qy ∧
        dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
    · obtain ⟨dest, ctx, l, qy, hloc, hqy, -, -⟩ := hL
      have hqv := (pv_queryValid_at args h3 dest ctx l hloc qy hqy
          (view - 1) h0).2.2.2.2.1
      exact ((pv_composite_certificate_transport _ _ _ _ _ (view - 1) vproof
        hqv (Or.inr hmono) (hrel.imp Eq.symm id)).2 hres).symm
    · obtain ⟨-, -, -, he⟩ := pv_next_other args hL
      have hEP : extraPrivs (next' args).extra = extraPrivs args.st.extra := by
        rcases he with e | e
        · rw [e]
        · rw [e, pv_extraPrivs_global]
      rw [pv_proxy_privs _ _ _ _ (view - 1) hEP, pv_priv_of_extraPrivs _ _ hEP
          (view - 1) h0' h0]
  · have hsh : AbstractView.seqHonest
        (ProofBuilder.nodesOverNat (next' args).nodes (view - 1)) =
        AbstractView.seqHonest
          (ProofBuilder.nodesOverNat args.st.nodes (view - 1)) := by
      rw [mv_seqHonest_over_nat _ _ (h2.1 (view - 1)).2.1,
        mv_seqHonest_over_nat _ _ (h1.1 (view - 1)).2.1]
      apply List.ext_getElem
      · simp [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes,
            (pv_nextNodes_shape args).1]
      · intro i hi hi'
        have hil : i < args.st.nodes.length := by
          simpa [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes] using hi'
        have := (pv_nextNodes_shape args).2 i
        rw [getElem!_pos _ i (by rw [(pv_nextNodes_shape args).1]; exact hil),
          getElem!_pos _ i hil] at this
        simp [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes, this]
    simp only [AbstractView.NodesSendsFresh] at hfr ⊢
    rw [hsh]
    exact Quorum.majority_monotonic _ _ _ (Partition.less_eq _ _
      (view_sendFreshPartition_monotonic args (view - 1) _ h1 h2)) hfr

theorem establish_checkEarlierPrepareCertificateEval {M P Nonce : Type}
    (args : NextArgs M P Nonce) (view0 pview : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h4 : dest < args.st.nodes.length) (h5 : args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy) :
    ∃ h0 : Dafny.IMap.Mem args.st.extra view0,
    ∃ hp : Dafny.IMap.Mem args.st.extra pview,
    Dafny.IMap.Mem args.st.nodes[dest]!.get! view0 ∧
    Dafny.IMap.Mem args.st.nodes[dest]!.get! pview ∧
    (let pcall0 := args.pcall0
      let codec := args.codec
      let st := args.st

      let epcertx :=
          checkEarlierPrepareCertificateProxy pcall0 codec st.extra view0

      let cargs : ConstantArgs P M Nonce :=
        { pcall0 := args.pcall0,
          crypto := args.crypto,
          codec := args.codec,
          tr := args.tr,
          qy := qy }
      let args0' : NextArgs' P M Nonce :=
        { ca := cargs,
          stk :=
            ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view0 h0,
            ProofBuilder.nodesOverNat args.st.nodes view0⟩,
          node := (st.nodes[dest]!.get! view0).get!,
          view := view0 }
      let argsp' : NextArgs' P M Nonce :=
        { ca := cargs,
          stk :=
            ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra pview hp,
            ProofBuilder.nodesOverNat args.st.nodes pview⟩,
          node := (st.nodes[dest]!.get! pview).get!,
          view := pview }
      CheckEarlierPrepareCertificateEval cargs.pcall0 cargs.codec epcertx
        argsp'.stk.extra.priv args0'.view pview) := by
  have _ := h2; have _ := hloc; have _ := hqy
  obtain ⟨h0, hn0, -⟩ := h1.1 view0
  obtain ⟨hp, hnp, -⟩ := h1.1 pview
  refine ⟨h0, hp, hn0 dest ⟨h4, h5⟩, hnp dest ⟨h4, h5⟩, ?_⟩
  dsimp only
  intro pcert
  dsimp only
  rintro ⟨hs, hv⟩
  subst hv
  rw [pv_proxy_at _ _ _ _ _ hp] at hs ⊢
  by_cases hge : pcert.view ≥ view0
  · simp [hge] at hs
  · simp only [hge, ite_false]
    exact ⟨Nat.le_of_lt (Nat.lt_of_not_le hge), trivial⟩

theorem establish_provenancePrecondition {M P Nonce : Type}
    (args : NextArgs M P Nonce) (view0 pview : View)
    (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : Invar' args.pcall0 args.codec (next' args)) (h3 : QueryValidity args)
    (qy : Query) (hqy : args.qy = some qy)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h7 : args.st.nodes[dest]!.isSome = true) :
    ∃ h0 : Dafny.IMap.Mem args.st.extra view0,
    ∃ h1 : Dafny.IMap.Mem args.st.extra (view0+1),
    ∃ hp : Dafny.IMap.Mem args.st.extra pview,
    Dafny.IMap.Mem args.st.nodes[dest]!.get! view0 ∧
    Dafny.IMap.Mem args.st.nodes[dest]!.get! (view0+1) ∧
    Dafny.IMap.Mem args.st.nodes[dest]!.get! pview ∧
    (let pcall0 := args.pcall0
      let codec := args.codec
      let st := args.st
      let st' := next' args

      let cargs : ConstantArgs P M Nonce :=
        { pcall0 := args.pcall0,
          crypto := args.crypto,
          codec := args.codec,
          tr := args.tr,
          qy := qy }

      let view1 : View := view0+1

      let args0' : NextArgs' P M Nonce :=
        { ca := cargs,
          stk :=
            ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view0 h0,
            ProofBuilder.nodesOverNat args.st.nodes view0⟩,
          node := (st.nodes[dest]!.get! view0).get!,
          view := view0 }
      let args1' : NextArgs' P M Nonce :=
        { ca := cargs,
          stk :=
            ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view1 h1,
            ProofBuilder.nodesOverNat args.st.nodes view1⟩,
          node := (st.nodes[dest]!.get! view1).get!,
          view := view1 }
      let argsp' : NextArgs' P M Nonce :=
        { ca := cargs,
          stk :=
            ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra pview hp,
            ProofBuilder.nodesOverNat args.st.nodes pview⟩,
          node := (st.nodes[dest]!.get! pview).get!,
          view := pview }

      let epcertx :=
          checkEarlierPrepareCertificateProxy pcall0 codec st.extra view0
      let epcertx' :=
          checkEarlierPrepareCertificateProxy pcall0 codec st'.extra view0

      ProvenancePrecondition cargs args0' args1' argsp' epcertx epcertx') := by
  have hd : dest < args.st.nodes.length := by
    by_contra hc; rw [getElem!_neg args.st.nodes dest hc] at h7; cases h7
  obtain ⟨h0, hn0, -⟩ := h1.1 view0
  obtain ⟨h1x, hn1, -⟩ := h1.1 (view0+1)
  obtain ⟨hp, hnp, -⟩ := h1.1 pview
  have m0 := hn0 dest ⟨hd, h7⟩
  have m1 := hn1 dest ⟨hd, h7⟩
  have mp := hnp dest ⟨hd, h7⟩
  refine ⟨h0, h1x, hp, m0, m1, mp, ?_⟩
  obtain ⟨d0, s0, n0⟩ := pv_stk_dest args.st.nodes dest view0 hd h7 hn0
  obtain ⟨d1, s1, n1⟩ := pv_stk_dest args.st.nodes dest (view0+1) hd h7 hn1
  obtain ⟨dp, sp, np⟩ := pv_stk_dest args.st.nodes dest pview hd h7 hnp
  have e0 := pv_nextExtra_local_at args dest ctx l hloc qy hqy hd h7 view0 h0 m0
  have ep := pv_nextExtra_local_at args dest ctx l hloc qy hqy hd h7 pview hp mp
  obtain ⟨h0', -, -⟩ := h2.1 view0
  obtain ⟨hp', -, -⟩ := h2.1 pview
  have g0 := Dafny.IMap.get_eq _ view0 h0'
  rw [e0] at g0
  have gp := Dafny.IMap.get_eq _ pview hp'
  rw [ep] at gp
  have hvc := view_checkViewChangeCertificateMonotonic args view0 h1 h3 h2
    (by rw [hloc, hqy]; exact ⟨hd, h7⟩)
  obtain ⟨_, _, hvc⟩ := hvc
  have hpc := view_checkPrepareCertificateMonotonic args pview h1 h3 h2
    (by rw [hloc, hqy]; exact ⟨hd, h7⟩)
  obtain ⟨_, _, hpc⟩ := hpc
  rw [← Option.some_inj.mp g0] at hvc
  rw [← Option.some_inj.mp gp] at hpc
  dsimp only
  simp only [ProvenancePrecondition, hloc]
  have q0 := pv_queryValid_at args h3 dest ctx l hloc qy hqy view0 h0
  have q1 := pv_queryValid_at args h3 dest ctx l hloc qy hqy (view0+1) h1x
  have qp := pv_queryValid_at args h3 dest ctx l hloc qy hqy pview hp
  rw [hloc] at q0 q1 qp
  refine ⟨Nat.succ_pos _, trivial, trivial, trivial, trivial, trivial, d0, s0,
    n0, d1, s1, n1, dp, sp, np, fun hv => ?_, ?_, q0, q1, qp,
    view_checkEarlierPrepareCertificateMonotonic args view0 h1 h2, hvc, hpc,
    pv_checkPrepareCertificate_localization args view0 h1 h3 qy hqy,
    (establish_checkEarlierPrepareCertificateEval args view0 pview h1 h3 dest
      ctx l hloc hd h7 qy hqy).2.2.2.2⟩
  · subst hv; rfl
  · simp only [Nat.add_sub_cancel]
    exact (h1.2.2.2 view0 h0 h1x).1

theorem pv_fresh_set {P M Nonce : Type}
    (args : NextArgs' P M Nonce) (dest : Nat)
    (hd : dest < args.stk.nodes.length)
    (hs : args.stk.nodes[dest]!.isSome = true)
    (hn : args.stk.nodes[dest]!.get! = args.node) (pc : Option ValueCertificate)
    (h : AbstractView.NodesSendsFresh args.stk.nodes pc) :
    AbstractView.NodesSendsFresh
      (args.stk.nodes.set dest (some (nextNodeView' args))) pc := by
  have hsh : AbstractView.seqHonest
      (args.stk.nodes.set dest (some (nextNodeView' args))) =
      AbstractView.seqHonest args.stk.nodes := by
    apply List.ext_getElem
    · simp [AbstractView.seqHonest, EnumeratedNetwork.honestNodes]
    · intro i hi hi'
      simp only [AbstractView.seqHonest, EnumeratedNetwork.honestNodes,
        List.getElem_set, List.getElem_map]
      split_ifs with he
      · subst he; rw [← getElem!_pos args.stk.nodes dest hd, hs]; rfl
      · rfl
  simp only [AbstractView.NodesSendsFresh] at h ⊢
  rw [hsh]
  refine Quorum.majority_monotonic _ _ _ (Partition.less_eq _ _ ?_) h
  rw [Partition.sub_iff]
  refine ⟨by simp [AbstractView.sendFreshPartition], fun i hi hi' hf => ?_⟩
  have hil : i < args.stk.nodes.length := by
    simpa [AbstractView.sendFreshPartition] using hi
  rw [← getElem!_pos _ i hi, pv_sendFresh_bang _ _ i hil] at hf
  rw [← getElem!_pos _ i hi', pv_sendFresh_bang _ _ i (by simpa using hil),
      List.getElem!_set_option]
  split_ifs with hdi
  · obtain ⟨rfl, -⟩ := hdi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf ⊢
    rw [hn] at hf
    obtain ⟨⟨-, hv⟩, hsf⟩ := hf
    obtain ⟨k1, k2⟩ := pv_view_vcsent_keep args hv
    simp only [Option.isSome_some, Option.get!_some, true_and]
    exact ⟨k1, by rw [k2]; exact hsf⟩
  · exact hf

theorem pv_spivs_tail {M P Nonce : Type} (cargs : ConstantArgs P M Nonce)
    (args0 args1 argsp : NextArgs' P M Nonce) (epcertx epcertx' :
      ValueCertificate → Option ViewValue) (vproof : ViewProof)
    (h3 : ProvenancePrecondition cargs args0 args1 argsp epcertx epcertx')
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : cargs.tr.base = .local_ dest ctx l) (v : ViewValue)
    (hs1 : (nextExtraView' args1).send.isSome = true)
    (hv1 : (nextExtraView' args1).send.get!.1 = v)
    (hres : (cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).vcertx
        args0.stk.extra.priv (AbstractView.privateCertificateValue
          (cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).pcertx
            epcertx args0.stk.extra.priv args0.view) vproof =
      (cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).vcertx
        (nextExtraView' args0).priv (AbstractView.privateCertificateValue
          (cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).pcertx
            epcertx' (nextExtraView' args0).priv args0.view) vproof)
    (hsome : ((cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).vcertx
        args0.stk.extra.priv (AbstractView.privateCertificateValue
          (cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).pcertx
            epcertx args0.stk.extra.priv args0.view) vproof).isSome = true)
    (hfresh : AbstractView.NodesSendsFresh args0.stk.nodes
      ((cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).vcertx
        args0.stk.extra.priv (AbstractView.privateCertificateValue
          (cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).pcertx
            epcertx args0.stk.extra.priv args0.view) vproof).get!)
    (hnone : ((cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).vcertx
        args0.stk.extra.priv (AbstractView.privateCertificateValue
          (cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).pcertx
            epcertx
          args0.stk.extra.priv args0.view) vproof).get!.isNone = true →
            v.isNone = true)
    (hval : ((cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).vcertx
        args0.stk.extra.priv (AbstractView.privateCertificateValue
          (cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).pcertx
            epcertx
          args0.stk.extra.priv args0.view) vproof).get!.isSome = true →
      AbstractView.privateCertificateValue
          (cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).pcertx
            epcertx args0.stk.extra.priv args0.view
        ((cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).vcertx
          args0.stk.extra.priv (AbstractView.privateCertificateValue
            (cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).pcertx
              epcertx
            args0.stk.extra.priv args0.view) vproof).get!.get! = some v) :
    (let res :=
        (cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).vcertx
        args0.stk.extra.priv (AbstractView.privateCertificateValue
          (cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).pcertx
            epcertx
          args0.stk.extra.priv args0.view) vproof
     argsp.view = (if res.isSome = true ∧ res.get!.isSome = true then res.get!.get!.view
        else args0.view)) →
    SendProvenanceInvarViewState cargs.pcall0 cargs.codec epcertx'
      (nextExtraView' args0) (nextExtraView' args1) (nextExtraView' argsp)
      (args0.stk.nodes.set dest (some (nextNodeView' args0)))
        args0.view vproof := by
  obtain ⟨-, hc1, hc0, hcp, -, -, hm⟩ := h3
  rw [hloc] at hm
  obtain ⟨d0, s0, n0, -, -, -, dp, sp, np, heq, -, hq0, -, hqp, -, -,
      hpc, -, heval⟩ := hm
  have hlocp :
      argsp.ca.tr.base = .local_ dest ctx l := by rw [← hcp]; exact hloc
  have hloc0 :
      args0.ca.tr.base = .local_ dest ctx l := by rw [← hc0]; exact hloc
  intro hpv
  simp only [SendProvenanceInvarViewState]
  rw [← hres]
  refine ⟨hs1, hsome, ?_, fun hc => ?_, fun hn => by rw [hv1]; exact hnone hn⟩
  · have :=
        pv_fresh_set args0 dest d0 s0 n0 _ (by rw [hc0] at hfresh; exact hfresh)
    rw [hc0]; exact this
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
    rw [hx] at hc hval hpv ⊢
    simp only [Option.get!_some] at hc hval hpv ⊢
    obtain ⟨pc, rfl⟩ := Option.isSome_iff_exists.1 hc
    simp only [Option.get!_some, Option.isSome_some, and_self, ite_true]
        at hval hpv ⊢
    have hv := hval trivial
    have hpre : (cargs.pcall0 (JoinProgram.codecAt cargs.codec pc.view)).pcertx
        argsp.stk.extra.priv pc = some v ∧ pc.view ≤ args0.view := by
      simp only [AbstractView.privateCertificateValue,
        AbstractView.privateCertificateValueHelper] at hv
      by_cases hvv : pc.view = args0.view
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hvv)] at hv
        have e := heq (hvv.symm.trans hpv.symm)
        rw [← e, hvv]
        exact ⟨hv, le_refl _⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hvv)] at hv
        obtain ⟨a, b⟩ := heval pc ⟨by rw [hv]; rfl, hpv.symm⟩
        exact ⟨b ▸ hv, a⟩
    rw [hpv] at hpc hqp
    have hmono := hpc pc (by rw [hpre.1]; rfl)
    have hvv' : (cargs.pcall0 (JoinProgram.codecAt cargs.codec pc.view)).pcertx
        (nextExtraView' argsp).priv pc = some v := by rw [← hmono]; exact hpre.1
    have hcur := hqp.2.2.2.1 pc
    have hsec := hqp.2.2.1 pc (by rw [hcur, hpre.1]; rfl)
    have hsend := hsec.2
    rw [hcur, hpre.1] at hsend
    have hes : argsp.stk.extra.send.isSome = true ∧
        argsp.stk.extra.send.get!.1 = v := by
      cases e : argsp.stk.extra.send with
      | none => rw [e] at hsend; simp at hsend
      | some y => rw [e] at hsend; simp at hsend; exact ⟨rfl, hsend.symm⟩
    have es := (pv_view_extra_facts argsp dest ctx l hlocp dp sp).2.1 hes.1
    rw [hvv', es, hv1]
    exact ⟨rfl, hpre.2, rfl, hes.1, hes.2⟩

theorem nextSend_provenance_invarHelper_receive {M P Nonce : Type}
    (cargs : ConstantArgs P M Nonce) (args0 args1 argsp : NextArgs' P M Nonce)
    (epcertx epcertx' : ValueCertificate → Option ViewValue)
    (vproof : ViewProof) (h1 : args1.stk.extra.send.isNone = true)
    (h2 : (nextExtraView' args1).send.isSome = true)
    (h3 : ProvenancePrecondition cargs args0 args1 argsp epcertx epcertx')
    (bdest : Nat) (bctx : ViewAPI.Context) (bl : EnumeratedNetwork.LocalTransition Nonce)
    (hb : baseV' cargs.crypto cargs.codec cargs.tr.base cargs.qy args1.view =
        .local_ bdest bctx bl) (h5 :
      let ex1' := nextExtraView' args1
      let res := bctx.pp.unseal_ vproof ()
      res.isSome = true ∧
      res.get!.1 = ex1'.send.get!.1) :
    ∃ (dest1 : Nat) (ctx1 : MultiviewAPI.Context)
      (l1 : EnumeratedNetwork.LocalTransition Nonce),
    args1.ca.tr.base = .local_ dest1 ctx1 l1 ∧
    dest1 < args0.stk.nodes.length ∧

    (let view0 : View := args0.view
      let ex0' := nextExtraView' args0
      let apc := AbstractView.privateCertificateValue
        (args1.ca.pcall0 (JoinProgram.codecAt args1.ca.codec view0)).pcertx
        epcertx args0.stk.extra.priv view0
      let apc' := AbstractView.privateCertificateValue
        (args1.ca.pcall0 (JoinProgram.codecAt args1.ca.codec view0)).pcertx
        epcertx' ex0'.priv view0
      let res :=
        (args1.ca.pcall0 (JoinProgram.codecAt args1.ca.codec view0)).vcertx
        args0.stk.extra.priv apc vproof
      let res' :=
        (args1.ca.pcall0 (JoinProgram.codecAt args1.ca.codec view0)).vcertx
        ex0'.priv apc' vproof
      res = res') ∧

    (let view0 : View := args0.view
      let ex0' := nextExtraView' args0
      let ex1' := nextExtraView' args1
      let exp' := nextExtraView' argsp

      let nodes0' := args0.stk.nodes.set dest1 (some (nextNodeView' args0))
      let apc := AbstractView.privateCertificateValue
        (args1.ca.pcall0 (JoinProgram.codecAt args1.ca.codec view0)).pcertx
        epcertx args0.stk.extra.priv view0
      let res :=
        (args1.ca.pcall0 (JoinProgram.codecAt args1.ca.codec view0)).vcertx
        args0.stk.extra.priv apc vproof
      let pview := if res.isSome = true ∧ res.get!.isSome = true then res.get!.get!.view
        else view0

      argsp.view = pview
      →
      SendProvenanceInvarViewState cargs.pcall0 cargs.codec epcertx' ex0' ex1'
        exp' nodes0' view0 vproof) := by
  have _ := h1
  have h3' := h3
  obtain ⟨hpos, hc1, hc0, hcp, hv01, -, hm⟩ := h3'
  rcases hcb : cargs.tr.base with g | ⟨dest, ctx, l⟩
  · rw [hcb] at hm; exact hm.elim
  rw [hcb] at hm
  obtain ⟨d0, s0, n0, -, -, -, -, -, -, -, hvsi, hq0, -, -, hmono, -, -,
      hlocz, -⟩ := hm
  rw [← hc1]
  refine ⟨dest, ctx, l, hcb, d0, ?_⟩
  have hloc0 : args0.ca.tr.base = .local_ dest ctx l := by rw [← hc0]; exact hcb
  have hview : args1.view = args0.view + 1 := hv01.symm
  have hpview : args0.stk.extra.params.view = args0.view := by
    have := hvsi.1; rw [hview, Nat.add_sub_cancel] at this; exact this
  rw [hcb] at hb
  obtain ⟨-, hu, -, -⟩ := pv_baseV_ctx _ _ _ _ _ _ _ _ _ _ hb
  have hun : bctx.pp.unseal_ vproof () = MultiviewImplementation.unsealHelper2
      ((cargs.qy.fn args0.view).checkReceivedNewViewMessage
        (MultiviewImplementation.checkEarlierPrepareCertificateImpl cargs.qy
            (args0.view+1))
        vproof ()) := by
    rw [hu, hview]
    simp [MultiviewImplementation.unsealImpl,
      MultiviewImplementation.unsealImplNonzero,
      MultiviewImplementation.unsealImplHelper]
  have hrecv := hq0.2.1
  have hlz := hrecv.1 epcertx
    (MultiviewImplementation.checkEarlierPrepareCertificateImpl cargs.qy
        (args0.view+1)) vproof
  rw [hpview] at hlz
  have hcl := pv_composite_certificate_localization_view
    (cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view))
      args0.stk.extra.priv cargs.qy
    epcertx args0.view hq0.2.2.2.1 hlocz
  obtain ⟨f1, f2, f3⟩ := pv_unsealHelper2_facts _ _ _ (hlz hcl)
  obtain ⟨hr1, hr2⟩ := h5
  rw [hun] at hr1 hr2
  have hsome := f1.1 hr1
  have hpr := pv_view_extra_priv_rel args0 dest ctx l hloc0 d0 s0
  rw [← hc0] at hpr
  have hres := (pv_composite_certificate_transport _ _ _ _ _ args0.view
    vproof hq0.2.2.2.2.1 (Or.inr hmono) (hpr.imp Eq.symm id)).2 hsome
  refine ⟨hres, pv_spivs_tail cargs args0 args1 argsp epcertx epcertx' vproof
    h3 dest ctx l hcb
    _ h2 rfl hres hsome ?_ ?_ ?_⟩
  · have := hrecv.2 vproof (AbstractView.privateCertificateValue
      (cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).pcertx epcertx
      args0.stk.extra.priv args0.view)
    exact this hsome
  · intro hn
    rw [← hr2, f2 hsome hn]; rfl
  · intro hs
    rw [← f3 hsome hs, hr2]

theorem pv_baseV_next_interrupt {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (dest : Nat)
    (ctx : MultiviewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (qy : Query) (view0 : View) (msg : Runtime.Message)
    (sigs : List Signature) (h : JoinProgram.eventFor view0 codec.dec
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) = .message msg sigs)
    (d : Nat) (c : ViewAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (hb : baseV' crypto codec (.local_ dest ctx l) qy (view0+1) =
        .local_ d c l') : l' = .interrupt := by
  cases l with
  | interrupt => simp [EnumeratedNetwork.transitionEvent, JoinProgram.eventFor] at h
  | timeout t => simp [EnumeratedNetwork.transitionEvent, JoinProgram.eventFor] at h
  | message cr src m ps =>
    simp only [EnumeratedNetwork.transitionEvent, JoinProgram.eventFor] at h
    split at h
    next ov hdec =>
      split_ifs at h with hv
      simp only [baseV', JoinNetwork.baseTransitionAt,
        MultiviewImplementation.context,
        EnumeratedNetwork.transitionEvent, hdec, JoinProgram.setOf_, Dafny.Seq.set_] at hb
      rw [hv] at hb
      have hlen : [view0, view0 + 1].length =
          (List.toFinset [view0, view0 + 1]).card := by
        rw [List.toFinset_card_of_nodup (by simp)]
      have hne : ¬ view0 = view0 + 1 := (Nat.succ_ne_self _).symm
      simp only [hlen, hne, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false, or_true] at hb
      injection hb with _ _ e
      exact e.symm
    · simp at h

theorem pv_view_send_interrupt {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true) (d : Nat) (c : ViewAPI.Context)
    (hb : baseV' args.ca.crypto args.ca.codec args.ca.tr.base
      args.ca.qy args.view =
      .local_ d c .interrupt) (hs0 : args.stk.extra.send.isNone = true)
    (hs : (nextExtraView' args).send.isSome = true)
    (val : ViewValue) (pay : ViewProof) (ocert : Option ValueCertificate)
    (hi : c.pp.interrupt () = .send val pay ocert) :
    (nextExtraView' args).send = some (val, some pay) := by
  obtain ⟨-, -, he⟩ :=
      pv_view_local args dest ctx l hloc h2 h3 d c .interrupt hb
  rw [he] at hs ⊢
  have hs0' : args.stk.extra.send = none := Option.isNone_iff_eq_none.mp hs0
  simp only [AbstractView.nextExtra, AbstractView.nextSend,
    AbstractView.proxy_old, hs0',
    Option.isSome_none, Bool.false_eq_true, ite_false,
    AbstractView.MaliciousSendTransitionOk] at hs ⊢
  split_ifs at hs ⊢ with h1 h2
  · simp only [hi]
  · simp at hs
  · simp at hs

theorem nextSend_provenance_invarHelper_send {M P Nonce : Type}
    (cargs : ConstantArgs P M Nonce) (args0 args1 argsp : NextArgs' P M Nonce)
    (epcertx epcertx' : ValueCertificate → Option ViewValue)
    (h1 : args1.stk.extra.send.isNone = true)
    (h2 : (nextExtraView' args1).send.isSome = true)
    (h3 : ProvenancePrecondition cargs args0 args1 argsp epcertx epcertx')
    (bdest : Nat) (bctx : ViewAPI.Context) (bl : EnumeratedNetwork.LocalTransition Nonce)
    (hb : baseV' cargs.crypto cargs.codec cargs.tr.base cargs.qy args1.view =
        .local_ bdest bctx bl) (sval : ViewValue) (spay : ViewProof)
    (socert : Option ValueCertificate)
    (hsend : bctx.pp.interrupt () = .send sval spay socert) :
    ∃ (dest1 : Nat) (ctx1 : MultiviewAPI.Context)
    (l1 : EnumeratedNetwork.LocalTransition Nonce),
    args1.ca.tr.base = .local_ dest1 ctx1 l1 ∧ dest1 < args0.stk.nodes.length ∧

    (let view0 : View := args0.view
      let ex0' := nextExtraView' args0
      let vproof := spay
      let apc := AbstractView.privateCertificateValue
        (args1.ca.pcall0 (JoinProgram.codecAt args1.ca.codec view0)).pcertx
        epcertx args0.stk.extra.priv view0
      let apc' := AbstractView.privateCertificateValue
        (args1.ca.pcall0 (JoinProgram.codecAt args1.ca.codec view0)).pcertx
        epcertx' ex0'.priv view0
      let res :=
        (args1.ca.pcall0 (JoinProgram.codecAt args1.ca.codec view0)).vcertx
        args0.stk.extra.priv apc vproof
      let res' :=
        (args1.ca.pcall0 (JoinProgram.codecAt args1.ca.codec view0)).vcertx
        ex0'.priv apc' vproof
      res = res') ∧

    (let view0 : View := args0.view
      let ex0' := nextExtraView' args0
      let ex1' := nextExtraView' args1
      let exp' := nextExtraView' argsp

      let nodes0' := args0.stk.nodes.set dest1 (some (nextNodeView' args0))
      let vproof := spay
      let apc := AbstractView.privateCertificateValue
        (args1.ca.pcall0 (JoinProgram.codecAt args1.ca.codec view0)).pcertx
        epcertx args0.stk.extra.priv view0
      let res :=
        (args1.ca.pcall0 (JoinProgram.codecAt args1.ca.codec view0)).vcertx
        args0.stk.extra.priv apc vproof
      let pview := if res.isSome = true ∧ res.get!.isSome = true then res.get!.get!.view
        else view0

      argsp.view = pview
      →
      SendProvenanceInvarViewState cargs.pcall0 cargs.codec epcertx' ex0' ex1'
        exp' nodes0' view0 vproof) := by
  have h3' := h3
  obtain ⟨hpos, hc1, hc0, hcp, hv01, -, hm⟩ := h3'
  rcases hcb : cargs.tr.base with g | ⟨dest, ctx, l⟩
  · rw [hcb] at hm; exact hm.elim
  rw [hcb] at hm
  obtain ⟨d0, s0, n0, d1, s1, -, -, -, -, -, hvsi, hq0, -, -, hmono, -, -,
      hlocz, -⟩ := hm
  rw [← hc1]
  refine ⟨dest, ctx, l, hcb, d0, ?_⟩
  have hloc0 : args0.ca.tr.base = .local_ dest ctx l := by rw [← hc0]; exact hcb
  have hloc1 : args1.ca.tr.base = .local_ dest ctx l := by rw [← hc1]; exact hcb
  have hview : args1.view = args0.view + 1 := hv01.symm
  have hpview : args0.stk.extra.params.view = args0.view := by
    have := hvsi.1; rw [hview, Nat.add_sub_cancel] at this; exact this
  have hb' := hb
  rw [hcb] at hb'
  obtain ⟨-, -, hi, -⟩ := pv_baseV_ctx _ _ _ _ _ _ _ _ _ _ hb'
  set nowS := (cargs.qy.fn args0.view).checkSendableNewViewMessage
    (MultiviewImplementation.checkEarlierPrepareCertificateImpl
        cargs.qy args0.view)
    (ViewAPI.checkViewProof
        (MultiviewImplementation.unsealImpl cargs.qy args0.view ctx.unseal_))
    () with hnowS
  have hint : bctx.pp.interrupt () = if nowS.isSome = true then
      PreprepareAPI.InterruptR.send nowS.get!.1 nowS.get!.2.2 nowS.get!.2.1
      else PreprepareAPI.InterruptR.noop := by
    rw [hi, hview]
    unfold MultiviewImplementation.interruptImpl
    simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false]
    rfl
  rw [hint] at hsend
  have hns : nowS.isSome = true := by
    by_contra hc
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hsend
    cases hsend
  rw [ite_eq_left_of_eq_true _ _ (eq_true hns)] at hsend
  injection hsend with esv espay
  have hcs := (hq0.1 _ (honestNode_iff_get!.2 ⟨d0, s0, rfl⟩)).2.2.2
    (MultiviewImplementation.checkEarlierPrepareCertificateImpl
        cargs.qy args0.view)
    (MultiviewImplementation.unsealImpl cargs.qy args0.view ctx.unseal_) epcertx
  obtain ⟨-, hmatch⟩ := hcs
  have hm := hmatch hns
  rcases hev : JoinProgram.eventFor args0.view cargs.codec.dec
    (EnumeratedNetwork.transitionEvent cargs.crypto (.local_ dest ctx l)) with
      _ | t | ⟨msg, sigs⟩
  · rw [hev] at hm; exact hm.elim
  · rw [hev] at hm; exact hm.elim
  rw [hev] at hm
  obtain ⟨-, -, -, hcons⟩ := hm
  rw [hview, Nat.add_sub_cancel] at hvsi
  rw [hpview] at hcons
  have hcons' := hvsi.2.2.2.2.1
  rw [hpview] at hcons'
  obtain ⟨hpc1, -, -, hnone', hsome'⟩ := hcons ⟨hlocz, hcons'⟩
  rw [espay] at hpc1 hnone' hsome'
  have hbl : bl = .interrupt := by
    rw [hview] at hb'
    exact pv_baseV_next_interrupt _ _ _ _ _ _ _ _ _ hev _ _ _ hb'
  subst hbl
  have hb1 : baseV' args1.ca.crypto args1.ca.codec args1.ca.tr.base
      args1.ca.qy args1.view =
      .local_ bdest bctx .interrupt := by rw [← hc1]; exact hb
  have hsendI := pv_view_send_interrupt args1 dest ctx l hloc1 d1 s1 bdest bctx
    hb1 h1 h2 _ _ _
    (by rw [hint, ite_eq_left_of_eq_true _ _ (eq_true hns), esv, espay])
  have hpr := pv_view_extra_priv_rel args0 dest ctx l hloc0 d0 s0
  rw [← hc0] at hpr
  have hres :=
    (pv_composite_certificate_transport _ _ _ _ _ args0.view spay hq0.2.2.2.2.1
    (Or.inr hmono) (hpr.imp Eq.symm id)).2 hpc1
  refine ⟨hres, pv_spivs_tail cargs args0 args1 argsp epcertx epcertx' spay
    h3 dest ctx l hcb sval h2 (by rw [hsendI]; rfl) hres hpc1 ?_ ?_ ?_⟩
  · exact hq0.2.1.2 spay _ hpc1
  · intro hn; rw [← esv]; exact hnone' hn
  · intro hs; rw [← (hsome' hs).2, esv]

theorem pv_view_new_send_cases {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (hs0 : args.stk.extra.send.isNone = true)
    (hs : (nextExtraView' args).send.isSome = true) :
    ∃ (d : Nat) (c : ViewAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce),
      baseV' args.ca.crypto args.ca.codec args.ca.tr.base args.ca.qy args.view =
        .local_ d c l' ∧
      ((∃ val pay ocert, c.pp.interrupt () = .send val pay ocert) ∨
       (∃ vproof, (c.pp.unseal_ vproof ()).isSome = true ∧
         (c.pp.unseal_ vproof ()).get!.1 =
           (nextExtraView' args).send.get!.1)) := by
  rcases hb : baseV' args.ca.crypto args.ca.codec args.ca.tr.base
      args.ca.qy args.view with
    g | ⟨d, c, l'⟩
  · rw [(pv_view_global args dest ctx l hloc h2 h3 g hb).2,
      Option.isNone_iff_eq_none.mp hs0] at hs
    cases hs
  · refine ⟨d, c, l', rfl, ?_⟩
    cases hi : c.pp.interrupt () with
    | send val pay ocert => exact Or.inl ⟨val, pay, ocert, rfl⟩
    | noop =>
      right
      obtain ⟨-, -, he⟩ := pv_view_local args dest ctx l hloc h2 h3 d c l' hb
      rw [he] at hs ⊢
      have hs0' : args.stk.extra.send = none := Option.isNone_iff_eq_none.mp hs0
      simp only [AbstractView.nextExtra, AbstractView.nextSend,
        AbstractView.proxy_old, hs0',
        Option.isSome_none, Bool.false_eq_true, ite_false] at hs ⊢
      split_ifs at hs ⊢ with g1 g2 g3
      · exfalso
        simp only [AbstractView.HonestSendTransitionOk] at g2
        cases l' <;> simp_all
      · cases l' with
        | message cr src msg ps =>
          simp only [AbstractView.MaliciousSendTransitionOk] at g3
          exact ⟨_, g3.2.2.2, rfl⟩
        | timeout t => simp [AbstractView.MaliciousSendTransitionOk] at g3
        | interrupt => simp [AbstractView.MaliciousSendTransitionOk] at g3
      · simp at hs
      · simp at hs

theorem pv_get_some {K V : Type} (m : K → Option V) (k : K) (x : V)
    (e : m k = some x) (h : Dafny.IMap.Mem m k) : Dafny.IMap.get m k h = x := by
  have := Dafny.IMap.get_eq m k h
  rw [e] at this
  exact (Option.some_inj.mp this).symm

theorem pv_spi_assemble {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : Invar' args.pcall0 args.codec (next' args))
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) (qy : Query)
    (hqy : args.qy = some qy)
    (hd : dest < args.st.nodes.length) (hs : args.st.nodes[dest]!.isSome = true)
    (v : View) (vproof : ViewProof) (h0 : Dafny.IMap.Mem args.st.extra v)
    (h0' : Dafny.IMap.Mem args.st.extra (v+1))
    (Hres : (args.pcall0 (JoinProgram.codecAt args.codec v)).vcertx
        (Dafny.IMap.get args.st.extra v h0).priv
          (AbstractView.privateCertificateValue
          (args.pcall0 (JoinProgram.codecAt args.codec v)).pcertx
          (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
              args.st.extra v)
          (Dafny.IMap.get args.st.extra v h0).priv v) vproof =
      (args.pcall0 (JoinProgram.codecAt args.codec v)).vcertx (nextExtraView'
          { ca := { pcall0 := args.pcall0, crypto := args.crypto,
                     codec := args.codec,
                    tr := args.tr, qy := qy },
            stk := ⟨args.st.stable, args.st.delay, args.st.time,
              Dafny.IMap.get args.st.extra v h0, ProofBuilder.nodesOverNat
                args.st.nodes v⟩,
            node := (args.st.nodes[dest]!.get! v).get!,
            view := v }).priv (AbstractView.privateCertificateValue
          (args.pcall0 (JoinProgram.codecAt args.codec v)).pcertx
          (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
              (next' args).extra v)
          (nextExtraView'
            { ca := { pcall0 := args.pcall0, crypto := args.crypto,
                       codec := args.codec,
                      tr := args.tr, qy := qy },
              stk := ⟨args.st.stable, args.st.delay, args.st.time,
                Dafny.IMap.get args.st.extra v h0, ProofBuilder.nodesOverNat
                  args.st.nodes v⟩,
              node := (args.st.nodes[dest]!.get! v).get!,
              view := v }).priv v) vproof)
    (HS : ∀ res, res = (args.pcall0 (JoinProgram.codecAt args.codec v)).vcertx
          (Dafny.IMap.get args.st.extra v h0).priv
            (AbstractView.privateCertificateValue
            (args.pcall0 (JoinProgram.codecAt args.codec v)).pcertx
            (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
                args.st.extra v)
            (Dafny.IMap.get args.st.extra v h0).priv v) vproof →
      ∀ pv (hp : Dafny.IMap.Mem args.st.extra pv),
      pv = (if res.isSome = true ∧ res.get!.isSome =
          true then res.get!.get!.view else v) →
      SendProvenanceInvarViewState args.pcall0 args.codec
        (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
            (next' args).extra v)
        (nextExtraView'
          { ca := { pcall0 := args.pcall0, crypto := args.crypto,
                     codec := args.codec,
                    tr := args.tr, qy := qy },
            stk := ⟨args.st.stable, args.st.delay, args.st.time,
              Dafny.IMap.get args.st.extra v h0, ProofBuilder.nodesOverNat
                args.st.nodes v⟩,
            node := (args.st.nodes[dest]!.get! v).get!,
            view := v })
        (nextExtraView'
          { ca := { pcall0 := args.pcall0, crypto := args.crypto,
                     codec := args.codec,
                    tr := args.tr, qy := qy },
            stk := ⟨args.st.stable, args.st.delay, args.st.time,
              Dafny.IMap.get args.st.extra (v+1) h0', ProofBuilder.nodesOverNat
                args.st.nodes (v+1)⟩,
            node := (args.st.nodes[dest]!.get! (v+1)).get!,
            view := v+1 })
        (nextExtraView'
          { ca := { pcall0 := args.pcall0, crypto := args.crypto,
                     codec := args.codec,
                    tr := args.tr, qy := qy },
            stk := ⟨args.st.stable, args.st.delay, args.st.time,
              Dafny.IMap.get args.st.extra pv hp, ProofBuilder.nodesOverNat
                args.st.nodes pv⟩,
            node := (args.st.nodes[dest]!.get! pv).get!,
            view := pv })
        ((ProofBuilder.nodesOverNat args.st.nodes v).set dest
          (some (nextNodeView'
          { ca := { pcall0 := args.pcall0, crypto := args.crypto,
                     codec := args.codec,
                    tr := args.tr, qy := qy },
            stk := ⟨args.st.stable, args.st.delay, args.st.time,
              Dafny.IMap.get args.st.extra v h0, ProofBuilder.nodesOverNat
                args.st.nodes v⟩,
            node := (args.st.nodes[dest]!.get! v).get!,
            view := v }))) v vproof) :
    SendProvenanceInvar args.pcall0 args.codec (next' args).extra
      (next' args).nodes v vproof := by
  obtain ⟨-, hn0, -⟩ := h1.1 v
  obtain ⟨-, hn1, -⟩ := h1.1 (v+1)
  obtain ⟨-, -, -, e0, eno⟩ :=
    pv_next_local_view args dest ctx l hloc qy hqy hd hs v h0
      (hn0 dest ⟨hd, hs⟩)
  obtain ⟨-, -, -, e1, -⟩ :=
    pv_next_local_view args dest ctx l hloc qy hqy hd hs (v+1) h0'
      (hn1 dest ⟨hd, hs⟩)
  refine ⟨(h2.1 v).1, (h2.1 (v+1)).1, ?_⟩
  dsimp only
  rw [pv_get_some _ _ _ e0 _, pv_get_some _ _ _ e1 _, ← Hres]
  generalize hr : (args.pcall0 (JoinProgram.codecAt args.codec v)).vcertx
          (Dafny.IMap.get args.st.extra v h0).priv
            (AbstractView.privateCertificateValue
            (args.pcall0 (JoinProgram.codecAt args.codec v)).pcertx
            (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
                args.st.extra v)
            (Dafny.IMap.get args.st.extra v h0).priv v) vproof = res
  obtain ⟨hp, hnp, -⟩ := h1.1
    (if res.isSome = true ∧ res.get!.isSome =
        true then res.get!.get!.view else v)
  obtain ⟨-, -, -, ep, -⟩ :=
    pv_next_local_view args dest ctx l hloc qy hqy hd hs _ hp
      (hnp dest ⟨hd, hs⟩)
  refine ⟨(h2.1 _).1, ?_⟩
  rw [pv_get_some _ _ _ ep _, eno]
  exact HS res hr.symm _ hp rfl

theorem nextSend_provenance_invar {M P Nonce : Type} (args : NextArgs M P Nonce)
    (view : View) (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : Invar' args.pcall0 args.codec (next' args)) (h3 : QueryValidity args)
    (h4 : AllSendProvenanceInvar args.pcall0 args.codec args.st) (h5 : view > 0)
    (h6 : Dafny.IMap.Mem (next' args).extra view)
    (h7 : (Dafny.IMap.get (next' args).extra view h6).send.isSome = true) :
    let view_1 : View := view-1
    ∃ vproof : ViewProof,
      SendProvenanceInvar args.pcall0 args.codec (next' args).extra
        (next' args).nodes view_1 vproof := by
  obtain ⟨h0, -, -⟩ := h1.1 view
  by_cases hs : (Dafny.IMap.get args.st.extra view h0).send.isSome = true
  · exact nextSend_provenance_invar_already_sent args view h1 h2 h3 h4
        h5 h0 h6 hs h7
  have hs0 : (Dafny.IMap.get args.st.extra view h0).send.isNone = true := by
    cases e : (Dafny.IMap.get args.st.extra view h0).send <;> simp_all
  by_cases hL : ∃ (dest : Nat) (ctx : MultiviewAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
      (qy : Query), args.tr.base = .local_ dest ctx l ∧ args.qy = some qy ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  swap
  · exfalso
    obtain ⟨-, -, -, he⟩ := pv_next_other args hL
    rcases he with e | e
    · rw [Dafny.IMap.get_congr _ _ e view h6 h0] at h7; exact hs h7
    · obtain ⟨hg, eg⟩ := pv_extra_global_get args view h0
      rw [Dafny.IMap.get_congr _ _ e view h6 hg, eg] at h7; exact hs h7
  obtain ⟨dest, ctx, l, qy, hloc, hqy, hd, hsd⟩ := hL
  have h5' : @LT.lt Nat _ 0 view := h5
  obtain ⟨v, rfl⟩ : ∃ v : Nat, @Eq Nat view (v + 1) := ⟨view - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨hv0, hnv, hpv⟩ := h1.1 v
  have hm1 := (h1.1 (v+1)).2.1 dest ⟨hd, hsd⟩
  have e1 :=
      pv_nextExtra_local_at args dest ctx l hloc qy hqy hd hsd (v+1) h0 hm1
  rw [pv_get_some _ _ _ e1 h6] at h7
  obtain ⟨d1, s1, -⟩ :=
      pv_stk_dest args.st.nodes dest (v+1) hd hsd (h1.1 (v+1)).2.1
  obtain ⟨bd, bc, bl, hb, hcase⟩ :=
      pv_view_new_send_cases _ dest ctx l hloc d1 s1 hs0 h7
  rcases hcase with ⟨sval, spay, socert, hsend⟩ | ⟨vproof, hu1, hu2⟩
  · refine ⟨spay, pv_spi_assemble args h1 h2 dest ctx l hloc qy hqy hd hsd v
        spay hv0 h0 ?_ ?_⟩
    · obtain ⟨_, _, _, -, -, -, pp⟩ :=
        establish_provenancePrecondition args v v h1 h2 h3 qy
        hqy dest ctx l hloc hsd
      obtain ⟨-, -, -, -, -, hres, -⟩ :=
        nextSend_provenance_invarHelper_send _ _ _ _ _ _ hs0 h7 pp
        bd bc bl hb sval spay socert hsend
      exact hres
    · intro res hr pv hp hpv
      obtain ⟨_, _, _, -, -, -, pp⟩ :=
        establish_provenancePrecondition args v pv h1 h2 h3 qy
        hqy dest ctx l hloc hsd
      obtain ⟨dest1, ctx1, l1, heq1, -, -, hsp⟩ :=
        nextSend_provenance_invarHelper_send _ _ _ _ _ _
        hs0 h7 pp bd bc bl hb sval spay socert hsend
      have hdd : dest1 = dest := by
        have := heq1.symm.trans hloc
        injection this
      subst hdd
      subst hr
      exact hsp hpv
  · refine ⟨vproof, pv_spi_assemble args h1 h2 dest ctx l hloc qy hqy hd hsd v
        vproof hv0 h0 ?_ ?_⟩
    · obtain ⟨_, _, _, -, -, -, pp⟩ :=
        establish_provenancePrecondition args v v h1 h2 h3 qy
        hqy dest ctx l hloc hsd
      obtain ⟨-, -, -, -, -, hres, -⟩ :=
        nextSend_provenance_invarHelper_receive _ _ _ _ _ _ vproof
        hs0 h7 pp bd bc bl hb ⟨hu1, hu2⟩
      exact hres
    · intro res hr pv hp hpv
      obtain ⟨_, _, _, -, -, -, pp⟩ :=
        establish_provenancePrecondition args v pv h1 h2 h3 qy
        hqy dest ctx l hloc hsd
      obtain ⟨dest1, ctx1, l1, heq1, -, -, hsp⟩ :=
        nextSend_provenance_invarHelper_receive _ _ _ _ _ _
        vproof hs0 h7 pp bd bc bl hb ⟨hu1, hu2⟩
      have hdd : dest1 = dest := by
        have := heq1.symm.trans hloc
        injection this
      subst hdd
      subst hr
      exact hsp hpv

theorem next_allSendProvenanceInvar {M P Nonce : Type}
    (args : NextArgs M P Nonce) (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : Invar' args.pcall0 args.codec (next' args)) (h3 : QueryValidity args)
    (h4 : AllSendProvenanceInvar args.pcall0 args.codec args.st) :
    AllSendProvenanceInvar args.pcall0 args.codec (next' args) := by
  intro view hv h hs
  exact nextSend_provenance_invar args view h1 h2 h3 h4 hv h hs

theorem pv_over_nat_some (nodes : List (Option Node)) (v w : View)
    (hv : ViewsInNodes nodes v) (hw : ViewsInNodes nodes w) (id : Nat)
    (h : id < (ProofBuilder.nodesOverNat nodes v).length ∧
      (ProofBuilder.nodesOverNat nodes v)[id]!.isSome = true) :
    id < (ProofBuilder.nodesOverNat nodes w).length ∧
      (ProofBuilder.nodesOverNat nodes w)[id]!.isSome = true := by
  rw [mv_nodesOverNat_length] at h ⊢
  rw [mv_nodesOverNat_bang _ _ hv, Option.isSome_map] at h
  rw [mv_nodesOverNat_bang _ _ hw, Option.isSome_map]
  exact h

theorem pv_majoritySent_node (nodes : List (Option AbstractView.Node))
    (h : AbstractView.MajoritySent nodes) :
    ∃ id, id < nodes.length ∧ nodes[id]!.isSome = true ∧
      nodes[id]!.get!.vcsent = true := by
  simp only [AbstractView.MajoritySent, Quorum.majority, decide_eq_true_eq] at h
  obtain ⟨i, hi, hv⟩ :=
      (Partition.count1 (AbstractView.nodesSent nodes)).1 (by omega)
  have hil : i < nodes.length := by simpa [AbstractView.nodesSent] using hi
  simp only [AbstractView.nodesSent, Dafny.Seq.getElem_gen, Fin.getElem_fin,
    Bool.and_eq_true] at hv
  refine ⟨i, hil, ?_⟩
  rw [getElem!_pos nodes i hil]
  exact hv

theorem pv_helper_at {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h1 : Invar' pcall0 codec st) (view : View) :
    ∃ (h0 : Dafny.IMap.Mem st.extra view)
      (h1' : Dafny.IMap.Mem st.extra (view+1)), ViewStateInvar1
        (checkEarlierPrepareCertificateProxy pcall0 codec st.extra view) pcall0
        ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view h0,
          ProofBuilder.nodesOverNat st.nodes view⟩ codec view ∧ ViewStateInvar2
        (checkEarlierPrepareCertificateProxy pcall0 codec st.extra view) pcall0
        ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view h0,
          ProofBuilder.nodesOverNat st.nodes view⟩
        ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra (view+1) h1',
          ProofBuilder.nodesOverNat st.nodes (view+1)⟩ codec view := by
  obtain ⟨h0, -, -⟩ := h1.1 view
  obtain ⟨h1', -, -⟩ := h1.1 (view+1)
  exact ⟨h0, h1', h1.2.2.2 view h0 h1'⟩

theorem pv_majoritySent_prev {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h1 : Invar' pcall0 codec st) (view : View) (id : Nat)
    (hid : id < (ProofBuilder.nodesOverNat st.nodes (view+1)).length ∧
      (ProofBuilder.nodesOverNat st.nodes (view+1))[id]!.isSome = true) (hvp :
        (ProofBuilder.nodesOverNat st.nodes (view+1))[id]!.get!.vproof.isSome =
        true) :
    AbstractView.MajoritySent (ProofBuilder.nodesOverNat st.nodes view) := by
  obtain ⟨h0, h1', -, i2⟩ := pv_helper_at pcall0 codec st h1 view
  have hid0 := pv_over_nat_some st.nodes (view+1) view (h1.1 (view+1)).2.1
      (h1.1 view).2.1 id hid
  exact ((i2.2.2.2.2.2 id ⟨hid0.1, hid.1, hid0.2, hid.2⟩).2.2.1 hvp).2.2.1

theorem majoritySent_monotonic_over_views {M P : Type}
    (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (view1 view2 : View) (h1 : Invar' pcall0 codec st)
    (h2 : Dafny.IMap.Mem st.extra view1) (h3 : Dafny.IMap.Mem st.extra view2)
    (h4 : view1 ≤ view2) (h5 :
      let nodes2 := ProofBuilder.nodesOverNat st.nodes view2
      AbstractView.MajoritySent nodes2) :
    let nodes1 := ProofBuilder.nodesOverNat st.nodes view1
    AbstractView.MajoritySent nodes1 := by
  have _ := h2
  have _ := h3
  dsimp only at h5 ⊢
  induction view2 with
  | zero =>
    have : view1 = 0 := Nat.le_zero.mp h4
    subst this; exact h5
  | succ v ih =>
    by_cases he : view1 = v + 1
    · subst he; exact h5
    obtain ⟨id, hl, hs, hvc⟩ := pv_majoritySent_node _ h5
    obtain ⟨h0, h1', i1, -⟩ := pv_helper_at pcall0 codec st h1 (v+1)
    have hvp := (i1.2.2.2.2.2.2 id ⟨hl, hs⟩).2.1 hvc
    exact ih (h1.1 v).1 (by unfold View at *; omega)
      (pv_majoritySent_prev pcall0 codec st h1 v id ⟨hl, hs⟩ hvp) (h1.1 v).1

theorem quorum_majority_intersection (part1 part2 part : Partition.T)
    (h1 : Partition.sub_ part1 part = true)
    (h2 : Partition.sub_ part2 part = true)
    (h3 : Quorum.majority (Partition.count part) (Partition.count part1) = true)
    (h4 : Quorum.majority (Partition.count part) (Partition.count part2) =
        true) :
    ∃ id : NodeID, id < part1.length ∧ id < part2.length ∧
      part1[id]! = true ∧ part2[id]! = true :=
  Partition.majorities_intersect' part1 part2 part h1 h2 h3 h4

theorem pv_seqHonest_eq {T : Type} (nodes : List (Option T)) :
    AbstractMultiview.seqHonest nodes = AbstractView.seqHonest nodes := rfl

theorem pv_fresh_sub (nodes : List (Option AbstractView.Node))
    (pc : Option ValueCertificate) :
    Partition.sub_ (AbstractView.sendFreshPartition nodes pc)
      (AbstractView.seqHonest nodes) = true := by
  rw [Partition.sub_iff]
  refine ⟨by simp [AbstractView.sendFreshPartition, AbstractView.seqHonest,
              EnumeratedNetwork.honestNodes],
    fun i h h' hi => ?_⟩
  simp only [AbstractView.sendFreshPartition, AbstractView.seqHonest,
    EnumeratedNetwork.honestNodes, Dafny.Seq.getElem_gen,
    Fin.getElem_fin, Bool.and_eq_true, List.getElem_map] at hi ⊢
  exact hi.1.1

theorem pv_sent_sub (nodes : List (Option AbstractView.Node)) :
    Partition.sub_ (AbstractView.nodesSent nodes)
    (AbstractView.seqHonest nodes) = true := by
  rw [Partition.sub_iff]
  refine
      ⟨by simp [AbstractView.nodesSent, AbstractView.seqHonest,
           EnumeratedNetwork.honestNodes], fun i h h' hi => ?_⟩
  simp only [AbstractView.nodesSent, AbstractView.seqHonest,
    EnumeratedNetwork.honestNodes, Dafny.Seq.getElem_gen,
    Fin.getElem_fin, Bool.and_eq_true, List.getElem_map] at hi ⊢
  exact hi.1

theorem pv_pcf_sub (nodes : List (Option AbstractView.Node)) (v : View) :
    Partition.sub_ (nodesSentPrepareCertificatesFreshViewPartition nodes v)
      (AbstractView.seqHonest nodes) = true := by
  rw [Partition.sub_iff]
  refine ⟨by simp [nodesSentPrepareCertificatesFreshViewPartition,
              AbstractView.seqHonest, EnumeratedNetwork.honestNodes],
    fun i h h' hi => ?_⟩
  simp only [nodesSentPrepareCertificatesFreshViewPartition,
    AbstractView.seqHonest, EnumeratedNetwork.honestNodes,
    Dafny.Seq.getElem_gen, Fin.getElem_fin, Bool.and_eq_true,
      List.getElem_map] at hi ⊢
  exact hi.1.1

theorem pv_bound_sub (nodes : List (Option AbstractView.Node)) (b : View) :
    Partition.sub_ (sendBoundPartition nodes b) (AbstractView.seqHonest nodes) =
      true := by
  rw [Partition.sub_iff]
  refine
      ⟨by simp [sendBoundPartition, AbstractView.seqHonest,
           EnumeratedNetwork.honestNodes], fun i h h' hi => ?_⟩
  simp only [sendBoundPartition, AbstractView.seqHonest, EnumeratedNetwork.honestNodes,
    Dafny.Seq.getElem_gen,
    Fin.getElem_fin, Bool.and_eq_true, List.getElem_map] at hi ⊢
  exact hi.1

theorem pv_sendFresh_some (s : ValueCertificate × ViewValue)
    (pc : Option ValueCertificate) (h : AbstractView.SendFresh (some s) pc) :
    pc.isSome = true ∧ pc.get!.view ≥ s.1.view := by
  cases pc with
  | none => simp [AbstractView.SendFresh] at h
  | some c => simpa [AbstractView.SendFresh] using h

theorem pv_fresh_node (nodes : List (Option AbstractView.Node))
    (pc : Option ValueCertificate) (i : Nat)
    (hi : i < (AbstractView.sendFreshPartition nodes pc).length)
    (h : (AbstractView.sendFreshPartition nodes pc)[i]! = true) :
    i < nodes.length ∧ nodes[i]!.isSome = true ∧ nodes[i]!.get!.vcsent = true ∧
      AbstractView.SendFresh nodes[i]!.get!.pcert pc := by
  have hil :
      i < nodes.length := by simpa [AbstractView.sendFreshPartition] using hi
  rw [getElem!_pos _ i hi] at h
  simp only [AbstractView.sendFreshPartition, Dafny.Seq.getElem_gen,
    Fin.getElem_fin, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [getElem!_pos nodes i hil]
  exact ⟨hil, h.1.1, h.1.2, h.2⟩

theorem pv_sent_nodeAt (nodes : List (Option AbstractView.Node)) (i : Nat)
    (hi : i < (AbstractView.nodesSent nodes).length)
    (h : (AbstractView.nodesSent nodes)[i]! = true) :
    i < nodes.length ∧ nodes[i]!.isSome = true ∧
      nodes[i]!.get!.vcsent = true := by
  have hil : i < nodes.length := by simpa [AbstractView.nodesSent] using hi
  rw [getElem!_pos _ i hi] at h
  simp only [AbstractView.nodesSent, Dafny.Seq.getElem_gen, Fin.getElem_fin,
    Bool.and_eq_true] at h
  rw [getElem!_pos nodes i hil]
  exact ⟨hil, h.1, h.2⟩

theorem pv_pcf_node (nodes : List (Option AbstractView.Node))
    (v : View) (i : Nat)
    (hi : i < (nodesSentPrepareCertificatesFreshViewPartition nodes v).length)
    (h : (nodesSentPrepareCertificatesFreshViewPartition nodes v)[i]! = true) :
    i < nodes.length ∧ nodes[i]!.isSome = true ∧
      nodes[i]!.get!.pcert.isSome = true ∧
      nodes[i]!.get!.pcert.get!.1.view ≥ v := by
  have hil : i < nodes.length := by
    simpa [nodesSentPrepareCertificatesFreshViewPartition] using hi
  rw [getElem!_pos _ i hi] at h
  simp only [nodesSentPrepareCertificatesFreshViewPartition,
    Dafny.Seq.getElem_gen,
    Fin.getElem_fin, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [getElem!_pos nodes i hil]
  exact ⟨hil, h.1.1, h.1.2, h.2⟩

theorem pv_fresh_bound (n : AbstractView.Node) (pc : Option ValueCertificate)
    (b : View) (hp : n.pcert.isSome = true)
    (hb : n.pcert.get!.1.view ≥ b) (hf : AbstractView.SendFresh n.pcert pc) :
    pc.isSome = true ∧ pc.get!.view ≥ b := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hp
  rw [hs] at hf hb
  have := pv_sendFresh_some s pc hf
  simp only [Option.get!_some] at hb
  exact ⟨this.1, le_trans hb this.2⟩

theorem committableView_bound_helper {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (view0 viewb : View) (id : NodeID)
    (h1 : Invar' pcall0 codec st) (h2 : viewb < view0)
    (h3 : CommittableView1 (ProofBuilder.nodesOverNat st.nodes viewb)) :
    let nodes0 := ProofBuilder.nodesOverNat st.nodes view0
    id < nodes0.length ∧
    nodes0[id]!.isSome = true
    →
    SendBound nodes0[id]!.get! viewb := by
  induction view0 using Nat.strong_induction_on generalizing id with
  | _ view0 ih =>
  intro nodes0 hid
  obtain ⟨v, rfl⟩ : ∃ v : Nat, @Eq Nat view0 (v + 1) :=
    ⟨view0 - 1, by unfold View at *; omega⟩
  obtain ⟨_, _, j1, i2⟩ := pv_helper_at pcall0 codec st h1 v
  obtain ⟨_, _, i1, _⟩ := pv_helper_at pcall0 codec st h1 (v+1)
  set nodes := ProofBuilder.nodesOverNat st.nodes v with hnodes
  have hidv :=
      pv_over_nat_some st.nodes (v+1) v (h1.1 (v+1)).2.1 (h1.1 v).2.1 id hid
  have n2 := i2.2.2.2.2.2 id ⟨hidv.1, hid.1, hidv.2, hid.2⟩
  obtain ⟨-, -, n2v, n2f, n2p⟩ := n2
  have n1 := i1.2.2.2.2.2.2 id hid
  obtain ⟨-, n1vc, -, n1p, -⟩ := n1
  dsimp only at n2f n2p n2v
  set pc : Option ValueCertificate :=
    if nodes0[id]!.get!.pcert.isSome = true then some nodes0[id]!.get!.pcert.get!.1 else none
    with hpc
  have key : nodes0[id]!.get!.vproof.isSome = true →
      AbstractView.NodesSendsFresh nodes pc →
      pc.isSome = true ∧ pc.get!.view ≥ viewb := by
    intro hvp hfr
    simp only [AbstractView.NodesSendsFresh] at hfr
    by_cases hbv : viewb < v
    · have hms := (n2v hvp).2.2.1
      simp only [AbstractView.MajoritySent] at hms
      obtain ⟨i, hi1, hi2, hs, hf⟩ :=
        Partition.majorities_intersect' _ _ _ (pv_sent_sub nodes)
        (pv_fresh_sub nodes pc) hms hfr
      obtain ⟨il, is, ivc⟩ := pv_sent_nodeAt nodes i hi1 hs
      obtain ⟨-, -, -, ifr⟩ := pv_fresh_node nodes pc i hi2 hf
      have hb := ih v (Nat.lt_succ_self v) i hbv ⟨il, is⟩
      exact pv_fresh_bound _ pc viewb (hb.1 ivc) (hb.2 (hb.1 ivc)) ifr
    · have hbv' : viewb = v := by unfold View at *; omega
      subst hbv'
      have hcf :=
          committableView1_fresh _ pcall0 _ codec viewb j1.2.2.2.2.2.2 h3
      simp only [NodesSentPrepareCertificatesFreshView, pv_seqHonest_eq] at hcf
      obtain ⟨i, hi1, hi2, hs, hf⟩ :=
        Partition.majorities_intersect' _ _ _ (pv_pcf_sub nodes viewb)
        (pv_fresh_sub nodes pc) hcf hfr
      obtain ⟨-, -, ip, iv⟩ := pv_pcf_node nodes viewb i hi1 hs
      obtain ⟨-, -, -, ifr⟩ := pv_fresh_node nodes pc i hi2 hf
      exact pv_fresh_bound _ pc viewb ip iv ifr
  refine ⟨fun hvc => ?_, fun hp => ?_⟩
  · have k := key (n1vc hvc) (n2f hvc)
    by_contra hc
    simp only [hpc, hc, Bool.false_eq_true, ite_false, Option.isSome_none] at k
    exact absurd k.1 (by decide)
  · have k := key (n1p hp).2.1 (n2p hp)
    simp only [hpc, hp, ite_true, Option.get!_some] at k
    exact k.2

theorem committableView_bound {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (view0 viewb : View) (h1 : Invar' pcall0 codec st) (h2 : viewb < view0)
    (h3 : CommittableView1 (ProofBuilder.nodesOverNat st.nodes viewb)) :
    let nodes0 := ProofBuilder.nodesOverNat st.nodes view0
    Quorum.majority (Partition.count (AbstractView.seqHonest nodes0))
      (Partition.count (sendBoundPartition nodes0 viewb)) = true := by
  intro nodes0
  have hsub : Partition.sub_ (AbstractView.seqHonest nodes0)
      (sendBoundPartition nodes0 viewb) = true := by
    rw [Partition.sub_iff]
    refine
        ⟨by simp [sendBoundPartition, AbstractView.seqHonest,
             EnumeratedNetwork.honestNodes], fun i h h' hi => ?_⟩
    have hil : i < nodes0.length := by
      simpa [AbstractView.seqHonest, EnumeratedNetwork.honestNodes] using h
    simp only [AbstractView.seqHonest, EnumeratedNetwork.honestNodes, sendBoundPartition,
      Dafny.Seq.getElem_gen,
      Fin.getElem_fin, Bool.and_eq_true, decide_eq_true_eq,
        List.getElem_map] at hi ⊢
    have hs :
        nodes0[i]!.isSome = true := by rw [getElem!_pos nodes0 i hil]; exact hi
    have := committableView_bound_helper pcall0 codec st view0 viewb i h1
        h2 h3 ⟨hil, hs⟩
    rw [getElem!_pos nodes0 i hil] at this
    exact ⟨hi, this⟩
  have hle := Partition.less_eq _ _ hsub
  obtain ⟨hid, hsid, -⟩ := h3
  have hw := pv_over_nat_some st.nodes viewb view0 (h1.1 viewb).2.1
      (h1.1 view0).2.1 _ ⟨hid, hsid⟩
  have hpos : Partition.count (AbstractView.seqHonest nodes0) > 0 := by
    refine (Partition.count1 _).2
        ⟨_, by simpa [AbstractView.seqHonest, EnumeratedNetwork.honestNodes] using hw.1,
                ?_⟩
    have := hw.2
    rw [getElem!_pos nodes0 _ hw.1] at this
    simpa [AbstractView.seqHonest, EnumeratedNetwork.honestNodes] using this
  simp only [Quorum.majority, decide_eq_true_eq]
  omega
theorem pv_get_eq_of {P : Type} (ex : ExtraState P) (w v : View)
    (hw : Dafny.IMap.Mem ex w) (hv : Dafny.IMap.Mem ex v) (e : w = v) :
    Dafny.IMap.get ex w hw = Dafny.IMap.get ex v hv := by
  subst e; rfl

theorem pv_fresh_cert_bound {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h1 : Invar' pcall0 codec st) (viewb view0 : View)
    (hb : CommittableView1 (ProofBuilder.nodesOverNat st.nodes viewb))
    (hle : viewb ≤ view0) (pc : Option ValueCertificate)
    (hfr : AbstractView.NodesSendsFresh
        (ProofBuilder.nodesOverNat st.nodes view0) pc) :
    pc.isSome = true ∧ pc.get!.view ≥ viewb := by
  set nodes0 := ProofBuilder.nodesOverNat st.nodes view0
  simp only [AbstractView.NodesSendsFresh] at hfr
  by_cases he : viewb = view0
  · subst he
    obtain ⟨_, _, j1, -⟩ := pv_helper_at pcall0 codec st h1 viewb
    have hcf := committableView1_fresh _ pcall0 _ codec viewb j1.2.2.2.2.2.2 hb
    simp only [NodesSentPrepareCertificatesFreshView, pv_seqHonest_eq] at hcf
    obtain ⟨i, hi1, hi2, hs, hf⟩ :=
      Partition.majorities_intersect' _ _ _ (pv_pcf_sub nodes0 viewb)
      (pv_fresh_sub nodes0 pc) hcf hfr
    obtain ⟨-, -, ip, iv⟩ := pv_pcf_node nodes0 viewb i hi1 hs
    obtain ⟨-, -, -, ifr⟩ := pv_fresh_node nodes0 pc i hi2 hf
    exact pv_fresh_bound _ pc viewb ip iv ifr
  · have hlt : viewb < view0 := by unfold View at *; omega
    have hbd := committableView_bound pcall0 codec st view0 viewb h1 hlt hb
    obtain ⟨i, hi1, hi2, hs, hf⟩ :=
      Partition.majorities_intersect' _ _ _ (pv_bound_sub nodes0 viewb)
      (pv_fresh_sub nodes0 pc) hbd hfr
    have hil : i < nodes0.length := by simpa [sendBoundPartition] using hi1
    rw [getElem!_pos _ i hi1] at hs
    simp only [sendBoundPartition, Dafny.Seq.getElem_gen, Fin.getElem_fin,
      Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [← getElem!_pos nodes0 i hil] at hs
    obtain ⟨-, -, ivc, ifr⟩ := pv_fresh_node nodes0 pc i hi2 hf
    exact pv_fresh_bound _ pc viewb (hs.2.1 ivc) (hs.2.2 (hs.2.1 ivc)) ifr

theorem pv_match_earlier_send {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h1 : Invar' pcall0 codec st) (h2 : AllSendProvenanceInvar pcall0 codec st)
    (viewb view0 : View) : ViewMatchesEarlierSend st viewb view0 := by
  induction view0 using Nat.strong_induction_on with
  | _ view0 ih =>
  rintro ⟨hb, hle⟩ hm1 hs1
  obtain ⟨vproof, hp⟩ := h2 (view0+1) (Nat.succ_pos _) hm1 hs1
  simp only [Nat.add_sub_cancel] at hp
  obtain ⟨h0, h1', hpm, hvs⟩ := hp
  simp only [SendProvenanceInvarViewState] at hvs
  obtain ⟨-, hres, hfr, hsome, -⟩ := hvs
  revert hpm hres hfr hsome
  generalize (pcall0 (JoinProgram.codecAt codec view0)).vcertx
    (Dafny.IMap.get st.extra view0 h0).priv
    (AbstractView.privateCertificateValue
      (pcall0 (JoinProgram.codecAt codec view0)).pcertx
      (checkEarlierPrepareCertificateProxy pcall0 codec st.extra view0)
      (Dafny.IMap.get st.extra view0 h0).priv view0) vproof = R
  intro hpm hres hfr hsome
  rcases R with _ | r
  · simp at hres
  simp only [Option.get!_some] at hfr hsome
  obtain ⟨hrs, hrv⟩ :=
      pv_fresh_cert_bound pcall0 codec st h1 viewb view0 hb hle r hfr
  obtain ⟨c, rfl⟩ := Option.isSome_iff_exists.1 hrs
  simp only [Option.get!_some, Option.isSome_some, and_self, ite_true]
      at hpm hsome hrv
  obtain ⟨-, hcle, -, hes, heq⟩ := hsome trivial
  have h1e : Dafny.IMap.get st.extra (view0+1) h1' =
      Dafny.IMap.get st.extra (view0+1) hm1 := rfl
  rw [h1e] at heq
  by_cases hbe : viewb = c.view
  · refine ⟨viewb, le_refl _, by unfold View at *; omega, hbe ▸ hpm, hm1,
      ?_, hs1, ?_⟩
    · rw [pv_get_eq_of _ _ _ _ hpm hbe]; exact hes
    · rw [pv_get_eq_of _ _ _ _ hpm hbe]; exact heq
  · have hk : c.view - 1 + 1 = c.view := by unfold View at *; omega
    have hpm' : Dafny.IMap.Mem st.extra (c.view - 1 + 1) := hk ▸ hpm
    obtain ⟨viewe, he1, he2, he, hpe, hse, -, hseq⟩ :=
      ih (c.view - 1) (by unfold View at *; omega)
        ⟨hb, by unfold View at *; omega⟩ hpm'
        (by rw [pv_get_eq_of _ _ _ _ hpm hk]; exact hes)
    refine ⟨viewe, he1, by unfold View at *; omega, he, hm1, hse, hs1, ?_⟩
    rw [hseq, pv_get_eq_of _ _ _ _ hpm hk, heq]

theorem next_viewMatchesEarlierSend {M P Nonce : Type}
    (args : NextArgs M P Nonce) (view0 viewb : View)
    (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : Invar' args.pcall0 args.codec (next' args)) (h3 : QueryValidity args)
    (h4 : AllSendProvenanceInvar args.pcall0 args.codec (next' args))
    (h5 : AllMatchEarlierSend args.st) :
    ViewMatchesEarlierSend (next' args) viewb view0 := by
  have _ := h1; have _ := h3; have _ := h5
  exact pv_match_earlier_send args.pcall0 args.codec (next' args)
      h2 h4 viewb view0

theorem next_allMatchEarlierSend {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : Invar' args.pcall0 args.codec (next' args)) (h3 : QueryValidity args)
    (h5 : AllMatchEarlierSend args.st)
    (h6 : AllSendProvenanceInvar args.pcall0 args.codec (next' args)) :
    AllMatchEarlierSend (next' args) := by
  intro viewb view0
  exact next_viewMatchesEarlierSend args view0 viewb h1 h2 h3 h6 h5

theorem committing_view_is_committable {M P : Type}
    (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (view : View) (id : NodeID)
    (h1 : Invar' pcall0 codec st) (h2 : PartialInvarViews pcall0 codec st)
    (h3 : ViewTimesOutAfterCommitted st view)
    (h4 : Dafny.IMap.Mem st.extra view)
    (h5 : (Dafny.IMap.get st.extra view h4).committing = true)
    (h6 : st.stable = true) :
    let vnodes := ProofBuilder.nodesOverNat st.nodes view
    id < vnodes.length ∧
    vnodes[id]!.isSome = true ∧
    vnodes[id]!.get!.vcsent = true
    →
    CommittableView st.nodes view := by
  intro vnodes ⟨hl, hs, hvc⟩
  obtain ⟨-, pni⟩ := h2 view h4
  have hto := (pni id ⟨hl, hs⟩).2.2.2.2.2 hvc
  simp only [AbstractView.NoNodesTimedOut, not_forall, not_not] at hto
  obtain ⟨id', hto⟩ := hto
  have hall := h3 id' h4 ⟨h5, hto⟩
  have hcc := (AbstractView.allNodesCommitted_iff _).1 hall id ⟨hl, hs⟩
  have hcv := ((pni id ⟨hl, hs⟩).2.2.2.2.1 hcc).1
  exact (convert_committableView st.nodes view (h1.1 view).2.1).2 hcv

theorem previous_view_committing_send {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (view view1 : View) (h1 : Invar' pcall0 codec st)
    (h2 : PartialInvarViews pcall0 codec st)
    (h3 : ViewTimesOutAfterCommitted st view) (h4 : view < view1)
    (h5 : Dafny.IMap.Mem st.extra view) (h6 : Dafny.IMap.Mem st.extra view1)
    (h7 : (Dafny.IMap.get st.extra view1 h6).send.isSome = true)
    (h8 : (Dafny.IMap.get st.extra view h5).committing = true)
    (h9 : st.stable = true) (h10 : AllSendProvenanceInvar pcall0 codec st) :
    CommittableView st.nodes view := by
  obtain ⟨vproof, hp⟩ := h10 view1 (by unfold View at *; omega) h6 h7
  obtain ⟨h0, _, _, hvs⟩ := hp
  simp only [SendProvenanceInvarViewState] at hvs
  obtain ⟨-, -, hfr, -⟩ := hvs
  have hms : AbstractView.MajoritySent
      (ProofBuilder.nodesOverNat st.nodes (view1 - 1)) := by
    simp only [AbstractView.NodesSendsFresh] at hfr
    simp only [AbstractView.MajoritySent]
    refine Quorum.majority_monotonic _ _ _ (Partition.less_eq _ _ ?_) hfr
    rw [Partition.sub_iff]
    refine ⟨by simp [AbstractView.sendFreshPartition, AbstractView.nodesSent],
      fun i h h' hi => ?_⟩
    simp only [AbstractView.sendFreshPartition, AbstractView.nodesSent,
      Dafny.Seq.getElem_gen, Fin.getElem_fin, Bool.and_eq_true] at hi ⊢
    exact hi.1
  have hm :=
    majoritySent_monotonic_over_views pcall0 codec st view (view1 - 1) h1 h5 h0
    (by unfold View at *; omega) hms
  obtain ⟨id, hl, hs, hvc⟩ := pv_majoritySent_node _ hm
  exact committing_view_is_committable pcall0 codec st view id h1 h2 h3 h5 h8
      h9 ⟨hl, hs, hvc⟩

theorem pv_commit_source {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (hpc0 : args.node.pcommit = true → args.node.pcert.isSome = true) :
    ((nextNodeView' args).pcert.isSome && (nextNodeView' args).pcommit) = true →
    (args.node.pcert.isSome && args.node.pcommit) = true ∨
      args.stk.extra.send.isSome = true := by
  rcases hb : baseV' args.ca.crypto args.ca.codec args.ca.tr.base
      args.ca.qy args.view with
    g | ⟨d, c, l'⟩
  · rw [((mvf1_extra_shape args dest ctx l hloc h2 h3).1 g hb).2]; exact Or.inl
  · obtain ⟨-, hn, -⟩ := pv_view_local args dest ctx l hloc h2 h3 d c l' hb
    rw [hn]
    exact (mvf1_node_local_facts _ _ _ _ _ d c l' rfl hpc0).2.2.1

theorem pv_ast_view0 {M P : Type} (codec : Codec.Bytes (View × M))
    (st : State P) (hv : ViewsInNodes st.nodes 0) (i : Nat)
    (hs : (ProofBuilder.nodesOverNat st.nodes 0)[i]!.isSome = true) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]!.isSome = true ∧
    (ProofBuilder.semiInterpretNodes interpretNode codec
      st)[i]!.get!.vproof.isSome =
      (ProofBuilder.nodesOverNat st.nodes 0)[i]!.get!.vproof.isSome ∧
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]!.get!.start =
      (ProofBuilder.nodesOverNat st.nodes 0)[i]!.get!.start := by
  rw [mv_nodesOverNat_bang _ _ hv] at hs ⊢
  rw [pv_semi_nodes_bang]
  rcases e : st.nodes[i]! with _ | m
  · rw [e] at hs; cases hs
  have hi : i < st.nodes.length := by
    by_contra hc; rw [getElem!_neg st.nodes i hc] at e; cases e
  have hm :
      Dafny.IMap.Mem m 0 := by have :=
                                hv i ⟨hi, by rw [e]; rfl⟩; rwa [e] at this
  simp only [Option.map_some, Option.isSome_some, Option.get!_some, true_and]
  unfold interpretNode
  simp only [hm, ite_true]
  split_ifs <;> simp_all

theorem committableView_someNodeStarted {M P Nonce : Type}
    (args : NextArgs M P Nonce) (view : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar' args.pcall0 args.codec (next args))
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h5 : dest < args.st.nodes.length) (h6 : args.st.nodes[dest]!.isSome = true)
    (h7 : CommittableView (next args).nodes view)
    (h8 : PartialInvarViews args.pcall0 args.codec args.st) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st
    AbstractMultiview.SomeNodeStarted ast.nodes ∧
    (view > 0 → ¬ AbstractMultiview.NoNodesTimedOut ast.time ast.extra
        ast.nodes) := by
  intro ast
  have hsimp : next args = next' args := simplify_next' args h1.1 h2
  rw [hsimp] at h3 h7
  have hq : args.qy.isSome = true := by
    have := h2.1; rw [hloc] at this; exact this.1 ⟨h5, h6⟩
  obtain ⟨qy, hqy⟩ := Option.isSome_iff_exists.1 hq
  obtain ⟨h0v, h0v', vsi, -⟩ :=
      pv_helper_at args.pcall0 args.codec args.st h1 view
  have hnv := (h1.1 view).2.1
  have hm := hnv dest ⟨h5, h6⟩
  obtain ⟨-, -, -, -, hnodes'⟩ :=
      pv_next_local_view args dest ctx l hloc qy hqy h5 h6 view h0v hm
  have hC' := (convert_committableView _ view (h3.1 view).2.1).1 h7
  rw [hnodes'] at hC'
  set cnodes := ProofBuilder.nodesOverNat args.st.nodes view with hcnodes
  have hS : ∃ cid, cid < cnodes.length ∧ cnodes[cid]!.isSome = true ∧
      cnodes[cid]!.get!.vproof.isSome = true := by
    have hcomm : ∀ i, i < cnodes.length → cnodes[i]!.isSome = true →
        cnodes[i]!.get!.pcert.isSome = true → ∃ cid, cid < cnodes.length ∧
          cnodes[cid]!.isSome = true ∧ cnodes[cid]!.get!.vproof.isSome = true :=
      fun i hi hs hp =>
        ⟨i, hi, hs, ((vsi.2.2.2.2.2.2 i ⟨hi, hs⟩).2.2.2.1 hp).2.1⟩
    by_cases hO : CommittableView1 cnodes
    · obtain ⟨hid, hs, hp, -⟩ := hO
      exact hcomm _ hid hs hp
    obtain ⟨d0, s0, n0⟩ := pv_stk_dest args.st.nodes dest view h5 h6 hnv
    have hch := committableView1_changes
      { ca := { pcall0 := args.pcall0, crypto := args.crypto,
                 codec := args.codec,
                tr := args.tr, qy := qy },
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra view h0v, cnodes⟩,
        node := (args.st.nodes[dest]!.get! view).get!,
        view := view } dest ctx l hloc d0 s0 n0.symm (fun hh => hO (hh.1 hC'))
    obtain ⟨-, -, hne⟩ := hch
    dsimp only at hne
    have hnd : ∀ x : AbstractView.Node, (cnodes.set dest (some x))[dest]! =
        some x := fun x => by
      rw [getElem!_pos _ dest (by simpa using d0), List.getElem_set_self]
    rw [hnd, Option.get!_some] at hne
    by_cases hold :
        (cnodes[dest]!.get!.pcert.isSome && cnodes[dest]!.get!.pcommit) = true
    · simp only [Bool.and_eq_true] at hold
      exact hcomm dest d0 s0 hold.1
    have hnew : ((nextNodeView'
        { ca := { pcall0 := args.pcall0, crypto := args.crypto,
                   codec := args.codec,
                  tr := args.tr, qy := qy },
          stk := ⟨args.st.stable, args.st.delay, args.st.time,
            Dafny.IMap.get args.st.extra view h0v, cnodes⟩,
          node := (args.st.nodes[dest]!.get! view).get!,
          view := view }).pcert.isSome && (nextNodeView'
        { ca := { pcall0 := args.pcall0, crypto := args.crypto,
                   codec := args.codec,
                  tr := args.tr, qy := qy },
          stk := ⟨args.st.stable, args.st.delay, args.st.time,
            Dafny.IMap.get args.st.extra view h0v, cnodes⟩,
          node := (args.st.nodes[dest]!.get! view).get!,
          view := view }).pcommit) = true := by
      have key : ∀ a b : Bool, a ≠ b → ¬ a = true → b = true := by decide
      exact key _ _ hne hold
    have hpc0 : ((args.st.nodes[dest]!.get! view).get!).pcommit = true →
        ((args.st.nodes[dest]!.get! view).get!).pcert.isSome = true := by
      rw [← n0]; exact fun h => ((vsi.2.2.2.2.2.2 dest ⟨d0, s0⟩).2.2.2.2 h).1
    rcases pv_commit_source _ dest ctx l hloc d0 s0 hpc0 hnew with h | h
    · rw [← n0] at h; exact absurd h hold
    · have := vsi.2.2.2.1 h
      simp only [NoNodesStartedView1, not_forall] at this
      obtain ⟨id, ⟨hl, hs⟩, hv⟩ := this
      refine ⟨id, hl, hs, ?_⟩
      rw [Option.isNone_iff_eq_none] at hv
      exact Option.isSome_iff_ne_none.mpr hv
  obtain ⟨cid, hcl, hcs, hcv⟩ := hS
  obtain ⟨h00, h01, vsi0, -⟩ := pv_helper_at args.pcall0 args.codec args.st h1 0
  have hn0 := (h1.1 0).2.1
  set nodes0 := ProofBuilder.nodesOverNat args.st.nodes 0 with hnodes0
  have hz : view > 0 → ∃ i, i < nodes0.length ∧ nodes0[i]!.isSome = true ∧
      nodes0[i]!.get!.vcsent = true := by
    intro hv
    obtain ⟨u, rfl⟩ : ∃ u : Nat, @Eq Nat view (u + 1) :=
      ⟨view - 1, by unfold View at *; omega⟩
    have hms := pv_majoritySent_prev args.pcall0 args.codec args.st h1 u
        cid ⟨hcl, hcs⟩ hcv
    have hm0 := majoritySent_monotonic_over_views args.pcall0 args.codec
      args.st 0 u h1 h00 (h1.1 u).1 (Nat.zero_le _) hms
    exact pv_majoritySent_node _ hm0
  have hstart : ∃ i, i < nodes0.length ∧ nodes0[i]!.isSome = true ∧
      nodes0[i]!.get!.vproof.isSome = true := by
    by_cases hv : view = 0
    · subst hv; exact ⟨cid, hcl, hcs, hcv⟩
    · obtain ⟨i, hl, hs, hvc⟩ := hz (by unfold View at *; omega)
      exact ⟨i, hl, hs, (vsi0.2.2.2.2.2.2 i ⟨hl, hs⟩).2.1 hvc⟩
  have hlen : ast.nodes.length = nodes0.length := by
    simp [ast, ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes, hnodes0, mv_nodesOverNat_length]
  have hast : ast.nodes = ProofBuilder.semiInterpretNodes interpretNode
      args.codec args.st := rfl
  refine ⟨?_, fun hv => ?_⟩
  · obtain ⟨i, hl, hs, hvp⟩ := hstart
    obtain ⟨a1, a2, -⟩ := pv_ast_view0 args.codec args.st hn0 i hs
    exact (AbstractMultiview.someNodeStarted_iff _).2
      ⟨i, by rw [hlen]; exact hl, by
              rw [hast]; exact a1, by rw [hast, a2]; exact hvp⟩
  · obtain ⟨i, hl, hs, hvc⟩ := hz hv
    obtain ⟨-, pni⟩ := h8 0 h00
    have hto := (pni i ⟨hl, hs⟩).2.2.2.2.2 hvc
    simp only [AbstractView.NoNodesTimedOut, AbstractView.nodeTimedOut_iff,
      not_forall, not_not] at hto
    obtain ⟨tid, htl, hts, htv, htt⟩ := hto
    obtain ⟨a1, a2, a3⟩ := pv_ast_view0 args.codec args.st hn0 tid hts
    have hdur : (ast.extra).params.duration0 =
        (Dafny.IMap.get args.st.extra 0 h00).params.duration0 := by
      simp only [ast, ProofBuilder.semiInterpretStateExtra, interpretExtra,
        interpretExtraHelper]
      rw [dite_eq_left_of_eq_true (eq_true h00)]
    have hpv : (Dafny.IMap.get args.st.extra 0 h00).params.view = 0 :=
        (h1.1 0).2.2
    intro hno
    apply hno tid
    rw [AbstractMultiview.nodeTimedOut_iff]
    refine
        ⟨by rw [hlen]; exact htl, by
             rw [hast]; exact a1, by rw [hast, a2]; exact htv, ?_⟩
    have : ast.time = args.st.time := rfl
    rw [hast, a3, this, hdur, ← hast, hlen]
    simp only [hpv] at htt
    exact htt

end MultiviewRestriction
