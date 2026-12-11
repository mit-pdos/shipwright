import
    Lib4.Multiview.Provenance

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)

open Classical

namespace MultiviewRestriction

theorem pi_commit_sends_bang (nodes : List (Option AbstractView.Node))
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

theorem pi_honestMajorities_mono {V : Type} (honest : Nat)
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

theorem pi_honestMajorities_unpack {V : Type} (honest : Nat)
    (sends : List (Option V)) (i : Nat) (hi : i < sends.length)
    (h : (SpecLibrary.honestMajorities honest sends)[i]! = true) :
    sends[i]!.isSome = true ∧ Quorum.majority honest
        (Partition.count (SpecLibrary.seqMatch sends sends[i]!)) = true := by
  rw [getElem!_pos _ i (by simpa [SpecLibrary.honestMajorities] using hi)] at h
  rw [getElem!_pos sends i hi]
  simpa [SpecLibrary.honestMajorities] using h

theorem pi_committableView1_iff (nodes : List (Option AbstractView.Node)) :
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
        (pi_honestMajorities_unpack _ _ _ (lt_of_lt_of_eq hf hl2.symm) hm2).1
    rw [pi_commit_sends_bang] at hs
    split_ifs at hs with hc
    · exact hc.2
    · simp at hs

theorem pi_committableView1_stable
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
  rw [pi_committableView1_iff] at h ⊢
  obtain ⟨i, hi, hm⟩ := h
  refine ⟨i, by omega, ?_⟩
  rw [hh]
  refine pi_honestMajorities_mono _ _ _
    (by simp [AbstractView.nodesCommitSends, hlen])
    (fun j hj hs => ?_) i (by simpa [AbstractView.nodesCommitSends] using hi) hm
  have hj' :
      j < nodes.length := by simpa [AbstractView.nodesCommitSends] using hj
  rw [pi_commit_sends_bang] at hs
  rw [pi_commit_sends_bang nodes', pi_commit_sends_bang nodes]
  split_ifs at hs with hc
  · obtain ⟨k1, k2⟩ := hkeep j hj' hc.2.1 hc.2.2.1 hc.2.2.2
    rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨by omega, by rw [hsome]; exact
                                                             hc.2.1,
      by rw [k1]; exact hc.2.2.1, k2⟩ hn), ite_eq_left_iff.mpr (fun hn =>
                                                             absurd hc hn), k1]
  · simp at hs
theorem pi_nextNodeLocal_pcommit_keep {Private Message Nonce : Type}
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

theorem pi_nextNodeView_pcommit_keep {P M Nonce : Type}
    (args : NextArgs' P M Nonce)
    (h1 : args.node.pcert.isSome = true) (h2 : args.node.pcommit = true) :
    (nextNodeView' args).pcert = args.node.pcert ∧
      (nextNodeView' args).pcommit = true := by
  simp only [nextNodeView']
  split
  · exact pi_nextNodeLocal_pcommit_keep _ _ _ _ _ h1 h2
  · exact ⟨rfl, h2⟩

theorem committableView_stable_aux {P M Nonce : Type}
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
  refine pi_committableView1_stable args.stk.nodes nodes'
    (by simp [nodes']) (fun i => ?_) (fun i hi hs hp hc => ?_) h1
  · simp only [nodes', List.getElem!_set_option]
    split_ifs with h
    · rw [← h.1, h4]; rfl
    · rfl
  · simp only [nodes', List.getElem!_set_option]
    split_ifs with h
    · rw [← h.1, ← h5] at hp hc ⊢
      exact pi_nextNodeView_pcommit_keep args hp hc
    · exact ⟨rfl, hc⟩

theorem pi_nextNodeViewProof_keep {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (h : st.node.vproof.isSome = true) :
    AbstractView.nextNodeViewProof pcall crypto codec st tr =
      st.node.vproof := by
  simp [AbstractView.nextNodeViewProof, h]

theorem pi_nextNodeLocal_vproof_keep {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (h : st.node.vproof.isSome = true) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).vproof =
      st.node.vproof ∧
    (AbstractView.nextNodeLocal pcall crypto codec st tr).start =
      st.node.start := by
  have hv := pi_nextNodeViewProof_keep pcall crypto codec st tr h
  have hn : st.node.vproof ≠ none := by cases e : st.node.vproof <;> simp_all
  obtain ⟨base, abs⟩ := tr
  cases base with
  | local_ d c l =>
    cases l <;> simp [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      apply_ite AbstractView.Node.vproof, apply_ite AbstractView.Node.start, hv,
        hn]
  | global g => simp [AbstractView.nextNodeLocal, hv, hn]

theorem pi_nextNodeLocal_vproof {Private Message Nonce : Type}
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

theorem pi_nextNodeLocal_pcert {Private Message Nonce : Type}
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
  exact pv_nextNodeLocal_pcert pcall crypto codec st tr

theorem pi_nextNodeLocal_vcsent {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (h : (AbstractView.nextNodeLocal pcall crypto codec st tr).vcsent =
        true) : st.node.vcsent = true ∨ (AbstractView.NodeEarlySendOk st tr ∧
      (AbstractView.nextNodeViewProof pcall crypto codec st tr).isSome = true) ∨
    AbstractView.NodeFirstSendOk st tr := by
  exact pv_nextNodeLocal_vcsent pcall crypto codec st tr h

theorem pi_nextNodeLocal_ccert {Private Message Nonce : Type}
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
  exact pv_nextNodeLocal_ccert pcall crypto codec st abs d c l

theorem pi_viewProof_of_commit {Private Message Nonce : Type}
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

theorem pi_nextExtra_fields {Private Message Nonce : Type}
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

theorem pi_view_local {P M Nonce : Type} (args : NextArgs' P M Nonce)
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

theorem pi_view_global {P M Nonce : Type} (args : NextArgs' P M Nonce)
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

theorem pi_view_extra_facts {P M Nonce : Type} (args : NextArgs' P M Nonce)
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
  · obtain ⟨-, he⟩ := pi_view_global args dest ctx l hloc h2 h3 g hb
    simp [ex', he]
  · obtain ⟨-, -, he⟩ := pi_view_local args dest ctx l hloc h2 h3 d c l' hb
    have hf := pi_nextExtra_fields pcall args.ca.crypto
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

theorem pi_computeCommittable_iff (nodes : List (Option AbstractView.Node)) :
    AbstractView.ComputeCommittable nodes ↔ CommittableView1 nodes :=
  (AbstractView.computeCommittable_iff _).trans Iff.rfl

theorem pi_view_node_facts {P M Nonce : Type} (args : NextArgs' P M Nonce)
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
  · obtain ⟨hn, -⟩ := pi_view_global args dest ctx l hloc h2 h3 g hb
    rw [hn]
    exact ⟨fun _ => ⟨rfl, rfl⟩, Or.inl rfl, Or.inl rfl, fun h => Or.inl h⟩
  · obtain ⟨-, hn, he⟩ := pi_view_local args dest ctx l hloc h2 h3 d c l' hb
    rw [hn]
    rw [he]
    set vcodec := JoinProgram.codecAt args.ca.codec args.view with hvcodec
    set pcall := args.ca.pcall0 vcodec with hpcall
    set stv :=
        AbstractView.proxy pcall args.ca.crypto args.stk args.node with hstv
    set trv : AbstractView.Transition P Nonce :=
      { base := .local_ d c l', abs := args.ca.tr.abs args.view } with htrv
    have hvp := pi_nextNodeLocal_vproof pcall args.ca.crypto vcodec stv trv
    refine ⟨fun hv => ?_, ?_, ?_, fun hs => ?_⟩
    · exact pi_nextNodeLocal_vproof_keep pcall args.ca.crypto vcodec stv trv hv
    · have hp := pi_nextNodeLocal_pcert pcall args.ca.crypto vcodec stv trv
      rw [hvp]
      exact hp
    · rcases pi_nextNodeLocal_ccert pcall args.ca.crypto vcodec stv
        (args.ca.tr.abs args.view)
        d c l' with e | ⟨msg, sigs, hev, hcr, e⟩
      · exact Or.inl e
      · right
        have hcr' := hcr
        simp only [AbstractView.CommitReceiveTransitionOk] at hcr'
        obtain ⟨-, hsend, hcomm, -, hval, -, -⟩ := hcr'
        rw [e]
        refine ⟨rfl, ?_, hsend, ?_, ?_⟩
        · exact (pi_computeCommittable_iff _).1
            (by simpa [stv, AbstractView.proxy_old, AbstractView.summarize]
                 using hcomm)
        · simp only [Option.get!_some]; exact hval
        · rw [hvp]
          exact pi_viewProof_of_commit pcall args.ca.crypto vcodec stv _ d c l'
              (by rw [hev]; exact hcr)
    · rcases pi_nextNodeLocal_vcsent pcall args.ca.crypto vcodec stv trv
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
          have hk := pi_nextNodeLocal_vproof_keep pcall args.ca.crypto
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

theorem pi_timed_out_persist {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (h4 : args.stk.nodes[dest]!.get! = args.node)
    (htime : args.node.time ≤ args.stk.time) (j : NodeID)
    (ht : AbstractView.NodeTimedOut args.stk.time args.stk.extra.params
        args.stk.nodes j) :
    AbstractView.NodeTimedOut args.stk.time (nextExtraView' args).params
      (args.stk.nodes.set dest (some (nextNodeView' args))) j := by
  have hp := (pi_view_extra_facts args dest ctx l hloc h2 h3).1
  have hv := (pi_view_node_facts args dest ctx l hloc h2 h3 htime).1
  rw [AbstractView.nodeTimedOut_iff] at ht
  obtain ⟨hj, hs, hvp, hlt⟩ := ht
  simp only [AbstractView.nodeTimedOut_iff, List.length_set, hp,
      List.getElem!_set_option]
  refine ⟨hj, ?_⟩
  split_ifs with h
  · obtain ⟨rfl, -⟩ := h
    rw [h4] at hvp hlt
    have := hv hvp
    simp only [Option.isSome_some, Option.get!_some, this.1, this.2, true_and]
    exact ⟨hvp, hlt⟩
  · exact ⟨hs, hvp, hlt⟩

theorem pi_not_none_timed_out {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (h4 : args.stk.nodes[dest]!.get! = args.node)
    (htime : args.node.time ≤ args.stk.time)
    (ht : ¬ AbstractView.NoNodesTimedOut args.stk.time args.stk.extra.params
        args.stk.nodes) :
    ¬ AbstractView.NoNodesTimedOut args.stk.time (nextExtraView' args).params
      (args.stk.nodes.set dest (some (nextNodeView' args))) := by
  intro hn
  apply ht
  intro j hj
  exact hn j (pi_timed_out_persist args dest ctx l hloc h2 h3 h4 htime j hj)

theorem pi_partial_node_step {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (epc epc' : ValueCertificate → Option ViewValue) (id : NodeID)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (h4 : args.stk.nodes[dest]!.get! = args.node)
    (hpre : PartialViewStateInvar1 epc args.ca.pcall0 args.ca.codec
        args.stk args.view)
    (hinv : ViewStateInvar1 epc args.ca.pcall0 args.stk args.ca.codec args.view)
    (hinv' :
      let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
      let stk' :=
        { args.stk with extra := nextExtraView' args, nodes := nodes' }
      ViewStateInvar1 epc' args.ca.pcall0 stk' args.ca.codec args.view)
    (hmono : AbstractView.CheckEarlierPrepareCertificateMonotonic epc epc') :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let stk' := { args.stk with extra := nextExtraView' args, nodes := nodes' }
    PartialNodeInvarAt1 epc' args.ca.pcall0 args.ca.codec stk'
      args.view id := by
  intro nodes' stk'
  obtain ⟨-, hpn⟩ := hpre
  obtain ⟨hview, -, -, -, -, -, hni⟩ := hinv
  obtain ⟨-, -, -, -, -, -, hni'⟩ := hinv'
  have htime : args.node.time ≤ args.stk.time := by
    have := (hni dest ⟨h2, h3⟩).2.2.1
    rwa [h4] at this
  obtain ⟨hpar, hsend, hpriv⟩ := pi_view_extra_facts args dest ctx l hloc h2 h3
  obtain ⟨hvk, hpc, hcc, hvc⟩ :=
      pi_view_node_facts args dest ctx l hloc h2 h3 htime
  have hcomm : CommittableView1 args.stk.nodes → CommittableView1 nodes' :=
      fun h => committableView_stable_aux args h dest ctx l hloc h2 h3 h4.symm
  have hnto := pi_not_none_timed_out args dest ctx l hloc h2 h3 h4 htime
  rintro ⟨hid, hs⟩
  have hlen : nodes'.length = args.stk.nodes.length := by simp [nodes']
  have hid' : id < args.stk.nodes.length := by simpa [stk', hlen] using hid
  by_cases hd : dest = id
  · subst hd
    have hn' : stk'.nodes[dest]!.get! = nextNodeView' args := by
      simp [stk', nodes', h2]
    obtain ⟨pa, pb, pc, pd, pe, pf⟩ := hpn dest ⟨h2, h3⟩
    rw [h4] at pa pb pc pd pe pf
    have nb := hni' dest ⟨hid, hs⟩
    rw [hn'] at nb ⊢
    refine ⟨fun ⟨ha1, ha2⟩ => ?_, fun ⟨hb1, hb2⟩ => ?_, fun ⟨hc1, hc2⟩ => ?_,
      fun hd1 => ?_, fun he1 => ?_, fun hf1 => ?_⟩
    · rcases hpc with e | ⟨-, hv, hx⟩ | ⟨hv1, hv2, e⟩
      · rw [e] at ha1 ha2 ⊢
        rw [← pa ⟨ha1, ha2⟩]
        exact hpriv _ (by rw [pa ⟨ha1, ha2⟩]; rfl)
      · exact hx
      · exfalso
        have := (nb.1 ⟨hv1, hv2⟩).1
        rw [e] at ha2
        simp only [Option.get!_some] at ha2
        exact absurd ha2 (ne_of_lt this)
    · rcases hpc with e | ⟨-, hv, hx⟩ | ⟨hv1, hv2, e⟩
      · rw [e] at hb1 hb2 ⊢
        have := pb ⟨hb1, hb2⟩
        rw [← this]; exact hmono _ (by rw [this]; rfl)
      · exact absurd (hv.trans hview) hb2
      · rw [e]; simpa using (nb.1 ⟨hv1, hv2⟩).2
    · rcases hcc with e | ⟨-, -, hs0, hv, -⟩
      · rw [e] at hc1 ⊢
        have hs0 := (pe hc1).2
        rw
            [show (nextExtraView' args).send = args.stk.extra.send
              from hsend hs0]
        exact pc ⟨hc1, hs0⟩
      · rw
            [show (nextExtraView' args).send = args.stk.extra.send
              from hsend hs0]
        exact hv
    · rcases hcc with e | ⟨-, -, -, -, hv⟩
      · rw [e]
        apply pd
        cases h : args.node.vproof with
        | none => rfl
        | some x =>
          have := (hvk (by simp [h])).1
          rw [this, h] at hd1; simp at hd1
      · simp_all
    · rcases hcc with e | ⟨-, hc, hs0, -, -⟩
      · rw [e] at he1
        obtain ⟨hc, hs0⟩ := pe he1
        exact ⟨hcomm hc, by rw [hsend hs0]; exact hs0⟩
      · exact ⟨hcomm hc, by rw [hsend hs0]; exact hs0⟩
    · rcases hvc hf1 with h | h | ⟨hv, hlt⟩
      · exact hnto (pf h)
      · obtain ⟨j, hj, hjs⟩ := (Partition.count1 _).1 h
        have hjl : j < args.stk.nodes.length := by
          simpa [AbstractView.nodesSent] using hj
        simp only [AbstractView.nodesSent, Dafny.Seq.getElem_gen,
          Fin.getElem_fin, Bool.and_eq_true] at hjs
        have hjs' : args.stk.nodes[j]!.isSome = true := by
          rw [getElem!_pos _ j hjl]; exact hjs.1
        have hjv : args.stk.nodes[j]!.get!.vcsent = true := by
          rw [getElem!_pos _ j hjl]; exact hjs.2
        exact hnto ((hpn j ⟨hjl, hjs'⟩).2.2.2.2.2 hjv)
      · intro hn
        apply hn dest
        rw [AbstractView.nodeTimedOut_iff]
        refine ⟨by simpa [stk'] using hid, ?_, ?_, ?_⟩
        · simp [stk', nodes', h2]
        · simp only [stk']; rw [hn']; exact hv
        · simp only [stk']; rw [hn', hpar, hlen]; exact hlt
  · have hn' : stk'.nodes[id]! = args.stk.nodes[id]! := by
      simp [stk', nodes', hd]
    have hs' : args.stk.nodes[id]!.isSome = true := by rw [← hn']; exact hs
    obtain ⟨pa, pb, pc, pd, pe, pf⟩ := hpn id ⟨hid', hs'⟩
    rw [hn']
    refine ⟨fun ha => ?_, fun hb => ?_, fun ⟨hc1, hc2⟩ => ?_, pd,
        fun he1 => ?_, fun hf1 => ?_⟩
    · rw [← pa ha]
      exact hpriv _ (by rw [pa ha]; rfl)
    · have := pb hb
      rw [← this]; exact hmono _ (by rw [this]; rfl)
    · have hs0 := (pe hc1).2
      rw [show (nextExtraView' args).send = args.stk.extra.send from hsend hs0]
      exact pc ⟨hc1, hs0⟩
    · obtain ⟨hc, hs0⟩ := pe he1
      exact ⟨hcomm hc, by rw [hsend hs0]; exact hs0⟩
    · exact hnto (pf hf1)

theorem pi_baseTransitionAt_ctx {K M C NN : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (dest : Nat) (c : JoinProgram.MapContext K C)
    (l : EnumeratedNetwork.LocalTransition NN) (k : K)
    (d' : Nat) (c' : C) (l' : EnumeratedNetwork.LocalTransition NN)
    (h : JoinNetwork.baseTransitionAt codec (.local_ dest c l) k =
        .local_ d' c' l') : d' = dest ∧ c' = c.kctx k := by
  unfold JoinNetwork.baseTransitionAt at h
  cases l <;> simp only at h <;> (repeat' split at h) <;>
                            (try simp only [reduceCtorEq] at h) <;>
    (injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩)

theorem pi_impl_context_kctx {M : Type} (codec : Codec.Bytes (View × M))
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

theorem pi_baseV_ctx {M Nonce : Type} (crypto : Cryptosystem Nonce)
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
  obtain ⟨hd, hc⟩ := pi_baseTransitionAt_ctx _ _ _ _ _ _ _ _ h
  rw [pi_impl_context_kctx] at hc
  subst hc
  exact ⟨hd, rfl, rfl, rfl⟩

theorem pi_interruptWake_vproof {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (h : AbstractView.InterruptWakeTransitionOk st tr) :
    (AbstractView.nextNodeViewProof pcall crypto codec st tr).isSome =
      true := by
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, c, l⟩
  · simp [AbstractView.InterruptWakeTransitionOk] at h
  · cases l with
    | interrupt =>
      have h' := h
      simp only [AbstractView.InterruptWakeTransitionOk] at h'
      obtain ⟨-, hv, hs⟩ := h'
      have hv' : st.node.vproof.isSome = false := by
        cases e : st.node.vproof <;> simp_all
      unfold AbstractView.nextNodeViewProof
      simp only [hv', Bool.false_eq_true, ite_false]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      split
      · rfl
      · rename_i e; rw [e] at hs; exact hs.elim
    | timeout t => simp [AbstractView.InterruptWakeTransitionOk] at h
    | message cr src msg ps =>
       simp [AbstractView.InterruptWakeTransitionOk] at h

theorem pi_stable_step {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (epc : ValueCertificate → Option ViewValue)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (h4 : args.stk.nodes[dest]!.get! = args.node)
    (hpre : PartialViewStateInvar1 epc args.ca.pcall0 args.ca.codec
        args.stk args.view)
    (hinv : ViewStateInvar1 epc args.ca.pcall0 args.stk args.ca.codec args.view)
    (hstep :
      let vcodec := JoinProgram.codecAt args.ca.codec args.view
      let stv := AbstractView.proxy (args.ca.pcall0 vcodec) args.ca.crypto
        args.stk args.node
      match baseV' args.ca.crypto args.ca.codec args.ca.tr.base
        args.ca.qy args.view with
      | .local_ _ vctx _ =>
        AbstractView.ValidContextExtra stv.extra vctx.pp.unseal_ ∧
        AbstractView.ValidContextNodes (args.ca.pcall0 vcodec)
          args.stk.extra.priv args.stk.nodes
          vctx.pp.unseal_ vctx.checkEarlierPrepareCertificate
            args.stk.extra.params.view
      | .global _ => True) :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let ex' := nextExtraView' args
    let leader := ProtocolDefinitions.leader (leader0 := ex'.params.leader0)
      (size := nodes'.length) (view := ex'.params.view)
    NoNodesStartedView1 nodes' →
    ex'.vstable = true ∧
      (leader < nodes'.length ∧ nodes'[leader]!.isSome = true →
      ex'.cstable = true) := by
  intro nodes' ex' leader hns'
  have htime : args.node.time ≤ args.stk.time := by
    have := (hinv.2.2.2.2.2.2 dest ⟨h2, h3⟩).2.2.1
    rwa [h4] at this
  have hvk := (pi_view_node_facts args dest ctx l hloc h2 h3 htime).1
  have hpar := (pi_view_extra_facts args dest ctx l hloc h2 h3).1
  have hlen : nodes'.length = args.stk.nodes.length := by simp [nodes']
  have hdest' :
      nodes'[dest]! = some (nextNodeView' args) := by simp [nodes', h2]
  have hns : NoNodesStartedView1 args.stk.nodes := by
    intro id ⟨hid, hs⟩
    by_cases hd : dest = id
    · subst hd
      rw [h4]
      cases e : args.node.vproof with
      | none => rfl
      | some x =>
        have := (hvk (by simp [e])).1
        have h' := hns' dest ⟨by rw [hlen]; exact h2, by rw [hdest']; rfl⟩
        rw [hdest', Option.get!_some, this, e] at h'
        simp at h'
    · have e : nodes'[id]! = args.stk.nodes[id]! := by simp [nodes', hd]
      have := hns' id ⟨by rw [hlen]; exact hid, by rw [e]; exact hs⟩
      rwa [e] at this
  have hnv :
      args.node.vproof.isNone = true := by rw [← h4]; exact hns dest ⟨h2, h3⟩
  obtain ⟨hvs, hcs⟩ := hpre.1 hns
  have hsend : args.stk.extra.send.isNone = true := by
    cases e : args.stk.extra.send with
    | none => rfl
    | some x => exact absurd hns (hinv.2.2.2.1 (by simp [e]))
  have hnes : ¬ AbstractView.ExistsSent args.stk.nodes := by
    intro h
    obtain ⟨j, hj, hjs⟩ := (Partition.count1 _).1 h
    have hjl :
        j < args.stk.nodes.length := by simpa [AbstractView.nodesSent] using hj
    simp only [AbstractView.nodesSent, Dafny.Seq.getElem_gen, Fin.getElem_fin,
      Bool.and_eq_true] at hjs
    have hjs' : args.stk.nodes[j]!.isSome =
        true := by rw [getElem!_pos _ j hjl]; exact hjs.1
    have hjv : args.stk.nodes[j]!.get!.vcsent =
        true := by rw [getElem!_pos _ j hjl]; exact hjs.2
    have := (hinv.2.2.2.2.2.2 j ⟨hjl, hjs'⟩).2.1 hjv
    have h0 := hns j ⟨hjl, hjs'⟩
    cases e : args.stk.nodes[j]!.get!.vproof <;> simp_all
  have hnto : AbstractView.NoNodesTimedOut args.stk.time args.stk.extra.params
      args.stk.nodes := by
    intro j
    rw [AbstractView.nodeTimedOut_iff]
    rintro ⟨hj, hjs, hjv, -⟩
    have := hns j ⟨hj, hjs⟩
    cases e : args.stk.nodes[j]!.get!.vproof <;> simp_all
  have hlead : leader < nodes'.length ∧ nodes'[leader]!.isSome = true →
      ProtocolDefinitions.leader args.stk.extra.params.leader0
        args.stk.nodes.length
        args.stk.extra.params.view < args.stk.nodes.length ∧
      args.stk.nodes[ProtocolDefinitions.leader args.stk.extra.params.leader0
        args.stk.nodes.length args.stk.extra.params.view]!.isSome = true := by
    rintro ⟨hl1, hl2⟩
    simp only [leader, ex', hpar, hlen] at hl1 hl2
    refine ⟨hl1, ?_⟩
    simp only [nodes', List.getElem!_set_option] at hl2
    split_ifs at hl2 with h
    · rw [← h.1]; exact h3
    · exact hl2
  rcases hb : baseV' args.ca.crypto args.ca.codec args.ca.tr.base
      args.ca.qy args.view with
    g | ⟨d, c, l'⟩
  · obtain ⟨hn, he⟩ := pi_view_global args dest ctx l hloc h2 h3 g hb
    simp only [ex', he]
    exact ⟨hvs, fun hl => hcs (hlead hl)⟩
  · obtain ⟨hd, hn, he⟩ := pi_view_local args dest ctx l hloc h2 h3 d c l' hb
    simp only [hb] at hstep
    obtain ⟨hvce, hvcn⟩ := hstep
    subst hd
    simp only [ex', he, AbstractView.nextExtra]
    set stv := AbstractView.proxy
      (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
      args.ca.crypto args.stk args.node with hstv
    set trv : AbstractView.Transition P Nonce :=
      { base := .local_ d c l', abs := args.ca.tr.abs args.view } with htrv
    have hesent : stv.xz.esent = false := by
      simp [stv, AbstractView.proxy_old, AbstractView.summarize, hnes]
    have hnvs : stv.node.vproof.isSome = false := by
      simp only [stv, AbstractView.proxy_old]; cases e :
          args.node.vproof <;> simp_all
    refine ⟨?_, fun hl => ?_⟩
    · rw [decide_eq_true_eq]
      simp only [AbstractView.NextViewProtocolStable]
      left
      refine ⟨hvs, Or.inr ?_⟩
      rintro (hf | ⟨-, hes⟩)
      · cases l' with
        | timeout t =>
          simp only [AbstractView.NodeFirstSendOk] at hf
          rw [hnvs] at hf; exact absurd hf.2.2.2 (by simp)
        | message cr src msg ps =>
           simp [AbstractView.NodeFirstSendOk, AbstractView.TimeoutOk] at hf
        | interrupt =>
           simp [AbstractView.NodeFirstSendOk, AbstractView.TimeoutOk] at hf
      · cases l' with
        | message cr src msg ps =>
          simp only [AbstractView.NodeEarlySendOk, trv] at hes
          rw [hesent] at hes
          exact absurd hes.2.1 (by simp)
        | timeout t => simp [AbstractView.NodeEarlySendOk] at hes
        | interrupt => simp [AbstractView.NodeEarlySendOk] at hes
    · have hl' := hlead hl
      have hlok : stv.leaderok = true := by
        simp only [stv, AbstractView.proxy_old, AbstractView.leader,
            Bool.and_eq_true]
        exact ⟨decide_eq_true hl'.1, hl'.2⟩
      have hact : stv.xz.active = true := by
        simp [stv, AbstractView.proxy_old, AbstractView.summarize, hnto]
      rw [decide_eq_true_eq]
      simp only [AbstractView.NextCommitProtocolStable, trv, hact, Bool.true_or]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨(hcs hl' : _), trivial⟩)]
      right; left
      simp only [AbstractView.PerturbCommitProtocolStable, hlok]
      rintro (h | ⟨hm, hs⟩ | ⟨hi, hs⟩)
      · exact absurd trivial h
      · rw [show stv.extra.send = args.stk.extra.send from rfl] at hs
        cases e : args.stk.extra.send <;> simp_all
      · cases l' with
        | interrupt =>
          have hw : AbstractView.InterruptWakeTransitionOk stv trv := by
            simp only [AbstractView.InterruptWakeTransitionOk, trv]
            refine ⟨by simpa [stv, AbstractView.proxy_old] using h2, ?_, hs⟩
            simp only [stv, AbstractView.proxy_old]; exact hnv
          have hv := pi_interruptWake_vproof
              (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
              args.ca.crypto (JoinProgram.codecAt args.ca.codec args.view) stv
              trv hw
          rw [← pi_nextNodeLocal_vproof
            (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view)) _ _ _
            _, ← hn] at hv
          have h' := hns' d ⟨by rw [hlen]; exact h2, by rw [hdest']; rfl⟩
          rw [hdest', Option.get!_some] at h'
          cases e : (nextNodeView' args).vproof <;> simp_all
        | message cr src msg ps => simp at hi
        | timeout t => simp at hi

theorem viewContextStepAt1 {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (epcertx : ValueCertificate → Option ViewValue)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (h4 : args.stk.nodes[dest]!.get! = args.node)
    (h5 : ViewStateInvar1 epcertx args.ca.pcall0 args.stk
        args.ca.codec args.view)
    (h6 : PartialViewStateInvar1 epcertx args.ca.pcall0 args.ca.codec
        args.stk args.view) (h7 :
      let eccheck := MultiviewImplementation.checkEarlierPrepareCertificateImpl
        args.ca.qy args.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx)
    (h8 : args.view = 0)
    (h9 : args.stk.extra.params.view = args.view)
    (h10 : ViewZeroExtraContextOk args)
    (h11 : ViewZeroNodesContextOk args) :
    let vcodec := JoinProgram.codecAt args.ca.codec args.view
    let stv := AbstractView.proxy (args.ca.pcall0 vcodec) args.ca.crypto
      args.stk args.node
    let trv : AbstractView.Transition P Nonce :=
      { base := baseV' args.ca.crypto args.ca.codec args.ca.tr.base
          args.ca.qy args.view,
        abs := args.ca.tr.abs args.view }
    match trv.base with
    | .local_ _ vctx _ =>
      AbstractView.ValidContextExtra stv.extra vctx.pp.unseal_ ∧
      AbstractView.ValidContextNodes (args.ca.pcall0 vcodec)
        args.stk.extra.priv args.stk.nodes
        vctx.pp.unseal_ vctx.checkEarlierPrepareCertificate
          args.stk.extra.params.view
    | .global _ => True := by
  have _ := h2; have _ := h3; have _ := h4; have _ := h7
  dsimp only
  rcases hb : baseV' args.ca.crypto args.ca.codec args.ca.tr.base
      args.ca.qy args.view with
    g | ⟨d, c, l'⟩
  · trivial
  · rw [hloc] at hb
    obtain ⟨-, hu, -, -⟩ := pi_baseV_ctx _ _ _ _ _ _ _ _ _ _ hb
    have hu0 :
        c.pp.unseal_ = MultiviewImplementation.unsealImplZero ctx.unseal_ := by
      rw [hu, h8]; simp [MultiviewImplementation.unsealImpl]
    simp only
    rw [hu0]
    simp only [ViewZeroExtraContextOk, hloc] at h10
    refine ⟨fun hs => ?_, (AbstractView.validContextNodes_iff _ _ _ _ _ _).2
      fun id hid => ⟨fun hv => ?_, fun hp => ?_⟩⟩
    · obtain ⟨r1, r2, r3⟩ := h10 hs
      simp only [AbstractView.proxy_old, MultiviewImplementation.unsealImplZero,
        r1, r2,
        Bool.and_self, ite_true, Option.isSome_some, Option.get!_some, true_and]
      exact r3.symm
    · have := h11 id
      simp only [ViewZeroNodesContextOkAt, hloc] at this
      obtain ⟨r1, r2⟩ := this ⟨hid.1, hid.2, hv⟩
      simp only [MultiviewImplementation.unsealImplZero, r1, r2,
        Bool.and_self, ite_true, Option.isSome_some]
    · have hn := (h5.2.2.2.2.2.2 id hid).2.2.2.1 hp
      have hv0 : args.stk.nodes[id]!.get!.pcert.get!.1.view = args.view := by
        have := hn.1; rw [h8] at this ⊢; exact Nat.le_zero.mp this
      have := (h6.2 id hid).1 ⟨hp, hv0⟩
      simp only [AbstractView.checkCertificate, h9, hv0, ite_true]
      exact this

theorem partialInvar_next1 {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (epcertx epcertx' : ValueCertificate → Option ViewValue)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (h4 : args.stk.nodes[dest]!.get! = args.node)
    (h5 : ViewStateInvar1 epcertx args.ca.pcall0 args.stk
        args.ca.codec args.view)
    (h6 : PartialViewStateInvar1 epcertx args.ca.pcall0 args.ca.codec
        args.stk args.view) (h7 :
      let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
      let stk' :=
        { args.stk with extra := nextExtraView' args, nodes := nodes' }
      ViewStateInvar1 epcertx' args.ca.pcall0 stk' args.ca.codec args.view)
    (h8 :
      let eccheck := MultiviewImplementation.checkEarlierPrepareCertificateImpl
        args.ca.qy args.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx)
    (h9 : AbstractView.CheckEarlierPrepareCertificateMonotonic epcertx epcertx')
    (h10 :
      let evt := EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base
      let evtv := JoinProgram.eventFor args.view args.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args.ca.codec args.view
      AbstractView.QueryValidHelper (args.ca.pcall0 vcodec) args.ca.crypto
        vcodec args.stk dest evtv (args.ca.qy.fn args.view))
    (h11 : args.view = 0)
    (h12 : ViewZeroExtraContextOk args)
    (h13 : ViewZeroNodesContextOk args) :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let stk' := { args.stk with extra := nextExtraView' args, nodes := nodes' }
    PartialViewStateInvar1 epcertx' args.ca.pcall0 args.ca.codec stk'
      args.view := by
  have _ := h10
  have hstep :=
      viewContextStepAt1 args epcertx dest ctx l hloc h2 h3 h4 h5 h6 h8
      h11 h5.1 h12 h13
  exact ⟨pi_stable_step args epcertx dest ctx l hloc h2 h3 h4 h6 h5 hstep,
    fun id => pi_partial_node_step args epcertx epcertx' id dest ctx l hloc h2
      h3 h4 h6 h5 h7 h9⟩

theorem composite_certificate_localization_view_aux {P : Type}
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

theorem pi_unsealHelper2_facts (vres : Option (Option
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

theorem viewContextStepAt2 {P M Nonce : Type} (args args1 : NextArgs' P M Nonce)
    (epcertx epcertx1 : ValueCertificate → Option ViewValue)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (h4 : args.stk.nodes[dest]!.get! = args.node)
    (h5 : args.stk.extra.params.view = args.view)
    (dest1 : Nat) (ctx1 : MultiviewAPI.Context)
    (l1 : EnumeratedNetwork.LocalTransition Nonce)
    (hloc1 : args1.ca.tr.base = .local_ dest1 ctx1 l1)
    (h7 : dest1 < args1.stk.nodes.length)
    (h8 : args1.stk.nodes[dest1]!.isSome = true)
    (h9 : args1.stk.nodes[dest1]!.get! = args1.node)
    (h10 : args1.stk.extra.params.view = args1.view)
    (h11 : ViewStateInvar1 epcertx args.ca.pcall0 args.stk
        args.ca.codec args.view)
    (h12 : ViewStateInvar1 epcertx1 args1.ca.pcall0 args1.stk
        args1.ca.codec args1.view)
    (h13 : ViewStateInvar2 epcertx args.ca.pcall0 args.stk args1.stk
        args.ca.codec args.view)
    (h14 : PartialViewStateInvar1 epcertx args.ca.pcall0 args.ca.codec
        args.stk args.view)
    (h15 : PartialViewStateInvar1 epcertx1 args1.ca.pcall0 args1.ca.codec
        args1.stk args1.view) (h16 :
      let eccheck := MultiviewImplementation.checkEarlierPrepareCertificateImpl
        args.ca.qy args.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx)
    (h17 :
      let eccheck1 :=
        MultiviewImplementation.checkEarlierPrepareCertificateImpl args1.ca.qy
        args1.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck1 epcertx1)
    (h18 :
      let evt := EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base
      let evtv := JoinProgram.eventFor args.view args.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args.ca.codec args.view
      AbstractView.QueryValidHelper (args.ca.pcall0 vcodec) args.ca.crypto
        vcodec args.stk dest evtv (args.ca.qy.fn args.view))
    (h19 :
      let evt := EnumeratedNetwork.transitionEvent args1.ca.crypto args1.ca.tr.base
      let evtv := JoinProgram.eventFor args1.view args1.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args1.ca.codec args1.view
      AbstractView.QueryValidHelper (args1.ca.pcall0 vcodec) args1.ca.crypto
        vcodec args1.stk dest1 evtv (args1.ca.qy.fn args1.view))
    (h20 : AbstractView.seqHonest args.stk.nodes = AbstractView.seqHonest
        args1.stk.nodes)
    (h21 : args1.view = args.view+1)
    (h22 : args.ca = args1.ca) :
    let vcodec1 := JoinProgram.codecAt args1.ca.codec args1.view
    let stv1 := AbstractView.proxy (args1.ca.pcall0 vcodec1) args1.ca.crypto
      args1.stk args1.node
    let trv1 : AbstractView.Transition P Nonce :=
      { base := baseV' args1.ca.crypto args1.ca.codec args1.ca.tr.base
          args1.ca.qy args1.view,
        abs := args1.ca.tr.abs args1.view }
    match trv1.base with
    | .local_ _ vctx _ =>
      AbstractView.ValidContextExtra stv1.extra vctx.pp.unseal_ ∧
      AbstractView.ValidContextNodes (args1.ca.pcall0 vcodec1)
        args1.stk.extra.priv args1.stk.nodes
        vctx.pp.unseal_ vctx.checkEarlierPrepareCertificate
          args1.stk.extra.params.view
    | .global _ => True := by
  have _ :=
      hloc; have _ :=
             h2; have _ :=
                  h3; have _ := h4; have _ := h7; have _ := h8; have _ := h9
  have _ := h11; have _ := h12; have _ := h14; have _ := h19
  dsimp only
  rcases hb : baseV' args1.ca.crypto args1.ca.codec args1.ca.tr.base args1.ca.qy
      args1.view with
    g | ⟨d, c, l'⟩
  · trivial
  · rw [hloc1] at hb
    obtain ⟨-, hu, -, hce⟩ := pi_baseV_ctx _ _ _ _ _ _ _ _ _ _ hb
    have hq : args1.ca.qy = args.ca.qy := by rw [h22]
    have hun : ∀ vp, c.pp.unseal_ vp () = MultiviewImplementation.unsealHelper2
        ((args.ca.qy.fn args.view).checkReceivedNewViewMessage
          (MultiviewImplementation.checkEarlierPrepareCertificateImpl
              args.ca.qy (args.view+1))
          vp ()) := by
      intro vp
      rw [hu, h21, hq]
      simp [MultiviewImplementation.unsealImpl,
        MultiviewImplementation.unsealImplNonzero,
        MultiviewImplementation.unsealImplHelper]
    obtain ⟨-, hrecv, -, hcur, -, -, -⟩ := h18
    set pcall :=
        args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view) with hpcall
    set apc := AbstractView.privateCertificateValue pcall.pcertx epcertx
      args.stk.extra.priv args.view with hapc
    have hcl := composite_certificate_localization_view_aux pcall
      args.stk.extra.priv args.ca.qy epcertx args.view hcur h16
    have hfacts : ∀ vp, _ := fun vp => pi_unsealHelper2_facts _
      (pcall.vcertx args.stk.extra.priv apc vp)
      apc (by
        have := hrecv.1 epcertx
          (MultiviewImplementation.checkEarlierPrepareCertificateImpl args.ca.qy
              (args.view+1)) vp
        rw [h5] at this
        exact this hcl)
    refine
      ⟨fun ⟨hs, hs2⟩ => ?_, (AbstractView.validContextNodes_iff _ _ _ _ _ _).2
      fun id hid => ⟨fun hv => ?_, fun hp => ?_⟩⟩
    · obtain ⟨hp1, hp2, hp3⟩ := h13.2.2.2.1 ⟨hs, hs2⟩
      obtain ⟨f1, f2, f3⟩ := hfacts args1.stk.extra.send.get!.2.get!
      simp only [AbstractView.proxy_old]
      rw [hun]
      refine ⟨f1.2 hp1, ?_⟩
      by_cases hn : (pcall.vcertx args.stk.extra.priv apc
          args1.stk.extra.send.get!.2.get!).get!.isNone = true
      · rw [f2 hp1 hn]
        exact Option.isNone_iff_eq_none.mp (hp2 hn)
      · have hn' : (pcall.vcertx args.stk.extra.priv apc
            args1.stk.extra.send.get!.2.get!).get!.isSome = true := by
          cases e : (pcall.vcertx args.stk.extra.priv apc
            args1.stk.extra.send.get!.2.get!).get! <;> simp_all
        obtain ⟨-, hpv⟩ := hp3 hn'
        have e3 := f3 hp1 hn'
        simp only [h5] at hpv
        change (apc _).get! = _ at hpv
        rw [← e3, Option.get!_some] at hpv
        rw [← hpv]
    · have hid1 : @LT.lt Nat _ id args1.stk.nodes.length := hid.1
      have hlen : args.stk.nodes.length = args1.stk.nodes.length := by
        have := congrArg List.length h20; simpa
            [AbstractView.seqHonest, EnumeratedNetwork.honestNodes] using this
      have hsS : args.stk.nodes[id]!.isSome = true := by
        have := congrArg (fun l => l[id]!) h20
        rw [getElem!_pos _ id
          (by simp [AbstractView.seqHonest, EnumeratedNetwork.honestNodes]; omega),
          getElem!_pos _ id
            (by simp [AbstractView.seqHonest, EnumeratedNetwork.honestNodes]; omega)]
            at this
        simp only [AbstractView.seqHonest, EnumeratedNetwork.honestNodes,
            List.getElem_map] at this
        rw [getElem!_pos _ id (by omega)]
        rw [getElem!_pos _ id hid.1] at hid
        rw [this]; exact hid.2
      have hidS : @LT.lt Nat _ id args.stk.nodes.length := by omega
      have hn2 := h13.2.2.2.2.2 id ⟨hidS, hid.1, hsS, hid.2⟩
      have hpc := (hn2.2.2.1 hv).1
      rw [hun]
      exact (hfacts _).1.2 hpc
    · simp only [AbstractView.checkCertificate, h10]
      by_cases hv : args1.stk.nodes[id]!.get!.pcert.get!.1.view = args1.view
      · simp only [hv, ite_true]
        exact (h15.2 id hid).1 ⟨hp, hv⟩
      · simp only [hv, ite_false]
        rw [hce, h17]
        exact (h15.2 id hid).2.1 ⟨hp, hv⟩

theorem partialInvar_next2 {P M Nonce : Type} (args args1 : NextArgs' P M Nonce)
    (epcertx epcertx1 epcertx1' : ValueCertificate → Option ViewValue)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (h4 : args.stk.nodes[dest]!.get! = args.node)
    (h5 : args.stk.extra.params.view = args.view)
    (dest1 : Nat) (ctx1 : MultiviewAPI.Context)
    (l1 : EnumeratedNetwork.LocalTransition Nonce)
    (hloc1 : args1.ca.tr.base = .local_ dest1 ctx1 l1)
    (h7 : dest1 < args1.stk.nodes.length)
    (h8 : args1.stk.nodes[dest1]!.isSome = true)
    (h9 : args1.stk.nodes[dest1]!.get! = args1.node)
    (h10 : args1.stk.extra.params.view = args1.view)
    (h11 : ViewStateInvar1 epcertx args.ca.pcall0 args.stk
        args.ca.codec args.view)
    (h12 : ViewStateInvar1 epcertx1 args1.ca.pcall0 args1.stk
        args1.ca.codec args1.view)
    (h13 : ViewStateInvar2 epcertx args.ca.pcall0 args.stk args1.stk
        args.ca.codec args.view) (h14 :
      let nodes' := args1.stk.nodes.set dest1 (some (nextNodeView' args1))
      let stk' :=
        { args1.stk with extra := nextExtraView' args1, nodes := nodes' }
      ViewStateInvar1 epcertx1' args1.ca.pcall0 stk' args1.ca.codec args1.view)
    (h15 : PartialViewStateInvar1 epcertx args.ca.pcall0 args.ca.codec
        args.stk args.view)
    (h16 : PartialViewStateInvar1 epcertx1 args1.ca.pcall0 args1.ca.codec
        args1.stk args1.view)
    (h17 : AbstractView.CheckEarlierPrepareCertificateMonotonic
        epcertx1 epcertx1')
    (h18 :
      let eccheck := MultiviewImplementation.checkEarlierPrepareCertificateImpl
        args.ca.qy args.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx)
    (h19 :
      let eccheck1 :=
        MultiviewImplementation.checkEarlierPrepareCertificateImpl args1.ca.qy
        args1.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck1 epcertx1)
    (h20 :
      let evt := EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base
      let evtv := JoinProgram.eventFor args.view args.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args.ca.codec args.view
      AbstractView.QueryValidHelper (args.ca.pcall0 vcodec) args.ca.crypto
        vcodec args.stk dest evtv (args.ca.qy.fn args.view))
    (h21 :
      let evt := EnumeratedNetwork.transitionEvent args1.ca.crypto args1.ca.tr.base
      let evtv := JoinProgram.eventFor args1.view args1.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args1.ca.codec args1.view
      AbstractView.QueryValidHelper (args1.ca.pcall0 vcodec) args1.ca.crypto
        vcodec args1.stk dest1 evtv (args1.ca.qy.fn args1.view))
    (h22 : AbstractView.seqHonest args.stk.nodes = AbstractView.seqHonest
        args1.stk.nodes)
    (h23 : args1.view = args.view+1)
    (h24 : args.ca = args1.ca) :
    let nodes' := args1.stk.nodes.set dest1 (some (nextNodeView' args1))
    let stk' :=
      { args1.stk with extra := nextExtraView' args1, nodes := nodes' }
    PartialViewStateInvar1 epcertx1' args1.ca.pcall0 args1.ca.codec stk'
      args1.view := by
  have hstep := viewContextStepAt2 args args1 epcertx epcertx1 dest ctx l hloc
    h2 h3 h4 h5 dest1
    ctx1 l1 hloc1 h7 h8 h9 h10 h11 h12 h13 h15 h16 h18 h19 h20 h21 h22 h23 h24
  exact ⟨pi_stable_step args1 epcertx1 dest1 ctx1 l1 hloc1 h7 h8
    h9 h16 h12 hstep,
    fun id => pi_partial_node_step args1 epcertx1 epcertx1' id dest1 ctx1 l1
      hloc1 h7 h8 h9 h16 h12 h14 h17⟩

theorem establish_queryValid_at {P M Nonce : Type} (args : NextArgs M P Nonce)
    (view : View) (h1 : QueryValidity args)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h3 : dest < args.st.nodes.length) (h4 : args.st.nodes[dest]!.isSome = true)
    (h5 : Dafny.IMap.Mem args.st.extra view)
    (h6 : Dafny.IMap.Mem args.st.nodes[dest]!.get! view)
    (qy : Query) (hqy : args.qy = some qy) :
    let st := args.st

    let cargs : ConstantArgs P M Nonce :=
      { pcall0 := args.pcall0,
        crypto := args.crypto,
        codec := args.codec,
        tr := args.tr,
        qy := qy }

    let args' : NextArgs' P M Nonce :=
      { ca := cargs,
        stk := ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view h5,
          ProofBuilder.nodesOverNat st.nodes view⟩,
        node := (args.st.nodes[dest]!.get! view).get!,
        view := view }

    let evt := EnumeratedNetwork.transitionEvent args'.ca.crypto args'.ca.tr.base
    let evtv := JoinProgram.eventFor args'.view args'.ca.codec.dec evt
    let vcodec := JoinProgram.codecAt args'.ca.codec args'.view
    AbstractView.QueryValidHelper (args'.ca.pcall0 vcodec) args'.ca.crypto
      vcodec args'.stk dest evtv (args'.ca.qy.fn args'.view) := by
  have _ := h3; have _ := h4; have _ := h6
  have hq := h1.2.1
  simp only [QueryValidityHelper, hloc, hqy] at hq
  obtain ⟨h, hv⟩ := hq view
  dsimp only
  rw [hloc]
  exact hv

theorem pi_proxy_at {M P : Type} (pcall0 : PrePrivateCall M P)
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

theorem checkPrepareCertificate_localization_aux {M P Nonce : Type}
    (args : NextArgs M P Nonce) (view : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (qy : Query) (hqy : args.qy = some qy) :
    AbstractView.CheckPrepareCertificateLocalizes
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy view)
      (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
          args.st.extra view) := by
  intro cert
  obtain ⟨hm, -, -⟩ := h1.1 cert.view
  rw [pi_proxy_at _ _ _ _ _ hm]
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

theorem pi_stk_dest (nodes : List (Option Node)) (dest : Nat) (view : View)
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

theorem pi_baseV_eq {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (tr : EnumeratedNetwork.Transition MultiviewAPI.Context Nonce)
    (ctx0 : Context) (q : Query) (view : View) :
    baseV crypto codec tr ctx0 (some q) view =
      baseV' crypto codec tr q view := by
  cases tr <;> rfl

theorem viewContext_step {P M Nonce : Type} (args : NextArgs M P Nonce)
    (view : View) (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : PartialInvarViews args.pcall0 args.codec args.st)
    (h3 : QueryValidity args) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h5 : dest < args.st.nodes.length) (h6 : args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy)
    (h8 : view = 0 → ViewZeroContextOk args) :
    let st := args.st
    let vcodec := JoinProgram.codecAt args.codec view
    let vnodes := ProofBuilder.nodesOverNat st.nodes view
    let trv := transitionV args.crypto args.codec args.tr args.ctx0 args.qy view
    ∃ h : Dafny.IMap.Mem st.extra view,
      (match trv.base with
       | .local_ _ vctx _ =>
         AbstractView.ValidContextExtra (Dafny.IMap.get st.extra view h)
             vctx.pp.unseal_ ∧
         AbstractView.ValidContextNodes (args.pcall0 vcodec)
           (Dafny.IMap.get st.extra view h).priv
           vnodes vctx.pp.unseal_ vctx.checkEarlierPrepareCertificate view
       | .global _ => True) := by
  dsimp only
  obtain ⟨h0, hn0, hp0⟩ := h1.1 view
  refine ⟨h0, ?_⟩
  simp only [transitionV, hqy, pi_baseV_eq]
  obtain ⟨d0, s0, n0⟩ := pi_stk_dest args.st.nodes dest view h5 h6 hn0
  have hm0 : Dafny.IMap.Mem args.st.nodes[dest]!.get! view := hn0 dest ⟨h5, h6⟩
  rcases Nat.eq_zero_or_pos view with hv | hv
  · subst hv
    have hz := h8 rfl
    simp only [ViewZeroContextOk, hloc, hqy] at hz
    obtain ⟨hz1, hz2⟩ := hz ⟨h5, h6⟩ h0 hm0
    obtain ⟨hi1, -⟩ := h1.2.2.2 0 h0 (h1.1 1).1
    have R := viewContextStepAt1 _ _ dest ctx l hloc d0 s0 n0 hi1 (h2 0 h0)
      (checkPrepareCertificate_localization_aux args 0 h1 h3 qy hqy)
        rfl hp0 hz1 hz2
    simp only [hp0] at R
    exact R
  · obtain ⟨v, rfl⟩ : ∃ v : Nat, @Eq Nat view (v + 1) := ⟨view - 1, by omega⟩
    obtain ⟨hv0, hnv, hpv⟩ := h1.1 v
    obtain ⟨dv, sv, nv⟩ := pi_stk_dest args.st.nodes dest v h5 h6 hnv
    obtain ⟨hi1, hi2⟩ := h1.2.2.2 v hv0 h0
    obtain ⟨hi1', -⟩ := h1.2.2.2 (v+1) h0 (h1.1 (v+1+1)).1
    have hm1 : Dafny.IMap.Mem args.st.nodes[dest]!.get! v := hnv dest ⟨h5, h6⟩
    let cargs : ConstantArgs P M Nonce :=
      { pcall0 := args.pcall0, crypto := args.crypto, codec :=
          args.codec, tr := args.tr,
        qy := qy }
    let argsv : NextArgs' P M Nonce :=
      { ca := cargs,
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra v hv0,
          ProofBuilder.nodesOverNat args.st.nodes v⟩,
        node := (args.st.nodes[dest]!.get! v).get!,
        view := v }
    let argsv1 : NextArgs' P M Nonce :=
      { ca := cargs,
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra (v+1) h0, ProofBuilder.nodesOverNat
            args.st.nodes (v+1)⟩,
        node := (args.st.nodes[dest]!.get! (v+1)).get!,
        view := v+1 }
    have hsh : AbstractView.seqHonest argsv.stk.nodes =
        AbstractView.seqHonest argsv1.stk.nodes := by
      simp only [argsv, argsv1]
      rw [mv_seqHonest_over_nat _ _ hnv, mv_seqHonest_over_nat _ _ hn0]
    have R := viewContextStepAt2 argsv argsv1
      (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
          args.st.extra v)
      (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
          args.st.extra (v+1))
      dest ctx l hloc dv sv nv hpv dest ctx l hloc d0 s0 n0 hp0 hi1
        hi1' hi2 (h2 v hv0)
      (h2 (v+1) h0)
        (checkPrepareCertificate_localization_aux args v h1 h3 qy hqy)
      (checkPrepareCertificate_localization_aux args (v+1) h1 h3 qy hqy)
      (establish_queryValid_at args v h3 dest ctx l hloc h5 h6 hv0 hm1 qy hqy)
      (establish_queryValid_at args (v+1) h3 dest ctx l hloc h5 h6 h0 hm0 qy
          hqy) hsh rfl rfl
    simp only [argsv1, cargs, hp0] at R
    exact R

theorem pi_nextExtra_local_at {M P Nonce : Type} (args : NextArgs M P Nonce)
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

theorem pi_nextNodes_local {M P Nonce : Type} (args : NextArgs M P Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) (qy : Query)
    (hqy : args.qy = some qy) (hd : dest < args.st.nodes.length)
    (hs : args.st.nodes[dest]!.isSome = true) :
    (next' args).nodes = args.st.nodes.set dest
      (some (nextNodesHelper' args ctx qy args.st.nodes[dest]!.get!)) := by
  simp only [next', nextNodes', hloc, hqy, hd, hs, and_self, ite_true,
      false_and, ite_false]

theorem pi_nextNodes_helper_at {M P Nonce : Type} (args : NextArgs M P Nonce)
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

theorem pi_nodesOverNat_set (nodes : List (Option Node)) (dest : Nat) (x : Node)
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

theorem pi_next_local_view {M P Nonce : Type} (args : NextArgs M P Nonce)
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
  refine ⟨by rw [hst], by rw [hst], by rw [hst], pi_nextExtra_local_at args dest
                                        ctx l hloc qy hqy hd hs
    view h0 hn, ?_⟩
  rw [pi_nextNodes_local args dest ctx l hloc qy hqy hd hs]
  exact pi_nodesOverNat_set _ _ _ _ _
      (pi_nextNodes_helper_at args dest ctx l hloc qy hqy hd hs view h0 hn)

theorem pi_next_other {M P Nonce : Type} (args : NextArgs M P Nonce)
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

theorem pi_extra_global_get {M P Nonce : Type} (args : NextArgs M P Nonce)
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

theorem pi_priv_mono {M P Nonce : Type} (args : NextArgs M P Nonce)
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
    have e := pi_nextExtra_local_at args dest ctx l hloc qy hqy hd hs v hv hn
    have hv' :
        Dafny.IMap.Mem (next' args).extra v := by simp [Dafny.IMap.Mem, e]
    refine ⟨hv', fun cert hc => ?_⟩
    have hget := Dafny.IMap.get_eq _ v hv'
    rw [e] at hget
    rw [← Option.some_inj.mp hget]
    obtain ⟨d0, s0, -⟩ := pi_stk_dest args.st.nodes dest v hd hs hnv
    exact (pi_view_extra_facts
      { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
                 args.codec, tr := args.tr,
                qy := qy },
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra v hv,
          ProofBuilder.nodesOverNat args.st.nodes v⟩,
        node := (args.st.nodes[dest]!.get! v).get!,
        view := v } dest ctx l hloc d0 s0).2.2 cert hc
  · obtain ⟨-, -, -, he⟩ := pi_next_other args hL
    rcases he with he | he
    · have hv' : Dafny.IMap.Mem (next' args).extra v := by rw [he]; exact hv
      refine ⟨hv', fun cert _ => ?_⟩
      rw [Dafny.IMap.get_congr _ _ he v hv' hv]
    · obtain ⟨hg, eg⟩ := pi_extra_global_get args v hv
      have hv' : Dafny.IMap.Mem (next' args).extra v := by rw [he]; exact hg
      refine ⟨hv', fun cert _ => ?_⟩
      rw [Dafny.IMap.get_congr _ _ he v hv' hg, eg]

theorem view_checkEarlierPrepareCertificateMonotonic_aux {M P Nonce : Type}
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
  obtain ⟨hm', hmono⟩ := pi_priv_mono args h1.1 pcert.view hm
  simp only [pi_proxy_at _ _ _ _ _ hm, pi_proxy_at _ _ _ _ _ hm'] at hs ⊢
  split_ifs at hs ⊢ with hv
  · rfl
  · exact hmono pcert hs

theorem pi_proxy_privs {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (ex ex' : ExtraState P)
    (view : View) (h : extraPrivs ex = extraPrivs ex') :
    checkEarlierPrepareCertificateProxy pcall0 codec ex view =
      checkEarlierPrepareCertificateProxy pcall0 codec ex' view :=
  congrArg (fun privs => fun (pcert : ValueCertificate) =>
    if h : ¬ Dafny.IMap.Mem privs pcert.view then none
    else checkEarlierPrepareCertificateProxyPriv pcall0 codec
      (Dafny.IMap.get privs pcert.view (not_not.mp h)) view pcert) h

theorem pi_partial_time {P M : Type} (epc : ValueCertificate →
        Option ViewValue) (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (stk stk' : AbstractView.State P) (view : View)
    (h : PartialViewStateInvar1 epc pcall0 codec stk view)
    (he : stk'.extra = stk.extra) (hn : stk'.nodes = stk.nodes)
    (ht : stk.time ≤ stk'.time) :
    PartialViewStateInvar1 epc pcall0 codec stk' view := by
  obtain ⟨h2, h3⟩ := h
  refine ⟨by rw [he, hn]; exact h2, fun id => ?_⟩
  have := h3 id
  simp only [PartialNodeInvarAt1, he, hn] at this ⊢
  intro hid
  obtain ⟨a, b, c, d, e, f⟩ := this hid
  refine ⟨a, b, c, d, e, fun hv hno => f hv fun j ⟨hj1, hj2, hj3, hj4⟩ => hno j
      ⟨hj1, hj2, hj3, ?_⟩⟩
  exact lt_of_lt_of_le hj4 ht

theorem partialInvar_next_view {P M Nonce : Type} (args : NextArgs M P Nonce)
    (view : View) (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : PartialInvarViews args.pcall0 args.codec args.st)
    (h3 : QueryValidity args) (h4 : Invar' args.pcall0 args.codec (next' args))
    (h5 : ViewZeroContextOk args) :
    PartialInvarView args.pcall0 args.codec (next' args) view := by
  by_cases hL : ∃ (dest : Nat) (ctx : MultiviewAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
      (qy : Query), args.tr.base = .local_ dest ctx l ∧ args.qy = some qy ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨dest, ctx, l, qy, hloc, hqy, hd, hs⟩ := hL
    intro h'
    obtain ⟨h0, hn0, hp0⟩ := h1.1 view
    have hm0 := hn0 dest ⟨hd, hs⟩
    obtain ⟨est, edl, etm, eex, eno⟩ :=
      pi_next_local_view args dest ctx l hloc qy hqy hd hs view h0 hm0
    have hget := Dafny.IMap.get_eq _ view h'
    rw [eex] at hget
    have hget' := Option.some_inj.mp hget
    obtain ⟨d0, s0, n0⟩ := pi_stk_dest args.st.nodes dest view hd hs hn0
    have hmono :=
        view_checkEarlierPrepareCertificateMonotonic_aux args view h1 h4
    obtain ⟨hv1', -⟩ := h4.2.2.2 view h' (h4.1 (view+1)).1
    simp only [← hget', eno, est, edl, etm] at hv1' ⊢
    obtain ⟨hi1, -⟩ := h1.2.2.2 view h0 (h1.1 (view+1)).1
    let cargs : ConstantArgs P M Nonce :=
      { pcall0 := args.pcall0, crypto := args.crypto, codec :=
          args.codec, tr := args.tr,
        qy := qy }
    rcases Nat.eq_zero_or_pos view with hv | hv
    · subst hv
      have hz := h5
      simp only [ViewZeroContextOk, hloc, hqy] at hz
      obtain ⟨hz1, hz2⟩ := hz ⟨hd, hs⟩ h0 hm0
      exact partialInvar_next1 _ _ _ dest ctx l hloc d0 s0 n0 hi1 (h2 0 h0) hv1'
        (checkPrepareCertificate_localization_aux args 0 h1 h3 qy hqy) hmono
        (establish_queryValid_at args 0 h3 dest ctx l hloc hd hs h0 hm0 qy hqy)
          rfl hz1 hz2
    · obtain ⟨v, rfl⟩ : ∃ v : Nat, @Eq Nat view (v + 1) := ⟨view - 1, by omega⟩
      obtain ⟨hv0, hnv, hpv⟩ := h1.1 v
      obtain ⟨dv, sv, nv⟩ := pi_stk_dest args.st.nodes dest v hd hs hnv
      obtain ⟨hj1, hj2⟩ := h1.2.2.2 v hv0 h0
      have hm1 : Dafny.IMap.Mem args.st.nodes[dest]!.get! v := hnv dest ⟨hd, hs⟩
      let argsv : NextArgs' P M Nonce :=
        { ca := cargs,
          stk := ⟨args.st.stable, args.st.delay, args.st.time,
            Dafny.IMap.get args.st.extra v hv0,
            ProofBuilder.nodesOverNat args.st.nodes v⟩,
          node := (args.st.nodes[dest]!.get! v).get!,
          view := v }
      let argsv1 : NextArgs' P M Nonce :=
        { ca := cargs,
          stk := ⟨args.st.stable, args.st.delay, args.st.time,
            Dafny.IMap.get args.st.extra (v+1) h0, ProofBuilder.nodesOverNat
              args.st.nodes (v+1)⟩,
          node := (args.st.nodes[dest]!.get! (v+1)).get!,
          view := v+1 }
      have hsh : AbstractView.seqHonest argsv.stk.nodes =
            AbstractView.seqHonest argsv1.stk.nodes := by
        simp only [argsv, argsv1]
        rw [mv_seqHonest_over_nat _ _ hnv, mv_seqHonest_over_nat _ _ hn0]
      exact partialInvar_next2 argsv argsv1
        (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
            args.st.extra v)
        (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
            args.st.extra (v+1))
        (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
            (next' args).extra (v+1))
        dest ctx l hloc dv sv nv hpv dest ctx l hloc d0 s0 n0 hp0 hj1 hi1 hj2
          hv1' (h2 v hv0)
        (h2 (v+1) h0) hmono
          (checkPrepareCertificate_localization_aux args v h1 h3 qy hqy)
        (checkPrepareCertificate_localization_aux args (v+1) h1 h3 qy hqy)
        (establish_queryValid_at args v h3 dest ctx l hloc hd hs hv0 hm1 qy hqy)
        (establish_queryValid_at args (v+1) h3 dest ctx l hloc hd hs h0 hm0 qy
            hqy) hsh rfl rfl
  · obtain ⟨eno, -, etm, eex⟩ := pi_next_other args hL
    obtain ⟨h0, -, -⟩ := h1.1 view
    have hpre := h2 view h0
    have hEP : extraPrivs (next' args).extra = extraPrivs args.st.extra := by
      rcases eex with e | e
      · rw [e]
      · rw [e]
        funext v
        unfold extraPrivs
        by_cases hv : Dafny.IMap.Mem args.st.extra v
        · obtain ⟨hg, eg⟩ := pi_extra_global_get args v hv
          rw [dite_eq_left_of_eq_true (eq_true hg), dite_eq_left_of_eq_true
              (eq_true hv), eg]
        · have hg : ¬ Dafny.IMap.Mem (nextExtraGlobal args) v := by
            simp only [Dafny.IMap.Mem, nextExtraGlobal] at hv ⊢
            simp [hv]
          simp only [hv, hg, dite_false]
    have hE : checkEarlierPrepareCertificateProxy args.pcall0 args.codec
        (next' args).extra view =
        checkEarlierPrepareCertificateProxy args.pcall0 args.codec
          args.st.extra view :=
      pi_proxy_privs _ _ _ _ view hEP
    intro h'
    have hg' : Dafny.IMap.get (next' args).extra view h' =
        Dafny.IMap.get args.st.extra view h0 := by
      rcases eex with e | e
      · exact Dafny.IMap.get_congr _ _ e view h' h0
      · obtain ⟨hg, eg⟩ := pi_extra_global_get args view h0
        rw [Dafny.IMap.get_congr _ _ e view h' hg, eg]
    dsimp only
    rw [hE]
    exact pi_partial_time _ _ _ _ _ view hpre (by simp [hg'])
        (by simp [eno]) etm

theorem partialInvar_next_views {P M Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : PartialInvarViews args.pcall0 args.codec args.st)
    (h3 : QueryValidity args) (h4 : Invar' args.pcall0 args.codec (next' args))
    (h5 : ViewZeroContextOk args) :
    PartialInvarViews args.pcall0 args.codec (next' args) :=
  fun view => partialInvar_next_view args view h1 h2 h3 h4 h5

theorem pi_semi_nodes_bang {M P : Type} (codec : Codec.Bytes (View × M))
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

theorem pi_interpretSend {M P : Type} (codec : Codec.Bytes (View × M))
    (pcall0 : PrePrivateCall M P) (st : State P)
    (h0 : Dafny.IMap.Mem st.extra 0)
    (hs : (Dafny.IMap.get st.extra 0 h0).send.isSome = true)
    (hv : (Dafny.IMap.get st.extra 0 h0).send.get!.1.isSome = true) :
    (interpretExtra pcall0 codec st).send =
      some ((Dafny.IMap.get st.extra 0 h0).send.get!.1.get!,
        (Dafny.IMap.get st.extra 0 h0).send.get!.2) := by
  simp only [interpretExtra, interpretExtraHelper]
  rw [dite_eq_left_of_eq_true (eq_true h0)]
  have : ¬ ((Dafny.IMap.get st.extra 0 h0).send.isNone = true ∨
      (Dafny.IMap.get st.extra 0 h0).send.get!.1.isNone = true) := by
    rintro (h | h)
    · cases e : (Dafny.IMap.get st.extra 0 h0).send <;> simp_all
    · cases e : (Dafny.IMap.get st.extra 0 h0).send.get!.1 <;> simp_all
  simp only [this, ite_false]

theorem viewZeroContextOk_from_abstract {M P Nonce : Type}
    (args : NextArgs M P Nonce) (h1 : Invar' args.pcall0 args.codec args.st)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) (h3 :
      let ast := ProofBuilder.semiInterpretStateExtra args.codec
        (interpretExtra args.pcall0) interpretNode args.st
      AbstractMultiview.ValidContextNodes ast.nodes ctx.unseal_ ∧
      AbstractMultiview.ValidContextExtra ast.extra ctx.unseal_) :
    ViewZeroContextOk args := by
  obtain ⟨hn3, he3⟩ := h3
  simp only [ViewZeroContextOk, hloc]
  split
  next dest' ctx' l' qy heq hq =>
    simp only [EnumeratedNetwork.Transition.local_.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    intro ⟨hd, hs⟩ h0 hm0
    obtain ⟨-, hnv0, hp0⟩ := h1.1 0
    obtain ⟨hi1, -⟩ := h1.2.2.2 0 h0 (h1.1 1).1
    refine ⟨?_, fun id => ?_⟩
    · simp only [ViewZeroExtraContextOk, hloc]
      rintro ⟨hs1, hs2⟩
      have hv := hi1.2.1 ⟨rfl, hs1⟩
      have e := pi_interpretSend args.codec args.pcall0 args.st h0 hs1 hv
      have := he3
          (by simp only [ProofBuilder.semiInterpretStateExtra, e]; simp [hs2])
      simp only [ProofBuilder.semiInterpretStateExtra, e, Option.get!_some]
          at this
      obtain ⟨a, b, c⟩ := this
      refine ⟨a, b, ?_⟩
      have hv' :
          (Dafny.IMap.get args.st.extra 0 h0).send.get!.1.isSome = true := hv
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 b
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hv'
      rw [hx, hy] at c ⊢
      simp only [Option.get!_some] at c
      rw [c]
    · simp only [ViewZeroNodesContextOkAt, hloc]
      rintro ⟨hid, his, hvp⟩
      rw [mv_nodesOverNat_bang _ _ hnv0, mv_nodesOverNat_length] at *
      have hid' : id < args.st.nodes.length := hid
      rcases e : args.st.nodes[id]! with _ | m
      · rw [e] at his; cases his
      · rw [e] at hvp
        simp only [Option.map_some, Option.get!_some] at hvp ⊢
        have hm : Dafny.IMap.Mem m 0 := by
          have := hnv0 id ⟨hid', by rw [e]; rfl⟩
          rwa [e] at this
        have := (AbstractMultiview.validContextNodes_iff _ _).1 hn3 id ⟨by simpa
                                                                            [ProofBuilder.semiInterpretStateExtra,
            ProofBuilder.semiInterpretNodes] using hid',
          by simp only [ProofBuilder.semiInterpretStateExtra,
              pi_semi_nodes_bang, e,
            Option.map_some, Option.isSome_some]⟩
        simp only [ProofBuilder.semiInterpretStateExtra, pi_semi_nodes_bang, e,
          Option.map_some, Option.get!_some,
            AbstractMultiview.ValidContextNodeAt] at this
        have hvi : (interpretNode args.codec args.st id m).vproof =
            some (m 0).get!.vproof.get!.1 := by
          unfold interpretNode
          simp only [hm, ite_true, hvp]
          split_ifs <;> rfl
        have h' := this (by rw [hvi]; rfl)
        rw [hvi] at h'
        exact h'
  · trivial

theorem partialInvar_next_local {M P Nonce : Type}
    (args : NextArgs M P Nonce) (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : QueryValidity args) (h3 : Invar' args.pcall0 args.codec (next args))
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st
    PartialInvar args.pcall0 args.codec args.st →
    AbstractMultiview.ValidContextNodes ast.nodes ctx.unseal_ →
    AbstractMultiview.ValidContextExtra ast.extra ctx.unseal_ →
    PartialInvar args.pcall0 args.codec (next args) := by
  intro ast hc' hv' hve
  have hsimp : next args = next' args := simplify_next' args h1.1 h2
  have h3' : Invar' args.pcall0 args.codec (next' args) := hsimp ▸ h3
  have hvz := viewZeroContextOk_from_abstract args h1 dest ctx l hloc ⟨hv', hve⟩
  have hpv := partialInvar_next_views args h1 hc'.1 h2 h3' hvz
  have hsp := next_allSendProvenanceInvar args h1 h3' h2 hc'.2.2
  have hme := next_allMatchEarlierSend args h1 h3' h2 hc'.2.1 hsp
  rw [hsimp]
  exact ⟨hpv, hme, hsp⟩

noncomputable def piI (s : Option (ViewValue × Option ViewProof)) :
    Option (ProtocolDefinitions.Value × Option ViewProof) :=
  if s.isNone = true ∨
    s.get!.1.isNone = true then none else some (s.get!.1.get!, s.get!.2)

theorem pi_interpretSend_i {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h0 : Dafny.IMap.Mem st.extra 0) : (interpretExtra pcall0 codec st).send =
      piI (Dafny.IMap.get st.extra 0 h0).send := by
  simp only [interpretExtra, interpretExtraHelper]
  rw [dite_eq_left_of_eq_true (eq_true h0)]
  rfl

theorem pi_send_c {P M Nonce : Type} (args : NextArgs' P M Nonce)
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
    (nextExtraView' args).send =
      if (args.node.vproof.isNone = true →
          (AbstractView.nextNodeViewProof pcall args.ca.crypto vcodec stv
              trv).isSome = true)
      then AbstractView.nextSend stv trv else args.stk.extra.send := by
  intro vcodec pcall stv trv
  obtain ⟨-, -, he⟩ := pi_view_local args dest ctx l hloc h2 h3 d c l' hb
  rw [he]
  rfl

theorem pi_send_a {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l) :
    (AbstractMultiview.nextExtra pcall crypto codec st tr).send =
      if (st.node.vproof.isNone = true →
          (AbstractMultiview.nextNodeViewProof pcall crypto codec st
              tr).isSome = true)
      then AbstractMultiview.nextSend st tr else st.extra.send := by
  unfold AbstractMultiview.nextExtra
  simp only [hb]

theorem pi_abs_msend {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h0 : Dafny.IMap.Mem args.st.extra 0) (qy : Query)
    (hqy : args.qy = some qy) :
    (interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr args.qy).msend =
    match baseV' args.crypto args.codec args.tr.base qy 0 with
    | .local_ .. => (args.tr.abs 0).msend
    | .global _ => none := by
  have hm :
      interpretMaliciousSend args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr
      args.qy = match baseV' args.crypto args.codec args.tr.base qy 0 with
        | .local_ .. => (args.tr.abs 0).msend
        | .global _ => none := by
    unfold interpretMaliciousSend
    simp only [transitionV, hqy, pi_baseV_eq]
    generalize baseV' args.crypto args.codec args.tr.base qy 0 = b
    cases b <;> rfl
  rw [← hm]
  unfold interpretTransition interpretTransitionHelper
  simp only [h0, not_true_eq_false, ↓reduceDIte]
  split <;> rfl

theorem pi_abs_vproof {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (h2 : QueryValidity args)
    (h0 : Dafny.IMap.Mem args.st.extra 0)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) (qy : Query)
    (hqy : args.qy = some qy)
    (hd : dest < args.st.nodes.length) (hs : args.st.nodes[dest]!.isSome = true)
    (hm : Dafny.IMap.Mem args.st.nodes[dest]!.get! 0)
    (d : Nat) (c : ViewAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (hb : baseV' args.crypto args.codec args.tr.base qy 0 = .local_ d c l') :
    (interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr args.qy).vproof =
    (nextNodeView' (mvArgsAt args qy args.st.nodes[dest]!.get! 0 h0)).vproof.map
      Prod.fst := by
  have hdd : d = dest := by
    have hb' := hb
    rw [hloc] at hb'
    simp only [baseV'] at hb'
    obtain ⟨c', l'', e⟩ := mv_base_at_dest _ _ _ _ _ _ hb'
    cases e; rfl
  subst hdd
  have hnv := mv_node_view_eq' args h1 d ctx l hloc qy hqy
      args.st.nodes[d]!.get! 0 h0 hm
  rw [← hnv]
  obtain ⟨-, -, hc⟩ := h2
  revert hloc hqy hb hd hs hm h0 hnv h1
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, tr, qy'⟩ := args
  simp only at hc ⊢
  subst hc
  intro h1 h0 hqy hb hloc hd hs hm hnv
  subst hqy
  unfold interpretTransition interpretTransitionHelper
  simp only [h0, not_true_eq_false, ↓reduceDIte, transitionV, pi_baseV_eq, hb]
  simp only [hloc, hd, hs, hm, and_self, ite_true]
  cases (nextNodeView _ _ ctx qy _ 0).vproof <;> rfl

theorem pi_baseV0_interrupt {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (dest : Nat)
    (ctx : MultiviewAPI.Context) (q : Query) :
    ∃ c, baseV' crypto codec (.local_ dest ctx .interrupt) q 0 =
      .local_ dest c .interrupt := by
  simp only [baseV', JoinNetwork.baseTransitionAt,
    MultiviewImplementation.context,
    EnumeratedNetwork.transitionEvent, JoinProgram.setOf_, Dafny.Seq.set_]
  simp

theorem pi_baseV0_kind {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (dest : Nat)
    (ctx : MultiviewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce) (q : Query)
    (d : Nat) (c : ViewAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (h : baseV' crypto codec (.local_ dest ctx l) q 0 = .local_ d c l') :
    (l = .interrupt ↔ l' = .interrupt) ∧
    ((∃ a b m p, l = .message a b m p) ↔ (∃ a b m p, l' = .message a b m p)) ∧
    ((∃ t, l = .timeout t) ↔ (∃ t, l' = .timeout t)) := by
  simp only [baseV', JoinNetwork.baseTransitionAt] at h
  cases l with
  | timeout t =>
    injection h with _ _ e; subst e; simp
  | interrupt =>
    simp only [MultiviewImplementation.context, EnumeratedNetwork.transitionEvent] at h
    revert h
    split_ifs <;> intro h <;> cases h <;>
      simp_all [JoinProgram.setOf_, Dafny.Seq.set_]
  | message cr src msg ps =>
    simp only at h
    revert h
    split
    next kmsg hdec =>
      split_ifs <;> intro h <;> cases h <;> simp_all
          [JoinProgram.setOf_, Dafny.Seq.set_, MultiviewImplementation.context,
          EnumeratedNetwork.transitionEvent]
    next hdec =>
      split_ifs <;> intro h <;> cases h <;> simp_all
          [JoinProgram.setOf_, Dafny.Seq.set_, MultiviewImplementation.context,
          EnumeratedNetwork.transitionEvent]

theorem pi_nnvp_unseal {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (d : Nat) (c : ViewAPI.Context) (a : Time) (b : NodeID)
    (m : EnumeratedNetwork.Message) (p : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d c (.message a b m p)) (hn : st.node.vproof = none)
    (x : ViewProof × ViewValue × Option ValueCertificate)
    (hx : AbstractView.nextNodeViewProof pcall crypto codec st tr = some x) :
    (c.pp.unseal_ x.1 ()).isSome = true := by
  obtain ⟨base, abs⟩ := tr
  simp only at hb; subst hb
  unfold AbstractView.nextNodeViewProof at hx
  simp only [hn, Option.isSome_none, Bool.false_eq_true, ite_false,
    AbstractView.InterruptWakeTransitionOk, EnumeratedNetwork.transitionEvent] at hx
  split_ifs at hx with h1 h2
  · simp only [AbstractView.CheckViewProof, hn, Option.isNone_none,
        forall_const] at h1
    injection hx with e; subst e
    exact h1.2
  · injection hx with e; subst e
    exact h2.2.2

theorem pi_final (vpC vpA : Prop) {_ : Decidable vpC} {_ : Decidable vpA}
    (NSC : Option (ViewValue × Option ViewProof)) (NSA : Option
        (ProtocolDefinitions.Value × Option ViewProof))
    (ha : piI NSC = NSA) (hb : NSA ≠ none → (vpC ↔ vpA)) :
    piI (if vpC then NSC else none) = if vpA then NSA else none := by
  by_cases hn : NSA = none
  · subst hn; split_ifs <;> simp_all [piI]
  · have := hb hn
    by_cases h : vpA
    · simp [h, this.2 h, ha]
    · have h' : ¬ vpC := fun h'' => h (this.1 h'')
      simp [h, h', piI]

theorem reachable_node_nextExtra_send {M P Nonce : Type}
    (args : NextArgs M P Nonce) (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : QueryValidity args) (h3 : Invar' args.pcall0 args.codec (next args))
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      (interpretExtra args.pcall0) interpretNode args.st
    let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
        (AbstractMultiview.ExtraTransition (Private P)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := next args

    dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
    →
    let asp := AbstractMultiview.proxy ctx.unseal_
      (interpretPrivateCall args.pcall0 args.codec)
      args.crypto ast ast.nodes[dest]!.get!
    (interpretExtra args.pcall0 args.codec st').send =
      (AbstractMultiview.nextExtra (interpretPrivateCall args.pcall0 args.codec)
        args.crypto args.codec asp atr).send := by
  intro ast atr st' hdv asp
  have hlen : ast.nodes.length = args.st.nodes.length := by
    simp [ast, ProofBuilder.semiInterpretStateExtra,
        ProofBuilder.semiInterpretNodes]
  have hast : ast.nodes = ProofBuilder.semiInterpretNodes interpretNode
      args.codec args.st := rfl
  have hd : dest < args.st.nodes.length := hlen ▸ hdv.1
  have hs : args.st.nodes[dest]!.isSome = true := by
    have := hdv.2; rw [hast, pi_semi_nodes_bang, Option.isSome_map]
        at this; exact this
  obtain ⟨node, hnode⟩ := Option.isSome_iff_exists.1 hs
  have hq : args.qy.isSome = true := by
    have := h2.1; rw [hloc] at this; exact this.1 ⟨hd, hs⟩
  obtain ⟨qy, hqy⟩ := Option.isSome_iff_exists.1 hq
  obtain ⟨h0, hn0, hpv0⟩ := h1.1 0
  have hm : Dafny.IMap.Mem args.st.nodes[dest]!.get! 0 := hn0 dest ⟨hd, hs⟩
  have hsimp : next args = next' args := simplify_next' args h1.1 h2
  have h0' : Dafny.IMap.Mem (next args).extra 0 := (h3.1 0).1
  have e0 := pi_nextExtra_local_at args dest ctx l hloc qy hqy hd hs 0 h0 hm
  rw [show (interpretExtra args.pcall0 args.codec st').send =
       _ from pi_interpretSend_i _ _ _ h0']
  rw [pi_send_a _ _ _ asp atr dest ctx l hloc]
  have hg : Dafny.IMap.get (next args).extra 0 h0' = nextExtraView'
      { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
                 args.codec, tr := args.tr,
                qy := qy },
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra 0 h0,
          ProofBuilder.nodesOverNat args.st.nodes 0⟩,
        node := (args.st.nodes[dest]!.get! 0).get!,
        view := 0 } := by
    revert h0'; rw [hsimp]; intro h0'; exact pv_get_some _ _ _ e0 h0'
  rw [hg]
  have hAS : asp.extra.send = piI (Dafny.IMap.get args.st.extra 0 h0).send :=
    pi_interpretSend_i args.pcall0 args.codec args.st h0
  obtain ⟨d0, s0, n0⟩ := pi_stk_dest args.st.nodes dest 0 hd hs hn0
  obtain ⟨_, _, vsi0, -⟩ := pv_helper_at args.pcall0 args.codec args.st h1 0
  by_cases hsA : (Dafny.IMap.get args.st.extra 0 h0).send.isSome = true
  · have hkeep := (pi_view_extra_facts
      { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
                 args.codec, tr := args.tr,
                qy := qy },
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra 0 h0,
          ProofBuilder.nodesOverNat args.st.nodes 0⟩,
        node := (args.st.nodes[dest]!.get! 0).get!,
        view := 0 } dest ctx l hloc d0 s0).2.1 hsA
    rw [hkeep, ← hAS]
    have hval := vsi0.2.1 ⟨rfl, hsA⟩
    have hAs : asp.extra.send.isSome = true := by
      rw [hAS, piI]
      have : ¬ ((Dafny.IMap.get args.st.extra 0 h0).send.isNone = true ∨
          (Dafny.IMap.get args.st.extra 0 h0).send.get!.1.isNone = true) := by
        rintro (h | h)
        · cases e : (Dafny.IMap.get args.st.extra 0 h0).send <;> simp_all
        · cases e : (Dafny.IMap.get args.st.extra 0 h0).send.get!.1 <;> simp_all
      simp only [this, ite_false, Option.isSome_some]
    simp only [AbstractMultiview.nextSend, hAs, ite_true, ite_self]
  have hn : (Dafny.IMap.get args.st.extra 0 h0).send = none := by
    cases e : (Dafny.IMap.get args.st.extra 0 h0).send <;> simp_all
  have hAn : asp.extra.send = none := by rw [hAS, hn]; simp [piI]
  have hAn' : asp.extra.send.isSome = false := by rw [hAn]; rfl
  have hmsend := pi_abs_msend args h0 qy hqy
  rcases hb :
      baseV' args.crypto args.codec args.tr.base qy 0 with g | ⟨d, c, l'⟩
  · have hx := (pi_view_global
      { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
                 args.codec, tr := args.tr,
                qy := qy },
        stk := ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra 0 h0,
          ProofBuilder.nodesOverNat args.st.nodes 0⟩,
        node := (args.st.nodes[dest]!.get! 0).get!,
        view := 0 } dest ctx l hloc d0 s0 g hb).2
    rw [hx]
    rw [hb] at hmsend
    have hH : ¬ AbstractMultiview.HonestSendTransitionOk asp atr := by
      simp only [AbstractMultiview.HonestSendTransitionOk, atr, hloc]
      cases l with
      | interrupt =>
        obtain ⟨c, hc⟩ := pi_baseV0_interrupt args.crypto args.codec dest ctx qy
        rw [hloc, hc] at hb; cases hb
      | _ => simp
    have hM : ¬ AbstractMultiview.MaliciousSendTransitionOk asp atr := by
      simp only [AbstractMultiview.MaliciousSendTransitionOk, atr, hloc]
      have : atr.abs.msend = none := hmsend
      simp [atr] at this
      simp [this]
    simp only [AbstractMultiview.nextSend, hH, hM, ite_false, hAn, hn, ite_self]
    simp [piI]
  have hb' : baseV' args.crypto args.codec (.local_ dest ctx l) qy 0 =
      .local_ d c l' := by rw [← hloc]; exact hb
  obtain ⟨rfl, hcu, hci, -⟩ :=
      pi_baseV_ctx args.crypto args.codec dest ctx l qy 0 d c l' hb'
  obtain ⟨kI, kM, kT⟩ :=
      pi_baseV0_kind args.crypto args.codec d ctx l qy d c l' hb'
  rw [pi_send_c
    { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
               args.codec, tr := args.tr,
              qy := qy },
      stk := ⟨args.st.stable, args.st.delay, args.st.time,
        Dafny.IMap.get args.st.extra 0 h0,
        ProofBuilder.nodesOverNat args.st.nodes 0⟩,
      node := (args.st.nodes[d]!.get! 0).get!,
      view := 0 } d ctx l hloc d0 s0 d c l' hb]
  rw [hb] at hmsend
  have hvA :=
      pi_abs_vproof args h1.1 h2 h0 d ctx l hloc qy hqy hd hs hm d c l' hb
  dsimp only
  rw [hn]
  have hnodeA : asp.node.vproof =
      ((args.st.nodes[d]!.get! 0).get!).vproof.map Prod.fst := by
    have : asp.node =
        interpretNode args.codec args.st d args.st.nodes[d]!.get! := by
      show ast.nodes[d]!.get! = _
      rw [hast, pi_semi_nodes_bang, hnode]; rfl
    rw [this]
    unfold interpretNode
    simp only [hm, ite_true]
    split <;> (cases hv : ((args.st.nodes[d]!.get! 0).get!).vproof <;> simp)
  have hsize : asp.size = args.st.nodes.length := hlen
  have hpar : asp.extra.params.leader0 =
      (Dafny.IMap.get args.st.extra 0 h0).params.leader0 := by
    simp only [asp, ast, AbstractMultiview.proxy_old,
      ProofBuilder.semiInterpretStateExtra,
      interpretExtra, interpretExtraHelper]
    rw [dite_eq_left_of_eq_true (eq_true h0)]
  have hlead : AbstractMultiview.leader asp.extra.params asp.size =
      AbstractView.leader (Dafny.IMap.get args.st.extra 0 h0).params
        (ProofBuilder.nodesOverNat args.st.nodes 0).length := by
    simp only [AbstractMultiview.leader, AbstractView.leader, hpar, hpv0,
      mv_nodesOverNat_length, hsize]
  have hlok : asp.leaderok =
      (AbstractView.proxy (args.pcall0 (JoinProgram.codecAt args.codec 0))
      args.crypto ⟨args.st.stable, args.st.delay, args.st.time,
        Dafny.IMap.get args.st.extra 0 h0, ProofBuilder.nodesOverNat
          args.st.nodes 0⟩
      ((args.st.nodes[d]!.get! 0).get!)).leaderok := by
    have e1 : asp.leaderok =
        (decide (AbstractMultiview.leader asp.extra.params asp.size <
        ast.nodes.length) && ast.nodes[AbstractMultiview.leader asp.extra.params
            asp.size]!.isSome) := by
      simp only [asp, AbstractMultiview.proxy_old]
    rw [e1, hlead]
    simp only [AbstractView.proxy_old, mv_nodesOverNat_length, hast,
      pi_semi_nodes_bang, Option.isSome_map, mv_nodesOverNat_bang _ _ hn0]
    rw [← hast, hlen]
  have hmsA : atr.abs.msend = (args.tr.abs 0).msend := hmsend
  have hmsI :
      (interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr args.qy).msend = (args.tr.abs 0).msend := hmsend
  rw [hAn]
  have hstvE :
      (AbstractView.proxy (args.pcall0 (JoinProgram.codecAt args.codec 0))
      args.crypto ⟨args.st.stable, args.st.delay, args.st.time,
        Dafny.IMap.get args.st.extra 0 h0, ProofBuilder.nodesOverNat
          args.st.nodes 0⟩
      ((args.st.nodes[d]!.get! 0).get!)).extra.send = none := hn
  have hleadV : ∀ n : AbstractView.Node, AbstractView.leader
      (AbstractView.proxy (args.pcall0 (JoinProgram.codecAt args.codec 0))
        args.crypto ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra 0 h0,
          ProofBuilder.nodesOverNat args.st.nodes 0⟩ n).extra.params
      (AbstractView.proxy (args.pcall0 (JoinProgram.codecAt args.codec 0))
        args.crypto ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra 0 h0,
          ProofBuilder.nodesOverNat args.st.nodes 0⟩ n).size =
      AbstractMultiview.leader asp.extra.params asp.size := fun _ => hlead.symm
  have hlokV : ∀ n : AbstractView.Node,
      (AbstractView.proxy (args.pcall0 (JoinProgram.codecAt args.codec 0))
        args.crypto ⟨args.st.stable, args.st.delay, args.st.time,
          Dafny.IMap.get args.st.extra 0 h0,
          ProofBuilder.nodesOverNat args.st.nodes 0⟩ n).leaderok =
            asp.leaderok :=
    fun _ => hlok.symm
  cases l with
  | timeout t =>
    obtain ⟨t', rfl⟩ := kT.1 ⟨t, rfl⟩
    apply pi_final
    · simp only [AbstractView.nextSend, AbstractView.HonestSendTransitionOk,
        AbstractView.MaliciousSendTransitionOk, AbstractMultiview.nextSend,
        AbstractMultiview.HonestSendTransitionOk,
          AbstractMultiview.MaliciousSendTransitionOk,
        atr, hloc, hAn, hstvE]
      simp [piI]
    · intro hne; exfalso; apply hne
      simp only [AbstractMultiview.nextSend,
        AbstractMultiview.HonestSendTransitionOk,
        AbstractMultiview.MaliciousSendTransitionOk, atr, hloc, hAn]
      simp
  | interrupt =>
    have hl' := kI.1 rfl
    subst hl'
    apply pi_final
    · simp only [AbstractView.nextSend, AbstractView.HonestSendTransitionOk,
        AbstractView.MaliciousSendTransitionOk, AbstractMultiview.nextSend,
        AbstractMultiview.HonestSendTransitionOk,
          AbstractMultiview.MaliciousSendTransitionOk,
        atr, hloc, hAn, hstvE, hci, hlokV, hleadV]
      rcases hI : ctx.interrupt () with ⟨val, pay⟩ | _
      · cases val <;> simp [MultiviewImplementation.interruptImpl, hI, piI]
        by_cases hc : d = AbstractMultiview.leader asp.extra.params asp.size ∧
            asp.leaderok = true
        · simp [hc]
        · have hc' : d = AbstractMultiview.leader asp.extra.params asp.size →
              asp.leaderok = false := fun h => by
            cases hlk : asp.leaderok
            · rfl
            · exact absurd ⟨h, hlk⟩ hc
          simp only [hc, ite_false]; simp only [piI] at *
          rw [ite_eq_left_iff.mpr]
          intro hh; exact absurd (Or.inl hc') hh
      · simp [MultiviewImplementation.interruptImpl, hI, piI]
    · intro hne
      have hdA : d < asp.size := by rw [hsize]; exact hd
      rcases hI : ctx.interrupt () with ⟨val, pay⟩ | _
      swap
      · exfalso; apply hne
        simp
          [AbstractMultiview.nextSend, AbstractMultiview.HonestSendTransitionOk,
          AbstractMultiview.MaliciousSendTransitionOk, atr, hloc, hAn, hI]
      cases val with
      | none =>
        exfalso; apply hne
        simp
          [AbstractMultiview.nextSend, AbstractMultiview.HonestSendTransitionOk,
          AbstractMultiview.MaliciousSendTransitionOk, atr, hloc, hAn, hI]
      | some v =>
        refine iff_of_true (fun hvn => ?_) (fun hvn => ?_)
        · rw [Option.isNone_iff_eq_none, getElem!_pos args.st.nodes d hd] at hvn
          simp only [AbstractView.nextNodeViewProof]
          simp [AbstractView.InterruptWakeTransitionOk,
            AbstractView.proxy_old, hci,
            MultiviewImplementation.interruptImpl, hI,
              mv_nodesOverNat_length, hd, hvn]
        · simp only [AbstractMultiview.nextNodeViewProof]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hvn))]
          simp [AbstractMultiview.InterruptWakeTransitionOk, atr,
              hloc, hI, hdA, hvn]
  | message a b m p =>
    obtain ⟨a', b', m', p', rfl⟩ := kM.1 ⟨a, b, m, p, rfl⟩
    apply pi_final
    · simp only [AbstractView.nextSend, AbstractView.HonestSendTransitionOk,
        AbstractView.MaliciousSendTransitionOk, AbstractMultiview.nextSend,
        AbstractMultiview.HonestSendTransitionOk,
          AbstractMultiview.MaliciousSendTransitionOk,
        atr, hloc, hAn, hstvE, hcu, hlokV, hmsI]
      simp only [MultiviewImplementation.unsealImpl,
        MultiviewImplementation.unsealImplZero, ↓reduceIte]
      rcases hms : (args.tr.abs 0).msend with _ | ms
      · simp [piI]
      · rcases hu : ctx.unseal_ ms () with _ | _ | v
        · simp [hu, piI]
        · simp [hu, piI]
        · cases hlk : asp.leaderok <;> simp [hu, piI]
    · intro _
      obtain ⟨-, hNL, -⟩ := pi_view_local
        { ca := { pcall0 := args.pcall0, crypto := args.crypto,
                   codec := args.codec,
                  tr := args.tr, qy := qy },
          stk := ⟨args.st.stable, args.st.delay, args.st.time,
            Dafny.IMap.get args.st.extra 0 h0,
            ProofBuilder.nodesOverNat args.st.nodes 0⟩,
          node := (args.st.nodes[d]!.get! 0).get!,
          view := 0 } d ctx _ hloc d0 s0 d c _ hb
      have hpc0 : ((args.st.nodes[d]!.get! 0).get!).pcommit = true →
          ((args.st.nodes[d]!.get! 0).get!).pcert.isSome = true := by
        rw [← n0]; exact fun h => ((vsi0.2.2.2.2.2.2 d ⟨d0, s0⟩).2.2.2.2 h).1
      have F1 :=
        (mvf1_node_local_facts (args.pcall0 (JoinProgram.codecAt args.codec 0))
        args.crypto (JoinProgram.codecAt args.codec 0)
        (AbstractView.proxy (args.pcall0 (JoinProgram.codecAt args.codec 0))
          args.crypto ⟨args.st.stable, args.st.delay, args.st.time,
            Dafny.IMap.get args.st.extra 0 h0,
            ProofBuilder.nodesOverNat args.st.nodes 0⟩
              (args.st.nodes[d]!.get! 0).get!)
        { base := .local_ d c (.message a' b' m' p'), abs := args.tr.abs 0 }
        d c (.message a' b' m' p') rfl hpc0).1 (fun t h => by cases h)
      rw [← hNL] at F1
      have hvA' : (interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st
          args.tr args.qy).vproof = (AbstractView.nextNodeViewProof
            (args.pcall0 (JoinProgram.codecAt args.codec 0)) args.crypto
            (JoinProgram.codecAt args.codec 0)
            (AbstractView.proxy (args.pcall0 (JoinProgram.codecAt args.codec 0))
              args.crypto ⟨args.st.stable, args.st.delay, args.st.time,
                Dafny.IMap.get args.st.extra 0 h0,
                ProofBuilder.nodesOverNat args.st.nodes 0⟩
                  (args.st.nodes[d]!.get! 0).get!)
            { base := .local_ d c (.message a' b' m' p'), abs :=
                args.tr.abs 0 }).map Prod.fst := by
        rw [hvA]
        exact congrArg _ F1
      constructor
      · intro hC hvn
        have hvn0 : ((args.st.nodes[d]!.get! 0).get!).vproof.isNone = true := by
          rw [hnodeA] at hvn; simpa using hvn
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hC hvn0)
        have hux := pi_nnvp_unseal _ _ _ _ _ d c a' b' m' p' rfl
          (Option.isNone_iff_eq_none.mp hvn0) x hx
        rw [hcu] at hux
        simp only [MultiviewImplementation.unsealImpl,
          MultiviewImplementation.unsealImplZero, ↓reduceIte] at hux
        have hu2 : (ctx.unseal_ x.1 ()).isSome = true ∧
            (ctx.unseal_ x.1 ()).get!.isSome = true := by
          revert hux; split_ifs with hh <;> simp_all
        have hvx : (interpretTransition args.pcall0 args.cparams args.crypto
            args.codec args.st
            args.tr args.qy).vproof = some x.1 := by rw [hvA', hx]; rfl
        simp only [AbstractMultiview.nextNodeViewProof]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hvn))]
        simp [atr, hloc, AbstractMultiview.InterruptWakeTransitionOk, hvx, hu2]
      · intro hA hvn0
        have hvn : asp.node.vproof.isNone = true := by
          rw [hnodeA]; simpa using hvn0
        have h' := hA hvn
        simp only [AbstractMultiview.nextNodeViewProof] at h'
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hvn))] at h'
        simp only [atr, hloc, AbstractMultiview.InterruptWakeTransitionOk] at h'
        revert hvA'
        generalize AbstractView.nextNodeViewProof
            (args.pcall0 (JoinProgram.codecAt args.codec 0)) args.crypto
            (JoinProgram.codecAt args.codec 0)
            (AbstractView.proxy (args.pcall0 (JoinProgram.codecAt args.codec 0))
              args.crypto ⟨args.st.stable, args.st.delay, args.st.time,
                Dafny.IMap.get args.st.extra 0 h0,
                ProofBuilder.nodesOverNat args.st.nodes 0⟩
                  (args.st.nodes[d]!.get! 0).get!)
            { base := .local_ d c (.message a' b' m' p'), abs :=
                args.tr.abs 0 } = N
        intro hvA'
        rcases N with _ | x
        · exfalso
          rw [Option.isNone_iff_eq_none] at hvn
          simp [hvA', hvn] at h'
        · rfl

end MultiviewRestriction
