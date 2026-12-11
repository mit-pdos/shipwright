import Lib4.LogView.Extra

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogViewRestriction

theorem commit_task_delivers {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (hcx : ViewContextStep args)
    (atask : AbstractLogView.Task)

    (h1 : match atask with | .commitF _ => True | .terminateF _ => False)
    (h2 : QueryValidity args) :

    let vx :=
        cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition LogViewAPI.Context Nonce
        (AbstractLogView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let rtr := restrictedTransition args
    let ctask := (measure_ args.codec atask args.st).2
    ProofBuilder.Fair vx.Tickp (vx.Fair args.crypto args.codec args.pcall0)
      ctask args.st rtr
      → AbstractLogView.Fair ((interpretPrivateCall args.pcall0) args.codec)
        args.crypto args.codec atask ast atr := by
  intro vx ast atr rtr ctask hF
  cases atask with
  | terminateF t => exact h1.elim
  | commitF tdest =>
  simp only [ctask, measure_, ProofBuilder.Fair, vx, cVertex,
    AbstractProtocol2ViewChange.spec,
    AbstractProtocol2ViewChange.Fair, AbstractEphemeralLog.spec,
      AbstractEphemeralLog.Fair] at hF
  simp only [AbstractLogView.Fair, AbstractLogView.fairHelper_old]
  rintro ⟨hnv, ht, hts, hcc, hs, hs2, hse, hcm, hcst, hst⟩
  have hF' : AbstractEphemeralLog.FairHelper
      (args.pcall0.first (AbstractProtocol2ViewChange.codec1
      args.codec)) args.crypto (AbstractProtocol2ViewChange.codec1 args.codec)
        { dest := tdest }
      (AbstractProtocol2ViewChange.state1 args.st)
      (AbstractProtocol2ViewChange.transition1 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)) := hF
  clear hF
  have hatr : atr.base = args.tr.base := rfl
  have hast : ast = abstractStateOf args := rfl
  rw [hast] at hnv ht hts hcc hs hs2 hse hcm hcst hst ⊢
  have htv : tdest < args.st.nodes.length ∧
      args.st.nodes[tdest]!.isSome = true := by
    rw [abstractStateOf_nodes_length] at ht
    rw [abstractStateOf_node, Option.isSome_map] at hts
    exact ⟨ht, hts⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp htv.2
  have hAn : (abstractStateOf args).nodes[tdest]!.get! =
      interpretNodeHelper n := by
    rw [abstractStateOf_node_get args tdest htv.2, hn]; rfl
  have hn1 : (AbstractProtocol2ViewChange.state1 args.st).nodes[tdest]! =
      some n.first := by rw [state1_node, hn]; rfl
  rw [hAn] at hcc
  simp only [interpretNodeHelper] at hcc
  have hcm' : InterpretCommitting args.st := of_decide_eq_true hcm
  have hdl : args.st.extra.first.deadline.isSome = true := by
    rcases hcm' with hd | hd
    · have := hd tdest htv
      rw [hn, Option.get!_some] at this
      simp [Option.isNone_iff_eq_none] at hcc
      rw [hcc] at this; cases this
    · exact hd.2.2.2.1
  rw [AbstractEphemeralLog.fairHelper_old] at hF'
  simp only at hF'
  rw [ite_pos' (state1_honest args.st tdest htv), hn1, Option.get!_some] at hF'
  rw [hatr] at hnv ⊢
  cases hb : args.tr.base with
  | global g =>
    have ht1 := transition1_global args g hb
    rw [ht1] at hF'
    exact (hF' ⟨hcc, trivial, hs, hs2, hse, hdl, hcst, hst⟩).elim
  | local_ dest ctx l =>
    obtain ⟨c1, l1, ht1⟩ := transition1_local args dest ctx l hb
    rw [hb] at hnv
    rw [ht1] at hF'
    simp only at hF'
    have hctx : ∀ hon : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true,
        ∃ q : Query,
          ((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
              (Nonce := Nonce)).Qyp args.crypto args.codec args.pcall0)
          args.st dest (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ∧
          AbstractProtocol2ViewChange.lockstep1 args.codec (.local_ dest
            (LogViewImplementation.context args.codec
              (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx)
                l) =
            .local_ dest c1 l1 := by
      intro hon
      obtain ⟨q, -, hqv, hr⟩ := honestQuery args h2 dest ctx l hb hon
      have ht1e := (transition1_honest args dest ctx l q hon hr).1
      refine ⟨q, hqv, ?_⟩
      have := ht1; rw [ht1e] at this; exact this
    have hvl1 :
        dest < (AbstractProtocol2ViewChange.state1 args.st).nodes.length ∧
        (AbstractProtocol2ViewChange.state1 args.st).nodes[dest]!.isSome =
          true →
        ¬ c1.checkTimedOut () = true := by
      intro hon1
      have hon : dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true := by
        rw [state1_nodes_length, state1_node, Option.isSome_map]
            at hon1; exact hon1
      obtain ⟨q, hqv, hlk⟩ := hctx hon
      obtain ⟨l', el'⟩ := lockstep1_local args.codec dest
        (LogViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx) l
      rw [el'] at hlk
      simp only [EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
      obtain ⟨rfl, -⟩ := hlk
      show ¬ q.second.checkTimedOut () = true
      rw [query_timed_out args dest q hon hqv]
      have := hnv (abstractStateOf_honest args dest hon)
      rw [abstractStateOf_node_get args dest hon.2] at this
      simpa [interpretNodeHelper] using this
    obtain ⟨hmsg, hdd, hcr⟩ := hF' ⟨hcc, hvl1, hs, hs2, hse, hdl, hcst, hst⟩
    subst hdd
    obtain ⟨q, -, hlk⟩ := hctx htv
    cases l with
    | interrupt =>
      simp only [AbstractProtocol2ViewChange.lockstep1,
        EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
      obtain ⟨-, rfl⟩ := hlk
      exact hmsg.elim
    | timeout t =>
      simp only [AbstractProtocol2ViewChange.lockstep1,
        EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
      obtain ⟨-, rfl⟩ := hlk
      exact hmsg.elim
    | message cr src msg ps =>
      simp only [AbstractProtocol2ViewChange.lockstep1] at hlk
      split at hlk
      · simp only [EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
        obtain ⟨rfl, rfl⟩ := hlk
        exact ⟨trivial, rfl, hcr⟩
      · simp only [EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
        obtain ⟨-, rfl⟩ := hlk
        exact hmsg.elim

theorem sent_sub_honest (nodes : List (Option Node)) :
    Partition.sub_ (nodesViewChangeSent nodes)
    (AbstractLogView.seqHonest nodes) = true := by
  rw [Partition.sub_iff]
  refine
      ⟨by simp [nodesViewChangeSent, AbstractLogView.seqHonest,
           EnumeratedNetwork.honestNodes], fun i h h' hi => ?_⟩
  simp only [nodesViewChangeSent, AbstractLogView.seqHonest,
    EnumeratedNetwork.honestNodes, Dafny.Seq.getElem_gen,
    Fin.getElem_fin, Bool.and_eq_true, List.getElem_map] at hi ⊢
  exact hi.1

theorem all_honest_voted_is_majority (nodes : List (Option Node))
    (dest : NodeID)

    (h1 : dest < nodes.length ∧ nodes[dest]!.isSome = true)
    (h2 :
      let hpart := AbstractLogView.seqHonest nodes
      let spart := nodesViewChangeSent nodes
      SeqUtil.find (Partition.compl_ spart hpart) = nodes.length) :

    MajorityViewChangeSent nodes := by
  have hsub := sent_sub_honest nodes
  simp only at h2
  have hlc := (Partition.compl_spec _ _).1 hsub
  have hlh : (AbstractLogView.seqHonest nodes).length = nodes.length := by
    simp [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes]
  have hnone : Partition.count (Partition.compl_ (nodesViewChangeSent nodes)
      (AbstractLogView.seqHonest nodes)) = 0 := by
    rw [← Partition.count_none, Partition.noneN_eq]
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hf : i < SeqUtil.find (Partition.compl_ (nodesViewChangeSent nodes)
          (AbstractLogView.seqHonest nodes)) := by
            rw [h2]; rw [hlc, hlh] at hi; exact hi
      simp only [List.getElem_replicate]
      exact SeqUtil.find_at _ i hf
  have hneg := (Partition.negate _ _ hsub).2
  rw [hnone] at hneg
  have hpos : Partition.count (AbstractLogView.seqHonest nodes) > 0 := by
    rw [Partition.count1]
    refine ⟨dest, by rw [hlh]; exact h1.1, ?_⟩
    simp only [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes, List.getElem_map]
    have := h1.2
    rwa [getElem!_pos nodes dest h1.1] at this
  simp only [MajorityViewChangeSent, Quorum.majority, decide_eq_true_eq]
  omega

theorem next_stable_mono {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h : args.st.stable = true) : (next args).stable = true := by
  cases hb : args.tr.base with
  | global g =>
    rcases next_global_cases args g hb with e | ⟨-, e⟩ | ⟨-, -, e⟩ <;> rw [e]
    · exact h
    · exact h
  | local_ dest ctx l =>
    rw [next_local args dest ctx l hb]
    exact h

theorem measure_nodes_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    (next args).nodes.length = args.st.nodes.length ∧
    (args.st.stable = true → (next args).stable = true) ∧
    AbstractLogView.seqHonest (next args).nodes =
      AbstractLogView.seqHonest args.st.nodes ∧
    Partition.sub_ (nodesViewChangeSent args.st.nodes)
      (nodesViewChangeSent (next args).nodes) = true ∧
    (MajorityViewChangeSent args.st.nodes → MajorityViewChangeSent
        (next args).nodes) := by
  obtain ⟨a, b, c⟩ := viewChange_sent_monotonic_aux args
  exact ⟨next_nodes_length args, next_stable_mono args, a, b, c⟩

theorem terminate_measure {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (atask : AbstractLogView.Task)

    (h1 : match atask with | .terminateF _ => True | .commitF _ => False)
    (h2 : args.st.stable = true) :

    let (amu, ctask) := measure_ args.codec atask args.st
    let (amu', ctask') := measure_ args.codec atask (next args)
    amu' < amu ∨ (amu = amu' ∧ ctask = ctask') := by
  cases atask with
  | commitF t => exact h1.elim
  | terminateF tdest =>
  have hst' := (measure_nodes_step args).2.1 h2
  obtain ⟨hlen, -, hh, hsub, hmono⟩ := measure_nodes_step args
  simp only [measure_, h2, hst', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hm : MajorityViewChangeSent args.st.nodes
  · have hm' := hmono hm
    simp only [hm, hm', not_true_eq_false, ↓reduceIte]
    simp
  · by_cases hm' : MajorityViewChangeSent (next args).nodes
    · simp only [hm, hm', not_true_eq_false, not_false_eq_true, ↓reduceIte]
      left; omega
    · simp only [hm, hm', not_false_eq_true, ↓reduceIte]
      rw [hh, hlen]
      have hmo :=
        Partition.find_compl_mono _ _ _ hsub (sent_sub_honest args.st.nodes)
        (by rw [← hh]; exact sent_sub_honest (next args).nodes)
      have hfl := (SeqUtil.find_spec
        (Partition.compl_ (nodesViewChangeSent (next args).nodes)
        (AbstractLogView.seqHonest args.st.nodes))).1
      have hcl := (Partition.compl_spec (nodesViewChangeSent (next args).nodes)
        (AbstractLogView.seqHonest args.st.nodes)).1
          (by rw [← hh]; exact sent_sub_honest _)
      have hsl : (AbstractLogView.seqHonest args.st.nodes).length =
          args.st.nodes.length := by
        simp [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes]
      rw [hcl, hsl] at hfl
      generalize SeqUtil.find
        (Partition.compl_ (nodesViewChangeSent args.st.nodes)
        (AbstractLogView.seqHonest args.st.nodes)) = a at hmo ⊢
      generalize SeqUtil.find
        (Partition.compl_ (nodesViewChangeSent (next args).nodes)
        (AbstractLogView.seqHonest args.st.nodes)) = b at hmo hfl ⊢
      by_cases hab : a = b
      · subst hab; exact Or.inr ⟨rfl, rfl⟩
      · left
        have : a < b := lt_of_le_of_ne hmo hab
        split_ifs <;> omega

theorem abstract_majority_aligns {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    (AbstractLogView.MajorityViewChangeSent ast.nodes ↔
      AbstractViewChangeVote.MajoritySent
        (AbstractProtocol2ViewChange.nodes2 st.nodes)) := by
  intro ast
  rw [← majorityViewChangeSent_nodes2]
  simp only [AbstractLogView.MajorityViewChangeSent,
    MajorityViewChangeSent, ast,
    ProofBuilder.semiInterpretStateExtra, nodesViewChangeSent_semi_interpret,
    seqHonest_semiInterpretNodes]

theorem sendable_is_majority {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2)
    (id : NodeID) (evt : Event) (qy : Query)

    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h2 : AbstractViewChangeVote.QueryValid (Private := P2) (Message := M2)
      (pcall0.second (AbstractProtocol2ViewChange.codec2 codec))
        (AbstractProtocol2ViewChange.codec2 codec)
      (AbstractProtocol2ViewChange.state2 st) id evt qy.second) :

    let iface := LogViewImplementation.interface codec evt qy
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
    ∀ (eccheck : LogViewAPI.CheckPrepareCertificateQ)
      (vccheck : LogViewAPI.CheckViewProofQ),
      (iface.checkSendableNewViewMessage eccheck vccheck ()).isSome = true →
        AbstractLogView.MajorityViewChangeSent ast.nodes := by
  intro iface ast eccheck vccheck hs
  have hv2 : id < (AbstractProtocol2ViewChange.state2 st).nodes.length ∧
      (AbstractProtocol2ViewChange.state2 st).nodes[id]!.isSome = true := by
    rw [state2_nodes_length, state2_node, Option.isSome_map]; exact h1
  simp only [AbstractViewChangeVote.QueryValid,
      AbstractViewChangeVote.QueryValidHelper] at h2
  obtain ⟨-, hns, -⟩ := (forall_honestNode_iff_get! _ _ _).1 h2.2.1 hv2
  have := (hns (LogViewImplementation.checkCertificate qy.second.getView
    qy.first.checkPrepareCertificate eccheck) vccheck (fun _ => none)).1.mp hs
  unfold AbstractViewChangeVote.MessageReceiveOk at this
  split at this
  · obtain ⟨-, -, -, hm, -⟩ := this
    simp only [AbstractViewChangeVote.proxy, AbstractViewChangeVote.summarize,
      decide_eq_true_eq] at hm
    exact (abstract_majority_aligns codec st).mpr hm
  · exact this.elim

theorem terminate_hypotheses_descend {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (atask : AbstractLogView.Task)

    (h1 : match atask with | .terminateF _ => True | .commitF _ => False)
    (h2 : args.st.stable = true)
    (h3 : MajorityViewChangeSent args.st.nodes)
    (h4 :
      let ast := ProofBuilder.semiInterpretStateExtra args.codec
        interpretExtra interpretNode args.st
      match atask with
      | .commitF dest | .terminateF dest =>
        dest < ast.nodes.length ∧
        ast.nodes[dest]!.isSome = true ∧
        ast.nodes[dest]!.get!.nvrecv = false) :

    let nodes2 := AbstractProtocol2ViewChange.nodes2 args.st.nodes
    AbstractViewChangeVote.MajoritySent nodes2 ∧
    (match atask with
      | .commitF dest | .terminateF dest =>
        dest < nodes2.length ∧
        nodes2[dest]!.isSome = true ∧
        nodes2[dest]!.get!.recv = false) ∧
    (AbstractProtocol2ViewChange.state2 args.st).stable = true := by
  intro nodes2
  refine ⟨(majoritySent_aligns args.st.nodes).mp h3, ?_, h2⟩
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec args.st.nodes
  have hl :=
      ProofBuilder.semiInterpretNodes_spec interpretNode args.codec args.st
  cases atask with
  | commitF dest => exact h1.elim
  | terminateF dest =>
    simp only [ProofBuilder.semiInterpretStateExtra] at h4
    obtain ⟨hd, hs, hr⟩ := h4
    rw [hl] at hd
    rw [semiInterpretNodes_getElem!] at hs hr
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
        (by simpa using hs : args.st.nodes[dest]!.isSome)
    rw [hn] at hr
    simp only [nodes2, nodes2_getElem!, hn]
    refine ⟨by rw [← hl2]; exact hd, rfl, ?_⟩
    simpa [interpretNodeHelper] using hr

theorem terminate_task_rises {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (atask : AbstractLogView.Task)

    (h1 : QueryValidity args)
    (h2 : match atask with | .terminateF _ => True | .commitF _ => False)
    (h4 : args.st.stable = true)
    (h5 : MajorityViewChangeSent args.st.nodes)
    (h6 :
      let ast := ProofBuilder.semiInterpretStateExtra args.codec
        interpretExtra interpretNode args.st
      match atask with
      | .commitF dest | .terminateF dest =>
        dest < ast.nodes.length ∧
        ast.nodes[dest]!.isSome = true ∧
        ast.nodes[dest]!.get!.nvrecv = false) :

    let vx :=
        cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition LogViewAPI.Context Nonce
        (AbstractLogView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let rtr := restrictedTransition args
    let ctask := (measure_ args.codec atask args.st).2
    ProofBuilder.Fair vx.Tickp (vx.Fair args.crypto args.codec args.pcall0)
      ctask args.st rtr
      → AbstractLogView.Fair ((interpretPrivateCall args.pcall0) args.codec)
        args.crypto args.codec atask ast atr := by
  intro vx ast atr rtr ctask hF
  cases atask with
  | commitF t => exact h2.elim
  | terminateF tdest =>
  have hdesc :=
      terminate_hypotheses_descend args (.terminateF tdest) trivial h4 h5 h6
  simp only at hdesc
  obtain ⟨hms2, ⟨htd2, hts2, hnr2⟩, hst2⟩ := hdesc
  simp only [ctask, measure_, h4, h5, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte,
    not_true_eq_false, ProofBuilder.Fair, vx, cVertex,
      AbstractProtocol2ViewChange.spec,
    AbstractProtocol2ViewChange.Fair, AbstractViewChangeVote.spec,
    AbstractViewChangeVote.Fair] at hF
  have hF' : AbstractViewChangeVote.FairHelper
      (args.pcall0.second (AbstractProtocol2ViewChange.codec2
      args.codec)) args.crypto (AbstractProtocol2ViewChange.codec2 args.codec)
        (.receiveF tdest)
      (AbstractProtocol2ViewChange.state2 args.st)
      (AbstractProtocol2ViewChange.transition2 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)) := hF
  clear hF
  simp only [AbstractLogView.Fair, AbstractLogView.fairHelper_old]
  rintro ⟨-, -, -, -, -⟩
  have hatr : atr.base = args.tr.base := rfl
  rw [hatr]
  replace hF' := AbstractViewChangeVote.fairHelper_receiveF_apply hF'
  simp only at hF'
  cases hb : args.tr.base with
  | global g =>
    have ht2 := tr2_global args.codec
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).ctx0 args.st _ g
        (restrictedTransition_global args g hb)
    rw [ht2] at hF'
    exact (hF' ⟨htd2, hts2,
        (by intro h; simp only [AbstractProtocol2ViewChange.state2]
             at h; rw [hnr2] at h; cases h), hms2, hst2⟩).elim
  | local_ dest ctx l =>
    obtain ⟨c2, l2, ht2⟩ := transition2_local args dest ctx l hb
    rw [ht2] at hF'
    simp only at hF'
    obtain ⟨hmsg, hdd, hvs, hsrc, hmro⟩ := hF' ⟨htd2, hts2,
        (by intro h; simp only [AbstractProtocol2ViewChange.state2]
             at h; rw [hnr2] at h; cases h), hms2, hst2⟩
    subst hdd
    have hl2 := AbstractProtocol2ViewChange.nodes2_spec args.st.nodes
    have hon : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true := by
      rw [nodes2_getElem!, Option.isSome_map] at hts2
      exact ⟨by rw [hl2]; exact htd2, hts2⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hon.2
    obtain ⟨q, -, hqv, hr⟩ := honestQuery args h1 dest ctx l hb hon
    have ht2e := (transition1_honest args dest ctx l q hon hr).2
    have hlk : AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ dest
        (LogViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx) l) =
            .local_ dest c2 l2 := by
      have := ht2; rw [ht2e] at this; exact this
    have hal := enter_view_check_aligns args h1 (by rw [hb]; trivial)
        (by rw [hb]; exact hon)
    simp only at hal
    rw [hb, ht2] at hal
    simp only at hal
    have hcc : c2.checkPrepareCertificate =
        checkPrepareCertificate args.st.extra.second.params.view
        args.st.extra.first.priv (applyCodec args.pcall0 args.codec).first.certx
        ctx.checkEarlierPrepareCertificate := by
      funext cert; ext u : 2
      cases u
      exact hal cert
    cases l with
    | interrupt =>
      simp only [AbstractProtocol2ViewChange.lockstep2,
        EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
      obtain ⟨-, rfl⟩ := hlk
      exact hmsg.elim
    | timeout t =>
      simp only [AbstractProtocol2ViewChange.lockstep2,
        EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
      obtain ⟨-, rfl⟩ := hlk
      exact hmsg.elim
    | message cr src msg ps =>
      simp only [AbstractProtocol2ViewChange.lockstep2] at hlk
      cases hdec : args.codec.dec msg with
      | none =>
        simp only [hdec, EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
        obtain ⟨-, rfl⟩ := hlk
        exact hmsg.elim
      | some m =>
        cases m with
        | first b =>
          simp only [hdec, EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
          obtain ⟨-, rfl⟩ := hlk
          exact hmsg.elim
        | second v =>
          simp only [hdec, EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
          obtain ⟨rfl, rfl⟩ := hlk
          refine ⟨trivial, rfl, ?_⟩
          have hc2 : SumCodec2View.codec2 args.codec =
              AbstractProtocol2ViewChange.codec2 args.codec := rfl
          have hms := majoritySent_aligns args.st.nodes
          simp only [EnumeratedNetwork.transitionEvent, LogViewImplementation.context,
            LogViewImplementation.viewChangeContext] at hmro hcc
          rw [hcc] at hmro
          simp only [AbstractViewChangeVote.MessageReceiveOk,
            AbstractProtocol2ViewChange.state2,
            ← hl2, nodes2_getElem!, hn, Option.map_some,
              Option.get!_some] at hmro
          obtain ⟨-, hvs', hsrc', hmaj, hmo, hnr, hvnc⟩ := hmro
          simp only [ast, AbstractLogView.NewViewReceiveTransitionOk,
            EnumeratedNetwork.transitionEvent,
            interpretPrivateCall, interpretEnterNewView, hdec,
            ProofBuilder.semiInterpretStateExtra, interpretExtra,
              interpretPrivate, applyCodec,
            hc2, hn, Option.get!_some, hon.1, true_and, and_true,
              AbstractViewChangeVote.MessageReceiveOk,
            Option.isSome_some]
          have hsn : ∀ o :
              Option Node, Option.map (fun n => n.second) o = (match o with
              | some n => some n.second
              | none => none) := fun o => by cases o <;> rfl
          rw [hsn] at hmo
          have hmaj' :
              decide (MajorityViewChangeSent args.st.nodes) = true := by
            rw [decide_eq_true_iff, hms]; exact of_decide_eq_true hmaj
          rw [ite_pos' ⟨hvs', hsrc'⟩,
              ite_pos' ⟨hvs', hsrc', hmaj', hmo, hnr, hvnc⟩]
          exact hvnc

theorem zip_with_getElem! {α β γ : Type} [Inhabited α]
    [Inhabited β] [Inhabited γ]
    (f : α → β → γ) (a : List α) (b : List β) (i : Nat) (ha : i < a.length)
    (hb : i < b.length) : (List.zipWith f a b)[i]! = f a[i]! b[i]! := by
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos a i ha,
    getElem!_pos b i hb, List.getElem_zipWith]

theorem nvs_getElem! (nodes : List (Option Node)) (i : Nat) :
    (nodesViewChangeSent nodes)[i]! =
      (nodes[i]!.isSome && nodes[i]!.get!.second.send.isSome) := by
  by_cases h : i < nodes.length
  · rw [getElem!_pos _ i (by simp [nodesViewChangeSent]; exact h),
        getElem!_pos nodes i h]
    simp [nodesViewChangeSent]
  · rw [getElem!_neg _ i (by simp [nodesViewChangeSent]; omega),
        getElem!_neg nodes i h]
    rfl

theorem send_task_descends {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (atask : AbstractLogView.Task)

    (h2 : match atask with | .terminateF _ => True | .commitF _ => False)
    (h3 :
      let ast := ProofBuilder.semiInterpretStateExtra args.codec
        interpretExtra interpretNode args.st
      (match args.tr.base with
        | .local_ dest _ _ => dest < ast.nodes.length ∧
            ast.nodes[dest]!.isSome = true
        | .global _ => False)
      → AbstractValidContextNodes args)
    (h4 : args.st.stable = true)
    (h5 : ¬ MajorityViewChangeSent args.st.nodes)
    (h6 :
      let ast := ProofBuilder.semiInterpretStateExtra args.codec
        interpretExtra interpretNode args.st
      match atask with
      | .commitF dest | .terminateF dest =>
        dest < ast.nodes.length ∧
        ast.nodes[dest]!.isSome = true ∧
        AbstractLogView.SomeNodeStarted ast.nodes) :

    let vx :=
        cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
    let rtr := restrictedTransition args
    let ctask := (measure_ args.codec atask args.st).2
    ProofBuilder.Fair vx.Tickp (vx.Fair args.crypto args.codec args.pcall0)
      ctask args.st rtr
      → (measure_ args.codec atask (next args)).1 <
        (measure_ args.codec atask args.st).1 := by
  intro vx rtr ctask hF
  cases atask with
  | commitF t => exact h2.elim
  | terminateF tdest =>
  simp only [ProofBuilder.semiInterpretStateExtra] at h6 h3
  obtain ⟨htd, hts, hsome⟩ := h6
  have hl :=
      ProofBuilder.semiInterpretNodes_spec interpretNode args.codec args.st
  rw [hl] at htd
  rw [semiInterpretNodes_getElem!, Option.isSome_map] at hts
  have hsub := sent_sub_honest args.st.nodes
  have hcl := (Partition.compl_spec _ _).1 hsub
  have hsl : (AbstractLogView.seqHonest args.st.nodes).length =
      args.st.nodes.length := by
    simp [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes]
  have hfl :=
    (SeqUtil.find_spec (Partition.compl_ (nodesViewChangeSent args.st.nodes)
    (AbstractLogView.seqHonest args.st.nodes))).1
  rw [hcl, hsl] at hfl
  have hidl : SeqUtil.find (Partition.compl_ (nodesViewChangeSent args.st.nodes)
      (AbstractLogView.seqHonest args.st.nodes)) < args.st.nodes.length := by
    rcases Nat.lt_or_ge
      (SeqUtil.find (Partition.compl_ (nodesViewChangeSent args.st.nodes)
      (AbstractLogView.seqHonest args.st.nodes)))
        args.st.nodes.length with h | h
    · exact h
    · exact absurd
          (all_honest_voted_is_majority args.st.nodes tdest ⟨htd, hts⟩ (by
        simp only; omega)) h5
  have hfv :=
    (SeqUtil.find_spec (Partition.compl_ (nodesViewChangeSent args.st.nodes)
    (AbstractLogView.seqHonest args.st.nodes))).2 (by rw [hcl, hsl]; exact hidl)
  rw [← getElem!_pos] at hfv
  generalize hidf :
    SeqUtil.find (Partition.compl_ (nodesViewChangeSent args.st.nodes)
    (AbstractLogView.seqHonest args.st.nodes)) = idf at hfv hidl hfl
  rw [Partition.compl_eq hsub, getElem!_pos _ idf
    (by simp [nodesViewChangeSent, hsl]; omega),
    List.getElem_zipWith, ← getElem!_pos, ← getElem!_pos,
      seqHonest_getElem!] at hfv
  rw [getElem!_pos _ idf (by simp [nodesViewChangeSent]; omega)] at hfv
  simp only [nodesViewChangeSent, Dafny.Seq.getElem_gen, Fin.getElem_fin,
    Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff] at hfv
  rw [← getElem!_pos args.st.nodes idf hidl] at hfv
  obtain ⟨hns, hhs⟩ := hfv
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hhs
  rw [hn] at hns
  simp only [Option.isSome_some, Bool.true_eq_false, false_or, Option.get!_some]
      at hns
  simp only [ctask, measure_, h4, h5, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte,
    not_false_eq_true, hidf, ProofBuilder.Fair, vx, cVertex,
      AbstractProtocol2ViewChange.spec,
    AbstractProtocol2ViewChange.Fair, AbstractViewChangeVote.spec,
    AbstractViewChangeVote.Fair] at hF
  have hF' : AbstractViewChangeVote.FairHelper
      (args.pcall0.second (AbstractProtocol2ViewChange.codec2
      args.codec)) args.crypto (AbstractProtocol2ViewChange.codec2 args.codec)
        (.sendF idf)
      (AbstractProtocol2ViewChange.state2 args.st)
      (AbstractProtocol2ViewChange.transition2 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)) := hF
  clear hF
  replace hF' := AbstractViewChangeVote.fairHelper_sendF_apply hF'
  simp only at hF'
  have hn2 : (AbstractProtocol2ViewChange.state2 args.st).nodes[idf]! =
      some n.second := by rw [state2_node, hn]; rfl
  have hes : AbstractViewChangeVote.ExistsStarted
      (AbstractProtocol2ViewChange.state2 args.st).nodes := by
    rw [AbstractViewChangeVote.existsStarted_iff]
    obtain ⟨sid, hsl', hss, hsv⟩ :=
        (AbstractLogView.someNodeStarted_iff _).1 hsome
    rw [hl] at hsl'
    rw [semiInterpretNodes_getElem!] at hss hsv
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp
        (by simpa using hss : args.st.nodes[sid]!.isSome)
    rw [hm] at hsv
    refine
        ⟨sid, by rw [state2_nodes_length]; exact hsl', by
                  rw [state2_node, hm]; rfl, ?_⟩
    rw [state2_node, hm]
    simpa [interpretNodeHelper] using hsv
  have hpre :
      idf < (AbstractProtocol2ViewChange.state2 args.st).nodes.length := by
    rw [state2_nodes_length]; exact hidl
  have hpost : ∃ m, (next args).nodes[idf]! = some m ∧
      m.second.send.isSome = true := by
    cases hb : args.tr.base with
    | global g =>
      have ht2 := tr2_global args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st _ g
          (restrictedTransition_global args g hb)
      rw [ht2] at hF'
      exact (hF'
          ⟨hpre, by rw [hn2]; rfl, by rw [hn2]; simpa using hns, hes, h4⟩).elim
    | local_ dest ctx l =>
      obtain ⟨c2, l2, ht2⟩ := transition2_local args dest ctx l hb
      have hF2 := hF' ⟨hpre, by rw [hn2]; rfl, by rw [hn2]; simpa using hns,
                                                   hes, h4⟩
      rw [ht2] at hF2
      obtain ⟨hdd, hsend⟩ := hF2
      subst hdd
      obtain ⟨c2', l2', ht2', hd⟩ := next_dest args dest ctx l hb n hn
      rw [ht2] at ht2'
      simp only [EnumeratedNetwork.Transition.local_.injEq, true_and] at ht2'
      obtain ⟨rfl, rfl⟩ := ht2'
      refine ⟨_, hd, ?_⟩
      simp only
      apply (vc_nextNodeLocal_send_isSome _ _ _ _ _).mpr
      rw [hn2, Option.get!_some] at hsend
      rw [ht2]
      rcases hsend with hf | ⟨hvs, hsrc, hes'⟩
      · right; left
        generalize AbstractProtocol2ViewChange.transition2 args.codec
          (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
              (Nonce := Nonce)).ctx0 args.st
          (restrictedTransition args) = T at ht2 hf ⊢
        obtain ⟨b2, a2⟩ := T
        simp only at ht2
        subst ht2
        exact hf
      · right; right
        obtain ⟨c, hr⟩ := restrictedTransition_local args dest ctx l hb
        have hlk : AbstractProtocol2ViewChange.lockstep2 args.codec
            (.local_ dest c l) = .local_ dest c2 l2 := by
          rw [← transition2_honest args.codec _ args.st _ dest c l hr
              ⟨hidl, by rw [hn]; rfl⟩]
          exact ht2
        have hmo : AbstractViewChangeVote.MessageOk
            (args.pcall0.second (AbstractProtocol2ViewChange.codec2 args.codec))
              n.second
            (AbstractViewChangeVote.proxy
              (args.pcall0.second
                  (AbstractProtocol2ViewChange.codec2 args.codec))
              (AbstractProtocol2ViewChange.state2 args.st)
              (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest c2 l2))
                n.second).snode
            (match EnumeratedNetwork.Transition.local_ dest c2 l2,
              EnumeratedNetwork.transitionEvent args.crypto
                (EnumeratedNetwork.Transition.local_ dest c2 l2) with
            | .local_ _ _ (.message _ _ lmsg _), .message _ sigs =>
              (args.pcall0.second
                  (AbstractProtocol2ViewChange.codec2 args.codec)).vote lmsg
                  sigs
            | _, _ => none).get!
            c2.checkPrepareCertificate c2.checkViewProof := by
          have := hes'
          unfold AbstractViewChangeVote.NodeEarlySendOk at this
          rw [ht2] at this
          exact this.1
        cases l with
        | interrupt =>
          simp only [AbstractProtocol2ViewChange.lockstep2,
            EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
          obtain ⟨rfl, rfl⟩ := hlk
          simp at hvs
        | timeout t =>
          simp only [AbstractProtocol2ViewChange.lockstep2,
            EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
          obtain ⟨rfl, rfl⟩ := hlk
          simp at hvs
        | message cr src msg ps =>
          simp only [AbstractProtocol2ViewChange.lockstep2] at hlk
          cases hdec : args.codec.dec msg with
          | none =>
            simp only [hdec, EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
            obtain ⟨rfl, rfl⟩ := hlk
            simp at hvs
          | some m =>
            cases m with
            | first b =>
              simp only [hdec, EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
              obtain ⟨rfl, rfl⟩ := hlk
              simp at hvs
            | second v =>
              simp only [hdec, EnumeratedNetwork.Transition.local_.injEq, true_and] at hlk
              obtain ⟨rfl, rfl⟩ := hlk
              simp only [EnumeratedNetwork.transitionEvent] at hvs hsrc hes' hmo ⊢
              refine ⟨hvs, hsrc, ?_, hmo, hes'⟩
              simp [AbstractProtocol2ViewChange.codec2,
                AbstractProtocol2ViewChange.decode2,
                SumCodec2View.decode2, hdec]
  obtain ⟨m, hm, hms⟩ := hpost
  obtain ⟨hlen, -, hh, hsub', hmono⟩ := measure_nodes_step args
  have hst' := (measure_nodes_step args).2.1 h4
  simp only [measure_, h4, hst', h5, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, not_false_eq_true, hidf]
  by_cases hm' : MajorityViewChangeSent (next args).nodes
  · simp only [hm', not_true_eq_false, ↓reduceIte]
    omega
  · simp only [hm', not_false_eq_true, ↓reduceIte]
    rw [hh, hlen]
    have hsub2 : Partition.sub_ (nodesViewChangeSent (next args).nodes)
        (AbstractLogView.seqHonest args.st.nodes) = true := by
      rw [← hh]; exact sent_sub_honest _
    have hle := Partition.find_compl_mono _ _ _ hsub' hsub hsub2
    rw [hidf] at hle
    have hcl2 := (Partition.compl_spec _ _).1 hsub2
    have hfl2 := (SeqUtil.find_spec
      (Partition.compl_ (nodesViewChangeSent (next args).nodes)
      (AbstractLogView.seqHonest args.st.nodes))).1
    rw [hcl2, hsl] at hfl2
    have hne :
        SeqUtil.find (Partition.compl_ (nodesViewChangeSent (next args).nodes)
        (AbstractLogView.seqHonest args.st.nodes)) ≠ idf := by
      intro heq
      have hv := (SeqUtil.find_spec
        (Partition.compl_ (nodesViewChangeSent (next args).nodes)
        (AbstractLogView.seqHonest args.st.nodes))).2
          (by rw [hcl2, hsl, heq]; exact hidl)
      rw [← getElem!_pos] at hv
      rw [heq, Partition.compl_eq hsub2, zip_with_getElem! _ _ _ idf
        (by simp [nodesViewChangeSent, hlen]; omega) (by rw [hsl]; exact hidl),
        nvs_getElem!, hm] at hv
      simp [hms] at hv
    generalize SeqUtil.find
      (Partition.compl_ (nodesViewChangeSent (next args).nodes)
      (AbstractLogView.seqHonest args.st.nodes)) = b at hle hne hfl2 ⊢
    have : idf < b := lt_of_le_of_ne hle (Ne.symm hne)
    split_ifs; omega

theorem task_fair {M1 M2 P1 P2 Nonce : Type} (args : NextArgs M1 M2 P1 P2 Nonce)
    (hcx : ViewContextStep args) (atask : AbstractLogView.Task)

    (h1 : QueryValidity args) :

    let vx :=
        cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition LogViewAPI.Context Nonce
        (AbstractLogView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let rtr := restrictedTransition args
    let (amu, ctask) := measure_ args.codec atask args.st
    let (amu', ctask') := measure_ args.codec atask (next args)
    AbstractLogView.Fair ((interpretPrivateCall args.pcall0) args.codec)
        args.crypto args.codec atask ast atr ∨
    amu' < amu ∨
    (¬ ProofBuilder.Fair vx.Tickp (vx.Fair args.crypto args.codec args.pcall0)
      ctask args.st rtr ∧ amu = amu' ∧ ctask = ctask') := by
  intro vx ast atr rtr
  have hCT := commit_task_delivers args hcx atask
  have hTM := terminate_measure args atask
  have hTR := terminate_task_rises args atask h1
  have hSD := send_task_descends args atask
  simp only at hCT hTM hTR hSD
  generalize hM : measure_ args.codec atask args.st = M at hCT hTM hTR hSD ⊢
  generalize hM' : measure_ args.codec atask (next args) = M' at hTM hSD ⊢
  obtain ⟨amu, ctask⟩ := M
  obtain ⟨amu', ctask'⟩ := M'
  simp only at hCT hTM hTR hSD ⊢
  cases atask with
  | commitF tdest =>
    by_cases hCF :
        ProofBuilder.Fair vx.Tickp (vx.Fair args.crypto args.codec args.pcall0)
        ctask args.st rtr
    · exact Or.inl (hCT trivial h1 hCF)
    · simp only [measure_, Prod.mk.injEq] at hM hM'
      obtain ⟨rfl, rfl⟩ := hM
      obtain ⟨rfl, rfl⟩ := hM'
      exact Or.inr (Or.inr ⟨hCF, rfl, rfl⟩)
  | terminateF tdest =>
    by_cases hstab : args.st.stable = true
    swap
    · left
      simp only [AbstractLogView.Fair, AbstractLogView.fairHelper_old]
      rintro ⟨-, -, -, -, hst⟩
      exact absurd hst hstab
    by_cases hhon : tdest < ast.nodes.length ∧ ast.nodes[tdest]!.isSome = true
    swap
    · left
      simp only [AbstractLogView.Fair, AbstractLogView.fairHelper_old]
      rintro ⟨ht, hs, -, -, -⟩
      exact absurd ⟨ht, hs⟩ hhon
    have hvl : (match args.tr.base with
        | .local_ dest _ _ => dest < ast.nodes.length ∧
                               ast.nodes[dest]!.isSome = true
        | .global _ => False) → AbstractValidContextNodes args := by
      unfold AbstractValidContextNodes
      rcases hb' : args.tr.base with g | ⟨dest, ctx, l⟩
      · intro h; exact h.elim
      · intro hloc
        change dest < (abstractStateOf args).nodes.length ∧
          (abstractStateOf args).nodes[dest]!.isSome = true at hloc
        rw [abstractStateOf_nodes_length, abstractStateOf_node,
          Option.isSome_map] at hloc
        exact (viewContextStep_local args hcx dest ctx l hb' hloc).2.2.1
    rcases hTM trivial hstab with hlt | ⟨he1, he2⟩
    · exact Or.inr (Or.inl hlt)
    by_cases hCF :
        ProofBuilder.Fair vx.Tickp (vx.Fair args.crypto args.codec args.pcall0)
        ctask args.st rtr
    swap
    · exact Or.inr (Or.inr ⟨hCF, he1, he2⟩)
    by_cases hmaj : MajorityViewChangeSent args.st.nodes
    · by_cases hnr : ast.nodes[tdest]!.get!.nvrecv = false
      · exact Or.inl (hTR trivial hstab hmaj ⟨hhon.1, hhon.2, hnr⟩ hCF)
      · left
        simp only [AbstractLogView.Fair, AbstractLogView.fairHelper_old]
        rintro ⟨-, -, hn, -, -⟩
        simp at hnr hn
        rw [hn] at hnr
        cases hnr
    · by_cases hsn : AbstractLogView.SomeNodeStarted ast.nodes
      · exact Or.inr
            (Or.inl (hSD trivial hvl hstab hmaj ⟨hhon.1, hhon.2, hsn⟩ hCF))
      · left
        simp only [AbstractLogView.Fair, AbstractLogView.fairHelper_old]
        rintro ⟨-, -, -, hs, -⟩
        exact absurd hs hsn

theorem traversal_transition_task {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (aparams : List (Option LogViewAPI.Parameters)) :
    let cparams := ProofBuilder.mapParams LogViewImplementation.pp aparams
    let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsTransitionTask
      crypto codec vx.ctx0
      LogViewImplementation.context (Invar pcall0) Orders.Nat_
      interpretExtra interpretNode (interpretTransition pcall0 cparams) measure_
      (vx.extra' crypto codec pcall0) (vx.node' crypto codec pcall0) vx.Tickp
        (vx.Qyp crypto codec pcall0) (vx.Fair crypto codec pcall0)
      (AbstractLogView.Fair (interpretPrivateCall pcall0 codec) crypto codec)
      (AbstractLogView.HonestContextStep (interpretPrivateCall pcall0 codec)) :=
        by
  rintro cparams vx atask st tr qy ⟨-, hq, hcs⟩
  let args : NextArgs M1 M2 P1 P2 Nonce :=
      ⟨crypto, cparams, codec, pcall0, st, tr, qy⟩
  have hcx : ViewContextStep args := hcs
  have h := task_fair args hcx atask hq
  exact h

end LogViewRestriction
