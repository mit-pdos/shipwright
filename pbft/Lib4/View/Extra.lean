import Lib4.View.NodeLocal

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ViewRestriction

theorem v_commit_seqMatch_sub_honest (nodes : List (Option Node))
    (v : Option ViewValue) (hv : v.isSome = true) :
    Partition.sub_ (SpecLibrary.seqMatch (nodesCommitSends nodes) v)
      (AbstractView.seqHonest nodes) = true := by
  rw [Partition.sub_iff]
  refine ⟨by simp [SpecLibrary.seqMatch, nodesCommitSends,
    AbstractView.seqHonest, EnumeratedNetwork.honestNodes], fun i h h' hi => ?_⟩
  simp [SpecLibrary.seqMatch, nodesCommitSends] at hi
  simp only [AbstractView.seqHonest, EnumeratedNetwork.honestNodes, List.getElem_map]
  split at hi
  · rename_i hc; exact hc.1
  · subst hi; simp at hv

theorem v_nodesCommitSends_unique (nodes : List (Option Node))
    (j : NodeID) (h1 : j < nodes.length) (h2 : (SpecLibrary.honestMajorities
      (Partition.count (AbstractView.seqHonest nodes))
      (nodesCommitSends nodes))[j]! = true)
    (h3 : (nodesCommitSends nodes)[j]!.isSome = true) :
    computeCommitSend nodes = (nodesCommitSends nodes)[j]! := by
  unfold NodeID at *
  set hpart := AbstractView.seqHonest nodes with hhpart
  set sends := nodesCommitSends nodes with hsends
  set hm := SpecLibrary.honestMajorities (Partition.count hpart) sends with hhm
  have hlen : sends.length = nodes.length := by simp [hsends, nodesCommitSends]
  have hmlen : hm.length =
      nodes.length := by simp [hhm, SpecLibrary.honestMajorities, hlen]
  have hkj : SeqUtil.find hm ≤ j :=
      SeqUtil.find_le_of_getElem! hm j (by omega) h2
  set k := SeqUtil.find hm with hk
  have hkl : k < nodes.length := by omega
  have hmk : hm[k]! = true := by
    rw [getElem!_pos hm k (by omega)]; exact (SeqUtil.find_spec hm).2 (by omega)
  have unpack : ∀ i, i < nodes.length → hm[i]! = true →
      sends[i]!.isSome = true ∧ Quorum.majority (Partition.count hpart)
          (Partition.count (SpecLibrary.seqMatch sends sends[i]!)) = true := by
    intro i hi hmi
    rw [getElem!_pos hm i (by omega)] at hmi
    rw [getElem!_pos sends i (by omega)]
    simpa [hhm, SpecLibrary.honestMajorities] using hmi
  obtain ⟨hsk, mk⟩ := unpack k hkl hmk
  obtain ⟨-, mj⟩ := unpack j h1 h2
  obtain ⟨i, hi, hij, hik⟩ := Partition.majorities_intersect _ _ _
    (v_commit_seqMatch_sub_honest nodes _ h3)
    (v_commit_seqMatch_sub_honest nodes _ hsk) mj mk
  have match_at : ∀ v, (SpecLibrary.seqMatch sends v)[i]! = true →
      sends[i]! = v := by
    intro v hv
    have hil : i < sends.length := by simpa [SpecLibrary.seqMatch] using hi
    rw [getElem!_pos _ i (by simpa [SpecLibrary.seqMatch] using hil)] at hv
    rw [getElem!_pos sends i hil]
    simpa [SpecLibrary.seqMatch] using hv
  have hjk : sends[j]! = sends[k]! :=
      (match_at _ hij).symm.trans (match_at _ hik)
  rw [hjk]
  have hsk' := hsk
  rw [getElem!_pos sends k (by omega)] at hsk' ⊢
  simp only [hsends, nodesCommitSends, Dafny.Seq.getElem_gen] at hsk' ⊢
  simp only [computeCommitSend, ← hhpart, ← hsends, ← hhm, ← hk]
  split at hsk'
  next hc =>
    simp only [Fin.getElem_fin] at hc ⊢
    rw [getElem!_pos nodes k hkl]
    simp [hkl, hc]
  · simp at hsk'

theorem v_nodesCommitSends_at (nodes : List (Option Node)) (i : Nat)
    (hi : i < nodes.length) : (nodesCommitSends nodes)[i]! =
      if nodes[i]!.isSome = true ∧ nodes[i]!.get!.first.pcert.isSome = true ∧
          nodes[i]!.get!.first.cvote.isSome = true then
        some nodes[i]!.get!.first.pcert.get!.2
      else none := by
  rw [getElem!_pos _ i (by simpa [nodesCommitSends] using hi),
    getElem!_pos nodes i hi]
  simp only [nodesCommitSends, Dafny.Seq.getElem_gen, Fin.getElem_fin]

theorem v_nodesCommitSends_persist (nodes nodes' : List (Option Node))
    (h1 : nodes'.length = nodes.length)
    (h2 : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome)
    (h3 : ∀ i : Nat, i < nodes.length ∧ nodes[i]!.isSome = true ∧
      nodes[i]!.get!.first.pcert.isSome = true → nodes'[i]!.get!.first.pcert =
        nodes[i]!.get!.first.pcert ∧ nodes'[i]!.get!.first.cvote =
          nodes[i]!.get!.first.cvote) (i : Nat) (hi : i < nodes.length)
    (hs : (nodesCommitSends nodes)[i]!.isSome = true) :
    (nodesCommitSends nodes')[i]! = (nodesCommitSends nodes)[i]! := by
  rw [v_nodesCommitSends_at nodes i hi] at hs ⊢
  rw [v_nodesCommitSends_at nodes' i (by omega)]
  split at hs
  next hc =>
    have hp := h3 i ⟨hi, hc.1, hc.2.1⟩
    rw [h2 i hi, hp.1, hp.2]
  · simp at hs

theorem v_computeCommitSend_monotone (nodes nodes' : List (Option Node))
    (h1 : nodes'.length = nodes.length)
    (h2 : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome)
    (h3 : ∀ i : Nat, i < nodes.length ∧ nodes[i]!.isSome = true ∧
      nodes[i]!.get!.first.pcert.isSome = true → nodes'[i]!.get!.first.pcert =
        nodes[i]!.get!.first.pcert ∧ nodes'[i]!.get!.first.cvote =
          nodes[i]!.get!.first.cvote) :
    (computeCommitSend nodes).isSome = true → computeCommitSend nodes' =
        computeCommitSend nodes := by
  intro hc
  have hhon : AbstractView.seqHonest nodes' = AbstractView.seqHonest nodes := by
    apply List.ext_getElem
    · simp [AbstractView.seqHonest, EnumeratedNetwork.honestNodes, h1]
    · intro i hi hi'
      have hil : i < nodes.length := by
        simpa [AbstractView.seqHonest, EnumeratedNetwork.honestNodes] using hi'
      have := h2 i hil
      rw [getElem!_pos nodes' i (by omega), getElem!_pos nodes i hil] at this
      simpa [AbstractView.seqHonest, EnumeratedNetwork.honestNodes] using this
  set honest := Partition.count (AbstractView.seqHonest nodes) with hhonest
  set sends := nodesCommitSends nodes with hsends
  set sends' := nodesCommitSends nodes' with hsends'
  set hm := SpecLibrary.honestMajorities honest sends with hhm
  set id := SeqUtil.find hm with hid
  have hcs : computeCommitSend nodes =
      if id < nodes.length ∧ nodes[id]!.isSome ∧
        nodes[id]!.get!.first.pcert.isSome ∧
        nodes[id]!.get!.first.cvote.isSome then
          some nodes[id]!.get!.first.pcert.get!.2 else none := rfl
  rw [hcs] at hc ⊢
  split at hc
  next hcond =>
    simp only [hcond, and_self, ↓reduceIte]
    have hidl := hcond.1
    have hsid : sends[id]! = some nodes[id]!.get!.first.pcert.get!.2 := by
      rw [hsends, v_nodesCommitSends_at nodes id hidl]
      simp only [hcond, and_self, ↓reduceIte]
    have hlen : sends.length = nodes.length := by
      simp [hsends, nodesCommitSends]
    have hmlen : hm.length =
        nodes.length := by simp [hhm, SpecLibrary.honestMajorities, hlen]
    have hmid : hm[id]! = true := by
      rw [getElem!_pos hm id (by omega)]; exact
          (SeqUtil.find_spec hm).2 (by omega)
    have hmaj : Quorum.majority honest
        (Partition.count (SpecLibrary.seqMatch sends sends[id]!)) = true := by
      rw [getElem!_pos hm id (by omega)] at hmid
      rw [getElem!_pos sends id (by omega)]
      simp only [hhm, SpecLibrary.honestMajorities, Dafny.Seq.getElem_gen,
        Fin.getElem_fin, Bool.and_eq_true] at hmid
      exact hmid.2
    have hpers := v_nodesCommitSends_persist nodes nodes' h1 h2 h3
    have hsid' : sends'[id]! = sends[id]! := hpers id hidl (by rw [hsid]; rfl)
    have hsub : Partition.sub_ (SpecLibrary.seqMatch sends sends[id]!)
        (SpecLibrary.seqMatch sends' sends'[id]!) = true := by
      rw [Partition.sub_iff]
      refine ⟨by simp [SpecLibrary.seqMatch, hsends, hsends',
        nodesCommitSends, h1], fun i h h' hi => ?_⟩
      have hil :
          i < nodes.length := by simpa [SpecLibrary.seqMatch, hlen] using h
      simp only [SpecLibrary.seqMatch, Dafny.Seq.getElem_gen, Fin.getElem_fin,
        decide_eq_true_eq] at hi ⊢
      rw [← getElem!_pos sends i (by omega)] at hi
      rw [← getElem!_pos sends' i (by simpa [hsends', nodesCommitSends,
        h1] using hil), hsid', hpers i hil (by rw [hi, hsid]; rfl), hi]
    have hmaj' : Quorum.majority honest
        (Partition.count (SpecLibrary.seqMatch sends' sends'[id]!)) = true := by
      have hle := Partition.less_eq _ _ hsub
      simp only [Quorum.majority, decide_eq_true_eq] at hmaj ⊢
      omega
    have hm' : (SpecLibrary.honestMajorities
        (Partition.count (AbstractView.seqHonest nodes')) sends')[id]! =
          true := by
      rw [hhon, ← hhonest]
      have hl' : id < sends'.length := by
        simp [hsends', nodesCommitSends, h1]; omega
      rw [getElem!_pos _ id (by simpa [SpecLibrary.honestMajorities] using hl')]
      simp only [SpecLibrary.honestMajorities, Dafny.Seq.getElem_gen,
        Fin.getElem_fin, Bool.and_eq_true]
      rw [← getElem!_pos sends' id hl', hsid', hsid]
      refine ⟨rfl, ?_⟩
      rw [← hsid, ← hsid']; exact hmaj'
    have := v_nodesCommitSends_unique nodes' id (by rw [h1]; exact hidl) hm'
        (by rw [hsid', hsid]; rfl)
    rw [this, hsid', hsid]
  · simp at hc

theorem nodesCommitSends_unique (nodes : List (Option Node))
    (j : NodeID) (h1 : j < nodes.length) (h2 : (SpecLibrary.honestMajorities
      (Partition.count (AbstractView.seqHonest nodes))
      (nodesCommitSends nodes))[j]! = true)
    (h3 : (nodesCommitSends nodes)[j]!.isSome = true) :
    computeCommitSend nodes = (nodesCommitSends nodes)[j]! :=
  v_nodesCommitSends_unique nodes j h1 h2 h3

theorem computeCommitSend_monotonic {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : QueryValidity args) (h2 : Invar args.crypto args.codec args.st) :
    let st := args.st
    let st' := next args
    (computeCommitSend st.nodes).isSome = true →
      computeCommitSend st.nodes = computeCommitSend st'.nodes := by
  intro st st' hc
  simp only [st, st', next_nodes] at hc ⊢
  refine (v_computeCommitSend_monotone _ _ (nextNodes_length args)
    (fun i _ => nextNodes_isSome args i) ?_ hc).symm
  rintro i ⟨-, -, hp⟩
  exact nextNodes_pcert args h1 h2 i hp

theorem validContextNodes_at {M1 M2 P1 P2 Private : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2)
    (pc : AbstractView.PrivateCall Private) (priv : Private)
    (u : PreprepareAPI.UnsealQ) (e : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (v : View) (h : AbstractView.ValidContextNodes pc priv
      (ProofBuilder.semiInterpretNodes interpretNode codec st) u e v)
    (i : Nat) (n : Node) (hn : st.nodes[i]! = some n) :
    AbstractView.ValidContextNodeAt pc priv (interpretNodeHelper n) u e v := by
  have hi : i < st.nodes.length := by
    by_contra hc; rw [getElem!_neg st.nodes i hc] at hn; cases hn
  have := (AbstractView.validContextNodes_iff _ _ _ _ _ _).1 h i
    ⟨by simpa [ProofBuilder.semiInterpretNodes] using hi,
      by rw [semiInterpretNodes_getElem!, hn]; rfl⟩
  rw [semiInterpretNodes_getElem!, hn] at this
  exact this

theorem next_ctx0 {M1 M2 P1 P2 Nonce : Type} (args : NextArgs M1 M2 P1 P2 Nonce)
    (c : Context) (h : QueryValidity args) :
    next { args with ctx0 := c } = next args := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | global g => rfl
  | local_ dest ctx l =>
  by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  · have hq := h.1
    simp only at hq
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp (hq.mp hv)
    simp only [next, nextNodes, nextExtra, transition1_some _ _ _ c ctx0,
      transition2_some _ _ _ c ctx0]
  · simp only [next, nextNodes, nextExtra, hv, ↓reduceIte]

theorem validContext_localizes {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let _atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest ctx _ =>
      let avalidContext :=
        AbstractView.ValidContextNodes apcall ast.extra.priv ast.nodes
        ctx.pp.unseal_ ctx.checkEarlierPrepareCertificate ast.extra.params.view
      let _pcall := applyCodec args.pcall0 args.codec
      let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy

      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true ∧ avalidContext
      →
      EphemeralBroadcastValidContext args.st.nodes ctx.pp.unseal_ ∧
      (match tr2.base with
        | .local_ _ ctx2 _ => ViewChangeValidContext args.st.nodes ctx2
        | .global _ => True)
    | .global _ => True := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
  simp only
  intro ⟨hd, hs, hvc⟩
  have hl : (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  simp only [ProofBuilder.semiInterpretStateExtra, hl,
    semiInterpretNodes_getElem!, Option.isSome_map] at hd hs hvc
  refine ⟨fun i ⟨_, hsi⟩ => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsi
    have := (validContextNodes_at codec st _ _ _ _ _ hvc i n hn).1
    simpa [EphemeralBroadcastValidContextAt, interpretNodeHelper, hn] using this
  · obtain ⟨q, hq, hE, hV⟩ :=
      queryValidity_local ⟨crypto, cparams, codec, ctx0, pcall0, st,
      ⟨.local_ dest ctx l, abs⟩, qy⟩ dest ctx l rfl ⟨hd, hs⟩ h2
    simp only at hq
    subst hq
    obtain ⟨l2, e2⟩ := lockstep2_local codec dest
      (ViewImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx) l
    simp only [transition2, e2]
    obtain ⟨-, -, -, -, -, -, -, -, hloc, -⟩ := hE
    obtain ⟨hgv, -⟩ := hV
    obtain ⟨-, hv, -, -, hNI, -⟩ := h1
    simp only at hv hNI
    intro i ⟨_, hsi⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsi
    obtain ⟨-, -, -, -, hvpm, -⟩ := nodeInvar_some st hNI i n hn
    have hat := validContextNodes_at codec st _ _ _ _ _ hvc i n hn
    simp only [hn, Option.get!_some, ViewChangeValidContextAt]
    simp only [AbstractView.ValidContextNodeAt, interpretNodeHelper, hvpm]
        at hat
    simp only [AbstractProtocol2ViewChange.state2] at hgv
    simp only [AbstractProtocol2ViewChange.state1] at hloc
    refine ⟨fun hvs => ?_, fun ⟨hs1, hs2⟩ => ?_⟩
    · simpa [ViewImplementation.context, ViewImplementation.viewChangeContext,
        ViewImplementation.checkViewProof, RuntimeLibrary.futureOptionBool]
          using hat.1 hvs
    · have := hat.2 (by simp [hs1, hs2])
      simp only [hs1, ↓reduceIte, AbstractView.checkCertificate, interpretExtra,
        interpretPrivateCall, interpretCheckCurrentPrepareCertificate,
          interpretPrivate] at this
      simp
        only [ViewImplementation.context, ViewImplementation.viewChangeContext,
        ViewImplementation.checkCertificate, hgv, ← hv]
      split
      next hc =>
        have hl := hloc n.second.send.get!.get!.1
        rw [hl]; simpa [hc, hv] using this
      next hc =>
        split at this
        · rename_i hc'; exact absurd hc' hc
        · exact this

theorem context_good_localizes {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : InterpretContextOk args.st)
    (h5 :
      let ast := ProofBuilder.semiInterpretStateExtra args.codec
        interpretExtra interpretNode args.st
      let apcall := interpretPrivateCall args.pcall0 args.codec

      match args.tr.base with
      | .local_ dest ctx _ =>
        dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
        →
        AbstractView.ValidContextNodes apcall ast.extra.priv
          ast.nodes ctx.pp.unseal_
          ctx.checkEarlierPrepareCertificate ast.extra.params.view ∧
        AbstractView.ValidContextExtra ast.extra ctx.pp.unseal_
      | .global _ => False) :
    let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy
    match args.tr.base with
    | .local_ dest ctx _ =>
      let unseal_ := ctx.pp.unseal_

      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
      →
      AbstractEphemeralBroadcast.ValidContextExtra args.st.extra.first unseal_ ∧
      EphemeralBroadcastValidContext args.st.nodes unseal_ ∧
      (match tr2.base with
        | .local_ _ ctx2 _ => ViewChangeValidContext args.st.nodes ctx2
        | .global _ => True)
    | .global _ => True := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
  intro tr2
  simp only at h5 ⊢
  intro hv
  obtain ⟨hn, he⟩ := h5 hv
  have hvl := validContext_localizes ⟨crypto, cparams, codec, ctx0, pcall0, st,
    ⟨.local_ dest ctx l, abs⟩, qy⟩ h1 h2 trivial
  simp only at hvl
  have hl : (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  obtain ⟨hE, hV⟩ := hvl ⟨by simpa [ProofBuilder.semiInterpretStateExtra, hl]
                              using hv.1,
    by simp only [ProofBuilder.semiInterpretStateExtra,
                              semiInterpretNodes_getElem!,
      Option.isSome_map]; exact hv.2, hn⟩
  exact ⟨by simpa [AbstractView.ValidContextExtra,
                     AbstractEphemeralBroadcast.ValidContextExtra,
    ProofBuilder.semiInterpretStateExtra, interpretExtra] using he, hE, hV⟩

theorem av_nnl_ccert_noCR_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (dest : NodeID) (ctx : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractView.ExtraTransition Private)
    (h : ¬ AbstractView.CommitReceiveTransitionOk codec pcall st dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) ctx.pp.unseal_) :
    (AbstractView.nextNodeLocal pcall crypto codec st
      ⟨.local_ dest ctx l, abs⟩).ccert = st.node.ccert := by
  cases l with
  | message cr src msg ps =>
    simp only [EnumeratedNetwork.transitionEvent] at h
    simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      AbstractView.TimeoutOk, h,
      apply_ite AbstractView.Node.ccert, ite_self, ↓reduceIte]
  | timeout t =>
    simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      AbstractView.CommitReceiveTransitionOk, apply_ite AbstractView.Node.ccert,
        ite_self,
      false_and, ↓reduceIte]
  | interrupt =>
    simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      AbstractView.TimeoutOk,
      AbstractView.CommitReceiveTransitionOk, false_and, ↓reduceIte]

theorem av_nnl_ccert_cr_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (dest : NodeID) (ctx : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractView.ExtraTransition Private)
    (msg : Runtime.Message) (sigs : List Signature)
    (he : EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) =
        .message msg sigs)
    (h : AbstractView.CommitReceiveTransitionOk codec pcall st dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) ctx.pp.unseal_) :
    (AbstractView.nextNodeLocal pcall crypto codec st
      ⟨.local_ dest ctx l, abs⟩).ccert =
      some (pcall.commit (ViewAPI.checkViewProof ctx.pp.unseal_) st.extra.priv
            dest msg sigs).get!.2 := by
  unfold AbstractView.nextNodeLocal
  simp only [h, ↓reduceIte]
  rw [he]

theorem eb_nnl_ccert_noCR_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.StateProxy Private)
    (dest : NodeID) (ctx : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractEphemeralBroadcast.ExtraTransition Private)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring st.time
        ⟨.local_ dest ctx l, abs⟩)
    (h : ¬ AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec
      ctx.unseal_ pcall st.xz.csend st.size st.extra.priv st.node dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))) :
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec st
      ⟨.local_ dest ctx l, abs⟩).ccert = st.node.ccert := by
  unfold AbstractEphemeralBroadcast.nextNodeLocal
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, h, ↓reduceIte]
  rw [apply_ite AbstractEphemeralBroadcast.Node.ccert]
  dsimp only
  rw [ite_self]

theorem eb_nnl_ccert_cr_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.StateProxy Private)
    (dest : NodeID) (ctx : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractEphemeralBroadcast.ExtraTransition Private)
    (msg : Runtime.Message) (sigs : List Signature) (pc : ValueCertificate)
    (v : ViewValue)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring st.time
        ⟨.local_ dest ctx l, abs⟩)
    (he : EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) =
        .message msg sigs)
    (hph : pcall.phase (EphemeralBroadcastAPI.checkViewProof ctx.unseal_)
      st.extra.priv dest msg sigs = .commit pc v)
    (h : AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec ctx.unseal_
      pcall st.xz.csend st.size st.extra.priv st.node dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))) :
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec st
      ⟨.local_ dest ctx l, abs⟩).ccert =
      if st.extra.send.isSome then
        some ({ pc with view := st.extra.params.view },
            st.extra.send.get!.1) else none := by
  unfold AbstractEphemeralBroadcast.nextNodeLocal
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, h, ↓reduceIte]
  rw [he]
  simp only [hph]

theorem transition1_eq_node_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (q : Query) (hq : args.qy = some q) :
    ∃ l1, transition1 args.crypto args.codec args.tr args.ctx0 args.qy =
      ⟨.local_ dest (ViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx).first l1,
          args.tr.abs.first⟩ ∧
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest
          (ViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q
              ctx).first l1) =
        EnumeratedNetwork.transitionEvent args.crypto args.tr.base ∨
       (l1 = .interrupt ∧ ∀ msg sigs, EnumeratedNetwork.transitionEvent
          args.crypto args.tr.base = .message msg sigs →
            (AbstractProtocol2ViewChange.codec1 args.codec).dec msg =
            none)) := by
  rw [hb]
  simp only [transition1, base1, hb, hq]
  cases l with
  | interrupt => exact ⟨_, rfl, Or.inl rfl⟩
  | timeout t => exact ⟨_, rfl, Or.inl rfl⟩
  | message cr src msg ps =>
    simp only [AbstractProtocol2ViewChange.lockstep1]
    cases hd : args.codec.dec msg with
    | none =>
      refine ⟨_, rfl, Or.inr ⟨rfl, ?_⟩⟩
      intro m sg he
      simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at he
      obtain ⟨rfl, -⟩ := he
      simp [AbstractProtocol2ViewChange.codec1,
        AbstractProtocol2ViewChange.decode1, SumCodec2View.decode1, hd]
    | some u =>
      cases u with
      | first b => exact ⟨_, rfl, Or.inl rfl⟩
      | second v =>
        refine ⟨_, rfl, Or.inr ⟨rfl, ?_⟩⟩
        intro m sg he
        simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at he
        obtain ⟨rfl, -⟩ := he
        simp [AbstractProtocol2ViewChange.codec1,
          AbstractProtocol2ViewChange.decode1, SumCodec2View.decode1, hd]

theorem context_ok_persists {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    AbstractEphemeralBroadcast.ValidContextExtra args.st.extra.first
      ctx.pp.unseal_ ∧
    EphemeralBroadcastValidContext args.st.nodes ctx.pp.unseal_ ∧
    (match (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base
      with
      | .local_ _ ctx2 _ => ViewChangeValidContext args.st.nodes ctx2
      | .global _ => True) ∧
    AbstractView.ValidContextNodes (interpretPrivateCall args.pcall0 args.codec)
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st).extra.priv
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st).nodes
      ctx.pp.unseal_ ctx.checkEarlierPrepareCertificate
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st).extra.params.view := by
  have hico : InterpretContextOk args.st := h1.2.2.2.2.2.2
  simp only [ContextStepArgs, AbstractView.ContextStep, hb] at hctx
  have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length = args.st.nodes.length := by
    simp [ProofBuilder.semiInterpretNodes]
  have hhon : ∃ node : AbstractView.Node, HonestNode
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st).nodes dest node := by
    refine ⟨_, honestNode_iff_get!.2 ⟨?_, ?_, rfl⟩⟩
    · simpa [ProofBuilder.semiInterpretStateExtra, hl] using hv.1
    · simp only [ProofBuilder.semiInterpretStateExtra,
        semiInterpretNodes_getElem!, Option.isSome_map]
      exact hv.2
  have hstep := hctx hhon
  have hcg := context_good_localizes args h1 h2 (by rw [hb]; trivial) hico
    (by rw [hb]; exact fun _ => hstep)
  rw [hb] at hcg
  simp only at hcg
  obtain ⟨hevce, hebvc, hvc⟩ := hcg hv
  exact ⟨hevce, hebvc, hvc, hstep.1⟩

theorem reachable_node_next_local_commit_certificate {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h1 : Invar args.crypto args.codec args.st)
    (h2 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (h3 : QueryValidity args)
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hctx : ContextStepArgs args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := ViewRestriction.next args

    (interpretNode args.codec st' id st'.nodes[id]!.get!).ccert =
      (AbstractView.nextNode ((interpretPrivateCall args.pcall0) args.codec)
        args.crypto args.codec ast atr id (interpretNode args.codec args.st id
            args.st.nodes[id]!.get!)).ccert := by
  intro ast atr st'
  simp only [ast, atr, st']
  obtain ⟨dest, ctx, l, hb⟩ : ∃ dest ctx l, args.tr.base =
      .local_ dest ctx l := by revert h4; cases args.tr.base <;> simp
  by_cases hid : id = dest
  swap
  · rw [interpret_next_other args id (by rw [hb]; simp [hid]),
      abstract_nextNode_other args id (by rw [hb]; exact hid)]
  subst hid
  rw [interpret_next_dest args id ctx l hb h2, abstract_nextNode_dest args
      id ctx l hb h2.1]
  obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args id ctx l hb h2 h3
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2.2
  have e_node : args.st.nodes[id]!.get! = n := by rw [hn]; rfl
  obtain ⟨-, hr0, -, -, -⟩ := eb_step_is_rule_local args id ctx l hb h2 h3 h1
  have hNI0 : NodesInvar args.st := h1.2.2.2.2.1
  rw [e_node] at hr0
  obtain ⟨hevce, hebvc, -⟩ := context_ok_persists args h1 h3 hctx id ctx l hb h2
  have hqok : AbstractProtocol2ViewChange.QueryOk
      ((AbstractEphemeralBroadcast.spec (Private := P1) (Message := M1)
          (Nonce := Nonce)).Qyp args.crypto
          (AbstractProtocol2ViewChange.codec1 args.codec) args.pcall0.first)
      ((AbstractViewChangeVote.spec (Private := P2) (Message := M2)
          (Nonce := Nonce)).Qyp args.crypto
          (AbstractProtocol2ViewChange.codec2 args.codec) args.pcall0.second)
        args.st id
      (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q := by
    have := h3.2
    rw [hb] at this
    rw [hb]
    exact this q hq
  have hcorr :=
    commit_receive_transition_correspondence args.pcall0 args.crypto args.codec
    args.cparams args.st id (EnumeratedNetwork.transitionEvent args.crypto args.tr.base)
      q ctx.pp.unseal_
    h1 h2 hqok
  rw [hb] at hcorr
  simp only [stepNode, interpretNodeHelper, e_node] at hcorr ⊢
  obtain ⟨l1, ht1, hev1⟩ := transition1_eq_node_next_local args id ctx l hb q hq
  rw [ht1] at hr0 ⊢
  generalize hc1 : (ViewImplementation.context args.codec
    (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx).first =
      c1 at hev1 hr0 ⊢
  have hu1 : c1.unseal_ = ctx.pp.unseal_ := by rw [← hc1]; rfl
  generalize habs :
    interpretTransition args.pcall0 args.cparams args.crypto args.codec args.st
    args.tr args.qy = abs' at ⊢
  rw [hb] at hev1 ⊢
  generalize hasp :
    AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec) args.crypto
    (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st)
    (interpretNode args.codec args.st id n) = asp
  have hasp' :
    AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec) args.crypto
    (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
      interpretNode args.st)
      { start := n.second.start, time := n.second.time, vproof :=
          n.first.vproof, pcert :=
            if n.second.send.isSome = true then n.second.send.get!
            else n.first.pcert,
          pcommit := n.first.pcert.isSome && n.first.cvote.isSome, ccert :=
            n.first.ccert.map (·.2), vcsent := n.second.send.isSome,
          nvrecv := n.second.recv } = asp := hasp
  rw [hasp'] at hcorr
  have g_extra :
      asp.extra = interpretExtra args.codec args.st := by rw [← hasp]; rfl
  have g_ccert : asp.node.ccert = n.first.ccert.map (·.2) := by rw [← hasp]; rfl
  generalize hsp1 : proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
    args.st n.first ctx.pp.unseal_ = sp1 at hr0 ⊢
  have f_extra : sp1.extra = args.st.extra.first := by rw [← hsp1]; rfl
  have f_node : sp1.node = n.first := by rw [← hsp1]; rfl
  have f_csend : sp1.xz.csend = computeCommitSend args.st.nodes := by
    rw [← hsp1]; exact (commit_send_bridge_invar args.st hNI0).2.1
  have f_size : sp1.size = args.st.nodes.length := by rw [← hsp1]; rfl
  have hcrE : AbstractEphemeralBroadcast.CommitReceiveTransitionOk
      (AbstractProtocol2ViewChange.codec1 args.codec) c1.unseal_
        (applyCodec args.pcall0 args.codec).first
      sp1.xz.csend sp1.size sp1.extra.priv sp1.node id
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ id c1 l1)) ↔
      AbstractEphemeralBroadcast.CommitReceiveTransitionOk
        (AbstractProtocol2ViewChange.codec1 args.codec)
        ctx.pp.unseal_ (applyCodec args.pcall0 args.codec).first
          (computeCommitSend args.st.nodes)
        args.st.nodes.length args.st.extra.first.priv n.first id
        (EnumeratedNetwork.transitionEvent args.crypto
            (EnumeratedNetwork.Transition.local_ id ctx l)) := by
    rw [hu1, f_csend, f_size, f_extra, f_node]
    rcases hev1 with he | ⟨rfl, hne⟩
    · rw [he]
    · constructor
      · intro h; simp [EnumeratedNetwork.transitionEvent,
                       AbstractEphemeralBroadcast.CommitReceiveTransitionOk]
                         at h
      · intro h
        exfalso
        cases hev : EnumeratedNetwork.transitionEvent args.crypto
            (EnumeratedNetwork.Transition.local_ id ctx l) with
        | message msg sigs =>
          rw [hev] at h
          have := hne msg sigs hev
          simp [AbstractEphemeralBroadcast.CommitReceiveTransitionOk, this] at h
        | _ =>
           rw [hev]
            at h; simp [AbstractEphemeralBroadcast.CommitReceiveTransitionOk]
                at h
  by_cases hcr : AbstractView.CommitReceiveTransitionOk args.codec
      (interpretPrivateCall args.pcall0 args.codec) asp id
      (EnumeratedNetwork.transitionEvent args.crypto (EnumeratedNetwork.Transition.local_ id ctx l))
        ctx.pp.unseal_
  swap
  · have hncr : ¬ AbstractEphemeralBroadcast.CommitReceiveTransitionOk
        (AbstractProtocol2ViewChange.codec1 args.codec) c1.unseal_
        (applyCodec args.pcall0 args.codec).first sp1.xz.csend sp1.size
          sp1.extra.priv sp1.node id
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ id c1 l1)) := by
      rw [hcrE, ← hcorr]; exact hcr
    rw [av_nnl_ccert_noCR_node_next_local _ _ _ _ _ _ _ _ hcr,
      eb_nnl_ccert_noCR_node_next_local _ _ _ _ _ _ _ _ hr0 hncr]
    simp only [f_node, g_ccert]
  have hcrE' := hcorr.mp hcr
  cases hev : EnumeratedNetwork.transitionEvent args.crypto
      (EnumeratedNetwork.Transition.local_ id ctx l) with
  | message msg sigs =>
    rw [hev] at hcrE' hcrE
    have hev1' : EnumeratedNetwork.transitionEvent args.crypto (.local_ id c1 l1) =
        .message msg sigs := by
      rcases hev1 with he | ⟨rfl, hne⟩
      · rw [he, hev]
      · have := hne msg sigs hev
        simp [AbstractEphemeralBroadcast.CommitReceiveTransitionOk, this]
            at hcrE'
    have hcrE1 := hcrE.mpr hcrE'
    rw [hev1'] at hcrE1
    cases hph : (applyCodec args.pcall0 args.codec).first.phase
        (EphemeralBroadcastAPI.checkViewProof ctx.pp.unseal_)
          args.st.extra.first.priv id msg sigs with
    | noop =>
      simp [AbstractEphemeralBroadcast.CommitReceiveTransitionOk, hph] at hcrE'
    | commit pc v =>
    have hph1 : (applyCodec args.pcall0 args.codec).first.phase
        (EphemeralBroadcastAPI.checkViewProof c1.unseal_)
          sp1.extra.priv id msg sigs =
        .commit pc v := by rw [hu1, f_extra]; exact hph
    rw [hev1'] at hcrE
    rw [av_nnl_ccert_cr_node_next_local _ _ _ _ _ _ _ _ msg sigs hev hcr,
      eb_nnl_ccert_cr_node_next_local _ _ _ _ _ _ _ _ msg sigs pc v hr0
        hev1' hph1 (by rw [hev1']; exact hcrE1)]
    rw [hev] at hcr
    obtain ⟨hdec, hsend, -, hcomm, hcomm2, -, -⟩ := hcr
    have hdec' : ∃ b, args.codec.dec msg = some (.broadcast b) := by
      obtain ⟨hd1, -⟩ := hcrE'
      revert hd1
      simp only [AbstractProtocol2ViewChange.codec1,
        AbstractProtocol2ViewChange.decode1, SumCodec2View.decode1]
      cases args.codec.dec msg with
      | none => simp
      | some u => cases u with
        | first b => intro; exact ⟨b, rfl⟩
        | second _ => simp
    obtain ⟨b, hd⟩ := hdec'
    have hph2 : (applyCodec args.pcall0 args.codec).first.phase
        (ViewAPI.checkViewProof ctx.pp.unseal_)
        asp.extra.priv.extra.first.priv id msg sigs = .commit pc v := by
      rw [g_extra]; exact hph
    simp only [interpretPrivateCall_commit, interpretCommit, hd, hph2]
        at hcomm hcomm2 ⊢
    have hs : asp.extra.send = args.st.extra.first.send := by rw [g_extra]; rfl
    have hview : asp.extra.params.view = sp1.extra.params.view := by
      rw [g_extra, f_extra]; rfl
    rw [hs] at hsend hcomm2
    split at hcomm
    · simp at hcomm
    next hc =>
      simp only [hc, ↓reduceIte, Option.get!_some] at hcomm2 ⊢
      rw [hview, f_extra] at *
      rw [hcomm2]
      simp [hsend]
  | _ => rw [hev] at hcr; simp [AbstractView.CommitReceiveTransitionOk] at hcr

theorem vc_nnl_time_node_next_local {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (d : NodeID) (c : ViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractViewChangeVote.ExtraTransition Private) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
      ⟨.local_ d c l, abs⟩).time =
      match l with
      | .timeout lt => if st.node.time < lt ∧
          lt ≤ st.time then lt else st.node.time
      | _ => st.node.time := by
  cases l with
  | interrupt =>
    simp only [AbstractViewChangeVote.nextNodeLocal,
      AbstractViewChangeVote.TimeoutOk,
      apply_ite AbstractViewChangeVote.Node.time, ↓reduceIte]
    split
    · split <;> rfl
    · rfl
  | timeout t =>
    simp only [AbstractViewChangeVote.nextNodeLocal,
      AbstractViewChangeVote.InterruptWakeOk, AbstractViewChangeVote.TimeoutOk,
        apply_ite AbstractViewChangeVote.Node.time, ite_self,
      false_and, ↓reduceIte]
    by_cases ht : st.node.time < t ∧ t ≤ st.time
    · simp only [ht, ↓reduceIte, and_self]
    · simp only [ht, ↓reduceIte]
  | message cr src msg ps =>
    simp only [AbstractViewChangeVote.nextNodeLocal,
      AbstractViewChangeVote.InterruptWakeOk,
      AbstractViewChangeVote.TimeoutOk, EnumeratedNetwork.transitionEvent,
      apply_ite AbstractViewChangeVote.Node.time, ite_self,
        false_and, ↓reduceIte]

theorem av_nnl_time_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (d : NodeID) (c : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractView.ExtraTransition Private) :
    (AbstractView.nextNodeLocal pcall crypto codec st
      ⟨.local_ d c l, abs⟩).time =
      match l with
      | .timeout lt => if st.node.time < lt ∧
          lt ≤ st.time then lt else st.node.time
      | _ => st.node.time := by
  cases l with
  | message cr src msg ps =>
    simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      AbstractView.TimeoutOk,
      apply_ite AbstractView.Node.time, ite_self, ↓reduceIte]
  | timeout t =>
    simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      AbstractView.CommitReceiveTransitionOk, apply_ite AbstractView.Node.time,
        ite_self,
      false_and, ↓reduceIte, AbstractView.TimeoutOk]
    by_cases ht : st.node.time < t ∧ t ≤ st.time
    · simp only [ht, ↓reduceIte]
    · simp only [ht, ↓reduceIte]
  | interrupt =>
    simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      AbstractView.TimeoutOk,
      AbstractView.CommitReceiveTransitionOk, false_and, ↓reduceIte]

theorem av_nnl_start_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (d : NodeID) (c : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractView.ExtraTransition Private) :
    (AbstractView.nextNodeLocal pcall crypto codec st
      ⟨.local_ d c l, abs⟩).start =
      if st.node.vproof.isNone = true ∧
        (AbstractView.nextNodeViewProof pcall crypto codec st
        ⟨.local_ d c l, abs⟩).isSome =
          true then st.node.time else st.node.start := by
  cases l with
  | message cr src msg ps =>
    simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      AbstractView.TimeoutOk,
      apply_ite AbstractView.Node.start, ite_self, ↓reduceIte]
  | timeout t =>
    have hv : AbstractView.nextNodeViewProof pcall crypto codec st
        ⟨.local_ d c (.timeout t), abs⟩ = st.node.vproof := by
      unfold AbstractView.nextNodeViewProof
      by_cases h : st.node.vproof.isSome = true
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        exact ite_eq_left trivial
    have : ¬ (st.node.vproof.isNone = true ∧ st.node.vproof.isSome = true) := by
      cases st.node.vproof <;> simp
    simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      AbstractView.CommitReceiveTransitionOk, apply_ite AbstractView.Node.start,
        ite_self,
      false_and, ↓reduceIte, hv, this]
  | interrupt =>
    simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
      AbstractView.TimeoutOk,
      AbstractView.CommitReceiveTransitionOk, false_and, ↓reduceIte]

theorem vc_nnl_start_node_next_local {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (d : NodeID) (c : ViewChangeVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractViewChangeVote.ExtraTransition Private) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
      ⟨.local_ d c l, abs⟩).start =
      if st.node.vproof.isNone = true ∧
        (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
        ⟨.local_ d c l, abs⟩).vproof.isSome =
          true then st.node.time else st.node.start := by
  cases l with
  | interrupt =>
    simp only [AbstractViewChangeVote.nextNodeLocal,
      AbstractViewChangeVote.TimeoutOk,
      apply_ite AbstractViewChangeVote.Node.start,
        apply_ite AbstractViewChangeVote.Node.vproof,
      ↓reduceIte]
    by_cases hw : AbstractViewChangeVote.InterruptWakeOk st.node
        ({ base := .local_ d c .interrupt, abs := abs } :
          AbstractViewChangeVote.Transition Private Nonce)
    · have hv : st.node.vproof.isNone = true := hw.2.1
      simp only [hw, ↓reduceIte, hv, true_and]
      have hi := hw.2.2
      split
      · simp
      · simp at hi
    · simp only [hw, ↓reduceIte]
      cases st.node.vproof <;> simp
  | timeout t =>
    simp only [AbstractViewChangeVote.nextNodeLocal,
      AbstractViewChangeVote.InterruptWakeOk,
      apply_ite AbstractViewChangeVote.Node.start,
        apply_ite AbstractViewChangeVote.Node.vproof,
      false_and, ↓reduceIte, ite_self]
    cases st.node.vproof <;> simp
  | message cr src msg ps =>
    simp only [AbstractViewChangeVote.nextNodeLocal,
      AbstractViewChangeVote.InterruptWakeOk,
      AbstractViewChangeVote.TimeoutOk, EnumeratedNetwork.transitionEvent,
      apply_ite AbstractViewChangeVote.Node.start,
        apply_ite AbstractViewChangeVote.Node.vproof,
      false_and, ↓reduceIte, ite_self]
    by_cases he :
        (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).isSome = true ∧
        (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!.src < st.size ∧
        (codec.dec msg).isSome = true ∧
        AbstractViewChangeVote.MessageEnterOk vv st.node st.snode
          (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!
            c.checkViewProof
    · simp only [he]
      cases st.node.vproof <;> simp
    · simp only [he, ↓reduceIte]
      cases st.node.vproof <;> simp

theorem av_node_ext_node_next_local (a b : AbstractView.Node)
    (h1 : a.start = b.start)
    (h2 : a.time = b.time) (h3 : a.vproof = b.vproof) (h4 : a.pcert = b.pcert)
    (h5 : a.pcommit = b.pcommit) (h6 : a.ccert = b.ccert)
    (h7 : a.vcsent = b.vcsent) (h8 : a.nvrecv = b.nvrecv) : a = b := by
  cases a; cases b; simp_all

theorem svt_node_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h1 : Invar args.crypto args.codec args.st)
    (h2 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (h3 : QueryValidity args)
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hI' : Invar args.crypto args.codec (next args)) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := next args
    let lhs := interpretNode args.codec st' id st'.nodes[id]!.get!
    let rhs :=
      AbstractView.nextNode ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec ast
      atr id (interpretNode args.codec args.st id args.st.nodes[id]!.get!)
    lhs.start = rhs.start ∧ lhs.time = rhs.time ∧ lhs.vproof = rhs.vproof := by
  intro ast atr st' lhs rhs
  simp only [ast, atr, st', lhs, rhs]
  obtain ⟨dest, ctx, l, hb⟩ : ∃ dest ctx l, args.tr.base =
      .local_ dest ctx l := by revert h4; cases args.tr.base <;> simp
  by_cases hid : id = dest
  swap
  · rw [interpret_next_other args id (by rw [hb]; simp [hid]),
      abstract_nextNode_other args id (by rw [hb]; exact hid)]
    exact ⟨rfl, rfl, rfl⟩
  subst hid
  rw [interpret_next_dest args id ctx l hb h2, abstract_nextNode_dest args
      id ctx l hb h2.1]
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2.2
  have e_node : args.st.nodes[id]!.get! = n := by rw [hn]; rfl
  obtain ⟨q, hq, -, -⟩ := queryValidity_local args id ctx l hb h2 h3
  have hvpE := node_next_local_viewProof args id ctx l hb h1 h2 h3 n hn
  have hmatch : (stepNode args id ctx).first.vproof =
      (stepNode args id ctx).second.vproof := by
    have hs : (next args).nodes[id]! = some (stepNode args id ctx) := by
      rw [next_nodes, nextNodes_getElem!, hb]; simp
          only [h2, and_self, ↓reduceIte]
    obtain ⟨-, -, -, -, hNI', -⟩ := hI'
    obtain ⟨-, -, -, -, hm, -⟩ := nodeInvar_some _ hNI' id _ hs
    exact hm
  obtain ⟨-, -, -, -, hNI, -⟩ := h1
  obtain ⟨-, -, -, -, hvpm, -⟩ := nodeInvar_some args.st hNI id n hn
  have hIN : interpretNode args.codec args.st id n = interpretNodeHelper n :=
      rfl
  rw [e_node, hIN]
  obtain ⟨ht1, ht2⟩ := transitions_node_next_local args id ctx l hb q hq
  have hVC :
      (stepNode args id ctx).second = AbstractViewChangeVote.nextNodeLocal
      (applyCodec args.pcall0 args.codec).second args.crypto args.codec
      (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) n.second)
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) := by
    simp only [stepNode, e_node]
  rw [ht2] at hVC
  obtain ⟨l2, hl2⟩ :=
    lockstep2_local args.codec id (ViewImplementation.context args.codec
    (EnumeratedNetwork.transitionEvent args.crypto (.local_ id ctx l)) q ctx) l
  rw [hl2] at hVC
  rw [hb] at hvpE ⊢
  rw [av_nnl_vproof_node_next_local]
  refine ⟨?_, ?_, hvpE⟩
  ·
    rw [av_nnl_start_node_next_local]
    simp only [interpretNodeHelper]
    rw [hVC, vc_nnl_start_node_next_local, ← hVC, ← hmatch, hvpE]
    have f :
        (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
        ⟨.local_ id (ViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ id ctx l)) q ctx).second
            l2, args.tr.abs.second⟩
        n.second).node = n.second := rfl
    rw [f]
    simp [AbstractView.proxy_old, interpretNodeHelper, hvpm]
  ·
    rw [av_nnl_time_node_next_local]
    rw [show (interpretNodeHelper (stepNode args id ctx)).time =
         (stepNode args id ctx).second.time
      from rfl]
    rw [hVC, vc_nnl_time_node_next_local]
    have f :
        (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
        ⟨.local_ id (ViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ id ctx l)) q ctx).second
            l2, args.tr.abs.second⟩
        n.second).node = n.second := rfl
    have f2 :
        (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
        ⟨.local_ id (ViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ id ctx l)) q ctx).second
            l2, args.tr.abs.second⟩
        n.second).time = args.st.time := rfl
    rw [f, f2]
    have g : (AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
        args.crypto
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st)
        (interpretNodeHelper n)).node.time = n.second.time := rfl
    have g2 : (AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
        args.crypto
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st)
        (interpretNodeHelper n)).time = args.st.time := rfl
    cases l with
    | interrupt =>
      simp only [AbstractProtocol2ViewChange.lockstep2,
          EnumeratedNetwork.Transition.local_.injEq] at hl2
      obtain ⟨-, -, rfl⟩ := hl2
      rfl
    | timeout t =>
      simp only [AbstractProtocol2ViewChange.lockstep2,
          EnumeratedNetwork.Transition.local_.injEq] at hl2
      obtain ⟨-, -, rfl⟩ := hl2
      rfl
    | message cr src msg ps =>
      simp only [AbstractProtocol2ViewChange.lockstep2] at hl2
      split at hl2 <;> obtain ⟨-, -, rfl⟩ := hl2 <;> rfl

theorem reachable_node_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h1 : Invar args.crypto args.codec args.st)
    (h2 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (h3 : QueryValidity args)
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hctx : ContextStepArgs args)
    (hI' : Invar args.crypto args.codec (next args)) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := next args

    interpretNode args.codec st' id st'.nodes[id]!.get! =
      AbstractView.nextNode ((interpretPrivateCall args.pcall0) args.codec)
        args.crypto args.codec ast atr id
        (interpretNode args.codec args.st id args.st.nodes[id]!.get!) := by
  intro ast atr st'
  have hCC :=
      reachable_node_next_local_commit_certificate args id h1 h2 h3 h4 hctx
  have hPC :=
      reachable_node_next_local_prepare_certificate args id h1 h2 h3 h4 hI'
  have hVS := reachable_node_next_local_viewChange_sent args id h1 h2 h3 h4
  have hNV := reachable_node_next_local_new_view_receive args id h1 h2 h3 h4
  have hSVT := svt_node_next_local args id h1 h2 h3 h4 hI'
  exact av_node_ext_node_next_local _ _ hSVT.1 hSVT.2.1 hSVT.2.2 hPC.1
      hPC.2 hCC hVS hNV

theorem interpretExtra_raise {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (st : State P1 P2) (s : Bool) (t : Time) :
    let st' : State P1 P2 := { st with stable := s, time := t }
    interpretExtra codec st' = interpretExtra codec st := by
  intro st'
  have hcm : decide (InterpretCommitting st') =
      decide (InterpretCommitting st) := decide_eq_decide.mpr Iff.rfl
  show AbstractView.ExtraState.mk _ _ _ _ (decide (InterpretCommitting st'))
      _ _ _ =
    AbstractView.ExtraState.mk _ _ _ _ (decide (InterpretCommitting st)) _ _ _
  rw [hcm]
  rfl

theorem reachable_global_nextExtra {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h2 :
        match args.tr.base with | .global _ => True | .local_ _ _ _ => False) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := next args
    interpretExtra args.codec st' =
      AbstractView.nextBase ((interpretPrivateCall args.pcall0) args.codec)
        args.crypto args.codec ast atr := by
  intro ast atr st'
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | local_ _ _ _ => exact h2.elim
  | global g =>
  simp only [AbstractView.nextBase_old, atr]
  simp only [ast, ProofBuilder.semiInterpretStateExtra, st']
  have hraise : ∀ s t,
      interpretExtra codec ({ st with stable := s, time := t } : State P1 P2) =
      interpretExtra codec st := fun s t =>
    interpretExtra_raise codec st s t
  cases g with
  | noop => simp only [next, false_and, ↓reduceIte]
  | stabilize =>
    simp only [next, false_and, ↓reduceIte]
    exact hraise true st.time
  | tick =>
    by_cases ht : TickOk st
    · simp only [next, ht, not_true_eq_false, and_false, ↓reduceIte]
      exact hraise st.stable (st.time + 1)
    · simp only [next, ht, not_false_eq_true, and_true, ↓reduceIte]

theorem next_extra_vc {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    (next args).extra =
      { first := AbstractEphemeralBroadcast.nextExtra
             (applyCodec args.pcall0 args.codec).first
             args.crypto (AbstractProtocol2ViewChange.codec1 args.codec)
             (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
               args.st args.st.nodes[dest]!.get!.first ctx.pp.unseal_)
             (summarize1 (nextNodes args) ctx.pp.unseal_)
             (transition1 args.crypto args.codec args.tr args.ctx0 args.qy),
        second := AbstractViewChangeVote.nextExtra
              (applyCodec args.pcall0 args.codec).second
              args.crypto (AbstractProtocol2ViewChange.codec2 args.codec)
              (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
                args.st
                (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
                args.st.nodes[dest]!.get!.second)
              (summarize2 (nextNodes args))
              (transition2 args.crypto args.codec args.tr args.ctx0
                  args.qy) } := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at hb hv ⊢
  subst hb
  simp only [next, nextExtra, hv, and_self, ↓reduceIte, false_and]

theorem noNodesTimedOut_of_active {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (st : State P1 P2) (h : NodesInvar st)
    (hview : st.extra.first.params.view = st.extra.second.params.view)
    (ha : AbstractView.NoNodesTimedOut st.time (interpretExtra codec st).params
      (ProofBuilder.semiInterpretNodes interpretNode codec st)) :
    NoNodesTimedOut st := by
  intro id ⟨hid, hs⟩ ht
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨-, -, -, -, hvpm, -⟩ := nodeInvar_some st h id n hn
  apply ha id
  have hl : (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  simp only [NodeTimedOut, hn, Option.get!_some] at ht
  simp only [AbstractView.nodeTimedOut_iff, hl, semiInterpretNodes_getElem!, hn,
    Option.map_some, Option.isSome_some, Option.get!_some, interpretNodeHelper,
      interpretExtra, hvpm, hview]
  exact ⟨hid, trivial, ht.2.2.1, ht.2.2.2⟩

theorem noNodesTimedOut_of_about {P1 P2 : Type} (st : State P1 P2)
    (hd : InterpretContextOkDeadline st) (ha : AboutToCommit st) :
    NoNodesTimedOut st := by
  intro id ⟨hid, hs⟩ ht
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨-, -, -, hdl, hb⟩ := ha
  have hc := hb id ⟨hid, hs, hdl⟩
  have htd := hd.2 hdl
  simp only [NodeTimedOut, hn, Option.get!_some] at ht
  simp only [hn, Option.get!_some, ht.2.2.1, ↓reduceIte] at hc
  unfold Time at *
  omega

theorem allCommitDelivered_of {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (st : State P1 P2) (h : AllCommitDelivered st.nodes) :
    AbstractView.AllNodesCommitted
      (ProofBuilder.semiInterpretNodes interpretNode codec st) := by
  intro id
  rw [AbstractView.nodeCommitted_iff]
  intro ⟨hid, hs⟩
  have hl : (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  rw [semiInterpretNodes_getElem!] at hs ⊢
  rw [Option.isSome_map] at hs
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  have := h id ⟨by rw [← hl]; exact hid, hs⟩
  rw [hn] at this ⊢
  simpa [interpretNodeHelper] using this

theorem av_proxy_extra {Private Nonce : Type}
    (pc : AbstractView.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (s : AbstractView.State Private)
    (x : AbstractView.Node) :
    (AbstractView.proxy pc crypto s x).extra = s.extra := rfl

theorem semiInterpretStateExtra_extra {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2) :
    (ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st).extra = interpretExtra codec st := rfl

theorem proxy2_extra {P1 P2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (pcall : AbstractViewChangeVote.PrivateCall P2) (st : State P1 P2)
    (tr2 : AbstractViewChangeVote.Transition P2 Nonce)
    (node : AbstractViewChangeVote.Node) :
    (proxy2 crypto pcall st tr2 node).extra = st.extra.second := rfl

theorem nextExtra_extraState_ext {Private : Type}
    (a b : AbstractView.ExtraState Private)
    (h1 : a.params = b.params) (h2 : a.priv = b.priv) (h3 : a.send = b.send)
    (h4 : a.pcerts = b.pcerts) (h5 : a.committing = b.committing)
    (h6 : a.cstable = b.cstable) (h7 : a.vstable = b.vstable)
    (h8 : a.vdeadline = b.vdeadline) : a = b := by
  cases a; cases b; simp_all

theorem nextExtra_params_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    (next args).extra.first.params = args.st.extra.first.params ∧
    (next args).extra.second.params = args.st.extra.second.params := by
  rw [next_extra_vc args dest ctx l hb hv]
  constructor
  · simp only [AbstractEphemeralBroadcast.nextExtra]
    split <;> rfl
  · rfl

theorem nextExtra_priv_valid_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h2 : QueryValidity args) : AbstractView.NextCheckCertificateValid
      (interpretPrivateCall args.pcall0 args.codec)
      (interpretPrivate args.st) (interpretPrivate (next args)) := by
  obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args dest ctx l hb hv h2
  have hpm := hV.2.2.2.1
  have hext := next_extra_vc args dest ctx l hb hv
  refine ⟨fun cert hc => ?_, fun epcertx epcertx' vproof ⟨hmono, hs⟩ => ?_⟩
  · simp only [interpretPrivateCall, interpretCheckCurrentPrepareCertificate,
      interpretPrivate] at hc ⊢
    rw [hext]
    obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest
      (ViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx) l
    have htr1 :
        (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).base =
        .local_ dest (ViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
            ctx).first l1 := by
      simp only [transition1, base1, hb, hq, e1]
    simp only [AbstractEphemeralBroadcast.nextExtra, htr1]
    split_ifs with hm
    · exact hm.1 cert hc
    · rfl
  · simp only [interpretPrivateCall, interpretCheckViewProof, interpretPrivate]
        at hs ⊢
    rw [hext]
    simp only [AbstractViewChangeVote.nextExtra, proxy2_extra]
    have key : ∀ p', (args.st.extra.second.priv = p' ∨
        AbstractViewChangeVote.CheckCertificateMonotonic
          (applyCodec args.pcall0 args.codec).second.vcertx
            args.st.extra.second.priv p') →
        (applyCodec args.pcall0 args.codec).second.vcertx
          args.st.extra.second.priv epcertx vproof =
        (applyCodec args.pcall0 args.codec).second.vcertx p'
          epcertx' vproof := by
      intro p' hp'
      have e1 : (applyCodec args.pcall0 args.codec).second.vcertx
          args.st.extra.second.priv epcertx vproof =
          (applyCodec args.pcall0 args.codec).second.vcertx p'
            epcertx vproof := by
        rcases hp' with rfl | hp'
        · rfl
        · exact hp' epcertx vproof hs
      rw [e1] at hs ⊢
      exact (hpm epcertx epcertx' p' vproof hmono hs).symm
    apply key
    by_cases hm : AbstractViewChangeVote.CheckCertificateMonotonic
        (applyCodec args.pcall0 args.codec).second.vcertx
          args.st.extra.second.priv
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).abs.priv
    · right; simp only [hm, ↓reduceIte]
    · left; simp only [hm, ↓reduceIte]

theorem eb_nextNodeLocal_pcert_cases {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring st.time tr) :
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec st tr).pcert =
      st.node.pcert ∨ (st.extra.send.isSome = true ∧ ∃ pcrt,
      (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto
        codec st tr).pcert = some (pcrt, st.extra.send.get!.1)) := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g =>
    left
    unfold AbstractEphemeralBroadcast.nextNodeLocal
    unfold AbstractEphemeralBroadcast.nextNodeRule
    simp only [hr, ite_false]
  | local_ dest ctx l =>
    rw [eb_nnl_pcert_node_next_local _ _ _ _ _ _ _ _ hr]
    split_ifs with hc <;> first
                    | exact Or.inl rfl | exact Or.inr ⟨hc.2.2.2.1, _, rfl⟩

theorem nextExtra_eb_send_keep {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h4 : QueryValidity args) (h5 : Invar args.crypto args.codec args.st)
    (hs : args.st.extra.first.send.isSome = true) :
    (next args).extra.first.send = args.st.extra.first.send := by
  cases hb : args.tr.base with
  | global g =>
    obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
    simp only at hb; subst hb
    cases g <;> simp only [next] <;> split_ifs <;> rfl
  | local_ dest ctx l =>
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · obtain ⟨-, hr, -, -, -⟩ :=
          eb_step_is_rule_local args dest ctx l hb hv h4 h5
      rw [next_extra_vc args dest ctx l hb hv]
      simp only [AbstractEphemeralBroadcast.nextExtra]
      split
      · rfl
      · simp only [hr, ite_false, decide_false, Bool.false_and,
            Bool.false_eq_true]
        simp [AbstractEphemeralBroadcast.nextSend, proxy1, hs]
    · obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
      simp only at hb hv hs ⊢; subst hb
      simp only [next, nextExtra, hv, false_and, ↓reduceIte]

theorem eb_nextDeadline_context_ok (deadline deadline' : Option Time)
    (stable : Bool) (time delay : Time) (delivered' pstable pstable' : Bool)
    (send : Option ViewValue) (newsend : Bool)
    (hd : deadline.isSome = true → time ≤ deadline.get! + 1) :
    let d := AbstractEphemeralBroadcast.nextDeadline deadline deadline' stable
      time delay delivered' pstable pstable' send newsend
    (send.isNone = true ∧ newsend = false → d.isNone = true) ∧
    (d.isSome = true → time ≤ d.get! + 1) := by
  intro d
  unfold Time at *
  simp only [d, AbstractEphemeralBroadcast.nextDeadline]
  have hvad : time ≤
      (if AbstractEphemeralBroadcast.ValidAcquireDeadline deadline' time delay
      then deadline'.get! else time) + 1 := by
    by_cases hv :
        AbstractEphemeralBroadcast.ValidAcquireDeadline deadline' time delay
    · simp only [hv, ↓reduceIte]; exact hv.2.1
    · simp only [hv, ↓reduceIte]; omega
  generalize
      (if AbstractEphemeralBroadcast.ValidAcquireDeadline deadline' time delay
      then deadline'.get! else time) = t0 at hvad ⊢
  split_ifs with c1 c2 c3 c4 c5 c6 c7
  all_goals
      (constructor <;> intro h <;>
        (simp_all; try ((cases_type* And); first | omega | exact Nat.le_succ_of_le (by assumption))))

theorem eb_nextSend_isNone (u : PreprepareAPI.UnsealQ) (s : Option
        (ViewValue × Option ViewProof))
    (hs : Option (ViewValue × ViewProof)) (ms : Option ViewValue)
    (h : (AbstractEphemeralBroadcast.nextSend u s hs ms).isNone = true) :
    s.isNone = true ∧ hs.isNone = true := by
  unfold AbstractEphemeralBroadcast.nextSend at h
  cases s <;> cases hs <;> cases ms <;> simp_all

theorem nextExtra_time_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) :
    (next args).time = args.st.time ∧ (next args).stable = args.st.stable ∧
    (next args).delay = args.st.delay := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at hb ⊢
  subst hb
  simp only [next, false_and, ↓reduceIte, and_self]

theorem nextExtra_context_ok_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h2 : QueryValidity args) (h5 : Invar args.crypto args.codec args.st)
    (hico : InterpretContextOk args.st)
    (hevce : AbstractEphemeralBroadcast.ValidContextExtra args.st.extra.first
        ctx.pp.unseal_)
    (hebvc : EphemeralBroadcastValidContext args.st.nodes ctx.pp.unseal_) :
    InterpretContextOk (next args) := by
  obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
  obtain ⟨hret, hr, hro, -, -⟩ :=
      eb_step_is_rule_local args dest ctx l hb hv h2 h5
  obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest
    (ViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx) l
  have htr1 :
      (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).base =
      .local_ dest (ViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
          ctx).first l1 := by
    simp only [transition1, base1, hb, hq, e1]
  have hext := next_extra_vc args dest ctx l hb hv
  have hnodes : (next args).nodes = nextNodes args := next_nodes args
  have htime := (nextExtra_time_local args dest ctx l hb).1
  have hlen := nextNodes_length args
  obtain ⟨hnodes0, hd1, hd2⟩ := hico
  refine ⟨?_, ?_, ?_⟩
  · intro i ⟨hi, hs⟩ hp
    rw [hnodes] at hi hs hp ⊢
    have hil : i < args.st.nodes.length := by rw [← hlen]; exact hi
    rcases nextNodes_cases args i with h | ⟨ctx', l', hb', -, hsi, h⟩
    · rw [h] at hs hp ⊢
      obtain ⟨hs0, he⟩ := hnodes0 i ⟨hil, hs⟩ hp
      rw [nextExtra_eb_send_keep args h2 h5 hs0]
      exact ⟨hs0, he⟩
    · rw [hb] at hb'
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
      obtain ⟨rfl, rfl, rfl⟩ := hb'
      rw [h] at hp ⊢
      simp only [Option.get!_some, stepNode] at hp ⊢
      rcases eb_nextNodeLocal_pcert_cases _ _ _ _ _
          hr with he | ⟨hs1, pcrt, he⟩
      · rw [he] at hp ⊢
        obtain ⟨hs0, he'⟩ := hnodes0 _ ⟨hil, hsi⟩ (by simpa [proxy1] using hp)
        rw [nextExtra_eb_send_keep args h2 h5 hs0]
        exact ⟨hs0, by simpa [proxy1] using he'⟩
      · have hs0 : args.st.extra.first.send.isSome =
            true := by simpa [proxy1] using hs1
        rw [he, nextExtra_eb_send_keep args h2 h5 hs0]
        simp [proxy1, hs0]
  all_goals
    rw [hext]
    try rw [htime]
    simp only [AbstractEphemeralBroadcast.nextExtra, htr1]
    simp only [↓reduceIte, hr, decide_false, Bool.false_and, Bool.false_eq_true]
  · intro hsn
    obtain ⟨hs0, hh0⟩ := eb_nextSend_isNone _ _ _ _ hsn
    rw [Option.isNone_iff_eq_none] at hs0 hh0
    refine (eb_nextDeadline_context_ok _ _ _ _ _ _ _ _ _ _ ?_).1 ⟨?_, ?_⟩
    · exact hd2
    · simp only [hs0, Option.isSome_none, Bool.false_eq_true,
          false_and, ↓reduceIte]
      split <;> rfl
    · rw [hh0]; rfl
  · exact (eb_nextDeadline_context_ok _ _ _ _ _ _ _ _ _ _ hd2).2

theorem reachable_invar_next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args) :
    Invar args.crypto args.codec (next args) := by
  cases hb : args.tr.base with
  | global g => exact invar_next_global args g hb h1
  | local_ dest ctx l =>
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · obtain ⟨hevce, hebvc, -, -⟩ :=
          context_ok_persists args h1 h2 hctx dest ctx l hb hv
      exact invar_next_local_present args dest ctx l hb hv h1 h2
        (nextExtra_context_ok_local args dest ctx l hb hv h2 h1
          h1.2.2.2.2.2.2 hevce hebvc)
    · have hN : nextNodes args = args.st.nodes := by
        unfold nextNodes; rw [hb]; simp only [hv, ↓reduceIte]
      have hX : nextExtra args args.st.nodes = args.st.extra := by
        unfold nextExtra; rw [hb]; simp only [hv, ↓reduceIte]
      rw [invar_next_next_local args dest ctx l hb, hN, hX]
      exact h1

theorem semiInterpretNodes_getD_isSome_nextExtra {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2) (i : Nat) :
    ((ProofBuilder.semiInterpretNodes interpretNode codec st)[i]?.getD
      default).isSome = (st.nodes[i]?.getD default).isSome := by
  have := congrArg Option.isSome (semiInterpretNodes_getElem! codec st i)
  simpa using this

theorem interpretTransition_msend_vproof_nextExtra {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (q : Query) (hq : args.qy = some q) :
    (interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr args.qy).msend = interpretMaliciousSend args ∧
    (interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr args.qy).vproof = interpretNextViewProof args := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, tr, qy⟩ := args
  simp only at hq
  subst hq
  simp only [interpretTransition, interpretMaliciousSend,
    interpretNextViewProof,
    transition1_some _ _ _ _ ctx0, transition2_some _ _ _ _ ctx0, and_self]

theorem nextExtra_vproofok_malicious {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (cr : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (presigs : List (EnumeratedNetwork.Message × Nonce)) (b : M1)
    (hb : args.tr.base = .local_ dest ctx (.message cr src msg presigs))
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h2 : QueryValidity args) (hd : args.codec.dec msg = some (.broadcast b))
    (hM : AbstractEphemeralBroadcast.MaliciousSendTransitionOk
      (applyCodec args.pcall0 args.codec).first args.crypto
      (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
        args.st.nodes[dest]!.get!.first ctx.pp.unseal_)
      (transition1 args.crypto args.codec args.tr args.ctx0 args.qy)) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let apcall := interpretPrivateCall args.pcall0 args.codec
    (AbstractView.proxy apcall args.crypto ast
        ast.nodes[dest]!.get!).node.vproof.isNone = true →
    (AbstractView.nextNodeViewProof apcall args.crypto args.codec
      (AbstractView.proxy apcall args.crypto ast ast.nodes[dest]!.get!)
      { base := .local_ dest ctx (.message cr src msg presigs),
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }).isSome = true := by
  intro ast apcall hn
  obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args dest ctx _ hb hv h2
  obtain ⟨-, hvpf⟩ := interpretTransition_msend_vproof_nextExtra args q hq
  obtain ⟨n, hnd⟩ := Option.isSome_iff_exists.mp hv.2
  have e_node : ast.nodes[dest]!.get! = interpretNodeHelper n := by
    simp only [ast, ProofBuilder.semiInterpretStateExtra,
      semiInterpretNodes_getElem!, hnd, Option.map_some, Option.get!_some]
  have htr1 :
      (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).base =
      .local_ dest (ViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto
          (.local_ dest ctx (.message cr src msg presigs))) q
          ctx).first (.message cr src msg presigs) := by
    simp
        only [transition1, base1, hb, hq, AbstractProtocol2ViewChange.lockstep1,
        hd]
  rw [e_node] at hn ⊢
  have hnv : n.first.vproof =
      none := by simpa [AbstractView.proxy_old, interpretNodeHelper] using hn
  simp only [AbstractEphemeralBroadcast.MaliciousSendTransitionOk, htr1,
    ViewImplementation.context, EnumeratedNetwork.transitionEvent, proxy1, true_and] at hM
  obtain ⟨-, -, -, hto, hpp, hun⟩ := hM
  simp only [AbstractView.nextNodeViewProof, AbstractView.proxy_old,
    interpretNodeHelper, hnv, hvpf,
    AbstractView.InterruptWakeTransitionOk, EnumeratedNetwork.transitionEvent,
    ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
  have hsend : n.second.send.isSome = false := by
    have := ((forall_honestNode_iff_get! _ _ _).1 hV.2.1 (by simp only
                                                              [AbstractProtocol2ViewChange.state2, nodes2_getElem!,
      ← AbstractProtocol2ViewChange.nodes2_spec,
                                                              Option.isSome_map]; exact hv)).2.2.2.1
    simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hnd,
      Option.map_some, Option.get!_some] at this
    rw [← this]; simpa using hto
  by_cases hc : AbstractView.CheckViewProof apcall ctx.pp.unseal_ ast.extra.priv
      { start := n.second.start, time := n.second.time, vproof := none,
        pcert := if n.second.send.isSome = true then n.second.send.get!
          else n.first.pcert,
        pcommit := n.first.pcert.isSome && n.first.cvote.isSome, ccert :=
                n.first.ccert.map (·.2),
        vcsent := n.second.send.isSome, nvrecv := n.second.recv }
      dest
        (Runtime.Event.message msg
          (EnumeratedNetwork.signMessages args.crypto presigs src))
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    simp only [AbstractView.CheckViewProof, apcall, interpretPrivateCall_vproof,
      interpretViewProof,
      hd, ast, ProofBuilder.semiInterpretStateExtra, interpretExtra,
        interpretPrivate,
      Option.isNone_none, forall_const] at hc
    have htr1q :
        (transition1 args.crypto args.codec args.tr args.ctx0 (some q)).base =
        .local_ dest (ViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ dest ctx (.message cr src msg presigs))) q
            ctx).first (.message cr src msg presigs) := by rw [← hq]; exact htr1
    have hIV : interpretNextViewProof args =
        (applyCodec args.pcall0 args.codec).first.pproof
        ctx.pp.unseal_ args.st.extra.first.priv dest msg
        (EnumeratedNetwork.signMessages args.crypto presigs src) := by
      simp only [interpretNextViewProof, hb, hq, hv, ↓reduceIte, hnd,
        Option.get!_some, hnv, Option.isNone_none, EnumeratedNetwork.transitionEvent,
          ViewImplementation.context,
        proxy1, hc, hpp, hun, true_and, htr1q]
      have : n.second.send.isNone = true := by simpa using hsend
      simp [this]
    simp [hIV, hpp, hun]

theorem nodesInvar_retired_getD {P1 P2 : Type} (st : State P1 P2)
    (h : NodesInvar st) (i : Nat) :
    (st.nodes[i]?.getD default).get!.first.retired = false := by
  by_cases hi : i < st.nodes.length
  · cases hn : st.nodes[i]! with
    | none =>
      have e : st.nodes[i]?.getD default = none := by simpa using hn
      rw [e]; rfl
    | some n =>
      have := (nodesInvar_cvote st h i ⟨hi, by rw [hn]; rfl⟩).1
      rw [hn] at this
      have e : st.nodes[i]?.getD default = some n := by simpa using hn
      rw [e]; simpa using this
  · have e : st.nodes[i]? = none := by simp [hi]
    rw [e]; rfl

theorem nextExtra_send_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h2 : QueryValidity args) (h5 : Invar args.crypto args.codec args.st)
    (xz : AbstractView.Summary) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let apcall := interpretPrivateCall args.pcall0 args.codec
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := .local_ dest ctx l,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    (ViewRestriction.next args).extra.first.send =
      (AbstractView.nextExtra apcall args.crypto args.codec
        (AbstractView.proxy apcall args.crypto ast ast.nodes[dest]!.get!) atr
          xz).send := by
  intro ast apcall atr
  by_cases hs : args.st.extra.first.send.isSome = true
  · rw [nextExtra_eb_send_keep args h2 h5 hs]
    simp only [AbstractView.nextExtra, AbstractView.nextSend, atr,
      av_proxy_extra, ast,
      semiInterpretStateExtra_extra, interpretExtra, hs, ↓reduceIte, ite_self]
  have hs' : args.st.extra.first.send = none := by simpa using hs
  obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args dest ctx l hb hv h2
  obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest
    (ViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx) l
  have htr1 :
      (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).base =
      .local_ dest (ViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
          ctx).first l1 := by
    simp only [transition1, base1, hb, hq, e1]
  obtain ⟨-, hr, -, -, hlead⟩ :=
      eb_step_is_rule_local args dest ctx l hb hv h2 h5
  rw [next_extra_vc args dest ctx l hb hv]
  simp only [AbstractEphemeralBroadcast.nextExtra, htr1,
    AbstractView.nextExtra, atr,
    av_proxy_extra, ast, semiInterpretStateExtra_extra]
  simp only [hr, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, hlead]
  have hp1 :
      (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
      args.st.nodes[dest]!.get!.first ctx.pp.unseal_).extra.send = none := hs'
  rw [hp1]
  cases l with
  | timeout t =>
    simp only [AbstractProtocol2ViewChange.lockstep1,
        EnumeratedNetwork.Transition.local_.injEq] at e1
    obtain ⟨-, -, rfl⟩ := e1
    simp [AbstractEphemeralBroadcast.HonestSendTransitionOk,
      AbstractEphemeralBroadcast.MaliciousSendTransitionOk,
        AbstractView.HonestSendTransitionOk,
      AbstractView.MaliciousSendTransitionOk, AbstractView.nextSend,
      AbstractEphemeralBroadcast.nextSend, htr1, hs', interpretExtra,
        av_proxy_extra,
      semiInterpretStateExtra_extra]
  | interrupt =>
    simp only [AbstractProtocol2ViewChange.lockstep1,
        EnumeratedNetwork.Transition.local_.injEq] at e1
    obtain ⟨-, -, rfl⟩ := e1
    have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
        args.st).length =
        args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
    cases hi : ctx.pp.interrupt () with
    | noop =>
      simp [AbstractEphemeralBroadcast.HonestSendTransitionOk,
        AbstractEphemeralBroadcast.MaliciousSendTransitionOk,
          AbstractView.HonestSendTransitionOk,
        AbstractView.MaliciousSendTransitionOk, AbstractView.nextSend,
        AbstractEphemeralBroadcast.nextSend, htr1, hs', interpretExtra,
          av_proxy_extra,
        semiInterpretStateExtra_extra, ViewImplementation.context,
        ViewImplementation.ephemeralBroadcastInterrupt,
          EnumeratedNetwork.transitionEvent, hi]
    | send val pay ocert =>
      have hlr : (args.st.nodes[ProtocolDefinitions.leader
          args.st.extra.first.params.leader0
          args.st.nodes.length args.st.extra.first.params.view]?.getD
            default).get!.first.retired =
          false :=
        nodesInvar_retired_getD args.st h5.2.2.2.2.1 _
      simp [hlr, AbstractEphemeralBroadcast.HonestSendTransitionOk,
        AbstractEphemeralBroadcast.MaliciousSendTransitionOk,
          AbstractView.HonestSendTransitionOk,
        AbstractView.MaliciousSendTransitionOk, AbstractView.nextSend,
        AbstractEphemeralBroadcast.nextSend, htr1, hs', interpretExtra,
        ViewImplementation.context,
        ViewImplementation.ephemeralBroadcastInterrupt,
          EnumeratedNetwork.transitionEvent, hi,
        AbstractView.nextNodeViewProof, AbstractView.InterruptWakeTransitionOk,
          proxy1,
        AbstractView.proxy_old, ProofBuilder.semiInterpretStateExtra, hl,
          leader,
        AbstractView.leader, AbstractEphemeralBroadcast.leader,
        semiInterpretNodes_getD_isSome_nextExtra]
      have hd := hv.1
      clear hE hV hp1 htr1 h2 hb hq hi hv hr hlead hlr
      generalize ((ProofBuilder.semiInterpretNodes interpretNode args.codec
        args.st)[dest]?.getD default).get!.vproof = X
      have hc : X = none → (if X.isSome = true then X else
          if dest < args.st.nodes.length ∧ X =
                                                     none then some (pay, val,
                                                                ocert) else
                                                                X).isSome =
            true := by
        intro h; subst h; simp [hd]
      conv_rhs => rw [ite_eq_left hc]
      split_ifs <;> rfl
  | message cr src msg presigs =>
    obtain ⟨hmsend, hvpf⟩ :=
        interpretTransition_msend_vproof_nextExtra args q hq
    have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
        args.st).length =
        args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
    have hEBM : l1 = .interrupt → interpretMaliciousSend args = none := by
      intro hl1
      have hnm : ¬ AbstractEphemeralBroadcast.MaliciousSendTransitionOk
          (applyCodec args.pcall0 args.codec).first args.crypto
          (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
            args.st.nodes[dest]!.get!.first ctx.pp.unseal_)
          (transition1 args.crypto args.codec args.tr args.ctx0 args.qy) := by
        simp [AbstractEphemeralBroadcast.MaliciousSendTransitionOk, htr1, hl1]
      simp only [interpretMaliciousSend, hb, hv, and_self, ↓reduceIte, hnm]
    cases hd : args.codec.dec msg with
    | none =>
      simp only [AbstractProtocol2ViewChange.lockstep1, hd,
          EnumeratedNetwork.Transition.local_.injEq] at e1
      obtain ⟨-, -, rfl⟩ := e1
      simp [hmsend, hEBM rfl, AbstractEphemeralBroadcast.HonestSendTransitionOk,
        AbstractEphemeralBroadcast.MaliciousSendTransitionOk,
          AbstractView.HonestSendTransitionOk,
        AbstractView.MaliciousSendTransitionOk, AbstractView.nextSend,
        AbstractEphemeralBroadcast.nextSend, htr1, hs', interpretExtra,
          av_proxy_extra,
        semiInterpretStateExtra_extra, ViewImplementation.context,
        ViewImplementation.ephemeralBroadcastInterrupt, EnumeratedNetwork.transitionEvent]
      intro _ _ _ _
      split_ifs <;> rfl
    | some u =>
      cases u with
      | second m =>
        simp only [AbstractProtocol2ViewChange.lockstep1, hd,
            EnumeratedNetwork.Transition.local_.injEq] at e1
        obtain ⟨-, -, rfl⟩ := e1
        simp
          [hmsend, hEBM rfl, AbstractEphemeralBroadcast.HonestSendTransitionOk,
          AbstractEphemeralBroadcast.MaliciousSendTransitionOk,
            AbstractView.HonestSendTransitionOk,
          AbstractView.MaliciousSendTransitionOk, AbstractView.nextSend,
          AbstractEphemeralBroadcast.nextSend, htr1, hs', interpretExtra,
            av_proxy_extra,
          semiInterpretStateExtra_extra, ViewImplementation.context,
          ViewImplementation.ephemeralBroadcastInterrupt,
            EnumeratedNetwork.transitionEvent]
        intro _ _ _ _
        split_ifs <;> rfl
      | first b =>
        simp only [AbstractProtocol2ViewChange.lockstep1, hd,
            EnumeratedNetwork.Transition.local_.injEq] at e1
        obtain ⟨-, -, rfl⟩ := e1
        simp only [AbstractView.nextSend, hmsend, interpretMaliciousSend,
          hb, hv, and_self, ↓reduceIte]
        simp [AbstractEphemeralBroadcast.HonestSendTransitionOk,
          AbstractView.HonestSendTransitionOk,
          AbstractEphemeralBroadcast.nextSend, htr1, hs', interpretExtra,
            av_proxy_extra,
          semiInterpretStateExtra_extra, EnumeratedNetwork.transitionEvent]
        have hvo := nextExtra_vproofok_malicious args dest ctx cr src msg
            presigs b hb hv h2 hd
        have hM'' : ∀ hA : AbstractEphemeralBroadcast.MaliciousSendTransitionOk
            (applyCodec args.pcall0 args.codec).first args.crypto
            (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
              args.st args.st.nodes[dest]!.get!.first ctx.pp.unseal_)
            (transition1 args.crypto args.codec args.tr args.ctx0 args.qy),
            ¬ (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
              args.st
              args.st.nodes[dest]!.get!.first ctx.pp.unseal_).leaderok = true ∧
            ((applyCodec args.pcall0 args.codec).first.pproof ctx.pp.unseal_
              args.st.extra.first.priv dest
              msg (EnumeratedNetwork.signMessages args.crypto presigs src)).isSome =
                true ∧
            (ctx.pp.unseal_
              ((applyCodec args.pcall0 args.codec).first.pproof ctx.pp.unseal_
              args.st.extra.first.priv dest msg
                (EnumeratedNetwork.signMessages args.crypto presigs src)).get!
              ()).isSome = true := by
          intro hA
          simp only [AbstractEphemeralBroadcast.MaliciousSendTransitionOk, htr1,
            ViewImplementation.context, EnumeratedNetwork.transitionEvent, proxy1,
              true_and] at hA
          exact ⟨hA.1, hA.2.2.2.2.1, hA.2.2.2.2.2⟩
        split_ifs
        next hA _ _ _ => simp [ViewImplementation.context, proxy1]
        next hA _ _ hD =>
          exact absurd (hM'' (by simpa using hA)).2.1 (by simpa using hD)
        next hA _ hC =>
          apply hC
          obtain ⟨hlo, hpp, hun⟩ := hM'' (by simpa using hA)
          simp only [AbstractView.MaliciousSendTransitionOk, hmsend,
            interpretMaliciousSend, hb, hv, and_self, ↓reduceIte]
          simp [hA, hpp, hun, hs', interpretExtra, AbstractView.proxy_old,
            ProofBuilder.semiInterpretStateExtra, hl, AbstractView.leader,
            semiInterpretNodes_getD_isSome_nextExtra, EnumeratedNetwork.transitionEvent]
          rw [hlead] at hlo
          simpa [leader] using hlo
        next hA hB =>
          apply hB
          simpa using hvo (by simpa using hA)
        next hA _ hC =>
          simp only [AbstractView.MaliciousSendTransitionOk, hmsend,
            interpretMaliciousSend, hb, hv, and_self, ↓reduceIte] at hC
          simp [hA] at hC
        · rfl
        · rfl

theorem vc_nextNodeLocal_clock_committing {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (tr : AbstractViewChangeVote.Transition Private Nonce) :
    let n' := AbstractViewChangeVote.nextNodeLocal vv crypto codec st tr
    st.node.time ≤ n'.time ∧
    (st.node.vproof.isSome = true → n'.vproof.isSome = true ∧ n'.start =
        st.node.start) ∧
    (st.node.vproof.isSome = false → n'.vproof.isSome = true → n'.start =
        st.node.time) := by
  intro n'
  obtain ⟨base, abs⟩ := tr
  simp only [n']
  unfold AbstractViewChangeVote.nextNodeLocal
  cases base with
  | global g =>
    simp only [AbstractViewChangeVote.InterruptWakeOk,
        AbstractViewChangeVote.TimeoutOk]
    simp
    intro h h'; simp [h] at h'
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      by_cases hw :
          AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨.local_ dest ctx .interrupt, abs⟩
      · simp only [hw, ↓reduceIte]
        have hw' := hw
        simp only [AbstractViewChangeVote.InterruptWakeOk] at hw'
        split
        · simp_all
        · simp_all
      · simp only [hw, AbstractViewChangeVote.TimeoutOk]
        simp
        intro h h'; simp [h] at h'
    | timeout t =>
      have hw :
          ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.timeout t), abs⟩ := by
        simp [AbstractViewChangeVote.InterruptWakeOk]
      simp only [hw, ↓reduceIte, AbstractViewChangeVote.TimeoutOk,
        apply_ite AbstractViewChangeVote.Node.time,
          apply_ite AbstractViewChangeVote.Node.vproof,
        apply_ite AbstractViewChangeVote.Node.start, ite_self]
      refine ⟨?_, fun h => ⟨h, trivial⟩, fun h h' => by simp [h] at h'⟩
      split_ifs <;> first | exact Nat.le_refl _ | exact Nat.le_of_lt ‹_›
    | message cr src msg ps =>
      have hw :
          ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.message cr src msg ps),
              abs⟩ := by
        simp [AbstractViewChangeVote.InterruptWakeOk]
      have ht :
          ¬ AbstractViewChangeVote.TimeoutOk (Nonce := Nonce) st.node st.time
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.message cr src msg ps),
              abs⟩ := by
        simp [AbstractViewChangeVote.TimeoutOk]
      simp only [hw, ht, ↓reduceIte, EnumeratedNetwork.transitionEvent,
        apply_ite AbstractViewChangeVote.Node.time,
          apply_ite AbstractViewChangeVote.Node.vproof,
        apply_ite AbstractViewChangeVote.Node.start, ite_self]
      clear hw ht
      refine ⟨Nat.le_refl _, fun h => ?_, fun h h' => ?_⟩
      · split_ifs <;> simp_all
      · split_ifs at h' ⊢ <;> simp_all

theorem eb_nextNodeLocal_ccert_committing {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.StateProxy Private)
    (dest : Nat) (ctx : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractEphemeralBroadcast.ExtraTransition Private)
    (hc : st.node.ccert.isSome = true)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring st.time
        ⟨.local_ dest ctx l, abs⟩) :
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec st
      ⟨.local_ dest ctx l, abs⟩).ccert.isSome = true := by
  unfold AbstractEphemeralBroadcast.nextNodeLocal
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, ite_false]
  split
  next hcr =>
    exfalso
    simp only [AbstractEphemeralBroadcast.CommitReceiveTransitionOk] at hcr
    split at hcr
    · simp_all
    · exact hcr
  · split
    all_goals
      split
      all_goals simp [hc]

theorem eb_nextDeadline_keep_committing
    (deadline deadline' : Option Time) (stable : Bool)
    (time delay : Time) (pstable pstable' : Bool)
    (send : Option ViewValue) (newsend : Bool)
    (hs : send.isSome = true) (hd : deadline.isSome = true)
    (hp : pstable' = true) :
    ∃ D, AbstractEphemeralBroadcast.nextDeadline deadline deadline' stable
      time delay false
      pstable pstable' send newsend = some D ∧ D ≤ deadline.get! := by
  simp only [AbstractEphemeralBroadcast.nextDeadline, hs, hd, hp, and_self,
    Bool.false_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
  split
  · rename_i h; exact h.2.2
  · exact le_refl _

theorem eb_nextDeadline_new_committing
    (deadline deadline' : Option Time) (stable : Bool)
    (time delay : Time) (pstable pstable' : Bool)
    (newsend : Bool) (hst : stable = true) (hp : pstable' = true)
    (hn : newsend = true) :
    ∃ D, AbstractEphemeralBroadcast.nextDeadline deadline deadline' stable
      time delay false pstable pstable' none newsend = some D ∧
      D ≤ time + delay + delay + delay + delay + delay + 6 := by
  simp only [AbstractEphemeralBroadcast.nextDeadline, hst, hp, hn, and_self,
    Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_and,
      Option.some.injEq,
    exists_eq_left']
  by_cases hv :
      AbstractEphemeralBroadcast.ValidAcquireDeadline deadline' time delay
  · simp only [hv, ↓reduceIte]; exact hv.2.2
  · simp only [hv, ↓reduceIte]; unfold Time at *; omega

theorem eb_nextSend_hsend_committing (u : PreprepareAPI.UnsealQ)
    (hs : Option (ViewValue × ViewProof)) (ms : Option ViewValue)
    (h : (AbstractEphemeralBroadcast.nextSend u none hs ms).isSome = true ∧
      (AbstractEphemeralBroadcast.nextSend u none hs ms).get!.2.isSome = true) :
    hs.isSome = true := by
  unfold AbstractEphemeralBroadcast.nextSend at h
  cases hs <;> cases ms <;> simp_all

theorem nextExtra_eb_good_committing {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hevce : AbstractEphemeralBroadcast.ValidContextExtra args.st.extra.first
        ctx.pp.unseal_)
    (hebvc : EphemeralBroadcastValidContext args.st.nodes ctx.pp.unseal_)
    (hstable : args.st.stable = true) (hps : args.st.extra.first.pstable = true)
    (hnto : NoNodesTimedOut args.st) : (next args).extra.first.pstable = true ∧
    (¬ AllCommitDelivered (next args).nodes →
      args.st.extra.first.send.isSome = true →
        args.st.extra.first.send.get!.2.isSome = true →
      args.st.extra.first.deadline.isSome = true →
      ∃ D, (next args).extra.first.deadline = some D ∧
        D ≤ args.st.extra.first.deadline.get!) ∧
    (¬ AllCommitDelivered (next args).nodes → args.st.extra.first.send = none →
      (next args).extra.first.send.isSome = true →
        (next args).extra.first.send.get!.2.isSome = true →
      ∃ D, (next args).extra.first.deadline = some D ∧
        D ≤ args.st.time + args.st.delay + args.st.delay + args.st.delay +
          args.st.delay + args.st.delay + 6) := by
  obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args dest ctx l hb hv h2
  obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest
    (ViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx) l
  have htr1 :
      (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).base =
      .local_ dest (ViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
          ctx).first l1 := by
    simp only [transition1, base1, hb, hq, e1]
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  obtain ⟨-, hr, hro, -, hlead⟩ :=
      eb_step_is_rule_local args dest ctx l hb hv h2 h1
  have hNI := h1.2.2.2.2.1
  have hsend := (nodeInvar_some args.st hNI dest n hn).2.2.2.2.2.2.1 hnto
  have hto : q.second.checkTimedOut () = false := by
    have := ((forall_honestNode_iff_get! _ _ _).1 hV.2.1 (by simp only
                                                              [AbstractProtocol2ViewChange.state2, nodes2_getElem!,
      ← AbstractProtocol2ViewChange.nodes2_spec,
                                                              Option.isSome_map]; exact hv)).2.2.2.1
    rw [this]
    simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hn,
      Option.map_some, Option.get!_some]
    simp only [Option.isNone_iff_eq_none] at hsend
    simp [hsend]
  have hnodes : (next args).nodes = nextNodes args := next_nodes args
  rw [hnodes, next_extra_vc args dest ctx l hb hv]
  simp only [AbstractEphemeralBroadcast.nextExtra, htr1]
  have hps' : decide (AbstractEphemeralBroadcast.NextProtocolStable
      (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
        args.st.nodes[dest]!.get!.first ctx.pp.unseal_)
      (transition1 args.crypto args.codec args.tr args.ctx0 args.qy)) =
        true := by
    simp [AbstractEphemeralBroadcast.NextProtocolStable, htr1,
      proxy1, hps, hstable, ViewImplementation.context, hto]
    exact Or.inl hr
  simp only [↓reduceIte, hps', hr, decide_false, Bool.false_and,
    Bool.false_eq_true]
  refine ⟨trivial, ?_, ?_⟩
  · intro hdel hs hs2 hd
    have hdel' :
        (summarize1 (nextNodes args) ctx.pp.unseal_).delivered = false := by
      simpa [summarize1] using hdel
    rw [hdel']
    have hlo :
        (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
        args.st.nodes[dest]!.get!.first ctx.pp.unseal_).leaderok = true := by
      have := h1.1 ⟨hs, hs2⟩
      rw [hlead]
      simpa [leader, AbstractEphemeralBroadcast.leader] using this
    simp only [hlo, ↓reduceIte]
    exact eb_nextDeadline_keep_committing _ _ _ _ _ _ _ _ _
      (by simp [proxy1, hs, hs2]) hd rfl
  · intro hdel hs0 hs hs2
    have hdel' :
        (summarize1 (nextNodes args) ctx.pp.unseal_).delivered = false := by
      simpa [summarize1] using hdel
    rw [hdel']
    have hp1 :
        (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
        args.st.nodes[dest]!.get!.first ctx.pp.unseal_).extra.send = none := hs0
    rw [hp1] at hs hs2 ⊢
    have hh := eb_nextSend_hsend_committing _ _ _ ⟨hs, hs2⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_and,
        ↓reduceIte, ite_self]
    exact eb_nextDeadline_new_committing _ _ _ _ _ _ _ _ hstable rfl hh

theorem allNodesCommitBeforeTimeout_next_committing {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (D : Time) (hD : (next args).extra.first.deadline = some D)
    (h : ∀ (i : Nat) (n : Node), args.st.nodes[i]! = some n →
      let dur := ProtocolDefinitions.duration
        (duration0 := args.st.extra.second.params.duration0)
        (size := args.st.nodes.length)
          (view := args.st.extra.second.params.view)
      if n.second.vproof.isSome then D < n.second.start +
                                      dur else D < n.second.time + dur) :
    AllNodesCommitBeforeTimeout (next args).extra (next args).nodes := by
  have hpar := (nextExtra_params_local args dest ctx l hb hv).2
  have hnodes : (next args).nodes = nextNodes args := next_nodes args
  have hlen := nextNodes_length args
  rintro i ⟨hi, hs, -⟩
  simp only [hD, hpar, hnodes, hlen, Option.get!_some]
  rw [hnodes] at hi hs
  rcases nextNodes_cases args i with he | ⟨ctx', l', hb', -, hsi, he⟩
  · rw [he] at hs ⊢
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have := h i n hn
    simp only [hn, Option.get!_some]
    exact this
  · rw [he]
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsi
    have := h i n hn
    have hv' : (some (stepNode args i ctx')).get!.second =
        AbstractViewChangeVote.nextNodeLocal
        (applyCodec args.pcall0 args.codec).second args.crypto args.codec
        (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
          (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
            args.st.nodes[i]!.get!.second)
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) := rfl
    obtain ⟨ht, hsm, hnn⟩ := vc_nextNodeLocal_clock_committing
      (applyCodec args.pcall0 args.codec).second args.crypto args.codec
      (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
          args.st.nodes[i]!.get!.second)
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
    rw [← hv'] at ht hsm hnn
    simp only [proxy2, hn, Option.get!_some] at ht hsm hnn
    rw [show (some (stepNode args i ctx')).get! = stepNode args i ctx' from rfl]
    generalize (stepNode args i ctx').second = n' at ht hsm hnn ⊢
    unfold Time at *
    by_cases hvp : n.second.vproof.isSome = true
    · obtain ⟨h1', h2'⟩ := hsm hvp
      simp only [hvp, ↓reduceIte] at this
      simp only [h1', ↓reduceIte, h2']
      exact this
    · simp only [hvp, Bool.false_eq_true, ↓reduceIte] at this
      by_cases hvp' : n'.vproof.isSome = true
      · simp only [hvp', ↓reduceIte, hnn (by simpa using hvp) hvp']
        exact this
      · simp only [hvp', Bool.false_eq_true, ↓reduceIte]
        omega

theorem allCommitDelivered_next_committing {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (h2 : QueryValidity args) (h5 : Invar args.crypto args.codec args.st)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (hevce : AbstractEphemeralBroadcast.ValidContextExtra args.st.extra.first
        ctx.pp.unseal_)
    (hebvc : EphemeralBroadcastValidContext args.st.nodes ctx.pp.unseal_)
    (hall : AllCommitDelivered args.st.nodes) :
    AllCommitDelivered (next args).nodes := by
  obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
  obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest
    (ViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx) l
  have htr1 :
      (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).base =
      .local_ dest (ViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
          ctx).first l1 := by
    simp only [transition1, base1, hb, hq, e1]
  have hnodes : (next args).nodes = nextNodes args := next_nodes args
  have hlen := nextNodes_length args
  rintro i ⟨hi, hs⟩
  rw [hnodes] at hi hs ⊢
  have hil : i < args.st.nodes.length := by rw [← hlen]; exact hi
  rcases nextNodes_cases args i with he | ⟨ctx', l', hb', -, hsi, he⟩
  · rw [he] at hs ⊢
    exact hall i ⟨hil, hs⟩
  · rw [hb] at hb'
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
    obtain ⟨rfl, rfl, rfl⟩ := hb'
    rw [he]
    simp only [Option.get!_some, stepNode]
    have htr : transition1 args.crypto args.codec args.tr args.ctx0 args.qy =
        ⟨.local_ dest (ViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l))
            q ctx).first l1,
          (transition1 args.crypto args.codec args.tr args.ctx0
              args.qy).abs⟩ := by
      rw [← htr1]
    obtain ⟨-, hr, -, -, -⟩ := eb_step_is_rule_local args dest ctx l hb hv h2 h5
    rw [htr] at hr
    rw [htr]
    apply eb_nextNodeLocal_ccert_committing
    · simpa [proxy1] using hall dest ⟨hil, hsi⟩
    · exact hr

theorem reachable_node_next_committing {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (ViewRestriction.next args))
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hctx : ContextStepArgs args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := ViewRestriction.next args
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest _ctx _ =>

      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
      →
      let asp :=
        AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
        args.crypto ast ast.nodes[dest]!.get!
      let anodes' :=
          AbstractView.nextNodes apcall args.crypto args.codec asp ast.nodes atr
      (interpretExtra args.codec st').committing =
        (AbstractView.nextExtra (interpretPrivateCall args.pcall0 args.codec)
          args.crypto args.codec asp atr
            (AbstractView.summarize ast.time ast.delay ast.extra.params
                anodes')).committing
    | .global _ => True := by
  have hN := fun c => next_ctx0 args c h2
  intro ast atr st' apcall
  simp only [ast, atr, st', apcall]
  split
  next dest ctx l hb =>
    rw [hb]
    intro hv0
    have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
        args.st).length =
        args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
    have hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true := by
      obtain ⟨h1', h2'⟩ := hv0
      simp only [ProofBuilder.semiInterpretStateExtra, hl,
        semiInterpretNodes_getElem!, Option.isSome_map] at h1' h2'
      exact ⟨h1', h2'⟩
    have habs : (interpretTransition args.pcall0 args.cparams args.crypto
        args.codec args.st args.tr args.qy).committing =
          decide (InterpretCommitting (ViewRestriction.next args)) := by
      simp only [interpretTransition, interpretExtra, hN]
    simp only [AbstractView.nextExtra, habs, interpretExtra]
    apply decide_eq_decide.mpr
    refine ⟨fun h => Or.inr (Or.inr (decide_eq_true h)), ?_⟩
    have hNI := h1.2.2.2.2.1
    have hview := h1.2.1
    rintro (hA | hB | hC)
    · obtain ⟨hst, hcst, -, ⟨hsn, hs1, hs2⟩, hdo, hsync, hact⟩ := hA
      have hico : InterpretContextOk args.st := h1.2.2.2.2.2.2
      obtain ⟨hevce, hebvc, -⟩ :=
          context_ok_persists args h1 h2 hctx dest ctx l hb hv
      have hnto : NoNodesTimedOut args.st :=
        noNodesTimedOut_of_active args.codec args.st hNI hview
          (of_decide_eq_true hact)
      have good := nextExtra_eb_good_committing args dest ctx l hb hv h1 h2
        hevce hebvc hst hcst hnto
      have hseq := nextExtra_send_local args dest ctx l hb hv h2 h1
        (AbstractView.summarize
          (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
          interpretNode args.st).time
            (ProofBuilder.semiInterpretStateExtra args.codec
          interpretExtra interpretNode args.st).delay
            (ProofBuilder.semiInterpretStateExtra
          args.codec interpretExtra interpretNode args.st).extra.params
          (AbstractView.nextNodes (interpretPrivateCall args.pcall0 args.codec)
            args.crypto args.codec
              (AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
              args.crypto
              (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
                  interpretNode args.st)
              (ProofBuilder.semiInterpretStateExtra args.codec
                interpretExtra interpretNode args.st).nodes[dest]!.get!)
            (ProofBuilder.semiInterpretStateExtra args.codec
              interpretExtra interpretNode args.st).nodes
            { base := .local_ dest ctx l,
              abs := interpretTransition args.pcall0 args.cparams args.crypto
                args.codec args.st args.tr args.qy }))
      simp only [AbstractView.nextExtra] at hseq
      rw [← hseq] at hs1 hs2
      by_cases hdel : AllCommitDelivered (ViewRestriction.next args).nodes
      · exact Or.inl hdel
      right
      have hs0 : args.st.extra.first.send = none := by simpa
                                                        [AbstractView.proxy_old,
        ProofBuilder.semiInterpretStateExtra, interpretExtra] using hsn
      obtain ⟨D, hD, hDle⟩ := good.2.2 hdel hs0 hs1 hs2
      refine ⟨good.1, hs1, hs2, by simp [hD], ?_⟩
      apply allNodesCommitBeforeTimeout_next_committing args dest
          ctx l hb hv D hD
      intro i n hn
      have hil : i < args.st.nodes.length := by
        by_contra hc; rw [getElem!_neg args.st.nodes i hc] at hn; cases hn
      have hvpm := (nodeInvar_some args.st hNI i n hn).2.2.2.2.1
      have hsy := (of_decide_eq_true hsync) i
      simp only [AbstractView.nodeSynchronizedAt_iff,
        ProofBuilder.semiInterpretStateExtra, hl,
        semiInterpretNodes_getElem!, hn, Option.map_some, Option.isSome_some,
          Option.get!_some,
        interpretNodeHelper, hvpm, hil, true_and, forall_const] at hsy
      simp only [AbstractView.DelayOk, AbstractView.delayLowerBound,
        AbstractView.proxy_old,
        ProofBuilder.semiInterpretStateExtra, interpretExtra, hl, hview] at hdo
      simp only [AbstractView.synchronizationTolerance] at hsy hdo
      simp only
      unfold Time at *
      by_cases hvp : n.second.vproof.isSome = true
      · simp only [hvp, ↓reduceIte] at hsy ⊢; omega
      · simp only [hvp, Bool.false_eq_true, ↓reduceIte] at hsy ⊢; omega
    · obtain ⟨hst, hcm⟩ := hB
      have hico : InterpretContextOk args.st := h1.2.2.2.2.2.2
      obtain ⟨hevce, hebvc, -⟩ :=
          context_ok_persists args h1 h2 hctx dest ctx l hb hv
      have hcm' : InterpretCommitting args.st := of_decide_eq_true hcm
      rcases hcm' with hall | habout
      · exact Or.inl (allCommitDelivered_next_committing args dest ctx l hb h2
          h1 hv hevce hebvc hall)
      have hnto := noNodesTimedOut_of_about args.st hico.2 habout
      obtain ⟨hps, hs, hs2, hd, hall⟩ := habout
      have good := nextExtra_eb_good_committing args dest ctx l hb hv h1 h2
        hevce hebvc hst hps hnto
      by_cases hdel : AllCommitDelivered (ViewRestriction.next args).nodes
      · exact Or.inl hdel
      right
      obtain ⟨D, hD, hDle⟩ := good.2.1 hdel hs hs2 hd
      have hkeep := nextExtra_eb_send_keep args h2 h1 hs
      refine ⟨good.1, by
          rw [hkeep]; exact hs, by rw [hkeep]; exact hs2, by simp [hD], ?_⟩
      apply allNodesCommitBeforeTimeout_next_committing args dest
          ctx l hb hv D hD
      intro i n hn
      have hil : i < args.st.nodes.length := by
        by_contra hc; rw [getElem!_neg args.st.nodes i hc] at hn; cases hn
      have := hall i ⟨hil, by rw [hn]; rfl, hd⟩
      simp only [hn, Option.get!_some] at this
      simp only
      unfold Time at *
      by_cases hvp : n.second.vproof.isSome = true
      · simp only [hvp, ↓reduceIte] at this ⊢; omega
      · simp only [hvp, Bool.false_eq_true, ↓reduceIte] at this ⊢; omega
    · exact of_decide_eq_true hC
  · trivial

theorem reachable_node_nextCommitProtocolStable {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (ViewRestriction.next args))
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hctx : ContextStepArgs args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := ViewRestriction.next args
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest _ctx _ =>

      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
      →
      let asp :=
        AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
        args.crypto ast ast.nodes[dest]!.get!
      let anodes' :=
          AbstractView.nextNodes apcall args.crypto args.codec asp ast.nodes atr
      (interpretExtra args.codec st').cstable =
        (AbstractView.nextExtra (interpretPrivateCall args.pcall0 args.codec)
          args.crypto args.codec asp atr
            (AbstractView.summarize ast.time ast.delay ast.extra.params
                anodes')).cstable
    | .global _ => True := by
  have hN := fun c => next_ctx0 args c h2
  intro ast atr st' apcall
  simp only [ast, atr, st', apcall]
  split
  next dest ctx l hb =>
    intro hv0
    have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
        args.st).length =
        args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
    have hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true := by
      obtain ⟨h1', h2'⟩ := hv0
      simp only [ProofBuilder.semiInterpretStateExtra, hl,
        semiInterpretNodes_getElem!, Option.isSome_map] at h1' h2'
      exact ⟨h1', h2'⟩
    obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args dest ctx l hb hv h2
    have habs :
        (interpretTransition args.pcall0 args.cparams args.crypto args.codec
        args.st args.tr args.qy).cstable =
          (interpretExtra args.codec (ViewRestriction.next args)).cstable := by
      simp only [interpretTransition, hN]
    simp only [AbstractView.nextExtra, hb]
    have heb : (ViewRestriction.next args).extra.first.pstable = _ :=
      congrArg (fun e : ExtraState P1 P2 => e.first.pstable)
        (next_extra_vc args dest ctx l hb hv)
    simp only [AbstractEphemeralBroadcast.nextExtra] at heb
    simp only [interpretExtra]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    simp only [AbstractView.NextCommitProtocolStable, habs]
    split
    next hC =>
      refine ⟨fun h => Or.inr (Or.inr h), ?_⟩
      rintro (hS | hP | hL)
      rotate_left 2
      · exact hL
      all_goals
        obtain ⟨hCs, hCa⟩ := hC
        have hico : InterpretContextOk args.st := h1.2.2.2.2.2.2
        obtain ⟨hevce, hebvc, -⟩ :=
            context_ok_persists args h1 h2 hctx dest ctx l hb hv
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
        have hNI := h1.2.2.2.2.1
        obtain ⟨-, hr, hro, -, hlead⟩ :=
            eb_step_is_rule_local args dest ctx l hb hv h2 h1
        have hret0 : (ViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
              ctx).first.retire () = false :=
          rfl
        have hnto : NoNodesTimedOut args.st := by
          simp only [AbstractView.proxy_old, AbstractView.summarize,
            Bool.or_eq_true, Bool.and_eq_true,
            Bool.not_eq_true', ProofBuilder.semiInterpretStateExtra] at hCa
          rcases hCa with ha | ⟨hnc, hcm⟩
          · exact noNodesTimedOut_of_active args.codec args.st hNI h1.2.1
                (of_decide_eq_true ha)
          · have hnc' := of_decide_eq_false hnc
            have hcm' : InterpretCommitting args.st := of_decide_eq_true hcm
            rcases hcm' with hall | habout
            · exact absurd (allCommitDelivered_of args.codec args.st hall) hnc'
            · exact noNodesTimedOut_of_about args.st hico.2 habout
        have hsend := (nodeInvar_some args.st hNI dest n hn).2.2.2.2.2.2.1 hnto
        have hto : q.second.checkTimedOut () = false := by
          have := ((forall_honestNode_iff_get! _ _ _).1 hV.2.1 (by simp only
                                                                    [AbstractProtocol2ViewChange.state2, nodes2_getElem!,
            ← AbstractProtocol2ViewChange.nodes2_spec,
                                                                    Option.isSome_map]; exact hv)).2.2.2.1
          rw [this]
          simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hn,
            Option.map_some, Option.get!_some]
          simp only [Option.isNone_iff_eq_none] at hsend
          simp [hsend]
        rw [heb]
        obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest
          (ViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx) l
        have htr1 : (transition1 args.crypto args.codec args.tr args.ctx0
            args.qy).base = .local_ dest (ViewImplementation.context args.codec
              (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
                ctx).first l1 := by
          simp only [transition1, base1, hb, hq, e1]
        simp only [AbstractEphemeralBroadcast.NextProtocolStable, htr1]
        apply decide_eq_true
        split
        next hC1 =>
          first
          | exact Or.inl (by simpa [proxy1, AbstractView.proxy_old,
              ProofBuilder.semiInterpretStateExtra] using hS)
          | refine Or.inr (Or.inl ?_)
            intro hEP
            apply hP
            have hlo :
                (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
                args.st
                args.st.nodes[dest]!.get!.first ctx.pp.unseal_).leaderok =
                (AbstractView.proxy
                  (interpretPrivateCall args.pcall0 args.codec) args.crypto
                  (ProofBuilder.semiInterpretStateExtra args.codec
                    interpretExtra interpretNode args.st)
                  (ProofBuilder.semiInterpretStateExtra args.codec
                    interpretExtra interpretNode
                    args.st).nodes[dest]!.get!).leaderok := by
              rw [hlead]
              simp only [AbstractView.proxy_old,
                ProofBuilder.semiInterpretStateExtra, hl,
                semiInterpretNodes_getElem!, Option.isSome_map, leader,
                  AbstractView.leader,
                interpretExtra]
              by_cases hc :
                ProtocolDefinitions.leader args.st.extra.first.params.leader0
                args.st.nodes.length args.st.extra.first.params.view <
                  args.st.nodes.length <;> simp [hc]
            simp only [AbstractEphemeralBroadcast.PerturbProtocolStable, htr1,
              hret0, Bool.false_eq_true, false_or] at hEP
            simp only [AbstractView.PerturbCommitProtocolStable, ← hlo]
            cases l with
            | interrupt =>
              simp only [AbstractProtocol2ViewChange.lockstep1,
                         EnumeratedNetwork.Transition.local_.injEq] at e1
              obtain ⟨-, -, rfl⟩ := e1
              simp only [ViewImplementation.context,
                ViewImplementation.ephemeralBroadcastInterrupt,
                EnumeratedNetwork.transitionEvent] at hEP
              revert hEP
              cases ctx.pp.interrupt () <;> simp
            | timeout t =>
              simp only [AbstractProtocol2ViewChange.lockstep1,
                         EnumeratedNetwork.Transition.local_.injEq] at e1
              obtain ⟨-, -, rfl⟩ := e1
              simpa using hEP
            | message cr src msg presigs =>
              cases hd : args.codec.dec msg with
              | none =>
                simp only [AbstractProtocol2ViewChange.lockstep1, hd,
                  EnumeratedNetwork.Transition.local_.injEq] at e1
                obtain ⟨-, -, rfl⟩ := e1
                rcases hEP with h | h | h
                · exact Or.inl h
                · exact absurd h.1 (by simp)
                · exact absurd h.2 (by
                    simp only [ViewImplementation.context,
                      ViewImplementation.ephemeralBroadcastInterrupt,
                        EnumeratedNetwork.transitionEvent]
                    split
                    · rename_i heq; split at heq <;> simp at heq
                    · simp)
              | some u =>
                cases u with
                | first b =>
                  simp only [AbstractProtocol2ViewChange.lockstep1, hd,
                    EnumeratedNetwork.Transition.local_.injEq] at e1
                  obtain ⟨-, -, rfl⟩ := e1
                  simpa [proxy1, AbstractView.proxy_old,
                    ProofBuilder.semiInterpretStateExtra,
                    interpretExtra] using hEP
                | second m =>
                  simp only [AbstractProtocol2ViewChange.lockstep1, hd,
                    EnumeratedNetwork.Transition.local_.injEq] at e1
                  obtain ⟨-, -, rfl⟩ := e1
                  rcases hEP with h | h | h
                  · exact Or.inl h
                  · exact absurd h.1 (by simp)
                  · exact absurd h.2 (by
                      simp only [ViewImplementation.context,
                        ViewImplementation.ephemeralBroadcastInterrupt,
                          EnumeratedNetwork.transitionEvent]
                      split
                      · rename_i heq; split at heq <;> simp at heq
                      · simp)
        next hC1 =>
          exfalso
          apply hC1
          refine ⟨?_, ?_, hr⟩
          · simpa [proxy1, AbstractView.proxy_old,
              ProofBuilder.semiInterpretStateExtra, interpretExtra] using hCs
          · simp [ViewImplementation.context, hto]
    · exact Iff.rfl
  · trivial

theorem interpretAddPrepareCertificate_none {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (pcall : PrivateCall P1 P2)
    (priv : Private P1 P2) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature)
    (ecc : ViewAPI.CheckPrepareCertificateQ) (pf : ViewAPI.CheckViewProofQ)
    (h : ∀ m, codec.dec msg ≠ some (.viewChange m)) :
    interpretAddPrepareCertificate codec pcall priv id msg sigs ecc pf =
      none := by
  simp only [interpretAddPrepareCertificate]
  split_ifs
  all_goals simp_all

theorem reachable_node_nextPrepareCertificates {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (ViewRestriction.next args))
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hctx : ContextStepArgs args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := ViewRestriction.next args
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest _ctx _ =>

      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
      →
      let asp :=
        AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
        args.crypto ast ast.nodes[dest]!.get!
      let anodes' :=
          AbstractView.nextNodes apcall args.crypto args.codec asp ast.nodes atr
      (interpretExtra args.codec st').pcerts =
        (AbstractView.nextExtra (interpretPrivateCall args.pcall0 args.codec)
          args.crypto args.codec asp atr
            (AbstractView.summarize ast.time ast.delay ast.extra.params
                anodes')).pcerts
    | .global _ => True := by
  intro ast atr st' apcall
  simp only [ast, atr, st', apcall]
  split
  next dest ctx l hb =>
    intro hv0
    have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
        args.st).length =
        args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
    have hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true := by
      obtain ⟨h1', h2'⟩ := hv0
      simp only [ProofBuilder.semiInterpretStateExtra, hl,
        semiInterpretNodes_getElem!, Option.isSome_map] at h1' h2'
      exact ⟨h1', h2'⟩
    obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args dest ctx l hb hv h2
    have hvce := viewChange_check_equivalences args h2 (by rw [hq]; rfl)
    rw [hb, hq] at hvce
    obtain ⟨-, hap, hcc, -⟩ := hvce
    obtain ⟨-, hview, -, -, -, -⟩ := h1
    simp only [interpretExtra]
    rw [next_extra_vc args dest ctx l hb hv]
    simp only [AbstractView.nextExtra, hb, AbstractView.nextPrepareCertificates,
      AbstractViewChangeVote.nextExtra, av_proxy_extra,
        semiInterpretStateExtra_extra,
      interpretPrivateCall]
    simp only [interpretExtra, interpretPrivate]
    have htr2 :
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base =
        AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ dest
          (ViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx) l) := by
      simp only [transition2, hb, hq]
    generalize hsp2 :
      proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
        args.st.nodes[dest]!.get!.second = sp2
    have f_extra : sp2.extra = args.st.extra.second := by rw [← hsp2]; rfl
    generalize transition2 args.crypto args.codec args.tr args.ctx0 args.qy =
        tr2 at htr2 hsp2
    obtain ⟨b2, a2⟩ := tr2
    simp only at htr2
    subst htr2
    cases l with
    | interrupt => simp [AbstractProtocol2ViewChange.lockstep2,
        AbstractViewChangeVote.updatePrepareCertificates, f_extra,
                    EnumeratedNetwork.transitionEvent]
    | timeout t => simp [AbstractProtocol2ViewChange.lockstep2,
        AbstractViewChangeVote.updatePrepareCertificates, f_extra,
                    EnumeratedNetwork.transitionEvent]
    | message cr src msg presigs =>
      have hAV : ∀ pc, AbstractView.checkCertificate
          (interpretCheckCurrentPrepareCertificate args.codec
              (applyCodec args.pcall0 args.codec))
          ctx.checkEarlierPrepareCertificate args.st.extra.first.params.view
          (interpretPrivate args.st) pc =
          checkPrepareCertificate args.st.extra.second.params.view
            args.st.extra.first.priv
            (applyCodec args.pcall0 args.codec).first.certx
              ctx.checkEarlierPrepareCertificate pc () := by
        intro pc
        simp only [AbstractView.checkCertificate, checkPrepareCertificate,
          interpretCheckCurrentPrepareCertificate, interpretPrivate, hview]
        split <;> rfl
      simp only [interpretPrivate] at hAV
      simp only [EnumeratedNetwork.transitionEvent, hAV]
      cases hd : args.codec.dec msg with
      | none =>
        simp only [AbstractProtocol2ViewChange.lockstep2, hd,
          AbstractViewChangeVote.updatePrepareCertificates, f_extra,
            EnumeratedNetwork.transitionEvent,
          interpretAddPrepareCertificate_none args.codec _ _ _ msg _ _ _
            (fun m => by simp [hd])]
        simp
      | some u =>
        cases u with
        | first b =>
          simp only [AbstractProtocol2ViewChange.lockstep2, hd,
            AbstractViewChangeVote.updatePrepareCertificates, f_extra,
              EnumeratedNetwork.transitionEvent,
            interpretAddPrepareCertificate_none args.codec _ _ _ msg _ _ _
              (fun m => by simp [hd])]
          simp
        | second m =>
          simp only [AbstractProtocol2ViewChange.lockstep2, hd,
            AbstractViewChangeVote.updatePrepareCertificates, f_extra,
              EnumeratedNetwork.transitionEvent, hb,
            interpretAddPrepareCertificate]
          cases hvote : (applyCodec args.pcall0 args.codec).second.vote msg
              (EnumeratedNetwork.signMessages args.crypto presigs src) with
          | none => simp
          | some v =>
            simp only [Option.isSome_some, Option.get!_some, true_and]
            by_cases hps : v.pcert.isSome = true
            · simp only [hps, true_and]
              have hp := hap args.st.extra.second.priv dest msg
                (EnumeratedNetwork.signMessages args.crypto presigs src)
                (ViewImplementation.context args.codec
                  (Runtime.Event.message msg
                      (EnumeratedNetwork.signMessages args.crypto presigs src))
                  q ctx).second.checkPrepareCertificate
                (checkPrepareCertificate args.st.extra.second.params.view
                  args.st.extra.first.priv
                  (applyCodec args.pcall0 args.codec).first.certx
                    ctx.checkEarlierPrepareCertificate)
                (ViewImplementation.context args.codec
                  (Runtime.Event.message msg
                      (EnumeratedNetwork.signMessages args.crypto presigs src))
                  q ctx).second.checkViewProof
                (ViewAPI.checkViewProof ctx.pp.unseal_)
                  ⟨fun p => (hcc p).symm, fun _ => rfl⟩
              have hc : (ViewImplementation.context args.codec
                  (Runtime.Event.message msg
                      (EnumeratedNetwork.signMessages args.crypto presigs src))
                  q ctx).second.checkPrepareCertificate v.pcert.get! () =
                  checkPrepareCertificate args.st.extra.second.params.view
                    args.st.extra.first.priv
                    (applyCodec args.pcall0 args.codec).first.certx
                      ctx.checkEarlierPrepareCertificate
                    v.pcert.get! () := (hcc _).symm
              simp only [hp, hc]
              by_cases h1 : (applyCodec args.pcall0 args.codec).second.Pcert'
                  args.st.extra.second.priv dest
                  msg (EnumeratedNetwork.signMessages args.crypto presigs src)
                  (checkPrepareCertificate args.st.extra.second.params.view
                    args.st.extra.first.priv
                    (applyCodec args.pcall0 args.codec).first.certx
                      ctx.checkEarlierPrepareCertificate)
                  (ViewAPI.checkViewProof ctx.pp.unseal_)
              · by_cases h2 :
                    (checkPrepareCertificate args.st.extra.second.params.view
                    args.st.extra.first.priv
                      (applyCodec args.pcall0 args.codec).first.certx
                    ctx.checkEarlierPrepareCertificate v.pcert.get! ()).isSome =
                      true
                · simp [h1, h2]
                · simp [h1, h2]
              · simp [h1]
            · simp [hps]
  · trivial

theorem viewChange_sent_monotonic {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    let st' := next args
    AbstractView.seqHonest st'.nodes = AbstractView.seqHonest args.st.nodes ∧
    Partition.sub_ (nodesViewChangeSent args.st.nodes)
      (nodesViewChangeSent st'.nodes) = true ∧
    (MajorityViewChangeSent args.st.nodes → MajorityViewChangeSent st'.nodes) :=
  viewChange_sent_monotonic_aux args

theorem allViewChangeDelivered_iff {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (s : State P1 P2) : AllViewChangeDelivered s.nodes ↔
      AbstractView.AllNewViewDelivered
        (ProofBuilder.semiInterpretNodes interpretNode codec s) := by
  have hl : (ProofBuilder.semiInterpretNodes interpretNode codec s).length =
      s.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  simp only [AllViewChangeDelivered, AbstractView.allNewViewDelivered_iff, hl,
             semiInterpretNodes_getElem!]
  apply forall_congr'; intro i
  cases s.nodes[i]! <;> simp [interpretNodeHelper]

theorem majorityViewChangeSent_iff {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (s : State P1 P2) : MajorityViewChangeSent s.nodes ↔
      AbstractView.MajoritySent
        (ProofBuilder.semiInterpretNodes interpretNode codec s) := by
  simp only [MajorityViewChangeSent, AbstractView.MajoritySent,
    nodesSent_semi_interpret, seqHonest_semiInterpretNodes]

theorem semiInterpretNodes_next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h3 : QueryValidity args)
    (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (hctx : ContextStepArgs args)
    (hI' : Invar args.crypto args.codec (next args)) :
    ProofBuilder.semiInterpretNodes interpretNode args.codec (next args) =
      AbstractView.nextNodes (interpretPrivateCall args.pcall0 args.codec)
        args.crypto args.codec
        (AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
          args.crypto
          (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st)
          (ProofBuilder.semiInterpretStateExtra args.codec
            interpretExtra interpretNode args.st).nodes[dest]!.get!)
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st).nodes
        ⟨args.tr.base, interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy⟩ := by
  have hloc := reachable_node_next_local args dest h1 hv h3
        (by rw [hb]; trivial) hctx hI'
  simp only at hloc
  rw [abstract_nextNode_dest args dest ctx l hb hv.1] at hloc
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp
    (show (next args).nodes[dest]!.isSome =
        true by rw [next_nodes, nextNodes_isSome]; exact hv.2)
  have hlen' : (next args).nodes.length = args.st.nodes.length := by
    rw [next_nodes, nextNodes_length]
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at hb hv hloc hn hn' hlen' ⊢
  subst hb
  have hl : (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  have hd' :
      dest < (ProofBuilder.semiInterpretNodes interpretNode codec st).length ∧
      (ProofBuilder.semiInterpretNodes interpretNode codec st)[dest]!.isSome =
        true :=
    ⟨by rw [hl]; exact hv.1, by
         rw [semiInterpretNodes_getElem!, Option.isSome_map]; exact hv.2⟩
  have hIN :
      (ProofBuilder.semiInterpretNodes interpretNode codec st)[dest]!.get! =
      interpretNode codec st dest st.nodes[dest]!.get! := by
    rw [semiInterpretNodes_getElem!, hn]; rfl
  simp only [AbstractView.nextNodes_old, ProofBuilder.semiInterpretStateExtra,
    hd', and_self, ↓reduceIte, hIN]
  apply List.ext_getElem
  · simp [ProofBuilder.semiInterpretNodes, hlen']
  · intro i h1' h2'
    by_cases hi : i = dest
    · subst hi
      rw [List.getElem_set_self, ← getElem!_pos _ i h1',
          semiInterpretNodes_getElem!]
      rw [hn'] at hloc ⊢
      exact congrArg some hloc
    · rw [List.getElem_set_ne (Ne.symm hi), ← getElem!_pos _ i h1',
        ← getElem!_pos _ i (by rw [List.length_set] at h2'; exact h2'),
        semiInterpretNodes_getElem!, semiInterpretNodes_getElem!, next_nodes]
      rcases nextNodes_cases _ i with h | ⟨ctx', l', hb', -, -, -⟩
      · rw [h]
      · simp only at hb'; cases hb'; exact absurd rfl hi

theorem view_deadline_correspondence {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (ViewRestriction.next args))
    (h4 : match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hctx : ContextStepArgs args)
    (h5 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length
      | .global _ => False)
    (h6 : match args.tr.base with
      | .local_ dest _ _ => args.st.nodes[dest]!.isSome = true
      | .global _ => False) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := ViewRestriction.next args
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest _ _ =>
      (ProofBuilder.semiInterpretNodes interpretNode args.codec
          args.st)[dest]!.isSome = true ∧
      (let asp := AbstractView.proxy apcall args.crypto ast
          ast.nodes[dest]!.get!
       let anodes' := AbstractView.nextNodes apcall args.crypto args.codec
         asp ast.nodes atr
       ProofBuilder.semiInterpretNodes interpretNode args.codec st' = anodes' ∧
       AbstractView.seqHonest args.st.nodes = AbstractView.seqHonest ast.nodes ∧
       AbstractView.seqHonest st'.nodes = AbstractView.seqHonest anodes' ∧
       (AllViewChangeDelivered args.st.nodes ↔
           AbstractView.AllNewViewDelivered ast.nodes) ∧
       (AllViewChangeDelivered st'.nodes ↔
           AbstractView.AllNewViewDelivered anodes') ∧
       (MajorityViewChangeSent args.st.nodes ↔
           AbstractView.MajoritySent ast.nodes) ∧
       (MajorityViewChangeSent st'.nodes ↔ AbstractView.MajoritySent anodes'))
    | .global _ => True := by
  intro ast atr st' apcall
  simp only [ast, atr, st', apcall]
  split
  next dest ctx l hb =>
    rw [hb] at h5 h6
    have hN := semiInterpretNodes_next args h1 h2 dest ctx l hb ⟨h5, h6⟩ hctx h3
    have hd : (ProofBuilder.semiInterpretNodes interpretNode args.codec
        args.st)[dest]!.isSome =
        true := by rw [semiInterpretNodes_getElem!, Option.isSome_map]; exact h6
    refine ⟨hd, hN, (seqHonest_semiInterpretNodes _ _).symm, ?_,
      allViewChangeDelivered_iff _ _, ?_, majorityViewChangeSent_iff _ _, ?_⟩
    · rw [← hN, seqHonest_semiInterpretNodes]
    · rw [← hN]; exact allViewChangeDelivered_iff _ _
    · rw [← hN]; exact majorityViewChangeSent_iff _ _
  · trivial

theorem deadline_rules (stable ps maj maj' del : Bool)
    (time delay : Nat) (dl trdl W : Option Nat)
    (hmaj : maj = true → maj' = true)
    (hdl : dl.isSome = true → dl.get! ≤ time + (delay + 1) + (delay + 1))
    (hnm : maj = false → dl = none) (hW : W =
      if del = true then none
      else if (stable && ps && maj && dl.isSome) = true then
        some (if trdl.isSome = true ∧ time ≤ trdl.get! ∧ trdl.get! ≤ dl.get! then trdl.get!
          else dl.get!)
      else if (stable && ps && (!maj && maj')) = true then
        some (if trdl.isSome = true ∧ time ≤ trdl.get! ∧
            trdl.get! ≤ time + (delay + 1) +
              (delay + 1) then trdl.get! else time)
      else if (!maj') = true then none
      else if trdl.isSome = true then
        (if dl.isSome = true ∧ dl.get! <
            (if trdl.isSome = true ∧ time ≤ trdl.get! ∧
                trdl.get! ≤ time + (delay + 1) + (delay + 1) then trdl.get!
              else if dl.isSome = true then dl.get! else time) then dl
          else some (if trdl.isSome = true ∧ time ≤ trdl.get! ∧
                trdl.get! ≤ time + (delay + 1) + (delay + 1) then trdl.get!
              else if dl.isSome = true then dl.get! else time))
      else trdl) :
    (if del = true then none
      else if stable = true ∧ ps = true ∧ maj = true ∧ dl.isSome = true then
        some (if W.isSome = true ∧ time ≤ W.get! ∧
            W.get! ≤ dl.get! then W.get! else dl.get!)
      else if stable = true ∧ ps = true ∧ ¬ maj = true ∧ maj' = true then
        some (if W.isSome = true ∧ time ≤ W.get! ∧ W.get! ≤ time +
          (delay + 1) + (delay + 1)
          then W.get! else time)
      else if ¬ maj' = true then none
      else if W.isSome = true then
        (if dl.isSome = true ∧ dl.get! <
            (if W.isSome = true ∧ time ≤ W.get! ∧ W.get! ≤ time +
              (delay + 1) + (delay + 1)
              then W.get! else if dl.isSome = true then dl.get! else time) then dl
          else some (if W.isSome = true ∧ time ≤ W.get! ∧
                W.get! ≤ time + (delay + 1) + (delay + 1) then W.get!
              else if dl.isSome = true then dl.get! else time))
      else W) = W := by
  generalize time + (delay + 1) + (delay + 1) = T at *
  cases del
  case true => simp [hW]
  cases maj'
  · have hm : maj = false := by cases maj <;> simp_all
    subst hm
    simp at hW ⊢
    exact hW.symm
  cases maj
  ·
    have hd : dl = none := hnm rfl
    subst hd hW
    by_cases hs : stable = true ∧ ps = true
    · obtain ⟨h1, h2⟩ := hs
      subst h1 h2
      rcases trdl with _ | t <;> simp
      split_ifs <;> omega
    · have hs2 : (stable && ps) = false := by
        cases stable <;> cases ps <;> simp_all
      rcases trdl with _ | t <;> simp [hs2, hs]
      split_ifs <;> omega
  · subst hW
    rcases dl with _ | d
    · rcases trdl with _ | t <;> simp
      split_ifs <;> omega
    have hd : d ≤ T := hdl rfl
    by_cases hs : stable = true ∧ ps = true
    · obtain ⟨h1, h2⟩ := hs
      subst h1 h2
      rcases trdl with _ | t <;> simp
      all_goals (split_ifs <;> omega)
    · have hs2 : (stable && ps) = false := by
        cases stable <;> cases ps <;> simp_all
      rcases trdl with _ | t <;> simp [hs2, hs]
      by_cases hc : time ≤ t ∧ t ≤ T
      · simp only [hc, and_self, ↓reduceIte]
        all_goals
          (split_ifs <;> simp only [Option.some.injEq, Option.get!_some,
          Option.isSome_some, true_and] at * <;> omega)
      · simp only [hc, ↓reduceIte]
        simp

theorem nextViewDeadline_fix {P Q Nonce : Type}
    (sp2 : AbstractViewChangeVote.StateProxy P)
    (asp : AbstractView.StateProxy Q) (xz2' : AbstractViewChangeVote.Summary)
    (xz' : AbstractView.Summary)
    (tr2 : AbstractViewChangeVote.Transition P Nonce)
    (atr : AbstractView.Transition Q Nonce) (ps : Bool) (dur : Time)
    (e1 : asp.stable = sp2.stable) (e2 : asp.time = sp2.time)
    (e3 : asp.delay = sp2.delay) (e4 : asp.extra.vdeadline = sp2.extra.deadline)
    (e5 : asp.xz.msent = sp2.xz.msent)
    (e6 : xz'.msent = xz2'.msent) (e7 : xz'.nvdelivered = xz2'.delivered)
    (e8 : atr.abs.vdeadline = AbstractViewChangeVote.nextDeadline
      sp2.stable ps sp2.time
      sp2.delay dur sp2.extra.deadline sp2.xz.msent xz2'.msent
        xz2'.delivered tr2.abs) (hmaj : sp2.xz.msent = true → xz2'.msent = true)
    (hdl : sp2.extra.deadline.isSome = true →
      sp2.extra.deadline.get! ≤ sp2.time + (sp2.delay + 1) + (sp2.delay + 1))
    (hnm : sp2.xz.msent = false → sp2.extra.deadline = none) :
    AbstractView.nextViewDeadline asp xz' atr ps =
      AbstractViewChangeVote.nextDeadline sp2.stable ps sp2.time sp2.delay dur
        sp2.extra.deadline sp2.xz.msent xz2'.msent xz2'.delivered tr2.abs := by
  have := deadline_rules sp2.stable ps sp2.xz.msent xz2'.msent
    xz2'.delivered sp2.time
    sp2.delay sp2.extra.deadline tr2.abs.deadline atr.abs.vdeadline hmaj hdl hnm
    (by rw [e8]; simp only [AbstractViewChangeVote.nextDeadline,
      AbstractViewChangeVote.ValidAcquireDeadline]; congr)
  rw [← e8]
  simp only [AbstractView.nextViewDeadline, AbstractView.ValidAcquireDeadline,
    e1, e2, e3, e4, e5, e6, e7]
  convert this using 0

theorem reachable_node_nextViewDeadline {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (ViewRestriction.next args))
    (hctx : ContextStepArgs args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := ViewRestriction.next args
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest _ctx _ =>

      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
      →
      (let asp := AbstractView.proxy
         (interpretPrivateCall args.pcall0 args.codec) args.crypto
         ast ast.nodes[dest]!.get!
       let anodes' := AbstractView.nextNodes apcall args.crypto args.codec
         asp ast.nodes atr
       let lhs := interpretExtra args.codec st'
       let rhs :=
         AbstractView.nextExtra (interpretPrivateCall args.pcall0 args.codec)
         args.crypto args.codec asp atr
           (AbstractView.summarize ast.time ast.delay ast.extra.params anodes')
       lhs.vstable = rhs.vstable
       →
       lhs.vdeadline = rhs.vdeadline)
    | .global _ => True := by
  have hN := fun c => next_ctx0 args c h2
  have hvsm := viewChange_sent_monotonic args
  intro ast atr st' apcall
  simp only [ast, atr, st', apcall] at hvsm ⊢
  split
  next dest ctx l hb =>
    intro hv0
    have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
        args.st).length =
        args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
    have hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true := by
      obtain ⟨h1', h2'⟩ := hv0
      simp only [ProofBuilder.semiInterpretStateExtra, hl,
        semiInterpretNodes_getElem!, Option.isSome_map] at h1' h2'
      exact ⟨h1', h2'⟩
    have hvdc :=
      view_deadline_correspondence args h1 h2 h3 (by rw [hb]; trivial) hctx
      (by rw [hb]; exact hv.1) (by rw [hb]; exact hv.2)
    rw [hb] at hvdc
    simp only at hvdc
    obtain ⟨-, -, -, -, -, hdel', hmaj, hmaj'⟩ := hvdc
    have habs :
        (interpretTransition args.pcall0 args.cparams args.crypto args.codec
        args.st args.tr args.qy).vdeadline =
          (ViewRestriction.next args).extra.second.deadline := by
      simp only [interpretTransition, interpretExtra, hN]
    have hd : (ViewRestriction.next args).extra.second.deadline =
        AbstractViewChangeVote.nextDeadline
        (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
          (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
          args.st.nodes[dest]!.get!.second).stable
        (ViewRestriction.next args).extra.second.pstable
        args.st.time args.st.delay
        (ProtocolDefinitions.duration args.st.extra.second.params.duration0
          args.st.nodes.length args.st.extra.second.params.view)
        args.st.extra.second.deadline
        (decide (MajorityViewChangeSent args.st.nodes))
        (decide (MajorityViewChangeSent (nextNodes args)))
        (decide (AllViewChangeDelivered (nextNodes args)))
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).abs := by
      rw [next_extra_vc args dest ctx l hb hv]
      rfl
    intro hvs
    simp only [interpretExtra] at hvs ⊢
    simp only [AbstractView.nextExtra, hb] at hvs ⊢
    rw [← hvs, hd]
    obtain ⟨-, -, hdlb, hnmaj, -, -⟩ := h1
    symm
    apply nextViewDeadline_fix (xz2' := summarize2 (nextNodes args))
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [AbstractView.proxy_old, AbstractView.summarize,
        proxy2, summarize2, ProofBuilder.semiInterpretStateExtra]
      exact decide_eq_decide.mpr (majorityViewChangeSent_iff _ _).symm
    · simp only [AbstractView.summarize, summarize2]
      rw [← next_nodes]
      exact decide_eq_decide.mpr hmaj'.symm
    · simp only [AbstractView.summarize, summarize2]
      rw [← next_nodes]
      exact decide_eq_decide.mpr hdel'.symm
    · simp only [habs, hd]; rfl
    · intro hm
      simp only [proxy2, summarize2, decide_eq_true_eq] at hm ⊢
      rw [← next_nodes]
      exact hvsm.2.2 hm
    · exact hdlb
    · intro hm
      simp only [proxy2, summarize2, decide_eq_false_iff_not] at hm ⊢
      exact Option.isNone_iff_eq_none.mp (hnmaj hm)
  · trivial

theorem first_send_corr {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st)
    (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (q : Query) (hq : args.qy = some q) : AbstractViewChangeVote.NodeFirstSendOk
        (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
          (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
          args.st.nodes[dest]!.get!.second)
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) ↔
      AbstractView.NodeFirstSendOk
        (AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
          args.crypto
          (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st)
          (ProofBuilder.semiInterpretStateExtra args.codec
            interpretExtra interpretNode args.st).nodes[dest]!.get!)
        ⟨args.tr.base, interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy⟩ := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  obtain ⟨-, hview, -, -, hNI, -⟩ := h1
  obtain ⟨-, -, -, -, hvpm, -⟩ := nodeInvar_some args.st hNI dest n hn
  have e1 : args.st.nodes[dest]!.get! = n := by rw [hn]; rfl
  have e2 : (ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode
      args.st).nodes[dest]!.get! = interpretNodeHelper n := by
    simp only [ProofBuilder.semiInterpretStateExtra,
        semiInterpretNodes_getElem!, hn]; rfl
  have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length =
      args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  rw [e1, e2]
  have htr2 :
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base =
      AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ dest
        (ViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx) l) := by
    simp only [transition2, hb, hq]
  simp only [AbstractViewChangeVote.NodeFirstSendOk,
    AbstractViewChangeVote.TimeoutOk,
    AbstractView.NodeFirstSendOk, AbstractView.TimeoutOk, htr2, hb]
  cases l with
  | interrupt => simp [AbstractProtocol2ViewChange.lockstep2]
  | timeout t =>
    simp only [AbstractProtocol2ViewChange.lockstep2, proxy2,
      AbstractView.proxy_old,
      interpretNodeHelper, ProofBuilder.semiInterpretStateExtra, interpretExtra,
        hl, hview, hvpm]
    simp
  | message cr src msg presigs =>
    cases hd : args.codec.dec msg with
    | none => simp [AbstractProtocol2ViewChange.lockstep2, hd]
    | some u => cases u <;> simp [AbstractProtocol2ViewChange.lockstep2, hd]

theorem early_send_corr {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (q : Query) (hq : args.qy = some q) {M : Type} (codec' : Codec.Bytes M)
    (h : match
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base,
        EnumeratedNetwork.transitionEvent args.crypto
          (transition2 args.crypto args.codec args.tr args.ctx0
              args.qy).base with
      | .local_ _ _ (.message _ _ lmsg _), .message emsg sigs =>
        ((applyCodec args.pcall0 args.codec).second.vote lmsg sigs).isSome =
            true ∧
        (codec'.dec emsg).isSome = true ∧
        ((applyCodec args.pcall0 args.codec).second.vote lmsg sigs).get!.src <
          (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
            (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
            args.st.nodes[dest]!.get!.second).size ∧
        AbstractViewChangeVote.NodeEarlySendOk
          (applyCodec args.pcall0 args.codec).second
          ((applyCodec args.pcall0 args.codec).second.vote lmsg sigs).get!
          (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
            (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
            args.st.nodes[dest]!.get!.second)
          (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
      | _, _ => False) :
    AbstractView.NodeEarlySendOk
      (AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
        args.crypto
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st)
        (ProofBuilder.semiInterpretStateExtra args.codec
          interpretExtra interpretNode args.st).nodes[dest]!.get!)
      ⟨args.tr.base, interpretTransition args.pcall0 args.cparams args.crypto
        args.codec args.st args.tr args.qy⟩ := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  have e1 : args.st.nodes[dest]!.get! = n := by rw [hn]; rfl
  have e2 : (ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode
      args.st).nodes[dest]!.get! = interpretNodeHelper n := by
    simp only [ProofBuilder.semiInterpretStateExtra,
        semiInterpretNodes_getElem!, hn]; rfl
  have hes := interpretTransition_earlysend args.pcall0 args.cparams
    args.crypto args.codec args.st args.tr args.qy
  have htr2 :
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base =
      AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ dest
        (ViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx) l) := by
    simp only [transition2, hb, hq]
  rw [htr2] at h
  cases l with
  | interrupt => simp [AbstractProtocol2ViewChange.lockstep2] at h
  | timeout t => simp [AbstractProtocol2ViewChange.lockstep2] at h
  | message cr src msg presigs =>
    cases hvc : args.codec.dec msg with
    | none =>
       simp [AbstractProtocol2ViewChange.lockstep2, hvc,
        EnumeratedNetwork.transitionEvent] at h
    | some u =>
    cases u with
    | first b =>
       simp [AbstractProtocol2ViewChange.lockstep2, hvc,
        EnumeratedNetwork.transitionEvent] at h
    | second m =>
      simp only [AbstractProtocol2ViewChange.lockstep2, hvc,
          EnumeratedNetwork.transitionEvent] at h
      obtain ⟨hvs, -, hsrc, hne⟩ := h
      have hne' := hne
      simp only [AbstractViewChangeVote.NodeEarlySendOk, htr2, hb,
        AbstractProtocol2ViewChange.lockstep2, hvc] at hne'
      obtain ⟨-, hsend, hes', -⟩ := hne'
      simp only [AbstractView.NodeEarlySendOk, hb, e2]
      refine ⟨?_, ?_, ?_⟩
      · simp only [proxy2] at hsend
        rw [e1] at hsend
        simpa [AbstractView.proxy_old, interpretNodeHelper] using hsend
      · simpa [AbstractView.proxy_old, AbstractView.summarize,
          AbstractView.ExistsSent,
          ProofBuilder.semiInterpretStateExtra, nodesSent_semi_interpret,
            proxy2, summarize2,
          ExistsViewChangeSent] using hes'
      · simp only [interpretTransition, decide_eq_true_eq,
          InterpretNextEarlySend, hb, EnumeratedNetwork.transitionEvent, hvc]
        rw [hq, transition2_some _ _ _ _ args.ctx0, ← hq]
        split
        · exact hne
        next hc =>
          exact absurd ⟨hvs, by simpa [proxy2] using hsrc, hv.1, hv.2⟩ hc

theorem reachable_node_nextViewProtocolStable {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (ViewRestriction.next args)) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := ViewRestriction.next args
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest _ctx _ =>

      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
      →
      let asp :=
        AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
        args.crypto ast ast.nodes[dest]!.get!
      let anodes' :=
          AbstractView.nextNodes apcall args.crypto args.codec asp ast.nodes atr
      (interpretExtra args.codec st').vstable =
        (AbstractView.nextExtra (interpretPrivateCall args.pcall0 args.codec)
          args.crypto args.codec asp atr
            (AbstractView.summarize ast.time ast.delay ast.extra.params
                anodes')).vstable
    | .global _ => True := by
  have hN := fun c => next_ctx0 args c h2
  intro ast atr st' apcall
  simp only [ast, atr, st', apcall]
  split
  next dest ctx l hb =>
    intro hv0
    have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
        args.st).length =
        args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
    have hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true := by
      obtain ⟨h1', h2'⟩ := hv0
      simp only [ProofBuilder.semiInterpretStateExtra, hl,
        semiInterpretNodes_getElem!, Option.isSome_map] at h1' h2'
      exact ⟨h1', h2'⟩
    obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args dest ctx l hb hv h2
    have habs :
        (interpretTransition args.pcall0 args.cparams args.crypto args.codec
        args.st args.tr args.qy).vstable =
          (interpretExtra args.codec (ViewRestriction.next args)).vstable := by
      simp only [interpretTransition, hN]
    simp only [AbstractView.nextExtra, hb]
    simp only [interpretExtra]
    have hvc : (ViewRestriction.next args).extra.second.pstable = _ :=
      congrArg (fun e : ExtraState P1 P2 => e.second.pstable)
        (next_extra_vc args dest ctx l hb hv)
    simp only [AbstractViewChangeVote.nextExtra] at hvc
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    simp only [AbstractView.NextViewProtocolStable, habs]
    refine ⟨Or.inr, ?_⟩
    rintro (⟨hA, hSP⟩ | h)
    · rw [hvc]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not]
      left
      refine ⟨?_, ?_⟩
      · simpa [AbstractView.proxy_old, ProofBuilder.semiInterpretStateExtra,
          interpretExtra, proxy2] using hA
      · rcases hSP with hs | hp
        · left; simpa
              [AbstractView.proxy_old, ProofBuilder.semiInterpretStateExtra,
                       proxy2] using hs
        · right
          intro hvp
          apply hp
          rcases hvp with hf | he
          · left
            have := (first_send_corr args h1 dest ctx l hb hv q hq).mp hf
            rw [hb] at this
            exact this
          · right
            have := early_send_corr args dest ctx l hb hv q hq
                (AbstractProtocol2ViewChange.codec2 args.codec) he
            rw [hb] at this
            refine ⟨?_, this⟩
            cases l with
            | message => trivial
            | _ => simp [AbstractView.NodeEarlySendOk] at this
    · exact h
  · trivial

theorem reachable_node_nextExtra {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (ViewRestriction.next args))
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hctx : ContextStepArgs args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := ViewRestriction.next args
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest _ctx _ =>

      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
      →
      let asp :=
        AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
        args.crypto ast ast.nodes[dest]!.get!
      let anodes' :=
          AbstractView.nextNodes apcall args.crypto args.codec asp ast.nodes atr
      interpretExtra args.codec st' =
        AbstractView.nextExtra (interpretPrivateCall args.pcall0 args.codec)
          args.crypto args.codec asp atr
            (AbstractView.summarize ast.time ast.delay ast.extra.params anodes')
    | .global _ => True := by
  have hN := fun c => next_ctx0 args c h2
  have hc := reachable_node_next_committing args h1 h2 h3 h4 hctx
  have hcs := reachable_node_nextCommitProtocolStable args h1 h2 h3 h4 hctx
  have hpc := reachable_node_nextPrepareCertificates args h1 h2 h3 h4 hctx
  have hvs := reachable_node_nextViewProtocolStable args h1 h2 h3
  have hvd := reachable_node_nextViewDeadline args h1 h2 h3 hctx
  intro ast atr st' apcall
  simp only [ast, atr, st', apcall] at hc hcs hpc hvs hvd ⊢
  split
  next dest ctx l hb =>
    rw [hb] at hc hcs hpc hvs hvd
    simp only at hc hcs hpc hvs hvd
    rw [hb]
    intro hv
    have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
        args.st).length =
        args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
    have hv' : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true := by
      obtain ⟨h1', h2'⟩ := hv
      simp only [ProofBuilder.semiInterpretStateExtra, hl,
        semiInterpretNodes_getElem!, Option.isSome_map] at h1' h2'
      exact ⟨h1', h2'⟩
    apply nextExtra_extraState_ext
    · obtain ⟨he, hc⟩ := nextExtra_params_local args dest ctx l hb hv'
      simp only [AbstractView.nextExtra, interpretExtra, he, hc, av_proxy_extra,
        semiInterpretStateExtra_extra]
    · have hpv := nextExtra_priv_valid_local args dest ctx l hb hv' h2
      have habs : (interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy).priv =
            interpretPrivate (ViewRestriction.next args) := by
        simp only [interpretTransition, interpretExtra, hN]
      simp only [AbstractView.nextExtra, av_proxy_extra,
          semiInterpretStateExtra_extra, habs]
      simp only [interpretExtra] at hpv ⊢
      simp only [hpv, ↓reduceIte]
    · exact nextExtra_send_local args dest ctx l hb hv' h2 h1 _
    · exact hpc hv
    · exact hc hv
    · exact hcs hv
    · exact hvs hv
    · exact hvd hv (hvs hv)
  · trivial

end ViewRestriction
