import Lib4H.HotStuffView.NodeLocal
import Framework.Std.Lemmas
import Lib4H.HSViewChangeVote.Relay

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffViewRestriction

theorem round_rule_at {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h4 : QueryValidity args) (h5 : Invar args.crypto args.codec args.st) :
    let pcall := applyCodec args.pcall0 args.codec
    let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy
    let st1 :=
      proxy1 args.crypto pcall.first args.st args.st.nodes[dest]!.get!.first
        ctx.unseal_
    ¬ AbstractHotStuffRound.Retiring st1.time tr1 ∧
    ¬ AbstractHotStuffRound.Broken st1.extra st1.node tr1 ∧
    AbstractHotStuffRound.nextNodeLocal pcall.first args.crypto
        (AbstractProtocol2Sum.codec1 args.codec) st1 tr1 =
      AbstractHotStuffRound.nextNodeRule pcall.first args.crypto
        (AbstractProtocol2Sum.codec1 args.codec) st1 tr1 ∧
    st1.leaderok = decide
      (HotStuffViewRestriction.leader args.st.extra args.st.nodes.length <
          args.st.nodes.length ∧
        args.st.nodes[HotStuffViewRestriction.leader args.st.extra
          args.st.nodes.length]!.isSome = true) := by
  have h := eb_step_is_rule args (by rw [hb]; trivial) (by rw [hb]; exact hv.1)
    (by rw [hb]; exact hv.2) h4 h5
  simp only [hb] at h
  obtain ⟨-, -, -, -, -, hr, -, hbr, hnl, hlo⟩ := h
  exact ⟨hr, hbr, hnl, hlo⟩

theorem transition1_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) (q : Query)
    (hq : args.qy = some q) :
    (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).base =
      AbstractProtocol2Sum.lockstep1 args.codec (.local_ dest
        (HotStuffViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l))
          q ctx) l) := by
  simp only [transition1, base1, hb, hq]

theorem v_commit_seqMatch_sub_honest (nodes : List (Option Node))
    (v : Option ViewValue) (hv : v.isSome = true) :
    Partition.sub_ (SpecLibrary.seqMatch (nodesCommitSends nodes) v)
      (AbstractHotStuffView.seqHonest nodes) = true := by
  rw [Partition.sub_iff]
  refine ⟨by simp [SpecLibrary.seqMatch, nodesCommitSends,
    AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes], fun i h h' hi => ?_⟩
  simp [SpecLibrary.seqMatch, nodesCommitSends] at hi
  simp only [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes, List.getElem_map]
  split at hi
  · rename_i hc; exact hc.1
  · subst hi; simp at hv

theorem v_nodesCommitSends_unique (nodes : List (Option Node))
    (j : NodeID) (h1 : j < nodes.length) (h2 : (SpecLibrary.honestMajorities
      (Partition.count (AbstractHotStuffView.seqHonest nodes))
      (nodesCommitSends nodes))[j]! = true)
    (h3 : (nodesCommitSends nodes)[j]!.isSome = true) :
    computeCommitSend nodes = (nodesCommitSends nodes)[j]! := by
  unfold NodeID at *
  set hpart := AbstractHotStuffView.seqHonest nodes with hhpart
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
      if nodes[i]!.isSome = true ∧ nodes[i]!.get!.first.pccert.isSome = true ∧
          nodes[i]!.get!.first.cvote.isSome = true then
        some nodes[i]!.get!.first.pccert.get!.2.1
      else none := by
  rw [getElem!_pos _ i (by simpa [nodesCommitSends] using hi),
    getElem!_pos nodes i hi]
  simp only [nodesCommitSends, Dafny.Seq.getElem_gen, Fin.getElem_fin]

theorem v_nodesCommitSends_persist (nodes nodes' : List (Option Node))
    (h1 : nodes'.length = nodes.length)
    (h2 : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome)
    (h3 : ∀ i : Nat, i < nodes.length ∧ nodes[i]!.isSome = true ∧
      nodes[i]!.get!.first.pccert.isSome = true → nodes'[i]!.get!.first.pccert =
        nodes[i]!.get!.first.pccert ∧ nodes'[i]!.get!.first.cvote =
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
      nodes[i]!.get!.first.pccert.isSome = true → nodes'[i]!.get!.first.pccert =
        nodes[i]!.get!.first.pccert ∧ nodes'[i]!.get!.first.cvote =
          nodes[i]!.get!.first.cvote) :
    (computeCommitSend nodes).isSome = true → computeCommitSend nodes' =
        computeCommitSend nodes := by
  intro hc
  have hhon : AbstractHotStuffView.seqHonest nodes' = AbstractHotStuffView.seqHonest nodes := by
    apply List.ext_getElem
    · simp [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes, h1]
    · intro i hi hi'
      have hil : i < nodes.length := by
        simpa [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes] using hi'
      have := h2 i hil
      rw [getElem!_pos nodes' i (by omega), getElem!_pos nodes i hil] at this
      simpa [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes] using this
  set honest := Partition.count (AbstractHotStuffView.seqHonest nodes) with hhonest
  set sends := nodesCommitSends nodes with hsends
  set sends' := nodesCommitSends nodes' with hsends'
  set hm := SpecLibrary.honestMajorities honest sends with hhm
  set id := SeqUtil.find hm with hid
  have hcs : computeCommitSend nodes =
      if id < nodes.length ∧ nodes[id]!.isSome ∧
        nodes[id]!.get!.first.pccert.isSome ∧
        nodes[id]!.get!.first.cvote.isSome then
          some nodes[id]!.get!.first.pccert.get!.2.1 else none := rfl
  rw [hcs] at hc ⊢
  split at hc
  next hcond =>
    simp only [hcond, and_self, ↓reduceIte]
    have hidl := hcond.1
    have hsid : sends[id]! = some nodes[id]!.get!.first.pccert.get!.2.1 := by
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
        (Partition.count (AbstractHotStuffView.seqHonest nodes')) sends')[id]! =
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
      (Partition.count (AbstractHotStuffView.seqHonest nodes))
      (nodesCommitSends nodes))[j]! = true)
    (h3 : (nodesCommitSends nodes)[j]!.isSome = true) :
    computeCommitSend nodes = (nodesCommitSends nodes)[j]! :=
  v_nodesCommitSends_unique nodes j h1 h2 h3

theorem computeCommitSend_monotonic {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : QueryValidity args) (h2 : Invar args.crypto args.codec args.st)
    (hctx : ContextStepArgs args)
    (h3 : Invar args.crypto args.codec (next args)) :
    let st := args.st
    let st' := next args
    (computeCommitSend st.nodes).isSome = true →
      computeCommitSend st.nodes = computeCommitSend st'.nodes := by
  intro st st' hc
  simp only [st, st'] at hc ⊢
  rw [next_nodes]
  refine (v_computeCommitSend_monotone _ _ (nextNodes_length args)
    (fun i _ => nextNodes_isSome args i) ?_ hc).symm
  rintro i ⟨-, -, hp⟩
  rcases nextNodes_cases args i with h' | ⟨ctx, l, hb, hi2, hi3, h'⟩
  · rw [h']; exact ⟨rfl, rfl⟩
  have hv : i < args.st.nodes.length ∧ args.st.nodes[i]!.isSome = true :=
    ⟨hi2, hi3⟩
  obtain ⟨-, -, hrok⟩ := round_ruleCtxOk_local args i ctx l hb hv h1 h2 hctx
  obtain ⟨hr, hbr, -, -⟩ := round_rule_at args i ctx l hb hv h1 h2
  have hpc : (stepNode args i ctx).first.pccert =
      args.st.nodes[i]!.get!.first.pccert := by
    simp only [stepNode]
    rw [HotStuffRoundRestriction.abstract_nextNodeLocal_pccert_keep _ _ _ _ _ hbr hr (Or.inr hp)]
    simp only [hrok, ↓reduceIte]
    rfl
  have hf := nodesInvar_cvote args.st h2.2.2.2.2.1 i hv
  have hv' : i < (next args).nodes.length ∧
      (next args).nodes[i]!.isSome = true := by
    rw [next_nodes, nextNodes_length, h']; exact ⟨hi2, rfl⟩
  have hf' := nodesInvar_cvote (next args) h3.2.2.2.2.1 i hv'
  rw [next_nodes, h'] at hf'
  simp only [Option.get!_some] at hf'
  obtain ⟨hn, hcv, -⟩ := hf
  obtain ⟨hn', hcv', -⟩ := hf'
  rw [h']
  simp only [Option.get!_some]
  refine ⟨hpc, ?_⟩
  rw [hcv hn, hcv' hn', hpc]

theorem validContextNodes_at {M1 M2 P1 P2 Private : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (pc : AbstractHotStuffView.PrivateCall Private) (priv : Private)
    (r : HotStuffViewAPI.Reads) (v : View)
    (h : AbstractHotStuffView.ValidContextNodes pc priv
      (ProofBuilder.semiInterpretNodes interpretNode codec st) r v)
    (i : Nat) (n : Node) (hn : st.nodes[i]! = some n) :
    AbstractHotStuffView.ValidContextNodeAt pc priv (interpretNodeHelper n) r
      v := by
  have hi : i < st.nodes.length := by
    by_contra hc; rw [getElem!_neg st.nodes i hc] at hn; cases hn
  have := (AbstractHotStuffView.validContextNodes_iff _ _ _ _ _).1 h i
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
    let _atr : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest ctx _ =>
      let avalidContext :=
        AbstractHotStuffView.ValidContextNodes apcall ast.extra.priv ast.nodes
        ctx.toReads ast.extra.params.view
      let _pcall := applyCodec args.pcall0 args.codec
      let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy

      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true ∧ avalidContext
      →
      EphemeralBroadcastValidContext args.st.nodes ctx.unseal_ ∧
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
    have := (validContextNodes_at codec st _ _ _ _ hvc i n hn).1
    simpa [EphemeralBroadcastValidContextAt, interpretNodeHelper, hn] using this
  · obtain ⟨q, hq, -, -⟩ := queryValidity_local ⟨crypto, cparams, codec, ctx0,
      pcall0, st, ⟨.local_ dest ctx l, abs⟩, qy⟩ dest ctx l rfl ⟨hd, hs⟩ h2
    simp only at hq
    subst hq
    have hvce := viewChange_check_equivalences ⟨crypto, cparams, codec, ctx0,
      pcall0, st, ⟨.local_ dest ctx l, abs⟩, some q⟩ h2 rfl
    simp only at hvce
    have hview : st.extra.first.params.view = st.extra.second.params.view :=
      h1.2.1
    generalize transition2 crypto codec ⟨.local_ dest ctx l, abs⟩ ctx0
      (some q) = tr2 at hvce ⊢
    obtain ⟨b2, a2⟩ := tr2
    cases b2 with
    | global g => trivial
    | local_ d2 ctx2 l2 =>
    simp only at hvce ⊢
    obtain ⟨-, -, -, hcc1, -, hcv⟩ := hvce
    intro i ⟨_, hsi⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsi
    have hat := validContextNodes_at codec st _ _ _ _ hvc i n hn
    obtain ⟨-, hE2, hP⟩ := hat
    simp only [hn, Option.get!_some, ViewChangeValidContextAt]
    refine ⟨fun hvs => ?_, fun ⟨hs1, hs2⟩ => ?_⟩
    · rw [hcv]
      have := hE2 (by simpa [interpretNodeHelper] using hvs)
      cases hvp : n.second.vproof with
      | none => rw [hvp] at hvs; cases hvs
      | some p => simpa [interpretNodeHelper, hvp] using this
    · rw [← hcc1]
      have := hP (by
        simp only [interpretNodeHelper]
        refine ⟨hs1, ?_⟩
        cases hsn : n.second.send with
        | none => rw [hsn] at hs1; cases hs1
        | some p => rw [hsn] at hs2; simpa using hs2)
      have hpay : (interpretNodeHelper n).payload = n.second.send.get! := by
        cases hsn : n.second.send with
        | none => rw [hsn] at hs1; cases hs1
        | some p => simp [interpretNodeHelper, hsn]
      rw [hpay] at this
      simp only [AbstractHotStuffView.checkCertificate, checkPrepareCertificate,
        interpretExtra, AbstractHotStuffView.anyCertx, roundAnyCertx,
        interpretPrivateCall, interpretCheckCurrentPrepareCertificate,
        interpretCheckCurrentPrecommitCertificate,
        interpretCheckCurrentCommitCertificate, interpretPrivate,
        hview] at this ⊢
      split
      · rename_i hc
        rw [ite_eq_left hc] at this
        have e : ∀ a b c, AbstractHotStuffView.firstSome a b c =
            AbstractHotStuffRound.firstSome a b c := by
          intro a b c; cases a <;> cases b <;> rfl
        rw [e] at this
        exact this
      · rename_i hc
        rw [ite_eq_right hc] at this
        exact this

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
        AbstractHotStuffView.ValidContextNodes apcall ast.extra.priv
          ast.nodes ctx.toReads ast.extra.params.view ∧
        AbstractHotStuffView.ValidContextExtra ast.extra ctx.unseal_
      | .global _ => False) :
    let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy
    match args.tr.base with
    | .local_ dest ctx _ =>
      let unseal_ := ctx.unseal_

      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
      →
      AbstractHotStuffRound.ValidContextExtra args.st.extra.first unseal_ ∧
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
  exact ⟨by simpa [AbstractHotStuffView.ValidContextExtra,
                     AbstractHotStuffRound.ValidContextExtra,
    ProofBuilder.semiInterpretStateExtra, interpretExtra] using he, hE, hV⟩

theorem transition1_eq_node_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) (q : Query) (hq : args.qy = some q) :
    ∃ l1, transition1 args.crypto args.codec args.tr args.ctx0 args.qy =
      ⟨.local_ dest (HotStuffViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q
          ctx).first l1,
          args.tr.abs.first⟩ ∧
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest
          (HotStuffViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q
              ctx).first l1) =
        EnumeratedNetwork.transitionEvent args.crypto args.tr.base ∨
       (l1 = .interrupt ∧ ∀ msg sigs, EnumeratedNetwork.transitionEvent
          args.crypto args.tr.base = .message msg sigs →
            (AbstractProtocol2Sum.codec1 args.codec).dec msg =
            none)) := by
  rw [hb]
  simp only [transition1, base1, hb, hq]
  cases l with
  | interrupt => exact ⟨_, rfl, Or.inl rfl⟩
  | timeout t => exact ⟨_, rfl, Or.inl rfl⟩
  | message cr src msg ps =>
    simp only [AbstractProtocol2Sum.lockstep1]
    cases hd : args.codec.dec msg with
    | none =>
      refine ⟨_, rfl, Or.inr ⟨rfl, ?_⟩⟩
      intro m sg he
      simp only [EnumeratedNetwork.transitionEvent,
        Runtime.Event.message.injEq] at he
      obtain ⟨rfl, -⟩ := he
      simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
        SumCodec2.decode1, hd]
    | some u =>
      cases u with
      | first b => exact ⟨_, rfl, Or.inl rfl⟩
      | second v =>
        refine ⟨_, rfl, Or.inr ⟨rfl, ?_⟩⟩
        intro m sg he
        simp only [EnumeratedNetwork.transitionEvent,
          Runtime.Event.message.injEq] at he
        obtain ⟨rfl, -⟩ := he
        simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
        SumCodec2.decode1, hd]

theorem context_ok_persists {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args) (dest : NodeID) (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    AbstractHotStuffRound.ValidContextExtra args.st.extra.first ctx.unseal_ ∧
    EphemeralBroadcastValidContext args.st.nodes ctx.unseal_ ∧
    (match (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base
      with
      | .local_ _ ctx2 _ => ViewChangeValidContext args.st.nodes ctx2
      | .global _ => True) ∧
    AbstractHotStuffView.ValidContextNodes
      (interpretPrivateCall args.pcall0 args.codec)
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st).extra.priv
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st).nodes
      ctx.toReads
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st).extra.params.view := by
  have hico : InterpretContextOk args.st := h1.2.2.2.2.2.2.1
  simp only [ContextStepArgs, AbstractHotStuffView.ContextStep, hb] at hctx
  have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length = args.st.nodes.length := by
    simp [ProofBuilder.semiInterpretNodes]
  have hhon : ∃ node : AbstractHotStuffView.Node, HonestNode
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st).nodes dest node := by
    refine ⟨_, honestNode_iff_get!.2 ⟨?_, ?_, rfl⟩⟩
    · simpa [ProofBuilder.semiInterpretStateExtra, hl] using hv.1
    · simp only [ProofBuilder.semiInterpretStateExtra,
        semiInterpretNodes_getElem!, Option.isSome_map]
      exact hv.2
  have hstep := hctx hhon
  have hcg := context_good_localizes args h1 h2 (by rw [hb]; trivial) hico
    (by rw [hb]; exact fun _ => ⟨hstep.1, hstep.2.1⟩)
  rw [hb] at hcg
  simp only at hcg
  obtain ⟨hevce, hebvc, hvc⟩ := hcg hv
  exact ⟨hevce, hebvc, hvc, hstep.1⟩

theorem interpretExtra_raise {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st st' : State P1 P2)
    (hn : st'.nodes = st.nodes) (hd : st'.delay = st.delay)
    (he : st'.extra = st.extra) :
    interpretExtra codec st' = interpretExtra codec st := by
  have hcm : decide (InterpretCommitting st') =
      decide (InterpretCommitting st) := by
    apply decide_eq_decide.mpr
    simp only [InterpretCommitting, AboutToCommit, AllNodesCommitBeforeTimeout,
      NodeCommitsBeforeTimeout, hn, hd, he]
  simp only [interpretExtra, interpretPrivate, hcm, hn, he]

theorem reachable_global_nextExtra {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st)
    (h2 :
        match args.tr.base with | .global _ => True | .local_ _ _ _ => False) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := next args
    interpretExtra args.codec st' =
      AbstractHotStuffView.nextBase ((interpretPrivateCall args.pcall0)
        args.codec) args.crypto args.codec ast atr := by
  intro ast atr st'
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  obtain ⟨⟨hok, hbr⟩, -⟩ := h1.2.2.2.2.2.2.2
  cases base with
  | local_ _ _ _ => exact h2.elim
  | global g =>
  simp only [AbstractHotStuffView.nextBase_old, atr]
  simp only [ast, ProofBuilder.semiInterpretStateExtra, st']
  have hx : ∀ c b : Bool,
      ({ first := { st.extra.first with
                    ctxok := st.extra.first.ctxok || c,
                    broken := st.extra.first.broken && b },
         second := st.extra.second } : ExtraState P1 P2) = st.extra := by
    intro c b
    have e1 : (st.extra.first.ctxok || c) = st.extra.first.ctxok := by
      rw [hok]; rfl
    have e2 : (st.extra.first.broken && b) = st.extra.first.broken := by
      rw [hbr]; rfl
    rw [e1, e2]
  cases g with
  | noop => simp only [next, false_and, ↓reduceIte]
  | stabilize =>
    simp only [next, false_and, ↓reduceIte]
    exact interpretExtra_raise codec _ _ rfl rfl (hx _ _)
  | tick =>
    by_cases ht : TickOk st
    · simp only [next, ht, not_true_eq_false, and_false, ↓reduceIte]
      exact interpretExtra_raise codec _ _ rfl rfl (hx _ _)
    · simp only [next, ht, not_false_eq_true, and_true, ↓reduceIte]

theorem next_extra_vc {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    (next args).extra =
      { first := AbstractHotStuffRound.nextExtra
             (applyCodec args.pcall0 args.codec).first
             args.crypto (AbstractProtocol2Sum.codec1 args.codec)
             (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
               args.st args.st.nodes[dest]!.get!.first ctx.unseal_)
             (summarize1 (nextNodes args) ctx.unseal_)
             (transition1 args.crypto args.codec args.tr args.ctx0 args.qy),
        second := { AbstractHSViewChangeVote.nextExtra
              (applyCodec args.pcall0 args.codec).second
              args.crypto (AbstractProtocol2Sum.codec2 args.codec)
              (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
                args.st
                (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
                args.st.nodes[dest]!.get!.second)
              (summarize2 (nextNodes args))
              (transition2 args.crypto args.codec args.tr args.ctx0
                  args.qy) with
          entryreach := AbstractHSViewChangeVote.entryreachAt
            (applyCodec args.pcall0 args.codec).second args.crypto
            (AbstractProtocol2Sum.codec2 args.codec) args.st.extra.second.entryreach
            (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).abs.entryreach
            args.st.stable (AbstractProtocol2Sum.state2 args.st)
            (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) } } := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at hb hv ⊢
  subst hb
  simp only [next, nextExtra, hv, and_self, ↓reduceIte, false_and]

theorem noNodesTimedOut_of_about {P1 P2 : Type} (st : State P1 P2)
    (hd : InterpretContextOkDeadline st) (ha : AboutToCommit st) :
    NoNodesTimedOut st := by
  intro id ⟨hid, hs⟩ ht
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨-, -, -, hdl, hb, -⟩ := ha
  have hc := hb id ⟨hid, hs, hdl⟩
  have htd := hd.2 hdl
  simp only [NodeTimedOut, hn, Option.get!_some] at ht
  simp only [hn, Option.get!_some, ht.2.2.1, ↓reduceIte] at hc
  unfold Time at *
  omega

theorem allCommitDelivered_of {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2))
    (st : State P1 P2) (h : AllCommitDelivered st.nodes) :
    AbstractHotStuffView.AllNodesCommitted
      (ProofBuilder.semiInterpretNodes interpretNode codec st) := by
  intro id
  rw [AbstractHotStuffView.nodeCommitted_iff]
  intro ⟨hid, hs⟩
  have hl : (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  rw [semiInterpretNodes_getElem!] at hs ⊢
  rw [Option.isSome_map] at hs
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  have := h id ⟨by rw [← hl]; exact hid, hs⟩
  rw [hn] at this ⊢
  simpa [interpretNodeHelper] using this

theorem av_proxy_extra {Private : Type} (s : AbstractHotStuffView.State Private)
    (x : AbstractHotStuffView.Node) :
    (AbstractHotStuffView.proxy s x).extra = s.extra := rfl

theorem semiInterpretStateExtra_extra {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2) :
    (ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st).extra = interpretExtra codec st := rfl

theorem proxy2_extra {P1 P2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (pcall : AbstractHSViewChangeVote.PrivateCall P2) (st : State P1 P2)
    (tr2 : AbstractHSViewChangeVote.Transition P2 Nonce)
    (node : AbstractHSViewChangeVote.Node) :
    (proxy2 crypto pcall st tr2 node).extra = st.extra.second := rfl

theorem nextExtra_extraState_ext {Private : Type}
    (a b : AbstractHotStuffView.ExtraState Private)
    (h1 : a.params = b.params) (h2 : a.priv = b.priv) (h3 : a.send = b.send)
    (h4 : a.pcerts = b.pcerts) (h5 : a.committing = b.committing)
    (h6 : a.cstable = b.cstable) (h7 : a.vstable = b.vstable)
    (h8 : a.vdeadline = b.vdeadline) (h9 : a.entryreach = b.entryreach) :
    a = b := by
  cases a; cases b; simp_all

theorem nextExtra_params_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    (next args).extra.first.params = args.st.extra.first.params ∧
    (next args).extra.second.params = args.st.extra.second.params := by
  rw [next_extra_vc args dest ctx l hb hv]
  constructor
  · simp only [AbstractHotStuffRound.nextExtra]
    split <;> rfl
  · rfl

theorem nextExtra_time_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) :
    (next args).time = args.st.time ∧ (next args).stable = args.st.stable ∧
    (next args).delay = args.st.delay := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at hb ⊢
  subst hb
  simp only [next, false_and, ↓reduceIte, and_self]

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
    · obtain ⟨hr, hbr, -, -⟩ := round_rule_at args dest ctx l hb hv h4 h5
      rw [next_extra_vc args dest ctx l hb hv]
      simp only [AbstractHotStuffRound.nextExtra]
      split
      · rfl
      · simp only [hr, hbr, decide_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        simp [AbstractHotStuffRound.nextSend, proxy1, hs]
    · obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
      simp only at hb hv hs ⊢; subst hb
      simp only [next, nextExtra, hv, false_and, ↓reduceIte]

theorem proxy_leaderok {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (x : AbstractHotStuffView.Node) :
    (AbstractHotStuffView.proxy (ProofBuilder.semiInterpretStateExtra codec
        interpretExtra interpretNode st) x).leaderok = decide
      (HotStuffViewRestriction.leader st.extra st.nodes.length <
          st.nodes.length ∧
        st.nodes[HotStuffViewRestriction.leader st.extra
          st.nodes.length]!.isSome = true) := by
  have hl : (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  have hld : AbstractHotStuffView.leader (interpretExtra codec st).params
      st.nodes.length = HotStuffViewRestriction.leader st.extra
        st.nodes.length := rfl
  simp only [AbstractHotStuffView.proxy_old, ProofBuilder.semiInterpretStateExtra,
    hl, semiInterpretNodes_getElem!, Option.isSome_map, hld]
  simp

theorem proxy_leader {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (x : AbstractHotStuffView.Node) :
    AbstractHotStuffView.leader
      (AbstractHotStuffView.proxy (ProofBuilder.semiInterpretStateExtra codec
        interpretExtra interpretNode st) x).extra.params
      (AbstractHotStuffView.proxy (ProofBuilder.semiInterpretStateExtra codec
        interpretExtra interpretNode st) x).size =
      HotStuffViewRestriction.leader st.extra st.nodes.length := by
  simp [AbstractHotStuffView.proxy_old, ProofBuilder.semiInterpretStateExtra,
    AbstractHotStuffView.leader, HotStuffViewRestriction.leader,
    interpretExtra, ProofBuilder.semiInterpretNodes]

theorem rr_vproof {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (hr : ¬ AbstractHotStuffRound.Retiring st.time tr) :
    (AbstractHotStuffRound.nextNodeRule pcall crypto codec st tr).vproof =
      AbstractHotStuffRound.nextNodeViewProof pcall crypto codec st tr := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g =>
    simp only [AbstractHotStuffRound.nextNodeRule, hr, ↓reduceIte]
  | local_ d c l =>
    simp only [AbstractHotStuffRound.nextNodeRule, hr, ↓reduceIte]
    split_ifs <;>
    · generalize EnumeratedNetwork.transitionEvent crypto (.local_ d c l) = ev
      cases ev <;> simp only <;> (try split) <;> rfl

theorem round_msg_vproof_some {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (d : NodeID) (c : HotStuffRoundAPI.Context) (cr : Time) (src : NodeID)
    (msg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce))
    (hb : tr.base = .local_ d c (.message cr src msg ps))
    (hdec : (codec.dec msg).isSome = true) (hn : st.node.vproof = none)
    (hpp : (pcall.pproof c.unseal_ st.extra.priv d msg
      (EnumeratedNetwork.signMessages crypto ps src)).isSome = true)
    (hun : (c.unseal_ (pcall.pproof c.unseal_ st.extra.priv d msg
      (EnumeratedNetwork.signMessages crypto ps src)).get! ()).isSome = true)
    (hst : ¬ c.stopped () = true) :
    (AbstractHotStuffRound.nextNodeViewProof pcall crypto codec st
        tr).isSome = true ∧
    (c.unseal_ (AbstractHotStuffRound.nextNodeViewProof pcall crypto codec st
        tr).get!.1 ()).isSome = true := by
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  simp only [AbstractHotStuffRound.nextNodeViewProof,
    EnumeratedNetwork.transitionEvent, AbstractHotStuffRound.nextMessageViewProof,
    hdec, hn, Option.isNone_none, and_self, ↓reduceIte]
  split_ifs <;> simp_all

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
    interpretNextViewProof, stepNodes, nextNodes,
    transition1_some _ _ _ _ ctx0, transition2_some _ _ _ _ ctx0, and_self]

theorem vote_nowEnterView_none_of_dec {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (id : NodeID) (evt : Event) (msg : Runtime.Message) (sigs : List Signature)
    (qy : Query) (n : Node)
    (hn : st.nodes[id]! = some n) (hid : id < st.nodes.length)
    (hV : AbstractHSViewChangeVote.QueryValidHelper
      (applyCodec pcall0 codec).second (AbstractProtocol2Sum.codec2 codec)
      (AbstractProtocol2Sum.state2 st) id evt qy.second)
    (hevt : evt = .message msg sigs)
    (hd : ((AbstractProtocol2Sum.codec2 codec).dec msg).isSome = false)
    (ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : HSViewChangeVoteAPI.CheckViewProofQ) :
    qy.second.nowEnterView ccheck pfcheck () = none := by
  obtain ⟨-, hnodeV, -⟩ := hV
  have hn2 : (AbstractProtocol2Sum.state2 st).nodes[id]! = some n.second :=
    by simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
      Option.map_some]
  have hhon2 : HonestNode (AbstractProtocol2Sum.state2 st).nodes id
      n.second := honestNode_iff_get!.2
    ⟨by simpa [AbstractProtocol2Sum.state2] using hid, by rw [hn2]; rfl,
      by rw [hn2]; rfl⟩
  obtain ⟨hNEVv, -⟩ := hnodeV n.second hhon2
  have h := (hNEVv ccheck pfcheck).1
  subst hevt
  apply Option.not_isSome_iff_eq_none.mp
  intro hs
  rcases (h.mp hs).2 with hA | hA
  · have h1 := hA.1
    rw [hd] at h1
    exact Bool.false_ne_true h1
  · have h1 := hA.2.2.2.1
    rw [hd] at h1
    exact Bool.false_ne_true h1

theorem vote_accept_iff_entryProof {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature)
    (n : Node) (m : M2)
    (hn : st.nodes[id]! = some n) (hid : id < st.nodes.length)
    (hd : codec.dec msg = some (.second m))
    (ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : HSViewChangeVoteAPI.CheckViewProofQ) :
    let sp := AbstractHSViewChangeVote.proxy (applyCodec pcall0 codec).second
      (AbstractProtocol2Sum.state2 st) (.message msg sigs) n.second
    (sp.node.vproof.isNone = true ∧
      (AbstractHSViewChangeVote.AcceptVote ccheck pfcheck
          (applyCodec pcall0 codec).second (AbstractProtocol2Sum.codec2 codec)
          sp msg sigs ∨
        AbstractHSViewChangeVote.AcceptEntry pfcheck
          (applyCodec pcall0 codec).second (AbstractProtocol2Sum.codec2 codec)
          sp.node msg sigs)) ↔
    (n.second.vproof.isNone = true ∧ ∃ p, interpretEntryProof codec
        (applyCodec pcall0 codec) (interpretPrivate st) id msg sigs = some p ∧
        pfcheck p () = true) := by
  intro sp
  have hdec2 : ((AbstractProtocol2Sum.codec2 codec).dec msg).isSome = true := by
    simp [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
      SumCodec2.decode2, hd]
  have hsn : sp.node = n.second := rfl
  rw [hsn]
  cases h2v : n.second.vproof with
  | some x => simp
  | none =>
    simp only [interpretEntryProof, hd, Option.isNone_none, true_and]
    rcases hvt : (applyCodec pcall0 codec).second.vote msg sigs with _ | vt
    · simp only [AbstractHSViewChangeVote.AcceptEntry,
        AbstractHSViewChangeVote.AcceptVote, hvt, h2v, hdec2,
        Option.isNone_none, true_and, and_true, Option.isSome_none]
      rcases hen : (applyCodec pcall0 codec).second.entry msg with _ | p
      · simp
      · simp [Runtime.Future.force]
    · simp only [AbstractHSViewChangeVote.AcceptEntry,
        AbstractHSViewChangeVote.AcceptVote, hvt, hdec2,
        Option.isNone_some, Bool.false_eq_true, and_false, or_false,
        Option.isSome_some, Option.get!_some, true_and, ↓reduceIte]
      have hsz : sp.size = st.nodes.length := by
        simp [sp, AbstractHSViewChangeVote.proxy, AbstractProtocol2Sum.state2]
      have hsn2 : sp.snode = (if vt.src < st.nodes.length ∧
          st.nodes[vt.src]!.isSome = true then
          some st.nodes[vt.src]!.get!.second else none) := by
        simp only [sp, AbstractHSViewChangeVote.proxy, AbstractProtocol2Sum.state2,
          hvt, Option.isSome_some, Option.get!_some, if_true,
          AbstractProtocol2Sum.nodes2_length]
        rw [nodes2_getElem!]
        by_cases hs : vt.src < st.nodes.length
        · rw [if_pos hs]
          generalize st.nodes[vt.src]! = o
          cases o <;> simp [hs]
        · simp [hs]
      have hsome : st.nodes[id]!.isSome = true := by rw [hn]; rfl
      have hget : st.nodes[id]!.get! = n := by rw [hn]; rfl
      rw [hsz, hsn2, hsn]
      by_cases hsrc : vt.src < st.nodes.length
      · simp only [hsrc, hid, hsome, hget, true_and, interpretPrivate,
          ↓reduceIte]
        rw [messageEnterOk_true_iff]
        simp only [h2v, Option.isNone_none, forall_const]
        generalize hG : AbstractHSViewChangeVote.MessageEnterOk _ _ _ vt
          (fun _ => Runtime.Future.const true) = G
        by_cases hme : G
        · have hme' := hme
          rw [← hG] at hme'
          by_cases hce : (pfcheck vt.proof).force () = true <;>
            simp [hme, hce] <;> simpa using hme'
        · by_cases hce : (pfcheck vt.proof).force () = true <;> simp [hme, hce] <;>
            exact fun hx => hme (by rw [← hG]; simpa using hx)
      · simp [hsrc, interpretPrivate]
theorem vote_nowEnterView_iff_entersOnStep {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (dest : NodeID) (ctx : HotStuffViewAPI.Context) (cr : Time) (src : NodeID)
    (msg : Runtime.Message) (ps : List (Runtime.Message × Nonce))
    (tabs : AbstractHotStuffView.ExtraTransition (Private P1 P2))
    (qy : Query) (n : Node) (m : M2)
    (hn : st.nodes[dest]! = some n) (hid : dest < st.nodes.length)
    (hV : AbstractHSViewChangeVote.QueryValidHelper
      (applyCodec pcall0 codec).second (AbstractProtocol2Sum.codec2 codec)
      (AbstractProtocol2Sum.state2 st) dest
      (EnumeratedNetwork.transitionEvent crypto
        (.local_ dest ctx (.message cr src msg ps))) qy.second)
    (hd : codec.dec msg = some (.second m))
    (ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ) :
    let ast := ProofBuilder.semiInterpretStateExtra codec
      interpretExtra interpretNode st
    (qy.second.nowEnterView ccheck ctx.checkEntry ()).isSome = true ↔
      AbstractHotStuffView.VoteEntersOnStep (interpretPrivateCall pcall0 codec)
        crypto (AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!)
        ⟨.local_ dest ctx (.message cr src msg ps), tabs⟩ := by
  intro ast
  obtain ⟨-, hnodeV, -⟩ := hV
  have hn2 : (AbstractProtocol2Sum.state2 st).nodes[dest]! = some n.second :=
    by simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
      Option.map_some]
  have hhon2 : HonestNode (AbstractProtocol2Sum.state2 st).nodes dest
      n.second := honestNode_iff_get!.2
    ⟨by simpa [AbstractProtocol2Sum.state2] using hid, by rw [hn2]; rfl,
      by rw [hn2]; rfl⟩
  obtain ⟨hNEVv, -⟩ := hnodeV n.second hhon2
  have h : _ ↔ _ := (hNEVv ccheck ctx.checkEntry).1
  refine h.trans ?_
  simp only [EnumeratedNetwork.transitionEvent]
  refine (vote_accept_iff_entryProof pcall0 codec st dest msg _ n m hn hid hd
    ccheck ctx.checkEntry).trans ?_
  have e_node : ast.nodes[dest]!.get! = interpretNodeHelper n := by
    simp only [ast, ProofBuilder.semiInterpretStateExtra,
      semiInterpretNodes_getElem!, hn, Option.map_some, Option.get!_some]
  simp only [AbstractHotStuffView.VoteEntersOnStep,
    EnumeratedNetwork.transitionEvent, interpretPrivateCall_eproof]
  have hnode : (AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!).node =
      interpretNodeHelper n := by rw [← e_node]; rfl
  have hpriv : (AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!).extra.priv =
      interpretPrivate st := rfl
  rw [hnode, hpriv]
  simp [interpretNodeHelper, Option.isNone_map]

set_option maxHeartbeats 1600000 in
theorem nextExtra_send_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h2 : QueryValidity args) (h5 : Invar args.crypto args.codec args.st)
    (xz : AbstractHotStuffView.Summary) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let apcall := interpretPrivateCall args.pcall0 args.codec
    let atr : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2)) :=
      { base := .local_ dest ctx l,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    (HotStuffViewRestriction.next args).extra.first.send =
      (AbstractHotStuffView.nextExtra apcall args.crypto
        (AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!) atr
          xz).send := by
  intro ast apcall atr
  by_cases hs : args.st.extra.first.send.isSome = true
  · rw [nextExtra_eb_send_keep args h2 h5 hs]
    simp only [AbstractHotStuffView.nextExtra, AbstractHotStuffView.nextSend,
      atr, av_proxy_extra, ast, semiInterpretStateExtra_extra, interpretExtra,
      hs, ↓reduceIte, ite_self]
  have hs' : args.st.extra.first.send = none := by simpa using hs
  obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args dest ctx l hb hv h2
  obtain ⟨hr, hbr, -, hlo⟩ := round_rule_at args dest ctx l hb hv h2 h5
  have htr1 := transition1_local args dest ctx l hb q hq
  have hS : (AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!).extra.send =
      none := hs'
  rw [next_extra_vc args dest ctx l hb hv]
  generalize hT1 : transition1 args.crypto args.codec args.tr args.ctx0
    args.qy = tr1 at hr hbr htr1
  obtain ⟨b1, a1⟩ := tr1
  simp only at htr1
  subst htr1
  simp only [AbstractHotStuffRound.nextExtra, hr, hbr, decide_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  simp only [AbstractHotStuffView.nextExtra, AbstractHotStuffView.nextSend, hS,
    atr]
  cases l with
  | timeout t =>
    simp [AbstractProtocol2Sum.lockstep1,
      AbstractHotStuffRound.HonestSendTransitionOk,
      AbstractHotStuffRound.MaliciousSendTransitionOk,
      AbstractHotStuffRound.nextSend,
      AbstractHotStuffView.HonestSendTransitionOk,
      AbstractHotStuffView.MaliciousSendTransitionOk, proxy1, hs']
  | interrupt =>
    have hld := proxy_leader args.codec args.st ast.nodes[dest]!.get!
    have hlok := proxy_leaderok args.codec args.st ast.nodes[dest]!.get!
    cases hi : ctx.interrupt () with
    | propose val pay ocert =>
      generalize hasp : AbstractHotStuffView.proxy ast ast.nodes[dest]!.get! =
        asp at hS hld hlok ⊢
      generalize hst1 : proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
        args.st args.st.nodes[dest]!.get!.first ctx.unseal_ = st1 at hlo hr hbr ⊢
      have hs1 : st1.extra.send = none := by rw [← hst1]; exact hs'
      have hl1 : AbstractHotStuffRound.leader st1.extra.params st1.size =
          leader args.st.extra args.st.nodes.length := by rw [← hst1]; rfl
      have hsz : dest < asp.size := by
        rw [← hasp]; simpa [AbstractHotStuffView.proxy_old, ast,
          ProofBuilder.semiInterpretStateExtra,
          ProofBuilder.semiInterpretNodes] using hv.1
      have hvp : asp.node.vproof = none →
          (AbstractHotStuffView.nextNodeViewProof apcall args.crypto asp
            { base := .local_ dest ctx .interrupt,
              abs := interpretTransition args.pcall0 args.cparams args.crypto
                args.codec args.st args.tr args.qy }).isSome = true := by
        intro hn
        simp [AbstractHotStuffView.nextNodeViewProof,
          AbstractHotStuffView.InterruptWakeTransitionOk, hn, hsz, hi]
      simp only [AbstractProtocol2Sum.lockstep1,
        AbstractHotStuffRound.HonestSendTransitionOk,
        AbstractHotStuffRound.MaliciousSendTransitionOk,
        AbstractHotStuffRound.nextSend,
        AbstractHotStuffView.HonestSendTransitionOk,
        AbstractHotStuffView.MaliciousSendTransitionOk, hs1, hS, hl1, hld,
        hlo, hlok, HotStuffViewImplementation.context,
        HotStuffViewImplementation.ephemeralBroadcastInterrupt,
        EnumeratedNetwork.transitionEvent, hi]
      by_cases hc : dest = leader args.st.extra args.st.nodes.length ∧
          (leader args.st.extra args.st.nodes.length < args.st.nodes.length ∧
            args.st.nodes[leader args.st.extra
              args.st.nodes.length]!.isSome = true)
      · have hvp' := hvp
        split_ifs <;> simp_all
      · split_ifs <;> simp_all
    | wake p =>
      simp [AbstractProtocol2Sum.lockstep1,
        AbstractHotStuffRound.HonestSendTransitionOk,
        AbstractHotStuffRound.MaliciousSendTransitionOk,
        AbstractHotStuffRound.nextSend,
        AbstractHotStuffView.HonestSendTransitionOk,
        AbstractHotStuffView.MaliciousSendTransitionOk, proxy1, hs',
        HotStuffViewImplementation.context,
        HotStuffViewImplementation.ephemeralBroadcastInterrupt,
        EnumeratedNetwork.transitionEvent, hi]
    | noop =>
      simp [AbstractProtocol2Sum.lockstep1,
        AbstractHotStuffRound.HonestSendTransitionOk,
        AbstractHotStuffRound.MaliciousSendTransitionOk,
        AbstractHotStuffRound.nextSend,
        AbstractHotStuffView.HonestSendTransitionOk,
        AbstractHotStuffView.MaliciousSendTransitionOk, proxy1, hs',
        HotStuffViewImplementation.context,
        HotStuffViewImplementation.ephemeralBroadcastInterrupt,
        EnumeratedNetwork.transitionEvent, hi]
  | message cr src msg ps =>
    have hmeq := (interpretTransition_msend_vproof_nextExtra args q hq).1
    cases hd : args.codec.dec msg with
    | none =>
      have hmal : interpretMaliciousSend args = none := by
        simp [interpretMaliciousSend, hb, hv, hT1, AbstractProtocol2Sum.lockstep1,
          hd, AbstractHotStuffRound.MaliciousSendTransitionOk]
      obtain ⟨n0, hn0⟩ := Option.isSome_iff_exists.mp hv.2
      have hNV := vote_nowEnterView_none_of_dec args.pcall0 args.codec args.st
        dest _ msg _ q n0 hn0 hv.1 hV (by rw [hb]; rfl)
        (by simp [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
          SumCodec2.decode2, hd])
        (HotStuffViewImplementation.routedCheck q ctx.checkEarlierCertificate)
        ctx.checkEntry
      simp [hmeq, hmal, hNV, AbstractProtocol2Sum.lockstep1, hd, apcall,
        AbstractHotStuffView.VoteEntersOnStep, interpretPrivateCall_eproof,
        interpretEntryProof,
        AbstractHotStuffRound.HonestSendTransitionOk,
        AbstractHotStuffRound.MaliciousSendTransitionOk,
        AbstractHotStuffRound.nextSend,
        AbstractHotStuffView.HonestSendTransitionOk,
        AbstractHotStuffView.MaliciousSendTransitionOk,
        HotStuffViewImplementation.context,
        HotStuffViewImplementation.ephemeralBroadcastInterrupt,
        EnumeratedNetwork.transitionEvent, hs', proxy1]
    | some u =>
      cases u with
      | second m =>
        have hmal : interpretMaliciousSend args = none := by
          simp [interpretMaliciousSend, hb, hv, hT1, AbstractProtocol2Sum.lockstep1,
            hd, AbstractHotStuffRound.MaliciousSendTransitionOk]
        obtain ⟨n0, hn0⟩ := Option.isSome_iff_exists.mp hv.2
        have hQVE := vote_nowEnterView_iff_entersOnStep args.pcall0 args.crypto
          args.codec args.st dest ctx cr src msg ps
          (interpretTransition args.pcall0 args.cparams args.crypto args.codec
            args.st args.tr args.qy) q n0 m hn0 hv.1 (by rw [← hb]; exact hV) hd
          (HotStuffViewImplementation.routedCheck q ctx.checkEarlierCertificate)
        cases hN : q.second.nowEnterView (HotStuffViewImplementation.routedCheck q
            ctx.checkEarlierCertificate) ctx.checkEntry () with
        | none =>
          have hVE0 := fun h => Bool.false_ne_true (by
            have h' := hQVE.mpr h; rw [hN] at h'; exact h')
          generalize hasp : AbstractHotStuffView.proxy ast ast.nodes[dest]!.get! =
            asp at hS hVE0 ⊢
          simp [hmeq, hmal, AbstractProtocol2Sum.lockstep1, hd, hN, hVE0,
              AbstractHotStuffRound.HonestSendTransitionOk,
              AbstractHotStuffRound.MaliciousSendTransitionOk,
              AbstractHotStuffRound.nextSend,
              AbstractHotStuffView.HonestSendTransitionOk,
              AbstractHotStuffView.MaliciousSendTransitionOk,
              HotStuffViewImplementation.context,
              HotStuffViewImplementation.ephemeralBroadcastInterrupt,
              EnumeratedNetwork.transitionEvent, hs', proxy1]
          exact fun _ _ _ _ hve _ => absurd hve hVE0
        | some p0 =>
          have hVE1 : AbstractHotStuffView.VoteEntersOnStep apcall args.crypto
              (AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!)
              { base := .local_ dest ctx (.message cr src msg ps),
                abs := interpretTransition args.pcall0 args.cparams args.crypto
                  args.codec args.st args.tr args.qy } :=
            hQVE.mp (by rw [hN]; rfl)
          have hld := proxy_leader args.codec args.st ast.nodes[dest]!.get!
          have hlok := proxy_leaderok args.codec args.st ast.nodes[dest]!.get!
          cases hi : ctx.interrupt () with
          | propose val pay ocert =>
            generalize hasp : AbstractHotStuffView.proxy ast ast.nodes[dest]!.get! =
              asp at hS hld hlok hVE1 ⊢
            generalize hst1 : proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
              args.st args.st.nodes[dest]!.get!.first ctx.unseal_ = st1 at hlo ⊢
            have hs1 : st1.extra.send = none := by rw [← hst1]; exact hs'
            have hl1 : AbstractHotStuffRound.leader st1.extra.params st1.size =
                leader args.st.extra args.st.nodes.length := by rw [← hst1]; rfl
            have hsz : dest < asp.size := by
              rw [← hasp]; simpa [AbstractHotStuffView.proxy_old, ast,
                ProofBuilder.semiInterpretStateExtra,
                ProofBuilder.semiInterpretNodes] using hv.1
            have hvp : asp.node.vproof = none →
                (AbstractHotStuffView.nextNodeViewProof apcall args.crypto asp
                  { base := .local_ dest ctx (.message cr src msg ps),
                    abs := interpretTransition args.pcall0 args.cparams args.crypto
                      args.codec args.st args.tr args.qy }).isSome = true := by
              intro hn
              have hW : AbstractHotStuffView.InterruptWakeTransitionOk apcall
                  args.crypto asp
                  { base := .local_ dest ctx (.message cr src msg ps),
                    abs := interpretTransition args.pcall0 args.cparams args.crypto
                      args.codec args.st args.tr args.qy } := by
                simp only [AbstractHotStuffView.InterruptWakeTransitionOk]
                exact ⟨hsz, by simp [hn], hVE1, by simp [hi]⟩
              simp [AbstractHotStuffView.nextNodeViewProof, hn, hW, hi]
            simp only [hmeq, hmal, AbstractProtocol2Sum.lockstep1, hd, hN,
              AbstractHotStuffRound.HonestSendTransitionOk,
              AbstractHotStuffRound.MaliciousSendTransitionOk,
              AbstractHotStuffRound.nextSend,
              AbstractHotStuffView.HonestSendTransitionOk,
              AbstractHotStuffView.MaliciousSendTransitionOk,
              HotStuffViewImplementation.context,
              HotStuffViewImplementation.ephemeralBroadcastInterrupt,
              EnumeratedNetwork.transitionEvent, hs1, hS, hl1, hld, hlo, hlok, hi]
            simp only [eq_true hVE1, true_and, and_true]
            by_cases hc : dest = leader args.st.extra args.st.nodes.length ∧
                (leader args.st.extra args.st.nodes.length < args.st.nodes.length ∧
                  args.st.nodes[leader args.st.extra
                    args.st.nodes.length]!.isSome = true)
            · have hvp' := hvp
              clear hQVE hN
              split_ifs <;> simp_all
            · clear hQVE hN hvp hVE1
              split_ifs <;> simp_all
          | wake p =>
            simp [hmeq, hmal, AbstractProtocol2Sum.lockstep1, hd, hN, hi,
              AbstractHotStuffRound.HonestSendTransitionOk,
              AbstractHotStuffRound.MaliciousSendTransitionOk,
              AbstractHotStuffRound.nextSend,
              AbstractHotStuffView.HonestSendTransitionOk,
              AbstractHotStuffView.MaliciousSendTransitionOk,
              HotStuffViewImplementation.context,
              HotStuffViewImplementation.ephemeralBroadcastInterrupt,
              EnumeratedNetwork.transitionEvent, hs']
            simp [proxy1, hs']
          | noop =>
            simp [hmeq, hmal, AbstractProtocol2Sum.lockstep1, hd, hN, hi,
              AbstractHotStuffRound.HonestSendTransitionOk,
              AbstractHotStuffRound.MaliciousSendTransitionOk,
              AbstractHotStuffRound.nextSend,
              AbstractHotStuffView.HonestSendTransitionOk,
              AbstractHotStuffView.MaliciousSendTransitionOk,
              HotStuffViewImplementation.context,
              HotStuffViewImplementation.ephemeralBroadcastInterrupt,
              EnumeratedNetwork.transitionEvent, hs']
            simp [proxy1, hs']
      | first b =>
        have hlok := proxy_leaderok args.codec args.st ast.nodes[dest]!.get!
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
        have hNV := vote_nowEnterView_none_of_dec args.pcall0 args.codec args.st
          dest _ msg _ q n hn hv.1 hV (by rw [hb]; rfl)
          (by simp [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
            SumCodec2.decode2, hd])
          (HotStuffViewImplementation.routedCheck q ctx.checkEarlierCertificate)
          ctx.checkEntry
        have hVEf : ¬ AbstractHotStuffView.VoteEntersOnStep apcall args.crypto
            (AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!)
            { base := .local_ dest ctx (.message cr src msg ps),
              abs := interpretTransition args.pcall0 args.cparams args.crypto
                args.codec args.st args.tr args.qy } := by
          simp [AbstractHotStuffView.VoteEntersOnStep,
            EnumeratedNetwork.transitionEvent, apcall, interpretPrivateCall_eproof,
            interpretEntryProof, hd]
        try simp only [hNV, hVEf, false_and, and_false]
        have e_node : ast.nodes[dest]!.get! = interpretNodeHelper n := by
          simp only [ast, ProofBuilder.semiInterpretStateExtra,
            semiInterpretNodes_getElem!, hn, Option.map_some, Option.get!_some]
        have hdec1 : ((AbstractProtocol2Sum.codec1 args.codec).dec
            msg).isSome = true := by
          simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1,
            SumCodec2.decode1, hd]
        by_cases hRM : AbstractHotStuffRound.MaliciousSendTransitionOk
            (applyCodec args.pcall0 args.codec).first args.crypto
            (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
              args.st args.st.nodes[dest]!.get!.first ctx.unseal_)
            { base := AbstractProtocol2Sum.lockstep1 args.codec (.local_ dest
                (HotStuffViewImplementation.context args.codec
                  (EnumeratedNetwork.transitionEvent args.crypto
                    (.local_ dest ctx (.message cr src msg ps))) q ctx)
                (.message cr src msg ps)), abs := a1 }
        · simp only [AbstractProtocol2Sum.lockstep1, hd] at hRM ⊢
          have hRM' := hRM
          simp only [AbstractHotStuffRound.MaliciousSendTransitionOk,
            EnumeratedNetwork.transitionEvent, true_and,
            AbstractHotStuffRound.MayVoteOk] at hRM'
          obtain ⟨hlo1, -, -, hpp, hun, -, hst⟩ := hRM'
          have hmal : interpretMaliciousSend args = some
              ((applyCodec args.pcall0 args.codec).first.pproof ctx.unseal_
                args.st.extra.first.priv dest msg
                (EnumeratedNetwork.signMessages args.crypto ps src)).get! := by
            simp only [interpretMaliciousSend, hb, hv, and_self, ↓reduceIte,
              hT1, AbstractProtocol2Sum.lockstep1, hd,
              EnumeratedNetwork.transitionEvent]
            have hRM2 := hRM
            simp only [EnumeratedNetwork.transitionEvent] at hRM2
            rw [if_pos hRM2]
            have hpp' := hpp
            simp only [proxy1] at hpp'
            exact if_pos hpp'
          have hvp : (AbstractHotStuffView.proxy ast
              ast.nodes[dest]!.get!).node.vproof = none →
              (AbstractHotStuffView.nextNodeViewProof apcall args.crypto
                (AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!)
                { base := .local_ dest ctx (.message cr src msg ps),
                  abs := interpretTransition args.pcall0 args.cparams
                    args.crypto args.codec args.st args.tr
                    args.qy }).isSome = true := by
            intro hn0
            have hn1 : args.st.nodes[dest]!.get!.first.vproof = none := by
              have h' : (interpretNodeHelper n).vproof = none := by
                rw [← e_node]; exact hn0
              rw [hn]; simpa [interpretNodeHelper] using h'
            have hrv := round_msg_vproof_some
              (applyCodec args.pcall0 args.codec).first args.crypto
              (AbstractProtocol2Sum.codec1 args.codec)
              (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
                args.st args.st.nodes[dest]!.get!.first ctx.unseal_)
              ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ dest
                (HotStuffViewImplementation.context args.codec
                  (EnumeratedNetwork.transitionEvent args.crypto
                    (.local_ dest ctx (.message cr src msg ps))) q ctx)
                (.message cr src msg ps)), a1⟩
              dest (HotStuffViewImplementation.context args.codec
                  (EnumeratedNetwork.transitionEvent args.crypto
                    (.local_ dest ctx (.message cr src msg ps))) q ctx).first
              cr src msg ps (by simp only [AbstractProtocol2Sum.lockstep1, hd])
              hdec1 hn1 hpp hun hst
            have hstep : (stepNode args dest ctx).first.vproof =
                AbstractHotStuffRound.nextNodeViewProof
                  (applyCodec args.pcall0 args.codec).first args.crypto
                  (AbstractProtocol2Sum.codec1 args.codec)
                  (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
                    args.st args.st.nodes[dest]!.get!.first ctx.unseal_)
                  ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ dest
                    (HotStuffViewImplementation.context args.codec
                      (EnumeratedNetwork.transitionEvent args.crypto
                        (.local_ dest ctx (.message cr src msg ps))) q ctx)
                    (.message cr src msg ps)), a1⟩ := by
              simp only [stepNode]
              rw [hT1]
              exact HotStuffRoundRestriction.abstract_nextNodeLocal_vproof
                _ _ _ _ _ hbr hr
            have hiv : interpretNextViewProof args = some
                (AbstractHotStuffRound.nextNodeViewProof
                  (applyCodec args.pcall0 args.codec).first args.crypto
                  (AbstractProtocol2Sum.codec1 args.codec)
                  (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
                    args.st args.st.nodes[dest]!.get!.first ctx.unseal_)
                  ⟨AbstractProtocol2Sum.lockstep1 args.codec (.local_ dest
                    (HotStuffViewImplementation.context args.codec
                      (EnumeratedNetwork.transitionEvent args.crypto
                        (.local_ dest ctx (.message cr src msg ps))) q ctx)
                    (.message cr src msg ps)), a1⟩).get!.1 := by
              unfold interpretNextViewProof
              rw [stepNodes_local args dest ctx _ hb hv]
              simp only [hn1, Option.isNone_none, hstep, hrv.1, and_self,
                ↓reduceIte]
            have hto : q.second.checkTimedOut () = n.second.send.isSome := by
              obtain ⟨-, hV2, -⟩ := hV
              have hl2 := AbstractProtocol2Sum.nodes2_spec args.st.nodes
              have p2 : dest < (AbstractProtocol2Sum.state2 args.st).nodes.length ∧
                  (AbstractProtocol2Sum.state2 args.st).nodes[dest]!.isSome =
                    true := by
                simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn, ← hl2]
                exact ⟨hv.1, rfl⟩
              have g2 : (AbstractProtocol2Sum.state2 args.st).nodes[dest]!.get! =
                  n.second := by
                simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
                    Option.map_some, Option.get!_some]
              obtain ⟨-, -, -, hto, -⟩ :=
                (forall_honestNode_iff_get! _ _ _).1 hV2 p2
              rw [g2] at hto
              exact hto
            have hns : decide (¬ AbstractHotStuffView.NotStopped
                (AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!).node ctx) =
                false := by
              have hst' := hst
              simp only [HotStuffViewImplementation.context, hto,
                Bool.or_eq_true, not_or] at hst'
              simp only [AbstractHotStuffView.proxy_old, e_node,
                AbstractHotStuffView.NotStopped, interpretNodeHelper,
                decide_eq_false_iff_not, not_not]
              exact ⟨hst'.1, hst'.2⟩
            have hpp1 : ((applyCodec args.pcall0 args.codec).first.pproof
                ctx.unseal_ args.st.extra.first.priv dest msg
                (EnumeratedNetwork.signMessages args.crypto ps src)).isSome =
                  true := hpp
            obtain ⟨pp, hpp2⟩ := Option.isSome_iff_exists.mp hpp1
            simp only [AbstractHotStuffView.nextNodeViewProof, hn0,
              Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              AbstractHotStuffView.InterruptWakeTransitionOk, hVEf, false_and,
              and_false, EnumeratedNetwork.transitionEvent, hns]
            simp only [AbstractHotStuffView.messageViewProof, apcall,
              interpretPrivateCall_vproof, interpretPrivateCall_pproof,
              interpretViewProof, interpretProposalProof, hd,
              AbstractHotStuffView.proxy_old, interpretExtra, interpretPrivate,
              ast, semiInterpretStateExtra_extra, hpp2]
            have hun2 : (ctx.unseal_ pp ()).isSome = true := by
              have h' : (ctx.unseal_ ((applyCodec args.pcall0
                  args.codec).first.pproof ctx.unseal_ args.st.extra.first.priv
                  dest msg (EnumeratedNetwork.signMessages args.crypto ps
                  src)).get! ()).isSome = true := hun
              rw [hpp2] at h'
              exact h'
            generalize (applyCodec args.pcall0 args.codec).first.vproof
              ctx.unseal_ args.st.extra.first.priv dest msg
              (EnumeratedNetwork.signMessages args.crypto ps src) = VP
            cases VP <;> simp only [hun2, and_true, ↓reduceIte] <;>
              (try split_ifs) <;> simp
          have hlv : (AbstractHotStuffView.proxy ast
              ast.nodes[dest]!.get!).leaderok = false := by
            rw [hlok, ← hlo]; simpa using hlo1
          have hun' : (ctx.unseal_ ((applyCodec args.pcall0
              args.codec).first.pproof ctx.unseal_ args.st.extra.first.priv dest
              msg (EnumeratedNetwork.signMessages args.crypto ps
                src)).get! ()).isSome = true := hun
          simp only [AbstractHotStuffRound.HonestSendTransitionOk,
            AbstractHotStuffRound.nextSend, hRM, ↓reduceIte,
            AbstractHotStuffView.HonestSendTransitionOk,
            AbstractHotStuffView.MaliciousSendTransitionOk, hmeq, hmal, hS,
            hlv, EnumeratedNetwork.transitionEvent]
          have hs1 : (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
              args.st args.st.nodes[dest]!.get!.first ctx.unseal_).extra.send =
                none := hs'
          simp only [hs1, Option.isSome_none, Bool.false_eq_true, false_and,
            ↓reduceIte, Option.isNone_none, true_and, Option.isSome_some,
            Option.get!_some, not_false_eq_true, hun', and_self]
          have hRM3 := hRM
          simp only [EnumeratedNetwork.transitionEvent] at hRM3
          simp only [hRM3, ↓reduceIte, Option.isSome_some, Option.get!_some]
          clear hVEf hNV e_node hlok hdec1
          simp only [and_false, ↓reduceIte]
          split_ifs <;> simp_all
          all_goals rfl
        · have hmal : interpretMaliciousSend args = none := by
            simp only [interpretMaliciousSend, hb, hv, and_self, ↓reduceIte,
              hT1, hRM]
          simp only [AbstractProtocol2Sum.lockstep1, hd] at hRM ⊢
          simp only [hRM, ↓reduceIte]
          simp [hmeq, hmal, AbstractProtocol2Sum.lockstep1, hd,
            AbstractHotStuffRound.HonestSendTransitionOk,
            AbstractHotStuffRound.nextSend,
            AbstractHotStuffView.HonestSendTransitionOk,
            AbstractHotStuffView.MaliciousSendTransitionOk,
            EnumeratedNetwork.transitionEvent, hs', proxy1]
          exact fun _ _ _ _ hve _ => absurd hve (by simpa using hVEf)

theorem nextExtra_priv_valid_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h2 : QueryValidity args) : AbstractHotStuffView.NextCheckCertificateValid
      (interpretPrivateCall args.pcall0 args.codec)
      (interpretPrivate args.st) (interpretPrivate (next args)) := by
  obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args dest ctx l hb hv h2
  have hpm := hV.2.2.2.1
  have hext := next_extra_vc args dest ctx l hb hv
  obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest
    (HotStuffViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
        ctx) l
  have htr1 :
      (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).base =
      .local_ dest (HotStuffViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
          ctx).first l1 := by
    rw [transition1_local args dest ctx l hb q hq, e1]
  have hfirst : (next args).extra.first.priv =
      if AbstractHotStuffRound.CheckCertificateMonotonic
          (applyCodec args.pcall0 args.codec).first.certx
          args.st.extra.first.priv
          (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).abs.priv ∧
        AbstractHotStuffRound.CheckCertificateMonotonic
          (applyCodec args.pcall0 args.codec).first.pccertx
          args.st.extra.first.priv
          (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).abs.priv ∧
        AbstractHotStuffRound.CheckCertificateMonotonic
          (applyCodec args.pcall0 args.codec).first.ccertx
          args.st.extra.first.priv
          (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).abs.priv
      then (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).abs.priv
      else args.st.extra.first.priv := by
    rw [hext]
    simp only [AbstractHotStuffRound.nextExtra, htr1]
    rfl
  refine ⟨fun cert hc => ?_, fun cert hc => ?_, fun cert hc => ?_,
    fun epcertx epcertx' vproof ⟨hmono, hs⟩ => ?_⟩
  · simp only [interpretPrivateCall, interpretCheckCurrentPrepareCertificate,
      interpretPrivate] at hc ⊢
    rw [hfirst]
    split_ifs with hm
    · exact hm.1 cert hc
    · rfl
  · simp only [interpretPrivateCall, interpretCheckCurrentPrecommitCertificate,
      interpretPrivate] at hc ⊢
    rw [hfirst]
    split_ifs with hm
    · exact hm.2.1 cert hc
    · rfl
  · simp only [interpretPrivateCall, interpretCheckCurrentCommitCertificate,
      interpretPrivate] at hc ⊢
    rw [hfirst]
    split_ifs with hm
    · exact hm.2.2 cert hc
    · rfl
  · simp only [interpretPrivateCall, interpretCheckViewProof, interpretPrivate]
        at hs ⊢
    rw [hext]
    simp only [AbstractHSViewChangeVote.nextExtra, proxy2_extra]
    have key : ∀ p', (args.st.extra.second.priv = p' ∨
        AbstractHSViewChangeVote.CheckCertificateMonotonic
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
    by_cases hm : AbstractHSViewChangeVote.CheckCertificateMonotonic
        (applyCodec args.pcall0 args.codec).second.vcertx
          args.st.extra.second.priv
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).abs.priv
    · right; simp only [hm, ↓reduceIte]
    · left; simp only [hm, ↓reduceIte]

theorem round_certs_cases {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (hk : ¬ AbstractHotStuffRound.Broken sp.extra sp.node tr)
    (hr : ¬ AbstractHotStuffRound.Retiring sp.time tr)
    (hok : sp.extra.ctxok = true)
    (hc : HotStuffRoundRestriction.RuleCtxOk sp tr = true) :
    let n' := AbstractHotStuffRound.nextNodeLocal pcall crypto codec sp tr
    (n'.pcert.isSome = true → n'.pcert = sp.node.pcert ∨
      (sp.extra.send.isSome = true ∧ n'.pcert.get!.2.1 = sp.extra.send.get!.1)) ∧
    (n'.pccert.isSome = true → n'.pccert = sp.node.pccert ∨
      (sp.extra.send.isSome = true ∧
        n'.pccert.get!.2.1 = sp.extra.send.get!.1)) ∧
    (n'.ccert.isSome = true → n'.ccert = sp.node.ccert ∨
      (sp.extra.send.isSome = true ∧
        n'.ccert.get!.2 = sp.extra.send.get!.1)) := by
  intro n'
  unfold HotStuffRoundRestriction.RuleCtxOk at hc
  obtain ⟨base, abs⟩ := tr
  simp only [n']
  unfold AbstractHotStuffRound.nextNodeLocal
  simp only [hk, not_false_eq_true, ↓reduceIte]
  unfold AbstractHotStuffRound.nextNodeRule
  simp only [hr, ↓reduceIte]
  rw [hok] at hc
  rcases base with g | ⟨dest, ctx, _ | _ | ⟨cr, src, msg, ps⟩⟩
  all_goals dsimp only at hc ⊢
  all_goals simp only [Bool.true_and] at hc
  all_goals simp only [hc, hok, Bool.true_and, ↓reduceIte,
    EnumeratedNetwork.transitionEvent]
  all_goals try split_ifs
  all_goals try split
  all_goals try split_ifs
  all_goals refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  all_goals first
    | exact Or.inl rfl
    | (left; simp [hc, AbstractHotStuffRound.nextNodeLocal,
        AbstractHotStuffRound.nextNodeRule, hk, hr]; done)
    | (right; simp_all)

theorem round_nextDeadline_ok (deadline deadline' : Option Time)
    (stable : Bool) (time delay : Time) (delivered' ctxgood pstable pstable' : Bool)
    (send : Option ViewValue) (newsend : Bool)
    (hd : deadline.isSome = true → time ≤ deadline.get! + 1) :
    let d := AbstractHotStuffRound.nextDeadline deadline deadline' stable
      time delay delivered' ctxgood pstable pstable' send newsend
    (send.isNone = true ∧ newsend = false → d.isNone = true) ∧
    (d.isSome = true → time ≤ d.get! + 1) := by
  intro d
  unfold Time at *
  simp only [d, AbstractHotStuffRound.nextDeadline]
  have hvad : time ≤
      (if AbstractHotStuffRound.ValidAcquireDeadline deadline' time delay
      then deadline'.get! else time) + 1 := by
    by_cases hv :
        AbstractHotStuffRound.ValidAcquireDeadline deadline' time delay
    · simp only [hv, ↓reduceIte]; exact hv.2.1
    · simp only [hv, ↓reduceIte]; omega
  generalize
      (if AbstractHotStuffRound.ValidAcquireDeadline deadline' time delay
      then deadline'.get! else time) = t0 at hvad ⊢
  split_ifs
  all_goals
      (constructor <;> intro h <;> simp_all <;> (cases_type* And) <;>
        first | omega | exact Nat.le_succ_of_le (by assumption))

theorem round_nextSend_isNone (u : PreprepareAPI.UnsealQ)
    (s : Option (ViewValue × Option ViewProof))
    (hs : Option (ViewValue × ViewProof)) (ms : Option ViewValue)
    (h : (AbstractHotStuffRound.nextSend u s hs ms).isNone = true) :
    s.isNone = true ∧ hs.isNone = true := by
  unfold AbstractHotStuffRound.nextSend at h
  cases s <;> cases hs <;> cases ms <;> simp_all

theorem nextExtra_context_ok_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h2 : QueryValidity args) (h5 : Invar args.crypto args.codec args.st)
    (hico : InterpretContextOk args.st)
    (hevce : AbstractHotStuffRound.ValidContextExtra args.st.extra.first
        ctx.unseal_)
    (hebvc : EphemeralBroadcastValidContext args.st.nodes ctx.unseal_) :
    InterpretContextOk (next args) := by
  obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
  obtain ⟨hr, hbr, -, -⟩ := round_rule_at args dest ctx l hb hv h2 h5
  have hro := eb_step_is_rule args (by rw [hb]; trivial)
    (by rw [hb]; exact hv.1) (by rw [hb]; exact hv.2) h2 h5
  simp only [hb] at hro
  have hro' := hro.2.2.2.2.2.2.1
  clear hro
  have hok : args.st.extra.first.ctxok = true := h5.2.2.2.2.2.2.2.1.1
  obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest
    (HotStuffViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
        ctx) l
  have htr1 := transition1_local args dest ctx l hb q hq
  rw [e1] at htr1
  have hext := next_extra_vc args dest ctx l hb hv
  have hnodes : (next args).nodes = nextNodes args := next_nodes args
  have htime := (nextExtra_time_local args dest ctx l hb).1
  have hlen := nextNodes_length args
  have hvc : (summarize1 args.st.nodes ctx.unseal_).validContext = true := by
    simpa [summarize1] using hebvc
  generalize hT1 : transition1 args.crypto args.codec args.tr args.ctx0
    args.qy = tr1 at hr hbr hro' htr1 hext
  obtain ⟨b1, a1⟩ := tr1
  simp only at htr1
  subst htr1
  have hok1 : (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
      args.st args.st.nodes[dest]!.get!.first ctx.unseal_).extra.ctxok =
        true := hok
  have hvc1 : (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
      args.st args.st.nodes[dest]!.get!.first
        ctx.unseal_).xz.validContext = true := hvc
  have hev1 : AbstractHotStuffRound.ValidContextExtra
      (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
        args.st.nodes[dest]!.get!.first ctx.unseal_).extra
      (HotStuffViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l))
          q ctx).first.unseal_ := hevce
  have hc : HotStuffRoundRestriction.RuleCtxOk
      (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
        args.st.nodes[dest]!.get!.first ctx.unseal_)
      { base := .local_ dest (HotStuffViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l))
            q ctx).first l1, abs := a1 } = true := by
    unfold HotStuffRoundRestriction.RuleCtxOk
    simp only [hok1, hev1, hvc1, hro', and_self, decide_true, Bool.true_and,
      Bool.true_or]
  have hgood := hc
  unfold HotStuffRoundRestriction.RuleCtxOk at hgood
  obtain ⟨hnodes0, hd1, hd2⟩ := hico
  refine ⟨?_, ?_, ?_⟩
  · intro i ⟨hi, hs⟩
    rw [hnodes] at hi hs ⊢
    have hil : i < args.st.nodes.length := by rw [← hlen]; exact hi
    rcases nextNodes_cases args i with h | ⟨ctx', l', hb', -, hsi, h⟩
    · rw [h] at hs ⊢
      obtain ⟨hp, hpc, hcc⟩ := hnodes0 i ⟨hil, hs⟩
      refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨hs0, he⟩ := hp hx
        rw [nextExtra_eb_send_keep args h2 h5 hs0]; exact ⟨hs0, he⟩
      · obtain ⟨hs0, he⟩ := hpc hx
        rw [nextExtra_eb_send_keep args h2 h5 hs0]; exact ⟨hs0, he⟩
      · obtain ⟨hs0, he⟩ := hcc hx
        rw [nextExtra_eb_send_keep args h2 h5 hs0]; exact ⟨hs0, he⟩
    · rw [hb] at hb'
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
      obtain ⟨rfl, rfl, rfl⟩ := hb'
      obtain ⟨hp0, hpc0, hcc0⟩ := hnodes0 _ ⟨hil, hsi⟩
      rw [h]
      simp only [Option.get!_some, stepNode]
      rw [hT1]
      obtain ⟨hp1, hp2, hp3⟩ := round_certs_cases _ _ _ _ _ hbr hr hok hc
      refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
      · rcases hp1 hx with he | ⟨hs1, hv1⟩
        · rw [he] at hx ⊢
          obtain ⟨hs0, he'⟩ := hp0 hx
          rw [nextExtra_eb_send_keep args h2 h5 hs0]; exact ⟨hs0, he'⟩
        · rw [nextExtra_eb_send_keep args h2 h5 hs1]; exact ⟨hs1, hv1⟩
      · rcases hp2 hx with he | ⟨hs1, hv1⟩
        · rw [he] at hx ⊢
          obtain ⟨hs0, he'⟩ := hpc0 hx
          rw [nextExtra_eb_send_keep args h2 h5 hs0]; exact ⟨hs0, he'⟩
        · rw [nextExtra_eb_send_keep args h2 h5 hs1]; exact ⟨hs1, hv1⟩
      · rcases hp3 hx with he | ⟨hs1, hv1⟩
        · rw [he] at hx ⊢
          obtain ⟨hs0, he'⟩ := hcc0 hx
          rw [nextExtra_eb_send_keep args h2 h5 hs0]; exact ⟨hs0, he'⟩
        · rw [nextExtra_eb_send_keep args h2 h5 hs1]; exact ⟨hs1, hv1⟩
  all_goals
    rw [hext]
    try rw [htime]
    simp only [AbstractHotStuffRound.nextExtra, hr, hbr, ↓reduceIte,
      decide_false, Bool.false_and, Bool.false_eq_true, hok1, hev1, hvc1, hro',
      and_self, decide_true, Bool.true_and, Bool.not_true]
  · intro hsn
    obtain ⟨hs0, hh0⟩ := round_nextSend_isNone _ _ _ _ hsn
    refine (round_nextDeadline_ok _ _ _ _ _ _ _ _ _ _ _ hd2).1 ⟨?_, ?_⟩
    · simp only [proxy1] at hs0 ⊢
      rw [Option.isNone_iff_eq_none] at hs0
      simp [hs0]
    · rw [Option.isNone_iff_eq_none] at hh0
      rw [hh0]; rfl
  · exact (round_nextDeadline_ok _ _ _ _ _ _ _ _ _ _ _ hd2).2

theorem reachable_invar_next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args) (hEK : RoundEngagedNew args) :
    Invar args.crypto args.codec (next args) := by
  cases hb : args.tr.base with
  | global g => exact invar_next_global args g hb h1
  | local_ dest ctx l =>
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · obtain ⟨hevce, hebvc, -, -⟩ :=
          context_ok_persists args h1 h2 hctx dest ctx l hb hv
      exact invar_next_local_present args dest ctx l hb hv h1 h2 hctx
        (nextExtra_context_ok_local args dest ctx l hb hv h2 h1
          h1.2.2.2.2.2.2.1 hevce hebvc) hEK
    · have hN : nextNodes args = args.st.nodes := by
        unfold nextNodes; rw [hb]; simp only [hv, ↓reduceIte]
      have hX : nextExtra args args.st.nodes = args.st.extra := by
        unfold nextExtra; rw [hb]; simp only [hv, ↓reduceIte]
      rw [invar_next_next_local args dest ctx l hb, hN, hX]
      exact h1

def EngagedEntered {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Prop :=
  match args.tr.base with
  | .local_ dest ctx _ =>
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let apcall := interpretPrivateCall args.pcall0 args.codec
    let asp := AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!
    let pcall := applyCodec args.pcall0 args.codec
    let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy
    let st1 := proxy1 args.crypto pcall.first args.st
      args.st.nodes[dest]!.get!.first ctx.unseal_
    let n' := AbstractHotStuffRound.nextNodeLocal pcall.first args.crypto
      (AbstractProtocol2Sum.codec1 args.codec) st1 tr1
    Invar args.crypto args.codec args.st → QueryValidity args →
    ContextStepArgs args →
    dest < args.st.nodes.length → args.st.nodes[dest]!.isSome = true →
    AbstractHotStuffRound.Engaged n' ∨ n'.ccert.isSome = true →
    (AbstractHotStuffView.nextNodeEntryProof apcall args.crypto asp
      atr).isSome = true
  | .global _ => True

theorem engagedEntered_of_kept {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (hEK : RoundEngagedNew args) :
    EngagedEntered args := by
  unfold EngagedEntered
  cases hb : args.tr.base with
  | global g => trivial
  | local_ dest ctx l =>
    simp only
    intro h1 h2 hctx hlen hsome hEng
    have hinv := engagedEnteredInv_next_local args dest ctx l hb ⟨hlen, hsome⟩ h1 h2 hctx hEK
    have hnode := reachable_node_next_local args dest h1 ⟨hlen, hsome⟩ h2
      (by rw [hb]; trivial) hctx
    simp only at hnode
    rw [abstract_nextNode_dest args dest ctx l hb hlen] at hnode
    have hdest : (nextNodes args)[dest]! = some (stepNode args dest ctx) := by
      rw [nextNodes_getElem!, hb]
      simp only [hlen, hsome, and_self, ↓reduceIte]
    have hl := nextNodes_length args
    have hE := hinv dest (by simpa [next_nodes, hl] using hlen)
      (by simp [next_nodes, hdest])
      (by
        simp only [next_nodes, hdest, Option.get!_some]
        simp only [stepNode]
        rcases hEng with h | h
        · unfold AbstractHotStuffRound.Engaged at h; tauto
        · tauto)
    have he := congrArg (·.eproof) hnode
    simp only [next_nodes, hdest, Option.get!_some] at he hE
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsome
    have hx : interpretNode args.codec args.st dest args.st.nodes[dest]!.get! =
        interpretNodeHelper n := by rw [hn]; rfl
    have hy : ((ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st).nodes[dest]!).get! = interpretNodeHelper n := by
      simp only [ProofBuilder.semiInterpretStateExtra]
      rw [semiInterpretNodes_getElem!, hn]; rfl
    rw [hx] at he
    rw [hy]
    have hz : interpretNode args.codec (next args) dest (stepNode args dest ctx) =
        interpretNodeHelper (stepNode args dest ctx) := rfl
    rw [hz] at he
    have hf : ∀ (s : AbstractHotStuffView.StateProxy (Private P1 P2))
        (t : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
          (AbstractHotStuffView.ExtraTransition (Private P1 P2))),
        t.base = .local_ dest ctx l →
        (AbstractHotStuffView.nextNodeLocal (interpretPrivateCall args.pcall0
          args.codec) args.crypto args.codec s t).eproof =
        AbstractHotStuffView.nextNodeEntryProof (interpretPrivateCall
          args.pcall0 args.codec) args.crypto s t := by
      intro s t ht
      unfold AbstractHotStuffView.nextNodeLocal
      simp only [ht]
      repeat' split
      all_goals first | rfl | simp
    rw [hf _ _ hb] at he
    simp only [interpretNodeHelper] at he ⊢
    try simp only [hb] at he
    rw [← he]
    simpa using hE

theorem entered_of_voteEntersOnStep {Private Nonce : Type}
    (pcall : AbstractHotStuffView.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : AbstractHotStuffView.StateProxy Private)
    (tr : AbstractHotStuffView.Transition Private Nonce)
    (h : AbstractHotStuffView.VoteEntersOnStep pcall crypto st tr) :
    (AbstractHotStuffView.nextNodeEntryProof pcall crypto st tr).isSome =
      true := by
  obtain ⟨base, abs⟩ := tr
  unfold AbstractHotStuffView.VoteEntersOnStep at h
  unfold AbstractHotStuffView.nextNodeEntryProof
  simp only at h ⊢
  cases base with
  | global g => exact h.elim
  | local_ dest ctx l =>
    cases l with
    | message cr src msg ps =>
      revert h
      generalize EnumeratedNetwork.transitionEvent crypto
        (.local_ dest ctx (.message cr src msg ps)) = evt
      cases evt with
      | message msg' sigs =>
        rintro ⟨hne, p, hp, hc⟩
        have he : st.node.eproof.isSome = false := by simpa using hne
        simp only [he, Bool.false_eq_true, ↓reduceIte, hp, hc]
        split <;> simp
      | interrupt => intro h; exact h.elim
      | timeout t => intro h; exact h.elim
    | interrupt => exact h.elim
    | timeout t => exact h.elim

theorem reachable_node_nextCommitProtocolStable {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (HotStuffViewRestriction.next args))
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hctx : ContextStepArgs args) (hEE : EngagedEntered args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := HotStuffViewRestriction.next args
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest _ctx _ =>

      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
      →
      let asp := AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!
      let anodes' :=
          AbstractHotStuffView.nextNodes apcall args.crypto args.codec asp
            ast.nodes atr
      (interpretExtra args.codec st').cstable =
        (AbstractHotStuffView.nextExtra apcall args.crypto asp atr
            (AbstractHotStuffView.summarize ast.time ast.delay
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
    obtain ⟨hctxs, hok, -⟩ := round_ruleCtxOk_local args dest ctx l hb hv h2 h1
      hctx
    obtain ⟨hr, -, -, hlo⟩ := round_rule_at args dest ctx l hb hv h2 h1
    have hEE2 := hEE
    simp only [EngagedEntered, hb] at hEE2
    replace hEE2 := hEE2 h1 h2 hctx hv.1 hv.2
    have habs :
        (interpretTransition args.pcall0 args.cparams args.crypto args.codec
        args.st args.tr args.qy).cstable =
          (interpretExtra args.codec
            (HotStuffViewRestriction.next args)).cstable := by
      simp only [interpretTransition, hN]
    simp only [AbstractHotStuffView.nextExtra, hb]
    have heb : (HotStuffViewRestriction.next args).extra.first.pstable = _ :=
      congrArg (fun e : ExtraState P1 P2 => e.first.pstable)
        (next_extra_vc args dest ctx l hb hv)
    obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest
      (HotStuffViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
          ctx) l
    have htr1 := transition1_local args dest ctx l hb q hq
    rw [e1] at htr1
    generalize hT1 : transition1 args.crypto args.codec args.tr args.ctx0
      args.qy = tr1 at heb hr hctxs htr1 hEE2
    obtain ⟨b1, a1⟩ := tr1
    simp only at htr1
    subst htr1
    simp only at hctxs
    generalize hst1 : proxy1 args.crypto
        (applyCodec args.pcall0 args.codec).first args.st
        args.st.nodes[dest]!.get!.first ctx.unseal_ = st1 at heb hr hctxs hok hlo hEE2
    obtain ⟨hc1, hc2, hc3⟩ := hctxs
    simp only [AbstractHotStuffRound.nextExtra, hok, hc1, hc2, hc3, and_self,
      decide_true, Bool.true_and] at heb
    simp only [interpretExtra]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    simp only [AbstractHotStuffView.NextCommitProtocolStable, habs]
    split
    next hC =>
      refine ⟨fun h => Or.inr (Or.inr h), ?_⟩
      rintro (hS | hP | hL)
      rotate_left 2
      · exact hL
      all_goals
        obtain ⟨hCs, -, hEn⟩ := hC
        rw [heb]
        apply decide_eq_true
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
        have e_node : (ProofBuilder.semiInterpretStateExtra args.codec
            interpretExtra interpretNode args.st).nodes[dest]!.get! =
              interpretNodeHelper n := by
          simp only [ProofBuilder.semiInterpretStateExtra,
            semiInterpretNodes_getElem!, hn, Option.map_some, Option.get!_some]
        have hst1e : st1.extra = args.st.extra.first := by rw [← hst1]; rfl
        have hst1s : st1.stable = args.st.stable := by rw [← hst1]; rfl
        have hst1n : st1.node = n.first := by
          have : st1.node = args.st.nodes[dest]!.get!.first := by rw [← hst1]; rfl
          rw [this, hn, Option.get!_some]
        simp only [AbstractHotStuffRound.NextProtocolStable]
        rw [if_pos]
        swap
        · refine ⟨?_, trivial, fun hEng => ?_, hr⟩
          · rw [hst1e]
            simpa [AbstractHotStuffView.proxy_old,
              ProofBuilder.semiInterpretStateExtra, interpretExtra] using hCs
          · obtain ⟨hns, hmv⟩ := hEn (by
              first
              | exact hEE2 (Or.inl hEng)
              | simpa using hEE2 (Or.inl hEng))
            refine ⟨?_, ?_⟩
            · simp only [AbstractHotStuffRound.StopOk]
              rcases hns with ⟨hns1, hns2⟩ | hcc
              · left
                have hsend : n.second.send.isSome = false := by
                  have := hns1
                  simp only [AbstractHotStuffView.proxy_old] at this
                  rw [e_node] at this
                  simpa [interpretNodeHelper] using this
                have hto : q.second.checkTimedOut () = false := by
                  have := ((forall_honestNode_iff_get! _ _ _).1 hV.2.1 (by
                    simp only [AbstractProtocol2Sum.state2, nodes2_getElem!,
                      ← AbstractProtocol2Sum.nodes2_spec, Option.isSome_map]
                    exact hv)).2.2.2.1
                  rw [this]
                  simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
                    Option.map_some, Option.get!_some]
                  exact hsend
                simp [HotStuffViewImplementation.context, hto, hns2]
              · right
                rw [hst1n]
                have := hcc
                simp only [AbstractHotStuffView.proxy_old] at this
                rw [e_node] at this
                simpa [interpretNodeHelper] using this
            · intro hsnd
              obtain ⟨hs1', hs2', hpv, hpc⟩ := hsnd
              rw [hst1n] at hpv hpc
              have := hmv (by
                refine ⟨?_, ?_, ?_, ?_⟩
                · simpa [AbstractHotStuffView.proxy_old,
                    ProofBuilder.semiInterpretStateExtra, interpretExtra, hst1e]
                    using hs1'
                · simpa [AbstractHotStuffView.proxy_old,
                    ProofBuilder.semiInterpretStateExtra, interpretExtra, hst1e]
                    using hs2'
                · simp only [AbstractHotStuffView.proxy_old]
                  rw [e_node]
                  simp_all [interpretNodeHelper]
                · simp only [AbstractHotStuffView.proxy_old]
                  rw [e_node]
                  simp_all [interpretNodeHelper])
              simpa [HotStuffViewImplementation.context, AbstractHotStuffView.proxy_old,
                ProofBuilder.semiInterpretStateExtra, interpretExtra, hst1e]
                using this
        first
        | exact Or.inl (by
            rw [hst1s]
            simpa [AbstractHotStuffView.proxy_old,
              ProofBuilder.semiInterpretStateExtra] using hS)
        | refine Or.inr (Or.inl ?_)
          intro hEP
          apply hP
          have hlv := proxy_leaderok args.codec args.st
            (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st).nodes[dest]!.get!
          have hld := proxy_leader args.codec args.st
            (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st).nodes[dest]!.get!
          have hl1 : AbstractHotStuffRound.leader st1.extra.params st1.size =
              leader args.st.extra args.st.nodes.length := by rw [← hst1]; rfl
          have hs1 : st1.extra.send = args.st.extra.first.send := by
            rw [hst1e]
          have hsv : (AbstractHotStuffView.proxy
              (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
                interpretNode args.st)
              (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
                interpretNode args.st).nodes[dest]!.get!).extra.send =
                args.st.extra.first.send := rfl
          simp only [AbstractHotStuffRound.PerturbProtocolStable, hlo, hl1,
            hs1] at hEP
          simp only [AbstractHotStuffView.PerturbCommitProtocolStable, hlv,
            hld, hsv]
          cases l with
          | interrupt =>
            simp only [AbstractProtocol2Sum.lockstep1,
              EnumeratedNetwork.Transition.local_.injEq] at e1
            obtain ⟨-, -, rfl⟩ := e1
            revert hEP
            simp only [HotStuffViewImplementation.context,
              HotStuffViewImplementation.ephemeralBroadcastInterrupt,
              EnumeratedNetwork.transitionEvent, RuntimeLibrary.futureFalse]
            cases ctx.interrupt () <;> simp
          | timeout t =>
            simp only [AbstractProtocol2Sum.lockstep1,
              EnumeratedNetwork.Transition.local_.injEq] at e1
            obtain ⟨-, -, rfl⟩ := e1
            simpa [HotStuffViewImplementation.context,
              RuntimeLibrary.futureFalse] using hEP
          | message cr src msg presigs =>
            revert hEP hEE2
            cases hd : args.codec.dec msg with
            | none =>
              simp only [AbstractProtocol2Sum.lockstep1, hd,
                EnumeratedNetwork.Transition.local_.injEq] at e1
              obtain ⟨-, -, rfl⟩ := e1
              simp [HotStuffViewImplementation.context,
                HotStuffViewImplementation.ephemeralBroadcastInterrupt,
                EnumeratedNetwork.transitionEvent, RuntimeLibrary.futureFalse]
              have hNV := vote_nowEnterView_none_of_dec args.pcall0 args.codec
                args.st dest _ msg _ q n hn hv.1 hV (by rw [hb]; rfl)
                (by simp [AbstractProtocol2Sum.codec2,
                  AbstractProtocol2Sum.decode2, SumCodec2.decode2, hd])
                (HotStuffViewImplementation.routedCheck q
                  ctx.checkEarlierCertificate) ctx.checkEntry
              simp only [hNV]
              tauto
            | some u =>
              cases u with
              | first b =>
                simp only [AbstractProtocol2Sum.lockstep1, hd,
                  EnumeratedNetwork.Transition.local_.injEq] at e1
                obtain ⟨-, -, rfl⟩ := e1
                simp [HotStuffViewImplementation.context,
                  RuntimeLibrary.futureFalse]
                try tauto
              | second m =>
                simp only [AbstractProtocol2Sum.lockstep1, hd,
                  EnumeratedNetwork.Transition.local_.injEq] at e1
                obtain ⟨-, -, rfl⟩ := e1
                simp [HotStuffViewImplementation.context,
                  HotStuffViewImplementation.ephemeralBroadcastInterrupt,
                  EnumeratedNetwork.transitionEvent, RuntimeLibrary.futureFalse]
                intro hA hC
                rcases hC with hC | hC
                · tauto
                · have hent := fun h => entered_of_voteEntersOnStep _ _ _ _
                    ((vote_nowEnterView_iff_entersOnStep args.pcall0 args.crypto
                      args.codec args.st dest ctx cr src msg presigs
                      (interpretTransition args.pcall0 args.cparams args.crypto
                        args.codec args.st args.tr args.qy) q n m hn hv.1
                      (by simpa [hb] using hV) hd
                      (HotStuffViewImplementation.routedCheck q
                        ctx.checkEarlierCertificate)).1 h)
                  revert hC
                  cases hX : q.second.nowEnterView
                      (HotStuffViewImplementation.routedCheck q
                        ctx.checkEarlierCertificate) ctx.checkEntry () <;>
                    cases hI : ctx.interrupt () <;> simp
                  all_goals
                    have hE := hent (by simp [hX])
                    simp at hE
                    simp [hE]
    · exact Iff.rfl
  · trivial

theorem not_exists_of_noSent {P1 P2 : Type} (st : State P1 P2)
    (h : ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.second.send.isNone = true) :
    ¬ ExistsViewChangeSent st.nodes := by
  simp only [ExistsViewChangeSent, Partition.count, gt_iff_lt,
    Nat.pos_iff_ne_zero, ne_eq, not_not, List.count_eq_zero]
  intro hm
  obtain ⟨i, hi, hx⟩ := List.getElem_of_mem hm
  have hl : i < st.nodes.length := by simpa [nodesViewChangeSent] using hi
  simp only [nodesViewChangeSent, Dafny.Seq.getElem_gen, Fin.getElem_fin,
    Bool.and_eq_true] at hx
  rw [← getElem!_pos st.nodes i hl] at hx
  have := h i ⟨hl, hx.1⟩
  rw [Option.isNone_iff_eq_none] at this
  have h2 := hx.2
  rw [this] at h2
  cases h2

theorem vc_nextNodeLocal_clock_committing {Private Message Nonce : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHSViewChangeVote.StateProxy Private)
    (tr : AbstractHSViewChangeVote.Transition Private Nonce) :
    let n' := AbstractHSViewChangeVote.nextNodeLocal vv crypto codec st tr
    st.node.time ≤ n'.time ∧
    (st.node.vproof.isSome = true → n'.vproof.isSome = true ∧ n'.start =
        st.node.start) ∧
    (st.node.vproof.isSome = false → n'.vproof.isSome = true → n'.start =
        st.node.time) := by
  intro n'
  obtain ⟨base, abs⟩ := tr
  simp only [n']
  unfold AbstractHSViewChangeVote.nextNodeLocal
  cases base with
  | global g =>
    simp only [AbstractHSViewChangeVote.InterruptWakeOk,
        AbstractHSViewChangeVote.TimeoutOk]
    simp
    intro h h'; simp [h] at h'
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      by_cases hw :
          AbstractHSViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨.local_ dest ctx .interrupt, abs⟩
      · simp only [hw, ↓reduceIte]
        have hw' := hw
        simp only [AbstractHSViewChangeVote.InterruptWakeOk] at hw'
        split
        · simp_all
        · simp_all
      · simp only [hw, AbstractHSViewChangeVote.TimeoutOk]
        simp
        intro h h'; simp [h] at h'
    | timeout t =>
      have hw :
          ¬ AbstractHSViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.timeout t), abs⟩ := by
        simp [AbstractHSViewChangeVote.InterruptWakeOk]
      simp only [hw, ↓reduceIte, AbstractHSViewChangeVote.TimeoutOk,
        apply_ite AbstractHSViewChangeVote.Node.time,
          apply_ite AbstractHSViewChangeVote.Node.vproof,
        apply_ite AbstractHSViewChangeVote.Node.start, ite_self]
      refine ⟨?_, fun h => ⟨h, trivial⟩, fun h h' => by simp [h] at h'⟩
      split_ifs <;> first | exact Nat.le_refl _ | exact Nat.le_of_lt ‹_›
    | message cr src msg ps =>
      have hw :
          ¬ AbstractHSViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.message cr src msg ps),
              abs⟩ := by
        simp [AbstractHSViewChangeVote.InterruptWakeOk]
      have ht :
          ¬ AbstractHSViewChangeVote.TimeoutOk (Nonce := Nonce) st.node st.time
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.message cr src msg ps),
              abs⟩ := by
        simp [AbstractHSViewChangeVote.TimeoutOk]
      simp only [hw, ht, ↓reduceIte, EnumeratedNetwork.transitionEvent,
        apply_ite AbstractHSViewChangeVote.Node.time,
          apply_ite AbstractHSViewChangeVote.Node.vproof,
        apply_ite AbstractHSViewChangeVote.Node.start, ite_self]
      clear hw ht
      refine ⟨Nat.le_refl _, fun h => ?_, fun h h' => ?_⟩
      · split_ifs <;> simp_all [AbstractHSViewChangeVote.AcceptEntry]
      · split_ifs at h' ⊢ <;> simp_all [AbstractHSViewChangeVote.AcceptEntry]

theorem vc_nextNodeLocal_send_none {Private Message Nonce : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHSViewChangeVote.StateProxy Private)
    (tr : AbstractHSViewChangeVote.Transition Private Nonce)
    (hs : st.node.send = none) (he : st.xz.esent = false)
    (hf : ¬ AbstractHSViewChangeVote.NodeFirstSendOk st tr) :
    (AbstractHSViewChangeVote.nextNodeLocal vv crypto codec st tr).send =
      none := by
  obtain ⟨base, abs⟩ := tr
  unfold AbstractHSViewChangeVote.nextNodeLocal
  cases base with
  | global g =>
    simp [AbstractHSViewChangeVote.InterruptWakeOk,
      AbstractHSViewChangeVote.TimeoutOk, hs]
  | local_ d c l =>
    cases l with
    | interrupt =>
      by_cases hw : AbstractHSViewChangeVote.InterruptWakeOk (Nonce := Nonce)
          st.node ⟨.local_ d c .interrupt, abs⟩
      · simp only [hw, ↓reduceIte]
        split <;> exact hs
      · simp [hw, AbstractHSViewChangeVote.TimeoutOk, hs]
    | timeout t =>
      have hw : ¬ AbstractHSViewChangeVote.InterruptWakeOk (Nonce := Nonce)
          st.node ⟨.local_ d c (.timeout t), abs⟩ := by
        simp [AbstractHSViewChangeVote.InterruptWakeOk]
      simp only [hw, ↓reduceIte]
      split_ifs <;> first | exact hs | exact absurd ‹_› hf
    | message cr src msg ps =>
      have hw : ¬ AbstractHSViewChangeVote.InterruptWakeOk (Nonce := Nonce)
          st.node ⟨.local_ d c (.message cr src msg ps), abs⟩ := by
        simp [AbstractHSViewChangeVote.InterruptWakeOk]
      have ht : ¬ AbstractHSViewChangeVote.TimeoutOk (Nonce := Nonce) st.node
          st.time ⟨.local_ d c (.message cr src msg ps), abs⟩ := by
        simp [AbstractHSViewChangeVote.TimeoutOk]
      simp only [hw, ht, ↓reduceIte, EnumeratedNetwork.transitionEvent]
      split_ifs with h1 h2 h3 <;>
        simp_all [AbstractHSViewChangeVote.NodeEarlySendOk]

theorem noSent_of_not_exists {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (h : ¬ AbstractHotStuffView.ExistsSent
      (ProofBuilder.semiInterpretNodes interpretNode codec st))
    (i : Nat) (hi : i < st.nodes.length ∧ st.nodes[i]!.isSome = true) :
    st.nodes[i]!.get!.second.send.isNone = true := by
  simp only [AbstractHotStuffView.ExistsSent, nodesSent_semi_interpret,
    Partition.count, gt_iff_lt, Nat.pos_iff_ne_zero, ne_eq, not_not,
    List.count_eq_zero] at h
  by_contra hc
  apply h
  have hl : i < (nodesViewChangeSent st.nodes).length := by
    simpa [nodesViewChangeSent] using hi.1
  have : (nodesViewChangeSent st.nodes)[i] = true := by
    simp only [nodesViewChangeSent, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    rw [← getElem!_pos st.nodes i hi.1]
    simp only [Option.isNone_iff_eq_none] at hc
    have h2 := hi.2
    simp only [getElem!_pos st.nodes i hi.1] at h2 hc ⊢
    simp [h2, Option.isSome_iff_ne_none, hc]
  rw [← this]
  exact List.getElem_mem hl

theorem allNodesCommitBeforeTimeout_next_committing {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (D : Time) (hD : (next args).extra.first.deadline = some D)
    (h : ∀ (i : Nat) (n : Node), args.st.nodes[i]! = some n →
      let bound := AbstractHotStuffView.committingTimer args.st.delay
      if n.second.vproof.isSome then D < n.second.start + bound
      else D < n.second.time + bound) :
    AllNodesCommitBeforeTimeout (next args).extra (next args).nodes
      (next args).delay := by
  have hdl := (nextExtra_time_local args dest ctx l hb).2.2
  have hnodes : (next args).nodes = nextNodes args := next_nodes args
  rintro i ⟨hi, hs, -⟩
  simp only [hD, hdl, hnodes, Option.get!_some]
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
        AbstractHSViewChangeVote.nextNodeLocal
        (applyCodec args.pcall0 args.codec).second args.crypto
        (AbstractProtocol2Sum.codec2 args.codec)
        (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
          (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
            args.st.nodes[i]!.get!.second)
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) := rfl
    obtain ⟨ht, hsm, hnn⟩ := vc_nextNodeLocal_clock_committing
      (applyCodec args.pcall0 args.codec).second args.crypto
      (AbstractProtocol2Sum.codec2 args.codec)
      (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
          args.st.nodes[i]!.get!.second)
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
    rw [← hv'] at ht hsm hnn
    simp only [proxy2, hn, Option.get!_some] at ht hsm hnn
    simp only [Option.get!_some] at ht hsm hnn ⊢
    dsimp only at this ⊢
    set n' := (stepNode args i ctx').second with hn'
    change (if n'.vproof.isSome = true then
      D < n'.start + AbstractHotStuffView.committingTimer args.st.delay
      else D < n'.time + AbstractHotStuffView.committingTimer args.st.delay)
    unfold Time at *
    by_cases hvp : n.second.vproof.isSome = true
    · obtain ⟨h1', h2'⟩ := hsm hvp
      simp only [hvp, ↓reduceIte] at this
      rw [if_pos h1', h2']; exact this
    · simp only [hvp, Bool.false_eq_true, ↓reduceIte] at this
      split_ifs with hvp'
      · rw [hnn (by simpa using hvp) hvp']; exact this
      · omega

theorem noSent_next_committing {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h0 : ∀ i, i < args.st.nodes.length ∧ args.st.nodes[i]!.isSome = true →
      args.st.nodes[i]!.get!.second.send.isNone = true)
    (he : ¬ ExistsViewChangeSent args.st.nodes)
    (hf : ∀ (dest : NodeID) ctx l, args.tr.base = .local_ dest ctx l →
      ¬ AbstractHSViewChangeVote.NodeFirstSendOk
      (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
        args.st.nodes[dest]!.get!.second)
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)) :
    ∀ i, i < (next args).nodes.length ∧ (next args).nodes[i]!.isSome = true →
      (next args).nodes[i]!.get!.second.send.isNone = true := by
  intro i ⟨hi, hs⟩
  rw [next_nodes] at hi hs ⊢
  rw [nextNodes_length] at hi
  rcases nextNodes_cases args i with h' | ⟨ctx', l', hb', -, hsi, h'⟩
  · rw [h'] at hs ⊢; exact h0 i ⟨hi, hs⟩
  · rw [h']
    simp only [Option.get!_some, stepNode]
    rw [Option.isNone_iff_eq_none]
    apply vc_nextNodeLocal_send_none _ _ _ _ _ _ _ (hf i ctx' l' hb')
    · simpa [proxy2] using h0 i ⟨hi, hsi⟩
    · simp [proxy2, summarize2, he]

theorem eb_nextDeadline_keep_committing
    (deadline deadline' : Option Time) (stable : Bool)
    (time delay : Time) (pstable pstable' : Bool)
    (send : Option ViewValue) (newsend : Bool)
    (hs : send.isSome = true) (hd : deadline.isSome = true)
    (hp : pstable' = true) :
    ∃ D, AbstractHotStuffRound.nextDeadline deadline deadline' stable
      time delay false true pstable pstable' send newsend = some D ∧
      D ≤ deadline.get! := by
  simp only [AbstractHotStuffRound.nextDeadline, hs, hd, hp, and_self,
    Bool.false_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
  split
  · rename_i h; exact h.2.2
  · exact le_refl _

theorem eb_nextDeadline_new_committing
    (deadline deadline' : Option Time) (stable : Bool)
    (time delay : Time) (pstable pstable' : Bool)
    (newsend : Bool) (hst : stable = true) (hp : pstable' = true)
    (hn : newsend = true) :
    ∃ D, AbstractHotStuffRound.nextDeadline deadline deadline' stable
      time delay false true pstable pstable' none newsend = some D ∧
      D ≤ time + delay + 3 * (3 * delay + 4) := by
  simp only [AbstractHotStuffRound.nextDeadline, hst, hp, hn, and_self,
    Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_and,
    Option.some.injEq, exists_eq_left']
  by_cases hv :
      AbstractHotStuffRound.ValidAcquireDeadline deadline' time delay
  · simp only [hv, ↓reduceIte]; exact hv.2.2
  · simp only [hv, ↓reduceIte]; unfold Time at *; omega

theorem eb_nextSend_hsend_committing (u : PreprepareAPI.UnsealQ)
    (hs : Option (ViewValue × ViewProof)) (ms : Option ViewValue)
    (h : (AbstractHotStuffRound.nextSend u none hs ms).isSome = true ∧
      (AbstractHotStuffRound.nextSend u none hs ms).get!.2.isSome = true) :
    hs.isSome = true := by
  unfold AbstractHotStuffRound.nextSend at h
  cases hs <;> cases ms <;> simp_all

theorem allCommitDelivered_next_committing {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h2 : QueryValidity args) (h5 : Invar args.crypto args.codec args.st)
    (hctx : ContextStepArgs args)
    (hall : AllCommitDelivered args.st.nodes) :
    AllCommitDelivered (next args).nodes := by
  rintro i ⟨hi, hs⟩
  rw [next_nodes] at hi hs ⊢
  rw [nextNodes_length] at hi
  rcases nextNodes_cases args i with h' | ⟨ctx', l', hb', -, hsi, h'⟩
  · rw [h'] at hs ⊢; exact hall i ⟨hi, hs⟩
  · rw [h']
    simp only [Option.get!_some, stepNode]
    have hv : i < args.st.nodes.length ∧ args.st.nodes[i]!.isSome = true :=
      ⟨hi, hsi⟩
    obtain ⟨-, -, hrok⟩ := round_ruleCtxOk_local args i ctx' l' hb' hv h2 h5
      hctx
    obtain ⟨hr, hbr, -, -⟩ := round_rule_at args i ctx' l' hb' hv h2 h5
    have hc := hall i hv
    obtain ⟨q, hq, -, -⟩ := queryValidity_local args i ctx' l' hb' hv h2
    obtain ⟨l1, e1⟩ := lockstep1_local args.codec i
      (HotStuffViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ i ctx' l')) q
          ctx') l'
    have htr1 := transition1_local args i ctx' l' hb' q hq
    rw [e1] at htr1
    generalize transition1 args.crypto args.codec args.tr args.ctx0
      args.qy = tr1 at hr hbr hrok htr1 ⊢
    rw [HotStuffRoundRestriction.abstract_nextNodeLocal_ccert_other _ _ _ _ _
      _ _ _ htr1 hbr hr]
    · unfold HotStuffRoundRestriction.RuleCtxOk at hrok
      rw [htr1] at hrok
      simp only at hrok
      split_ifs with hX
      · simpa [proxy1] using hc
      · exact absurd (by simpa using hrok) hX
    · rw [htr1]
      have hc' : (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
          args.st args.st.nodes[i]!.get!.first ctx'.unseal_).node.ccert.isSome =
            true := hc
      simp only [AbstractHotStuffRound.CommitReceiveTransitionOk]
      split
      · intro h
        have h6 := h.2.2.2.2.2
        rw [Option.isNone_iff_eq_none] at h6
        rw [h6] at hc'
        cases hc'
      · simp

def CommitLeftMayVote {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Prop :=
  match args.tr.base with
  | .local_ dest ctx _ =>
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let sp := AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!
    sp.node.ccert.isSome = true → ctx.left () = true →
      AbstractHotStuffView.MayVoteSend sp.extra sp.node ctx
  | .global _ => True

theorem commitLeftMayVote_holds {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : CommitLeftMayVote args := by
  unfold CommitLeftMayVote
  split
  · intro _ _ hc _ hm
    exact absurd hc (Option.not_isSome_iff_eq_none.mpr
      (Option.isNone_iff_eq_none.mp hm.2.2.2.2))
  · trivial

theorem reachable_node_next_committing {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (HotStuffViewRestriction.next args))
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hctx : ContextStepArgs args) (hLMV : CommitLeftMayVote args)
    (hEE : EngagedEntered args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := HotStuffViewRestriction.next args
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest _ctx _ =>

      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
      →
      let asp := AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!
      let anodes' :=
          AbstractHotStuffView.nextNodes apcall args.crypto args.codec asp
            ast.nodes atr
      (interpretExtra args.codec st').committing =
        (AbstractHotStuffView.nextExtra apcall args.crypto asp atr
            (AbstractHotStuffView.summarize ast.time ast.delay
                anodes')).committing
    | .global _ => True := by
  have hN := fun c => next_ctx0 args c h2
  have hcs := reachable_node_nextCommitProtocolStable args h1 h2 h3 h4 hctx hEE
  intro ast atr st' apcall
  simp only [ast, atr, st', apcall] at hcs ⊢
  split
  next dest ctx l hb =>
    rw [hb] at hcs
    simp only at hcs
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
    have hcs' := hcs hv0
    have habs : (interpretTransition args.pcall0 args.cparams args.crypto
        args.codec args.st args.tr args.qy).committing =
          decide (InterpretCommitting (HotStuffViewRestriction.next args)) := by
      simp only [interpretTransition, interpretExtra, hN]
    have hsend := nextExtra_send_local args dest ctx l hb hv h2 h1
      (AbstractHotStuffView.summarize
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
          interpretNode args.st).time
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
          interpretNode args.st).delay
        (AbstractHotStuffView.nextNodes (interpretPrivateCall args.pcall0
          args.codec) args.crypto args.codec
          (AbstractHotStuffView.proxy (ProofBuilder.semiInterpretStateExtra
            args.codec interpretExtra interpretNode args.st)
            (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st).nodes[dest]!.get!)
          (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st).nodes
          { base := .local_ dest ctx l,
            abs := interpretTransition args.pcall0 args.cparams args.crypto
              args.codec args.st args.tr args.qy }))
    simp only [interpretExtra] at hcs'
    simp only [AbstractHotStuffView.nextExtra] at hcs' hsend ⊢
    simp only [habs, interpretExtra]
    apply decide_eq_decide.mpr
    refine ⟨fun h => Or.inr (Or.inr (decide_eq_true h)), ?_⟩
    obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args dest ctx l hb hv h2
    obtain ⟨hctxs, hok, -⟩ := round_ruleCtxOk_local args dest ctx l hb hv h2 h1
      hctx
    obtain ⟨hr, hbr, -, hlo⟩ := round_rule_at args dest ctx l hb hv h2 h1
    obtain ⟨l1, e1⟩ := lockstep1_local args.codec dest
      (HotStuffViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
          ctx) l
    have htr1 := transition1_local args dest ctx l hb q hq
    rw [e1] at htr1
    have hext := next_extra_vc args dest ctx l hb hv
    have hdl := congrArg (fun e : ExtraState P1 P2 => e.first.deadline) hext
    have hsd := congrArg (fun e : ExtraState P1 P2 => e.first.send) hext
    have hpsd := congrArg (fun e : ExtraState P1 P2 => e.first.pstable) hext
    simp only at hdl hsd hpsd
    generalize hT1 : transition1 args.crypto args.codec args.tr args.ctx0
      args.qy = tr1 at hdl hsd hpsd hr hbr hctxs htr1
    obtain ⟨b1, a1⟩ := tr1
    simp only at htr1
    subst htr1
    simp only at hctxs
    obtain ⟨hc1, hc2, hc3⟩ := hctxs
    generalize hst1 : proxy1 args.crypto
        (applyCodec args.pcall0 args.codec).first args.st
        args.st.nodes[dest]!.get!.first ctx.unseal_ = st1
      at hdl hsd hpsd hr hbr hok hlo hc1 hc2 hc3
    have hst1e : st1.extra = args.st.extra.first := by rw [← hst1]; rfl
    simp only [AbstractHotStuffRound.nextExtra, hok, hc1, hc2, hc3, and_self,
      decide_true, Bool.true_and, Bool.not_true, hr, hbr, decide_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hdl hsd hpsd
    rw [← hpsd] at hdl
    have ht1 : st1.time = args.st.time := by rw [← hst1]; rfl
    have hd1 : st1.delay = args.st.delay := by rw [← hst1]; rfl
    have hsb1 : st1.stable = args.st.stable := by rw [← hst1]; rfl
    have hnodes : (HotStuffViewRestriction.next args).nodes = nextNodes args :=
      next_nodes args
    rintro (hA | hB | hC)
    · obtain ⟨hst, -, hcsp, ⟨hsn, hs1, hs2⟩, hsync, -, hes⟩ := hA
      have hps' : (HotStuffViewRestriction.next args).extra.first.pstable =
          true := by rw [hcs']; exact decide_eq_true hcsp
      rw [← hsend] at hs1 hs2
      by_cases hdel : AllCommitDelivered (HotStuffViewRestriction.next args).nodes
      · exact Or.inl hdel
      right
      have hs0 : st1.extra.send = none := by
        rw [hst1e]
        simpa [AbstractHotStuffView.proxy_old,
          ProofBuilder.semiInterpretStateExtra, interpretExtra] using hsn
      have hS1 := hs1
      have hS2 := hs2
      rw [hsd, hs0] at hs1 hs2
      have hh := eb_nextSend_hsend_committing _ _ _ ⟨hs1, hs2⟩
      have hdel' : (summarize1 (nextNodes args) ctx.unseal_).delivered =
          false := by
        rw [hnodes] at hdel; simpa [summarize1] using hdel
      rw [hdel', hps', hs0] at hdl
      simp only [Option.isSome_none, Bool.false_eq_true, false_and,
        ↓reduceIte, ite_self] at hdl
      have hst' : st1.stable = true := by
        rw [hsb1]
        simpa [AbstractHotStuffView.proxy_old,
          ProofBuilder.semiInterpretStateExtra] using hst
      obtain ⟨D, hD0, hDle⟩ :=
        eb_nextDeadline_new_committing _ _ _ _ _ _ _ _ hst' rfl hh
      rw [hD0] at hdl
      rw [ht1, hd1] at hDle
      have hne : ¬ AbstractHotStuffView.ExistsSent
          (ProofBuilder.semiInterpretNodes interpretNode args.codec args.st) := by
        simpa [AbstractHotStuffView.proxy_old, AbstractHotStuffView.summarize,
          ProofBuilder.semiInterpretStateExtra] using hes
      refine ⟨hps', hS1, hS2, by simp [hdl], ?_, ?_⟩
      · apply allNodesCommitBeforeTimeout_next_committing args dest ctx l hb
          D hdl
        intro i n hn
        have hil : i < args.st.nodes.length := by
          by_contra hc; rw [getElem!_neg args.st.nodes i hc] at hn; cases hn
        have hsy0 : AbstractHotStuffView.NodesSynchronized args.st.time
            args.st.delay
            (ProofBuilder.semiInterpretNodes interpretNode args.codec
              args.st) := by
          simpa [AbstractHotStuffView.proxy_old, AbstractHotStuffView.summarize,
            ProofBuilder.semiInterpretStateExtra] using hsync
        have hsy := hsy0 i
        simp only [AbstractHotStuffView.nodeSynchronizedAt_iff, hl,
          semiInterpretNodes_getElem!, hn, Option.map_some,
          Option.isSome_some, Option.get!_some, interpretNode,
          interpretNodeHelper, hil, true_and, forall_const,
          Option.isSome_map] at hsy
        simp only [AbstractHotStuffView.committingTimer,
          AbstractHotStuffView.delayLowerBound,
          AbstractHotStuffView.synchronizationTolerance] at hsy ⊢
        unfold Time at *
        by_cases hvp : n.second.vproof.isSome = true
        · simp only [hvp, ↓reduceIte] at hsy ⊢; omega
        · simp only [hvp, Bool.false_eq_true, ↓reduceIte] at hsy ⊢; omega
      · apply noSent_next_committing args
          (fun i hi => noSent_of_not_exists args.codec args.st hne i hi)
        · simpa [ExistsViewChangeSent, AbstractHotStuffView.ExistsSent,
            nodesSent_semi_interpret] using hne
        · intro d' _ _ _
          cases l with
          | timeout t =>
            exfalso
            simp only [AbstractProtocol2Sum.lockstep1,
              EnumeratedNetwork.Transition.local_.injEq] at e1
            obtain ⟨-, -, rfl⟩ := e1
            simp [AbstractHotStuffRound.HonestSendTransitionOk] at hh
          | interrupt =>
            simp [AbstractHSViewChangeVote.NodeFirstSendOk,
              AbstractHSViewChangeVote.TimeoutOk, transition2, hb, hq,
              AbstractProtocol2Sum.lockstep2]
          | message cr src msg ps =>
            cases hd : args.codec.dec msg with
            | none =>
              simp [AbstractHSViewChangeVote.NodeFirstSendOk,
                AbstractHSViewChangeVote.TimeoutOk, transition2, hb, hq,
                AbstractProtocol2Sum.lockstep2, hd]
            | some u =>
              cases u <;>
              simp [AbstractHSViewChangeVote.NodeFirstSendOk,
                AbstractHSViewChangeVote.TimeoutOk, transition2, hb, hq,
                AbstractProtocol2Sum.lockstep2, hd]
    · obtain ⟨hst, hcm, hT⟩ := hB
      have hcm' : InterpretCommitting args.st := by
        simpa [AbstractHotStuffView.proxy_old,
          ProofBuilder.semiInterpretStateExtra, interpretExtra] using hcm
      by_cases hdel : AllCommitDelivered (HotStuffViewRestriction.next args).nodes
      · exact Or.inl hdel
      rcases hcm' with hall | habout
      · exact absurd (allCommitDelivered_next_committing args h2 h1 hctx hall)
          hdel
      right
      have hTim : AbstractHotStuffView.TimelyStep
          (AbstractHotStuffView.proxy (ProofBuilder.semiInterpretStateExtra
            args.codec interpretExtra interpretNode args.st)
            (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st).nodes[dest]!.get!)
          { base := .local_ dest ctx l,
            abs := interpretTransition args.pcall0 args.cparams args.crypto
              args.codec args.st args.tr args.qy } := by
        rcases hT with hT | hT
        · exact hT
        · exfalso
          apply hdel
          apply allCommitDelivered_next_committing args h2 h1 hctx
          intro i ⟨hi, hsi⟩
          have hc := (AbstractHotStuffView.nodeCommitted_iff _ _).1 (by
            have := hT
            simp only [AbstractHotStuffView.proxy_old,
              AbstractHotStuffView.summarize,
              ProofBuilder.semiInterpretStateExtra, decide_eq_true_eq] at this
            exact this i) ⟨by rw [hl]; exact hi,
              by rw [semiInterpretNodes_getElem!, Option.isSome_map]; exact hsi⟩
          rw [semiInterpretNodes_getElem!] at hc
          obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsi
          rw [hn] at hc ⊢
          simpa [interpretNode, interpretNodeHelper] using hc
      obtain ⟨hps, hs, hs2, hd, hallb, hnos⟩ := habout
      simp only [AbstractHotStuffView.TimelyStep] at hTim
      unfold CommitLeftMayVote at hLMV
      rw [hb] at hLMV
      have hmv := hTim.elim (fun h => hLMV h.1 h.2) (fun h => h.2.2)
      have hnl := hTim.symm.imp (fun h => h.2.1) (fun h => h.1)
      have hdo := fun (hn : ¬ ctx.left () = true) =>
        (hTim.resolve_left (fun h => hn h.2)).1
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
      have e_node : (ProofBuilder.semiInterpretStateExtra args.codec
          interpretExtra interpretNode args.st).nodes[dest]!.get! =
            interpretNodeHelper n := by
        simp only [ProofBuilder.semiInterpretStateExtra,
          semiInterpretNodes_getElem!, hn, Option.map_some, Option.get!_some]
      have hst1n : st1.node = n.first := by
        have : st1.node = args.st.nodes[dest]!.get!.first := by rw [← hst1]; rfl
        rw [this, hn, Option.get!_some]
      have hsn : n.second.send = none := by
        have := hnos dest hv; rw [hn] at this
        simpa using this
      have hto : q.second.checkTimedOut () = false := by
        have := ((forall_honestNode_iff_get! _ _ _).1 hV.2.1 (by
          simp only [AbstractProtocol2Sum.state2, nodes2_getElem!,
            ← AbstractProtocol2Sum.nodes2_spec, Option.isSome_map]
          exact hv)).2.2.2.1
        rw [this]
        simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
          Option.map_some, Option.get!_some, hsn, Option.isSome_none]
      have hps' : (HotStuffViewRestriction.next args).extra.first.pstable =
          true := by
        rw [hpsd]
        apply decide_eq_true
        simp only [AbstractHotStuffRound.NextProtocolStable]
        rw [if_pos]
        · left; rw [hsb1]
          simpa [AbstractHotStuffView.proxy_old,
            ProofBuilder.semiInterpretStateExtra] using hst
        · refine ⟨by rw [hst1e]; exact hps, trivial, fun _ => ⟨?_, ?_⟩, hr⟩
          · simp only [AbstractHotStuffRound.StopOk]
            rcases hnl with hnl | hcc
            · left
              simp [HotStuffViewImplementation.context, hto, hnl]
            · right
              rw [hst1n]
              simp only [AbstractHotStuffView.proxy_old] at hcc
              rw [e_node] at hcc
              simpa [interpretNodeHelper] using hcc
          · intro hsnd
            obtain ⟨hs1', hs2', hpv, hpc⟩ := hsnd
            rw [hst1n] at hpv hpc
            have := hmv (by
              refine ⟨?_, ?_, ?_, ?_⟩
              · simpa [AbstractHotStuffView.proxy_old,
                  ProofBuilder.semiInterpretStateExtra, interpretExtra, hst1e]
                  using hs1'
              · simpa [AbstractHotStuffView.proxy_old,
                  ProofBuilder.semiInterpretStateExtra, interpretExtra, hst1e]
                  using hs2'
              · simp only [AbstractHotStuffView.proxy_old]
                rw [e_node]
                simp_all [interpretNodeHelper]
              · simp only [AbstractHotStuffView.proxy_old]
                rw [e_node]
                simp_all [interpretNodeHelper])
            simpa [HotStuffViewImplementation.context,
              AbstractHotStuffView.proxy_old,
              ProofBuilder.semiInterpretStateExtra, interpretExtra, hst1e]
              using this
      have hkeep := nextExtra_eb_send_keep args h2 h1 hs
      have hdel' : (summarize1 (nextNodes args) ctx.unseal_).delivered =
          false := by
        rw [hnodes] at hdel; simpa [summarize1] using hdel
      have hlok : st1.leaderok = true := by
        rw [hlo]
        have := h1.1 ⟨hs, hs2⟩
        simpa [leader, AbstractHotStuffRound.leader] using this
      rw [hdel', hps', hlok, hst1e] at hdl
      obtain ⟨D, hdl', hDle⟩ : ∃ D,
          (HotStuffViewRestriction.next args).extra.first.deadline = some D ∧
            D ≤ args.st.extra.first.deadline.get! := by
        rw [hdl]
        exact eb_nextDeadline_keep_committing _ _ _ _ _ _ _ _ _
          (by simp [hs, hs2]) hd rfl
      have hico := h1.2.2.2.2.2.2.1
      refine ⟨hps', by rw [hkeep]; exact hs, by rw [hkeep]; exact hs2,
        by simp [hdl'], ?_, ?_⟩
      · apply allNodesCommitBeforeTimeout_next_committing args dest ctx l hb
          D hdl'
        intro i n' hn'
        have hil : i < args.st.nodes.length := by
          by_contra hc; rw [getElem!_neg args.st.nodes i hc] at hn'; cases hn'
        have := hallb i ⟨hil, by rw [hn']; rfl, hd⟩
        simp only [hn', Option.get!_some] at this
        dsimp only
        unfold Time at *
        by_cases hvp : n'.second.vproof.isSome = true
        · simp only [hvp, ↓reduceIte] at this ⊢; omega
        · simp only [hvp, Bool.false_eq_true, ↓reduceIte] at this ⊢; omega
      · apply noSent_next_committing args hnos
        · exact not_exists_of_noSent args.st hnos
        · intro d' ctx' l' hb' hF
          have hdd : d' = dest := by
            rw [hb] at hb'
            simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
            exact hb'.1.symm
          subst hdd
          have hdl0 := hico.2.2 hd
          simp only [AbstractHSViewChangeVote.NodeFirstSendOk] at hF
          obtain ⟨hTO, hrest⟩ := hF
          cases l with
          | timeout t =>
            simp only [transition2, hb, hq, AbstractProtocol2Sum.lockstep2,
              AbstractHSViewChangeVote.TimeoutOk,
              AbstractHSViewChangeVote.stepFailures, proxy2,
              HotStuffViewImplementation.context,
              HotStuffViewImplementation.viewChangeContext] at hTO hrest
            obtain ⟨hnlf, -, hlt, hvs⟩ := hrest
            have hdo := hdo (by simpa using hnlf) (by
              simp only [AbstractHotStuffView.proxy_old,
                ProofBuilder.semiInterpretStateExtra, semiInterpretNodes_getElem!,
                hn, Option.map_some, Option.get!_some, interpretNodeHelper,
                Option.isSome_map]
              simpa [hn] using hvs)
            simp only [AbstractHotStuffView.DelayOk,
              AbstractHotStuffView.proxy_old,
              ProofBuilder.semiInterpretStateExtra, interpretExtra, hl] at hdo
            by_cases hd' : d' < args.st.nodes.length ∧
                args.st.nodes[d']!.isSome = true
            · obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hd'.2
              have hb' := hallb d' ⟨hd'.1, hd'.2, hd⟩
              have hti := (nodeInvar_some args.st h1.2.2.2.2.1 d' n' hn').1
              simp only [hn', Option.get!_some] at hb' hlt hvs hti
              simp only [hvs, ↓reduceIte, Option.isNone_iff_eq_none,
                Option.isSome_iff_ne_none] at hb' hlt
              simp only [AbstractHotStuffView.committingTimer] at hb'
              unfold Time at *
              split_ifs at hlt <;> omega
            · exfalso
              have hnone : args.st.nodes[d']! = none := by
                by_cases hl' : d' < args.st.nodes.length
                · cases h' : args.st.nodes[d']! with
                  | none => rfl
                  | some _ => exact absurd ⟨hl', by rw [h']; rfl⟩ hd'
                · exact getElem!_neg args.st.nodes d' hl'
              rw [hnone] at hvs
              exact absurd hvs (by decide)
          | interrupt =>
            simp [transition2, hb, hq, AbstractProtocol2Sum.lockstep2,
              AbstractHSViewChangeVote.TimeoutOk] at hTO
          | message cr src msg ps =>
            cases hdc : args.codec.dec msg with
            | none =>
              simp [transition2, hb, hq, AbstractProtocol2Sum.lockstep2,
                AbstractHSViewChangeVote.TimeoutOk, hdc] at hTO
            | some u =>
              cases u <;>
              simp [transition2, hb, hq, AbstractProtocol2Sum.lockstep2,
                AbstractHSViewChangeVote.TimeoutOk, hdc] at hTO
    · exact of_decide_eq_true hC
  · trivial

theorem reachable_node_nextPrepareCertificates {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (HotStuffViewRestriction.next args))
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hctx : ContextStepArgs args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := HotStuffViewRestriction.next args
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest _ctx _ =>

      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
      →
      let asp := AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!
      let anodes' :=
          AbstractHotStuffView.nextNodes apcall args.crypto args.codec asp
            ast.nodes atr
      (interpretExtra args.codec st').pcerts =
        (AbstractHotStuffView.nextExtra apcall args.crypto asp atr
            (AbstractHotStuffView.summarize ast.time ast.delay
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
    have hview := h1.2.1
    simp only [interpretExtra]
    rw [next_extra_vc args dest ctx l hb hv]
    simp only [AbstractHotStuffView.nextExtra, hb,
      AbstractHotStuffView.nextPrepareCertificates,
      AbstractHSViewChangeVote.nextExtra, av_proxy_extra,
      semiInterpretStateExtra_extra, interpretPrivateCall]
    simp only [interpretExtra, interpretPrivate]
    have htr2 :
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base =
        AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest
          (HotStuffViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q
              ctx) l) := by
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
    | interrupt => simp [AbstractProtocol2Sum.lockstep2,
        AbstractHSViewChangeVote.updatePrepareCertificates, f_extra,
        EnumeratedNetwork.transitionEvent]
    | timeout t => simp [AbstractProtocol2Sum.lockstep2,
        AbstractHSViewChangeVote.updatePrepareCertificates, f_extra,
        EnumeratedNetwork.transitionEvent]
    | message cr src msg presigs =>
      have hAV : ∀ pc, AbstractHotStuffView.checkCertificate
          (AbstractHotStuffView.anyCertx (interpretPrivateCall args.pcall0
            args.codec))
          ctx.checkEarlierCertificate args.st.extra.first.params.view
          (interpretPrivate args.st) pc =
          checkPrepareCertificate args.st.extra.second.params.view
            args.st.extra.first.priv
            (roundAnyCertx (applyCodec args.pcall0 args.codec).first)
              ctx.checkEarlierCertificate pc () := by
        intro pc
        simp only [AbstractHotStuffView.checkCertificate,
          checkPrepareCertificate, AbstractHotStuffView.anyCertx,
          interpretPrivateCall, interpretCheckCurrentPrepareCertificate,
          interpretCheckCurrentPrecommitCertificate,
          interpretCheckCurrentCommitCertificate, roundAnyCertx,
          interpretPrivate, hview]
        split
        · simp only [AbstractHotStuffView.firstSome,
            AbstractHotStuffRound.firstSome]
          cases (applyCodec args.pcall0 args.codec).first.certx
              args.st.extra.first.priv pc <;>
            cases (applyCodec args.pcall0 args.codec).first.pccertx
              args.st.extra.first.priv pc <;> rfl
        · rfl
      simp only [interpretPrivateCall, interpretPrivate] at hAV
      simp only [EnumeratedNetwork.transitionEvent, hAV]
      have hnone : ∀ m : EnumeratedNetwork.Message,
          (∀ v, args.codec.dec m ≠ some (.second v)) →
          ∀ sigs ecc pf, interpretAddPrepareCertificate args.codec
            (applyCodec args.pcall0 args.codec)
            { extra := args.st.extra, nodes := args.st.nodes } dest m sigs
              ecc pf = none := by
        intro m hm sigs ecc pf
        simp only [interpretAddPrepareCertificate]
        split_ifs
        all_goals (try rfl)
        all_goals (split <;> simp_all)
      cases hd : args.codec.dec msg with
      | none =>
        simp only [AbstractProtocol2Sum.lockstep2, hd,
          AbstractHSViewChangeVote.updatePrepareCertificates, f_extra,
          EnumeratedNetwork.transitionEvent,
          hnone msg (fun v => by simp [hd])]
        simp
      | some u =>
        cases u with
        | first b =>
          simp only [AbstractProtocol2Sum.lockstep2, hd,
            AbstractHSViewChangeVote.updatePrepareCertificates, f_extra,
            EnumeratedNetwork.transitionEvent,
            hnone msg (fun v => by simp [hd])]
          simp
        | second m =>
          simp only [AbstractProtocol2Sum.lockstep2, hd,
            AbstractHSViewChangeVote.updatePrepareCertificates, f_extra,
            EnumeratedNetwork.transitionEvent, interpretAddPrepareCertificate]
          cases hvote : (applyCodec args.pcall0 args.codec).second.vote msg
              (EnumeratedNetwork.signMessages args.crypto presigs src) with
          | none => simp
          | some v =>
            simp only [Option.isSome_some, Option.get!_some, true_and]
            by_cases hps : v.pcert.isSome = true
            · simp only [hps, true_and]
              have hp := hap args.st.extra.second.priv dest msg
                (EnumeratedNetwork.signMessages args.crypto presigs src)
                (checkPrepareCertificate args.st.extra.second.params.view
                  args.st.extra.first.priv
                  (roundAnyCertx (applyCodec args.pcall0 args.codec).first)
                    ctx.checkEarlierCertificate)
                (HotStuffViewImplementation.routedCheck q
                  ctx.checkEarlierCertificate)
                ctx.checkEntry ctx.checkEntry ⟨hcc, fun _ => rfl⟩
              have hc : HotStuffViewImplementation.routedCheck q
                  ctx.checkEarlierCertificate v.pcert.get! () =
                  checkPrepareCertificate args.st.extra.second.params.view
                    args.st.extra.first.priv
                    (roundAnyCertx (applyCodec args.pcall0 args.codec).first)
                      ctx.checkEarlierCertificate
                    v.pcert.get! () := (hcc _).symm
              simp only [HotStuffViewImplementation.context,
                HotStuffViewImplementation.viewChangeContext, ← hp, hc]
              by_cases h1 : (applyCodec args.pcall0 args.codec).second.Pcert'
                  args.st.extra.second.priv dest
                  msg (EnumeratedNetwork.signMessages args.crypto presigs src)
                  (checkPrepareCertificate args.st.extra.second.params.view
                    args.st.extra.first.priv
                    (roundAnyCertx (applyCodec args.pcall0 args.codec).first)
                      ctx.checkEarlierCertificate) ctx.checkEntry
              · by_cases h2 :
                    (checkPrepareCertificate args.st.extra.second.params.view
                    args.st.extra.first.priv
                    (roundAnyCertx (applyCodec args.pcall0 args.codec).first)
                    ctx.checkEarlierCertificate v.pcert.get! ()).isSome = true
                · simp [h1, h2]
                · simp [h1, h2]
              · simp [h1]
            · simp [hps]
  · trivial

theorem vc_nnl_send_of_early {Private Message Nonce : Type}
    (vv : AbstractHSViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHSViewChangeVote.StateProxy Private)
    (tr : AbstractHSViewChangeVote.Transition Private Nonce)
    (h : match tr.base, EnumeratedNetwork.transitionEvent crypto tr.base with
      | .local_ _ _ (.message _ _ lmsg _), .message emsg sigs =>
        (vv.vote lmsg sigs).isSome = true ∧
        (codec.dec emsg).isSome = true ∧
        (vv.vote lmsg sigs).get!.src < st.size ∧
        AbstractHSViewChangeVote.NodeEarlySendOk vv (vv.vote lmsg sigs).get!
          st tr
      | _, _ => False) :
    (AbstractHSViewChangeVote.nextNodeLocal vv crypto codec st tr).send.isSome =
      true := by
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, c, _ | _ | ⟨cr, src, lmsg, ps⟩⟩
  · simp at h
  · simp [EnumeratedNetwork.transitionEvent] at h
  · simp [EnumeratedNetwork.transitionEvent] at h
  simp only [EnumeratedNetwork.transitionEvent] at h
  obtain ⟨hvs, hdec, hsrc, hne⟩ := h
  have hne' := hne
  simp only [AbstractHSViewChangeVote.NodeEarlySendOk] at hne'
  obtain ⟨hmok, -⟩ := hne'
  have hent := hmok.1
  unfold AbstractHSViewChangeVote.nextNodeLocal
  simp only [AbstractHSViewChangeVote.InterruptWakeOk,
    AbstractHSViewChangeVote.TimeoutOk, EnumeratedNetwork.transitionEvent,
    false_and, ↓reduceIte, hvs, hdec, hsrc, hent, hmok, hne, and_self,
    Option.isSome_some]

theorem first_send_corr {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : NodeID) (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (q : Query) (hq : args.qy = some q) :
    AbstractHSViewChangeVote.NodeFirstSendOk
        (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
          (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
          args.st.nodes[dest]!.get!.second)
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) →
      AbstractHotStuffView.NodeFirstSendOk
        (AbstractHotStuffView.proxy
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
  have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length =
      args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  rw [e1, e2]
  have htr2 :
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base =
      AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest
        (HotStuffViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q
            ctx) l) := by
    simp only [transition2, hb, hq]
  simp only [AbstractHSViewChangeVote.NodeFirstSendOk,
    AbstractHSViewChangeVote.TimeoutOk, AbstractHSViewChangeVote.stepFailures,
    AbstractHotStuffView.NodeFirstSendOk, AbstractHotStuffView.TimeoutOk,
    AbstractHotStuffView.stepFailures, htr2, hb]
  cases l with
  | interrupt => simp [AbstractProtocol2Sum.lockstep2]
  | timeout t =>
    simp only [AbstractProtocol2Sum.lockstep2, proxy2,
      AbstractHotStuffView.proxy_old, interpretNodeHelper,
      ProofBuilder.semiInterpretStateExtra, interpretExtra, hl,
      HotStuffViewImplementation.context,
      HotStuffViewImplementation.viewChangeContext]
    intro ⟨ht, hl2, hs, hlt, hvp⟩
    refine ⟨ht, hl2, by simpa using hs, ?_, by simpa using hvp⟩
    cases hx : n.second.vproof <;> simp_all
  | message cr src msg presigs =>
    cases hd : args.codec.dec msg with
    | none => simp [AbstractProtocol2Sum.lockstep2, hd]
    | some u => cases u <;> simp [AbstractProtocol2Sum.lockstep2, hd]

theorem stepNodes_ctx0 {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (c : Context)
    (h : args.qy.isSome = true) :
    stepNodes { args with ctx0 := c } = stepNodes args := by
  unfold stepNodes
  rw [(next_ctx0_node_next_local args c h).1]

theorem early_send_corr {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (q : Query) (hq : args.qy = some q)
    (h : match
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base,
        EnumeratedNetwork.transitionEvent args.crypto
          (transition2 args.crypto args.codec args.tr args.ctx0
              args.qy).base with
      | .local_ _ _ (.message _ _ lmsg _), .message emsg sigs =>
        ((applyCodec args.pcall0 args.codec).second.vote lmsg sigs).isSome =
            true ∧
        ((AbstractProtocol2Sum.codec2 args.codec).dec emsg).isSome = true ∧
        ((applyCodec args.pcall0 args.codec).second.vote lmsg sigs).get!.src <
          (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
            (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
            args.st.nodes[dest]!.get!.second).size ∧
        AbstractHSViewChangeVote.NodeEarlySendOk
          (applyCodec args.pcall0 args.codec).second
          ((applyCodec args.pcall0 args.codec).second.vote lmsg sigs).get!
          (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
            (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
            args.st.nodes[dest]!.get!.second)
          (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
      | _, _ => False) :
    AbstractHotStuffView.NodeEarlySendOk
      (AbstractHotStuffView.proxy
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
  have hpost := vc_nnl_send_of_early _ _ _ _ _ h
  have htr2 :
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base =
      AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest
        (HotStuffViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q
            ctx) l) := by
    simp only [transition2, hb, hq]
  have hsn := stepNodes_local args dest ctx l hb hv
  rw [htr2] at h
  cases l with
  | interrupt => simp [AbstractProtocol2Sum.lockstep2] at h
  | timeout t => simp [AbstractProtocol2Sum.lockstep2] at h
  | message cr src msg presigs =>
    cases hvc : args.codec.dec msg with
    | none =>
       simp [AbstractProtocol2Sum.lockstep2, hvc,
        EnumeratedNetwork.transitionEvent] at h
    | some u =>
    cases u with
    | first b =>
       simp [AbstractProtocol2Sum.lockstep2, hvc,
        EnumeratedNetwork.transitionEvent] at h
    | second m =>
      simp only [AbstractProtocol2Sum.lockstep2, hvc,
          EnumeratedNetwork.transitionEvent] at h
      obtain ⟨-, -, -, hne⟩ := h
      have hne' := hne
      simp only [AbstractHSViewChangeVote.NodeEarlySendOk, htr2,
        AbstractProtocol2Sum.lockstep2, hvc] at hne'
      obtain ⟨-, hsend, hes', -⟩ := hne'
      simp only [AbstractHotStuffView.NodeEarlySendOk, hb, e2]
      refine ⟨?_, ?_, ?_⟩
      · simp only [proxy2] at hsend
        rw [e1] at hsend
        simpa [AbstractHotStuffView.proxy_old, interpretNodeHelper] using hsend
      · simpa [AbstractHotStuffView.proxy_old, AbstractHotStuffView.summarize,
          AbstractHotStuffView.ExistsSent,
          ProofBuilder.semiInterpretStateExtra, nodesSent_semi_interpret,
            proxy2, summarize2,
          ExistsViewChangeSent] using hes'
      · simp only [interpretTransition, decide_eq_true_eq,
          InterpretNextEarlySend, hb]
        first | refine ⟨trivial, ?_⟩ | skip
        rw [stepNodes_ctx0 args _ (by rw [hq]; rfl), hsn]
        refine ⟨?_, ?_⟩
        · simp only [proxy2] at hsend; rw [e1] at hsend; rw [e1]
          simpa using hsend
        · simpa [stepNode] using hpost

theorem reachable_node_nextViewProtocolStable {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (HotStuffViewRestriction.next args))
    (hctx : ContextStepArgs args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := HotStuffViewRestriction.next args
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest _ctx _ =>

      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
      →
      let asp := AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!
      let anodes' :=
          AbstractHotStuffView.nextNodes apcall args.crypto args.codec asp
            ast.nodes atr
      (interpretExtra args.codec st').vstable =
        (AbstractHotStuffView.nextExtra apcall args.crypto asp atr
            (AbstractHotStuffView.summarize ast.time ast.delay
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
    obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
    have habs :
        (interpretTransition args.pcall0 args.cparams args.crypto args.codec
        args.st args.tr args.qy).vstable =
          (interpretExtra args.codec
            (HotStuffViewRestriction.next args)).vstable := by
      simp only [interpretTransition, hN]
    simp only [AbstractHotStuffView.nextExtra, hb]
    simp only [interpretExtra]
    have hvc : (HotStuffViewRestriction.next args).extra.second.pstable = _ :=
      congrArg (fun e : ExtraState P1 P2 => e.second.pstable)
        (next_extra_vc args dest ctx l hb hv)
    simp only [AbstractHSViewChangeVote.nextExtra] at hvc
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    simp only [AbstractHotStuffView.NextViewProtocolStable, habs]
    refine ⟨Or.inr, ?_⟩
    rintro (⟨hA, hSP⟩ | h)
    · rw [hvc]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not]
      left
      refine ⟨?_, ?_⟩
      · simpa [AbstractHotStuffView.proxy_old,
          ProofBuilder.semiInterpretStateExtra, interpretExtra, proxy2]
          using hA
      · rcases hSP with hs | hp
        · left; simpa
              [AbstractHotStuffView.proxy_old,
                ProofBuilder.semiInterpretStateExtra, proxy2] using hs
        · right
          intro hvp
          apply hp
          rcases hvp with hf | he
          · left
            have := first_send_corr args dest ctx l hb hv q hq hf
            rw [hb] at this
            exact this
          · right
            have := early_send_corr args dest ctx l hb hv q hq he
            rw [hb] at this
            refine ⟨?_, this⟩
            cases l with
            | message => trivial
            | _ => simp [AbstractHotStuffView.NodeEarlySendOk] at this
    · exact h
  · trivial

theorem viewChange_sent_monotonic {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    let st' := next args
    AbstractHotStuffView.seqHonest st'.nodes =
      AbstractHotStuffView.seqHonest args.st.nodes ∧
    Partition.sub_ (nodesViewChangeSent args.st.nodes)
      (nodesViewChangeSent st'.nodes) = true ∧
    (MajorityViewChangeSent args.st.nodes → MajorityViewChangeSent st'.nodes) :=
  viewChange_sent_monotonic_aux args

theorem allViewChangeDelivered_iff {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2))
    (s : State P1 P2) : AllViewChangeDelivered s.nodes ↔
      AbstractHotStuffView.AllNewViewDelivered
        (ProofBuilder.semiInterpretNodes interpretNode codec s) := by
  have hl : (ProofBuilder.semiInterpretNodes interpretNode codec s).length =
      s.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  simp only [AllViewChangeDelivered,
    AbstractHotStuffView.allNewViewDelivered_iff, hl,
    semiInterpretNodes_getElem!]
  apply forall_congr'; intro i
  cases s.nodes[i]! <;> simp [interpretNodeHelper]

theorem majorityViewChangeSent_iff {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2))
    (s : State P1 P2) : MajorityViewChangeSent s.nodes ↔
      AbstractHotStuffView.MajoritySent
        (ProofBuilder.semiInterpretNodes interpretNode codec s) := by
  simp only [MajorityViewChangeSent, AbstractHotStuffView.MajoritySent,
    nodesSent_semi_interpret, seqHonest_semiInterpretNodes]

theorem semiInterpretNodes_next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h3 : QueryValidity args)
    (dest : NodeID) (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (hctx : ContextStepArgs args)
    (hI' : Invar args.crypto args.codec (next args)) :
    ProofBuilder.semiInterpretNodes interpretNode args.codec (next args) =
      AbstractHotStuffView.nextNodes
        (interpretPrivateCall args.pcall0 args.codec) args.crypto args.codec
        (AbstractHotStuffView.proxy
          (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st)
          (ProofBuilder.semiInterpretStateExtra args.codec
            interpretExtra interpretNode args.st).nodes[dest]!.get!)
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st).nodes
        ⟨args.tr.base, interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy⟩ := by
  have hloc := reachable_node_next_local args dest h1 hv h3
        (by rw [hb]; trivial) hctx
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
  simp only [AbstractHotStuffView.nextNodes_old,
    ProofBuilder.semiInterpretStateExtra, hd', and_self, ↓reduceIte, hIN]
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
    (h3 : Invar args.crypto args.codec (HotStuffViewRestriction.next args))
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
    let atr : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := HotStuffViewRestriction.next args
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest _ _ =>
      (ProofBuilder.semiInterpretNodes interpretNode args.codec
          args.st)[dest]!.isSome = true ∧
      (let asp := AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!
       let anodes' := AbstractHotStuffView.nextNodes apcall args.crypto
         args.codec asp ast.nodes atr
       ProofBuilder.semiInterpretNodes interpretNode args.codec st' = anodes' ∧
       AbstractHotStuffView.seqHonest args.st.nodes =
         AbstractHotStuffView.seqHonest ast.nodes ∧
       AbstractHotStuffView.seqHonest st'.nodes =
         AbstractHotStuffView.seqHonest anodes' ∧
       (AllViewChangeDelivered args.st.nodes ↔
           AbstractHotStuffView.AllNewViewDelivered ast.nodes) ∧
       (AllViewChangeDelivered st'.nodes ↔
           AbstractHotStuffView.AllNewViewDelivered anodes') ∧
       (MajorityViewChangeSent args.st.nodes ↔
           AbstractHotStuffView.MajoritySent ast.nodes) ∧
       (MajorityViewChangeSent st'.nodes ↔
         AbstractHotStuffView.MajoritySent anodes'))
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
        some (if trdl.isSome = true ∧ time ≤ trdl.get! ∧ trdl.get! ≤ dl.get!
          then trdl.get! else dl.get!)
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
              then W.get! else if dl.isSome = true then dl.get! else time)
            then dl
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
    (sp2 : AbstractHSViewChangeVote.StateProxy P)
    (asp : AbstractHotStuffView.StateProxy Q)
    (xz2' : AbstractHSViewChangeVote.Summary)
    (xz' : AbstractHotStuffView.Summary)
    (tr2 : AbstractHSViewChangeVote.Transition P Nonce)
    (atr : AbstractHotStuffView.Transition Q Nonce) (ps : Bool) (dur : Time)
    (e1 : asp.stable = sp2.stable) (e2 : asp.time = sp2.time)
    (e3 : asp.delay = sp2.delay) (e4 : asp.extra.vdeadline = sp2.extra.deadline)
    (e5 : asp.xz.msent = sp2.xz.msent)
    (e6 : xz'.msent = xz2'.msent) (e7 : xz'.nvdelivered = xz2'.delivered)
    (e8 : atr.abs.vdeadline = AbstractHSViewChangeVote.nextDeadline
      sp2.stable ps sp2.time
      sp2.delay dur sp2.extra.deadline sp2.xz.msent xz2'.msent
        xz2'.delivered tr2.abs) (hmaj : sp2.xz.msent = true → xz2'.msent = true)
    (hdl : sp2.extra.deadline.isSome = true →
      sp2.extra.deadline.get! ≤ sp2.time + (sp2.delay + 1) + (sp2.delay + 1))
    (hnm : sp2.xz.msent = false → sp2.extra.deadline = none) :
    AbstractHotStuffView.nextViewDeadline asp xz' atr ps =
      AbstractHSViewChangeVote.nextDeadline sp2.stable ps sp2.time sp2.delay dur
        sp2.extra.deadline sp2.xz.msent xz2'.msent xz2'.delivered tr2.abs := by
  have := deadline_rules sp2.stable ps sp2.xz.msent xz2'.msent
    xz2'.delivered sp2.time
    sp2.delay sp2.extra.deadline tr2.abs.deadline atr.abs.vdeadline hmaj hdl hnm
    (by rw [e8]; simp only [AbstractHSViewChangeVote.nextDeadline,
      AbstractHSViewChangeVote.ValidAcquireDeadline]; congr)
  rw [← e8]
  simp only [AbstractHotStuffView.nextViewDeadline,
    AbstractHotStuffView.ValidAcquireDeadline,
    e1, e2, e3, e4, e5, e6, e7]
  convert this using 0

theorem reachable_node_nextViewDeadline {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (HotStuffViewRestriction.next args))
    (hctx : ContextStepArgs args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := HotStuffViewRestriction.next args
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest _ctx _ =>

      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
      →
      let asp := AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!
      let anodes' :=
          AbstractHotStuffView.nextNodes apcall args.crypto args.codec asp
            ast.nodes atr
      let lhs := interpretExtra args.codec st'
      let rhs := AbstractHotStuffView.nextExtra apcall args.crypto asp atr
           (AbstractHotStuffView.summarize ast.time ast.delay anodes')
      lhs.vstable = rhs.vstable
      →
      lhs.vdeadline = rhs.vdeadline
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
          (HotStuffViewRestriction.next args).extra.second.deadline := by
      simp only [interpretTransition, interpretExtra, hN]
    have hd : (HotStuffViewRestriction.next args).extra.second.deadline =
        AbstractHSViewChangeVote.nextDeadline
        (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
          (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
          args.st.nodes[dest]!.get!.second).stable
        (HotStuffViewRestriction.next args).extra.second.pstable
        args.st.time args.st.delay
        (ProtocolDefinitions.duration args.st.extra.second.params.duration0
          args.st.nodes.length (AbstractHSViewChangeVote.stepFailures
            (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)))
        args.st.extra.second.deadline
        (decide (MajorityViewChangeSent args.st.nodes))
        (decide (MajorityViewChangeSent (nextNodes args)))
        (decide (AllViewChangeDelivered (nextNodes args)))
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).abs := by
      rw [next_extra_vc args dest ctx l hb hv]
      rfl
    intro hvs
    simp only [interpretExtra] at hvs ⊢
    simp only [AbstractHotStuffView.nextExtra, hb] at hvs ⊢
    rw [← hvs, hd]
    obtain ⟨-, -, hdlb, hnmaj, -⟩ := h1
    symm
    apply nextViewDeadline_fix (xz2' := summarize2 (nextNodes args))
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [AbstractHotStuffView.proxy_old, AbstractHotStuffView.summarize,
        proxy2, summarize2, ProofBuilder.semiInterpretStateExtra]
      exact decide_eq_decide.mpr (majorityViewChangeSent_iff _ _).symm
    · simp only [AbstractHotStuffView.summarize, summarize2]
      rw [← next_nodes]
      exact decide_eq_decide.mpr hmaj'.symm
    · simp only [AbstractHotStuffView.summarize, summarize2]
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

theorem av_nextNodeLocal_eproof {P M Nonce : Type}
    (pcall : AbstractHotStuffView.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : AbstractHotStuffView.StateProxy P)
    (tr : AbstractHotStuffView.Transition P Nonce)
    {d : NodeID} {kc : HotStuffViewAPI.Context}
    {lw : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d kc lw) :
    (AbstractHotStuffView.nextNodeLocal pcall crypto codec st tr).eproof =
      AbstractHotStuffView.nextNodeEntryProof pcall crypto st tr := by
  generalize hx : AbstractHotStuffView.nextNodeLocal pcall crypto codec st tr = x
  unfold AbstractHotStuffView.nextNodeLocal at hx
  rw [hb] at hx
  simp only at hx
  generalize EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ d kc lw) = evt at hx
  split_ifs at hx
  all_goals (subst hx; (repeat' split) <;> rfl)

theorem av_nextNodeLocal_eproof' {P M Nonce : Type}
    (pcall : AbstractHotStuffView.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : AbstractHotStuffView.StateProxy P) (d : NodeID)
    (kc : HotStuffViewAPI.Context) (lw : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractHotStuffView.ExtraTransition P) :
    (AbstractHotStuffView.nextNodeLocal pcall crypto codec st
      ⟨.local_ d kc lw, abs⟩).eproof =
      AbstractHotStuffView.nextNodeEntryProof pcall crypto st
        ⟨.local_ d kc lw, abs⟩ :=
  av_nextNodeLocal_eproof pcall crypto codec st _ rfl

theorem task_viewChangeValidContext_nodes2 (nodes : List (Option Node))
    (c : HSViewChangeVoteAPI.Context) : ViewChangeValidContext nodes c ↔
      AbstractHSViewChangeVote.ValidContext
        (AbstractProtocol2Sum.nodes2 nodes)
        c.checkPrepareCertificate c.checkViewProof := by
  have hl2 := AbstractProtocol2Sum.nodes2_spec nodes
  simp only [ViewChangeValidContext, AbstractHSViewChangeVote.validContext_iff,
    ViewChangeValidContextAt, AbstractHSViewChangeVote.ValidContextAt,
    nodes2_getElem!, ← hl2]
  apply forall_congr'; intro id
  cases nodes[id]! <;> simp

theorem vc_context_step2 {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args) (dest : NodeID)
    (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    AbstractHSViewChangeVote.ContextStep (AbstractProtocol2Sum.state2 args.st)
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) := by
  obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
  obtain ⟨-, -, hvc, -⟩ := context_ok_persists args h1 h2 hctx dest ctx l hb hv
  have hT2 : (transition2 args.crypto args.codec args.tr args.ctx0
      args.qy).base = AbstractProtocol2Sum.lockstep2 args.codec (.local_ dest
        (HotStuffViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto
          (.local_ dest ctx l)) q ctx) l) := by
    simp only [transition2, hb, hq]
  unfold AbstractHSViewChangeVote.ContextStep
  rw [hT2] at hvc ⊢
  generalize HotStuffViewImplementation.context args.codec
    (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
      ctx = C at hvc ⊢
  obtain ⟨l2, e2⟩ := lockstep2_local args.codec dest C l
  rw [e2] at hvc ⊢
  exact fun _ => (task_viewChangeValidContext_nodes2 _ _).mp hvc

theorem keep_entry_witness {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args)
    (dest : NodeID) (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (d : NodeID)
    (hk : AbstractHotStuffView.KeepsEntry
      (interpretPrivateCall args.pcall0 args.codec) args.crypto
      (AbstractHotStuffView.proxy (ProofBuilder.semiInterpretStateExtra args.codec
        interpretExtra interpretNode args.st)
        (ProofBuilder.semiInterpretStateExtra args.codec
          interpretExtra interpretNode args.st).nodes[dest]!.get!)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy } d) :
    ((next args).extra.second.entryreach d).isSome = true ∧
      ∀ p, args.st.extra.second.entryreach d = some p →
        ∃ t ≤ p, (next args).extra.second.entryreach d = some t := by
  obtain ⟨hdh, hs, hp, hne⟩ := hk
  have hs : args.st.stable = true := by
    simpa [AbstractHotStuffView.proxy, ProofBuilder.semiInterpretStateExtra]
      using hs
  have hp : (args.st.extra.second.entryreach d).isSome = true := by
    simpa [AbstractHotStuffView.proxy, ProofBuilder.semiInterpretStateExtra,
      interpretExtra] using hp
  simp only [hb] at hne
  have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length = args.st.nodes.length := by
    simp [ProofBuilder.semiInterpretNodes]
  obtain ⟨x, hx⟩ := hdh
  rw [honestNode_iff_getElem!] at hx
  simp only [AbstractHotStuffView.proxy, ProofBuilder.semiInterpretStateExtra,
    semiInterpretNodes_getElem!] at hx
  obtain ⟨nd, hd⟩ : ∃ nd, args.st.nodes[d]! = some nd := by
    cases hm : args.st.nodes[d]! with
    | none => rw [hm] at hx; simp at hx
    | some m => exact ⟨m, rfl⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  have hn' : args.st.nodes[dest]!.get! = n := by rw [hn]; rfl
  obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
  obtain ⟨l2, e2⟩ := lockstep2_local args.codec dest
    (HotStuffViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l))
        q ctx) l
  have hT2 : transition2 args.crypto args.codec args.tr args.ctx0
      args.qy =
        { base := .local_ dest
            (HotStuffViewImplementation.context args.codec
              (EnumeratedNetwork.transitionEvent args.crypto
                (.local_ dest ctx l)) q ctx).second l2,
          abs := args.tr.abs.second } := by
    simp only [transition2, hb, hq, e2]
  have hbase := congrArg (·.base) hT2
  simp only at hbase
  have hcs := vc_context_step2 args h1 h2 hctx dest ctx l hb hv
  have hER : (next args).extra.second.entryreach =
      AbstractHSViewChangeVote.entryreachAt
        (applyCodec args.pcall0 args.codec).second args.crypto
        (AbstractProtocol2Sum.codec2 args.codec) args.st.extra.second.entryreach
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).abs.entryreach
        args.st.stable (AbstractProtocol2Sum.state2 args.st)
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) := by
    simp only [next, nextExtra, hb, hv, and_self, false_and, ↓reduceIte]
  rw [hER]
  have HN : HonestNode (AbstractProtocol2Sum.state2 args.st).nodes d nd.second := by
    rw [honestNode_iff_getElem!]
    simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hd, Option.map_some]
  refine ⟨AbstractHSViewChangeVote.entryreachAt_kept (node := nd.second) (hn := HN)
      (hs := hs) (hs' := hs) (hp := hp) (hcs := hcs) (hnone := ?hnone),
    fun p hp' => AbstractHSViewChangeVote.entryreachAt_kept_le (node := nd.second)
      (hn := HN) (hs := hs) (hs' := hs) (hp := hp') (hcs := hcs) (hnone := ?hnone)⟩
  by_cases hdd : d = dest
  · subst hdd
    have hnd : nd = n := by rw [hd] at hn; exact Option.some.inj hn
    subst hnd
    rw [if_pos rfl] at hne
    have hnode : (ProofBuilder.semiInterpretStateExtra args.codec
        interpretExtra interpretNode args.st).nodes[d]!.get! =
          interpretNode args.codec args.st d nd := by
      simp only [ProofBuilder.semiInterpretStateExtra,
        semiInterpretNodes_getElem!, hd, Option.map_some, Option.get!_some,
        interpretNode]
    have hnv := congrArg AbstractHotStuffView.Node.eproof
      (reachable_node_next_local args d h1 hv h2 (by rw [hb]; trivial) hctx)
    rw [interpret_next_dest args d ctx l hb hv, hn'] at hnv
    simp only [AbstractHotStuffView.nextNode, hb, and_true,
      ProofBuilder.semiInterpretStateExtra, hl, hv.1, ↓reduceIte,
      av_nextNodeLocal_eproof'] at hnv
    rw [hnode] at hne
    have h' : (interpretNodeHelper (stepNode args d ctx)).eproof.isNone =
        true := by rw [hnv]; exact hne
    have hsome : (stepNode args d ctx).second.vproof.isNone = true := by
      simpa [interpretNodeHelper] using h'
    simp only [stepNode] at hsome
    rw [hT2, proxy2_eq_proxy args.crypto _ args.st
      ⟨.local_ d _ l2, args.tr.abs.second⟩ _, hn'] at hsome
    simp only [AbstractHSViewChangeVote.nextNode, hbase, ↓reduceIte]
    rw [hT2]
    simpa [applyCodec] using hsome
  · rw [if_neg hdd] at hne
    have hx' := hne (interpretNode args.codec args.st d nd) (by
      rw [honestNode_iff_getElem!]
      simp only [AbstractHotStuffView.proxy, ProofBuilder.semiInterpretStateExtra,
        semiInterpretNodes_getElem!, hd, Option.map_some, interpretNode])
    have hnone : nd.second.vproof.isNone = true := by
      simpa [interpretNode, interpretNodeHelper] using hx'
    rw [hT2]
    simpa [AbstractHSViewChangeVote.nextNode, hdd] using hnone

theorem arm_entry_witness {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (hctx : ContextStepArgs args)
    (dest : NodeID) (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (d : NodeID)
    (hdh : ∃ x, HonestNode (ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st).nodes d x)
    (hs : args.st.stable = true)
    (hen : ((ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st).nodes[dest]!.get!).eproof.isNone = true)
    (hep : (AbstractHotStuffView.nextNodeEntryProof
      (interpretPrivateCall args.pcall0 args.codec) args.crypto
      (AbstractHotStuffView.proxy (ProofBuilder.semiInterpretStateExtra args.codec
        interpretExtra interpretNode args.st)
        (ProofBuilder.semiInterpretStateExtra args.codec
          interpretExtra interpretNode args.st).nodes[dest]!.get!)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }).isSome = true) :
    ((next args).extra.second.entryreach d).isSome = true ∧
      ∀ t, (next args).extra.second.entryreach d = some t →
        t ≤ (AbstractProtocol2Sum.state2 args.st).time +
          (AbstractProtocol2Sum.state2 args.st).delay := by
  have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length = args.st.nodes.length := by
    simp [ProofBuilder.semiInterpretNodes]
  obtain ⟨x, hx⟩ := hdh
  rw [honestNode_iff_getElem!] at hx
  simp only [ProofBuilder.semiInterpretStateExtra,
    semiInterpretNodes_getElem!] at hx
  obtain ⟨nd, hd⟩ : ∃ nd, args.st.nodes[d]! = some nd := by
    cases hm : args.st.nodes[d]! with
    | none => rw [hm] at hx; simp at hx
    | some m => exact ⟨m, rfl⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  have hn' : args.st.nodes[dest]!.get! = n := by rw [hn]; rfl
  obtain ⟨q, hq, -, -⟩ := queryValidity_local args dest ctx l hb hv h2
  obtain ⟨l2, e2⟩ := lockstep2_local args.codec dest
    (HotStuffViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l))
        q ctx) l
  have hT2 : transition2 args.crypto args.codec args.tr args.ctx0
      args.qy =
        { base := .local_ dest
            (HotStuffViewImplementation.context args.codec
              (EnumeratedNetwork.transitionEvent args.crypto
                (.local_ dest ctx l)) q ctx).second l2,
          abs := args.tr.abs.second } := by
    simp only [transition2, hb, hq, e2]
  have e : (AbstractProtocol2Sum.state2 args.st).nodes[dest]!.get! =
      n.second := by
    simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn,
      Option.map_some, Option.get!_some]
  have hnode : (ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st).nodes[dest]!.get! =
        interpretNode args.codec args.st dest n := by
    simp only [ProofBuilder.semiInterpretStateExtra,
      semiInterpretNodes_getElem!, hn, Option.map_some, Option.get!_some,
      interpretNode]
  have hnone : n.second.vproof.isNone = true := by
    rw [hnode] at hen
    simpa [interpretNode, interpretNodeHelper] using hen
  have hsome : (stepNode args dest ctx).second.vproof.isSome = true := by
    have hnv := congrArg AbstractHotStuffView.Node.eproof
      (reachable_node_next_local args dest h1 hv h2 (by rw [hb]; trivial) hctx)
    rw [interpret_next_dest args dest ctx l hb hv, hn'] at hnv
    simp only [AbstractHotStuffView.nextNode, hb, and_true,
      ProofBuilder.semiInterpretStateExtra, hl, hv.1, ↓reduceIte,
      av_nextNodeLocal_eproof'] at hnv
    rw [hnode] at hep
    simp only [hb] at hep
    have h' : (interpretNodeHelper (stepNode args dest ctx)).eproof.isSome =
        true := by rw [hnv]; exact hep
    simpa [interpretNodeHelper] using h'
  have hER : (next args).extra.second.entryreach =
      AbstractHSViewChangeVote.entryreachAt
        (applyCodec args.pcall0 args.codec).second args.crypto
        (AbstractProtocol2Sum.codec2 args.codec) args.st.extra.second.entryreach
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).abs.entryreach
        args.st.stable (AbstractProtocol2Sum.state2 args.st)
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) := by
    simp only [next, nextExtra, hb, hv, and_self, false_and, ↓reduceIte]
  rw [hER]
  have HN : HonestNode (AbstractProtocol2Sum.state2 args.st).nodes d nd.second := by
    rw [honestNode_iff_getElem!]
    simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hd, Option.map_some]
  refine ⟨AbstractHSViewChangeVote.entryreachAt_arm (node := nd.second) HN hs hs ?hse,
    AbstractHSViewChangeVote.entryreachAt_arm_le (node := nd.second) HN hs hs ?hse⟩
  · unfold AbstractHSViewChangeVote.SendsEntry
    rw [hT2]
    refine ⟨n.second, ?_, ?_, ?_⟩
    · rw [honestNode_iff_getElem!]
      simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn, Option.map_some]
    · exact hnone
    · simp only [stepNode] at hsome
      rw [hT2, proxy2_eq_proxy args.crypto _ args.st
        ⟨.local_ dest _ l2, args.tr.abs.second⟩ _, hn'] at hsome
      simpa [AbstractHSViewChangeVote.nextNode, applyCodec, ← hT2] using hsome

theorem reachable_node_nextExtra {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st) (h2 : QueryValidity args)
    (h3 : Invar args.crypto args.codec (HotStuffViewRestriction.next args))
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hctx : ContextStepArgs args) (hLMV : CommitLeftMayVote args)
    (hEE : EngagedEntered args) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
        (AbstractHotStuffView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := HotStuffViewRestriction.next args
    let apcall := interpretPrivateCall args.pcall0 args.codec
    match args.tr.base with
    | .local_ dest _ctx _ =>

      dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
      →
      let asp := AbstractHotStuffView.proxy ast ast.nodes[dest]!.get!
      let anodes' :=
          AbstractHotStuffView.nextNodes apcall args.crypto args.codec asp
            ast.nodes atr
      interpretExtra args.codec st' =
        AbstractHotStuffView.nextExtra apcall args.crypto asp atr
            (AbstractHotStuffView.summarize ast.time ast.delay anodes')
    | .global _ => True := by
  have hc := reachable_node_next_committing args h1 h2 h3 h4 hctx hLMV hEE
  have hcs := reachable_node_nextCommitProtocolStable args h1 h2 h3 h4 hctx hEE
  have hpc := reachable_node_nextPrepareCertificates args h1 h2 h3 h4 hctx
  have hvs := reachable_node_nextViewProtocolStable args h1 h2 h3 hctx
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
    have hN := fun c => next_ctx0 args c h2
    apply nextExtra_extraState_ext
    · obtain ⟨he, hc⟩ := nextExtra_params_local args dest ctx l hb hv'
      simp only [AbstractHotStuffView.nextExtra, interpretExtra, he, hc,
        av_proxy_extra, semiInterpretStateExtra_extra]
    · have hpv := nextExtra_priv_valid_local args dest ctx l hb hv' h2
      have habs : (interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy).priv =
            interpretPrivate (HotStuffViewRestriction.next args) := by
        simp only [interpretTransition, interpretExtra, hN]
      simp only [AbstractHotStuffView.nextExtra, av_proxy_extra,
          semiInterpretStateExtra_extra, habs]
      simp only [interpretExtra] at hpv ⊢
      simp only [hpv, ↓reduceIte]
    · exact nextExtra_send_local args dest ctx l hb hv' h2 h1 _
    · exact hpc hv
    · exact hc hv
    · exact hcs hv
    · exact hvs hv
    · exact hvd hv (hvs hv)
    · have habs : (interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy).entryreach =
            (HotStuffViewRestriction.next args).extra.second.entryreach := by
        simp only [interpretTransition, interpretExtra, hN]
      simp only [AbstractHotStuffView.nextExtra, av_proxy_extra,
          semiInterpretStateExtra_extra]
      funext d
      rw [AbstractHotStuffView.entryreachNext_eq]
      · simp only [habs, interpretExtra]
      · rintro ⟨hdh, hst, hen, hep⟩
        have := (arm_entry_witness args h1 h2 hctx dest ctx l hb hv' d hdh
          (by simpa [AbstractHotStuffView.proxy,
            ProofBuilder.semiInterpretStateExtra] using hst) hen
          (by rw [hb]; exact hep))
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp this.1
        refine ⟨t, ?_, ?_⟩
        · simp only [habs, interpretExtra, ht]
        · have := this.2 t ht
          simpa [AbstractHotStuffView.proxy, ProofBuilder.semiInterpretStateExtra,
            AbstractProtocol2Sum.state2] using this
      · intro hk p hp
        have := keep_entry_witness args h1 h2 hctx dest ctx l hb hv' d
          (by rw [hb]; exact hk)
        obtain ⟨t, hle, ht⟩ := this.2 p (by simpa [AbstractHotStuffView.proxy,
          ProofBuilder.semiInterpretStateExtra, interpretExtra] using hp)
        exact ⟨t, by simp only [habs, interpretExtra, ht], hle⟩
  · trivial

end HotStuffViewRestriction
