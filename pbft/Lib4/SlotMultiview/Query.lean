import Lib4.SlotMultiview.Context

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace SlotMultiviewRestriction

theorem epochUnseal_ext (cc cc' : Nat → Nat → ValueCertificate →
      Option ViewValue) (checks : SlotMultiviewAPI.Checks)
    (epoch : Nat) (pay : ViewProof)
    (h1 : ∀ (ep k : Nat) (c : ValueCertificate), cc ep k c = cc' ep k c) :
    SlotMultiviewAPI.epochUnseal cc checks epoch pay =
      SlotMultiviewAPI.epochUnseal cc' checks epoch pay := by
  have hcc : cc = cc' :=
      funext fun ep => funext fun k => funext fun c => h1 ep k c
  rw [hcc]

theorem entered_iff {Q : Type} (m0 : Q) (e : Nat) (nv : Option
      (ViewProof × ViewValue × Option ValueCertificate))
    (vp vp' pp pp' : Option ViewProof) (U U' : PreprepareAPI.UnsealQ)
    (hv : vp' = vp) (hp : pp' = pp) (hU : ∀ x, U' x () = U x ()) (res : Option
      (ViewProof × ViewValue × Option ValueCertificate))
    (hres : res.isSome = (nv.isNone && true &&
      (if (some m0).isSome = true ∧ nv.isNone = true then
        if vp.isSome = true ∧ (U vp.get! ()).isSome = true then
          some (vp.get!, (U vp.get! ()).get!.1, (U vp.get! ()).get!.2)
        else if pp.isSome = true ∧ (U pp.get! ()).isSome = true ∧
              ¬ false = true then
          some (pp.get!, (U pp.get! ()).get!.1, (U pp.get! ()).get!.2)
        else nv
      else nv).isSome))
    (hget : res.isSome = true → res.get! =
      (if (some m0).isSome = true ∧ nv.isNone = true then
        if vp.isSome = true ∧ (U vp.get! ()).isSome = true then
          some (vp.get!, (U vp.get! ()).get!.1, (U vp.get! ()).get!.2)
        else if pp.isSome = true ∧ (U pp.get! ()).isSome = true ∧
              ¬ false = true then
          some (pp.get!, (U pp.get! ()).get!.1, (U pp.get! ()).get!.2)
        else nv
      else nv).get!) :
    res.map (fun r => (e, r.1)) =
      (if nv.isNone = true ∧ vp'.isSome = true ∧
          (U' vp'.get! ()).isSome = true then
        some (e, vp'.get!)
      else if nv.isNone = true ∧ pp'.isSome = true ∧
            (U' pp'.get! ()).isSome = true then
        some (e, pp'.get!)
      else none) := by
  rw [hv, hp]
  simp only [hU]
  rcases
      res with _
                | res <;> simp only [Option.map_none, Option.map_some] at hres hget ⊢ <;>
  generalize U vp.get! () = a at hres hget ⊢ <;>
  generalize U pp.get! () = b at hres hget ⊢ <;>
  rcases nv with _ | nv <;> rcases vp with _ | vp <;> rcases pp with _ | pp <;>
    rcases a with _ | a <;> rcases b with _ | b <;>
    simp_all

theorem entered_matches {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (checks : SlotMultiviewAPI.Checks) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : HonestAt st id)
    (h4 : match evt with | .message _ _ => True | _ => False) :
    match evt with
    | .message msg sigs =>
      SlotMultiviewImplementation.nowEnteredHelper codec evt qy checks =
        enteredOf pcall0 codec checks (interpretPrivate st) id msg sigs
    | _ => True := by
  cases evt with
  | message msg sigs =>
    dsimp only
    rcases hdec : codec.dec msg with _ | ⟨e, m0⟩
    · simp [SlotMultiviewImplementation.nowEnteredHelper, enteredOf, hdec]
    · obtain ⟨h, hlen, hhon, hq⟩ :=
        epoch_query pcall0 cparams crypto codec st id
          (.message msg sigs) qy e h1 h2
      obtain ⟨hn, hnode⟩ := hhon h3
      have hevt : JoinProgram.eventFor e codec.dec (.message msg sigs) =
          .message msg sigs := by simp [JoinProgram.eventFor, hdec]
      rw [hevt] at hq
      have hhonk : id < (epochSt st e h).nodes.length ∧
          (epochSt st e h).nodes[id]!.isSome = true :=
            ⟨hlen ▸ h3.1, by rw [hnode]; rfl⟩
      have hok :=
        (hq.2.1 _ (honestNode_iff_get!.2 ⟨hhonk.1, hhonk.2, rfl⟩)).2.2.2.2.2.2.2
        (SlotMultiviewImplementation.unsealImpl qy e checks)
        RuntimeLibrary.futureFalse
      simp only [hnode, Option.get!_some] at hok
      obtain ⟨-, hue, -⟩ :=
        priv_unseal_matches pcall0 cparams crypto codec st id
        (.message msg sigs) qy checks e h1 h2
      have hvp := hq.2.2.2.2.2.2.2.2.2.2.2.1
      have hpp := hq.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hdk : (JoinProgram.codecAt codec e).dec msg = some m0 := by
        simp [JoinProgram.codecAt, JoinProgram.decoderAt, hdec]
      simp only [AbstractEphemeralBroadcast.NowEnterViewOkAt,
        AbstractEphemeralBroadcast.proxy_old,
        AbstractEphemeralBroadcast.nextMessageViewProof, hdk,
          RuntimeLibrary.futureFalse] at hok
      have hv' := hvp (privUnsealQ pcall0 codec (interpretPrivate st) checks e)
        (SlotMultiviewImplementation.unsealImpl qy e checks)
          (Dafny.IMap.get st.extra e h).priv id
        msg sigs hue
      have hp' := hpp (privUnsealQ pcall0 codec (interpretPrivate st) checks e)
        (SlotMultiviewImplementation.unsealImpl qy e checks)
          (Dafny.IMap.get st.extra e h).priv id
        msg sigs hue
      unfold SlotMultiviewImplementation.nowEnteredHelper enteredOf
      simp only [hdec]
      have hc : Dafny.IMap.Mem (interpretPrivate st).extra e ∧
          (id < (interpretPrivate st).nodes.length ∧
            (interpretPrivate st).nodes[id]!.isSome = true ∧
            Dafny.IMap.Mem (interpretPrivate st).nodes[id]!.get! e) :=
              ⟨h, h3.1, h3.2, hn⟩
      rw [dite_eq_left hc]
      refine Eq.trans ?_ (entered_iff m0 e _ _ _ _ _ _ _ hv' hp'
          (fun x => hue x) _ hok.1 hok.2)
      show _ = Option.map (fun r => (e, r.1)) ((qy.fn e).nowEnterView
        (SlotMultiviewImplementation.unsealImpl qy e checks)
        RuntimeLibrary.futureFalse)
      cases (qy.fn e).nowEnterView
        (SlotMultiviewImplementation.unsealImpl qy e checks)
        RuntimeLibrary.futureFalse <;> rfl
  | _ => trivial

theorem commitCongruent_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : HonestAt st id) :
    AbstractSlotMultiview.CommitCongruent (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) id := by
  intro checks checks' msg sigs hce
  have hu : ∀ e, privUnsealQ pcall0 codec (interpretPrivate st) checks e =
      privUnsealQ pcall0 codec (interpretPrivate st) checks' e := by
    intro e
    funext pay; ext u : 2
    exact unseal_with_ext _ _ checks checks' e pay (fun _ _ _ => rfl) hce
  refine ⟨?_, rfl⟩
  show commitOf pcall0 codec checks (interpretPrivate st) id msg sigs =
    commitOf pcall0 codec checks' (interpretPrivate st) id msg sigs
  unfold commitOf
  rcases codec.dec msg with _ | ores
  · rfl
  · dsimp only
    simp only [hu]

theorem entered_unseals {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (checks : SlotMultiviewAPI.Checks)
    (priv : Private P) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature)
    (h : (enteredOf pcall0 codec checks priv id msg sigs).isSome = true) :
    (privUnsealAt pcall0 codec priv checks
      (enteredOf pcall0 codec checks priv id msg sigs).get!.1
      (enteredOf pcall0 codec checks priv id msg sigs).get!.2).isSome =
        true := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
  rw [hr]
  simp only [Option.get!_some]
  unfold enteredOf at hr
  generalize codec.dec msg = od at hr
  rcases od with _ | ores
  · simp at hr
  · dsimp only at hr
    split at hr
    · split at hr
      · rename_i hc; cases hr; exact hc.2.2
      · split at hr
        · rename_i hc; cases hr; exact hc.2.2
        · simp at hr
    · simp at hr

theorem pinned_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : HonestAt st id) :
    AbstractSlotMultiview.PrivateCallPinned (interpretPrivateCall pcall0 codec)
      (aState codec st)
      id evt (SlotMultiviewImplementation.interface codec evt qy) := by
  have hcc := privCC_matches pcall0 cparams crypto codec st id evt qy h1 h2
  refine ⟨commitCongruent_at pcall0 cparams crypto codec st id evt qy h1 h2 h3,
    fun e kind cert => (hcc e kind cert).symm, fun checks e pf => rfl,
      fun checks => ?_,
    fun checks msg sigs hs => entered_unseals pcall0 codec checks _
      id msg sigs hs⟩
  have hm := entered_matches pcall0 cparams crypto codec st id evt qy
      checks h1 h2 h3
  cases evt with
  | message msg sigs => exact hm trivial
  | _ => rfl

theorem epoch_query_node {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (key : Nat) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : HonestAt st id) :
    ∃ hn : Dafny.IMap.Mem st.nodes[id]!.get! key,
      let node := Dafny.IMap.get st.nodes[id]!.get! key hn
      (qy.fn key).getCommitCertificate () = node.ccert ∧
      (qy.fn key).getPrepareCertificate () = node.pcert ∧
      (node.pcert.isSome = true →
        privCertAt pcall0 codec (interpretPrivate st) key 0 node.pcert.get!.1 =
          some node.pcert.get!.2) ∧
      (node.ccert.isSome = true →
        privCertAt pcall0 codec (interpretPrivate st) key 1 node.ccert.get!.1 =
          some node.ccert.get!.2) := by
  obtain ⟨h, hlen, hhon, hq⟩ :=
      epoch_query pcall0 cparams crypto codec st id evt qy key h1 h2
  obtain ⟨hn, hnode⟩ := hhon h3
  refine ⟨hn, ?_⟩
  have hhonk : id < (epochSt st key h).nodes.length ∧
      (epochSt st key h).nodes[id]!.isSome = true :=
        ⟨hlen ▸ h3.1, by rw [hnode]; rfl⟩
  have hb := hq.2.1 _ (honestNode_iff_get!.2 ⟨hhonk.1, hhonk.2, rfl⟩)
  have hpc :=
    ((AbstractEphemeralBroadcast.checkPrepareCertificateCorrect_iff _ _).1
    hq.2.2.2.2.2.2.1) id
  have hcc :=
    ((AbstractEphemeralBroadcast.checkCommitCertificateCorrect_iff _ _).1
    hq.2.2.2.2.2.2.2.1) id
  simp only [hnode, Option.get!_some] at hb hpc hcc
  have hpx : ∀ k c, privCertAt pcall0 codec (interpretPrivate st) key k c =
      if k = 0 then (pcall0 (JoinProgram.codecAt codec key)).certx
        (Dafny.IMap.get st.extra key h).priv c
      else (pcall0 (JoinProgram.codecAt codec key)).ccertx
        (Dafny.IMap.get st.extra key h).priv c := by
    intro k c
    unfold privCertAt
    split
    · rename_i hm; exact absurd h hm
    · rfl
  refine ⟨hb.2.2.2.2.2.2.1, hb.1, fun hp => ?_, fun hc => ?_⟩
  · rw [hpx]; exact hpc ⟨hhonk.1, rfl, hp⟩
  · rw [hpx]; exact hcc ⟨hhonk.1, rfl, hc⟩

theorem scan_facts {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : HonestAt st id) (b : Nat) :
    (((qy.fn b).getCommitCertificate ()).isSome = true →
      (privCertAt pcall0 codec (interpretPrivate st) b 1
        ((qy.fn b).getCommitCertificate ()).get!.1).isSome = true) ∧
    (((qy.fn b).getPrepareCertificate ()).isSome = true →
      (privCertAt pcall0 codec (interpretPrivate st) b 0
        ((qy.fn b).getPrepareCertificate ()).get!.1).isSome = true) := by
  obtain ⟨hn, hc, hp, hpp, hcc⟩ :=
    epoch_query_node pcall0 cparams crypto codec st id evt qy b h1 h2 h3
  rw [hc, hp]
  exact ⟨fun hs => by rw [hcc hs]; rfl, fun hs => by rw [hpp hs]; rfl⟩

theorem highest_covers {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (w : Nat) (bound : Nat) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : HonestAt st id)
    (h4 : w ≤ bound)
    (h5 : ∃ hw : Dafny.IMap.Mem st.nodes[id]!.get! w,
      (Dafny.IMap.get st.nodes[id]!.get! w hw).pcert.isSome = true) :
    let h := SlotMultiviewImplementation.highestHelper qy bound
    h.isSome = true ∧ (w ≤ h.get!.1 ∧ h.get!.1 ≤ bound) ∧
    (privCertAt pcall0 codec (interpretPrivate st) h.get!.1 h.get!.2.1
      h.get!.2.2).isSome = true := by
  have hf := scan_facts pcall0 cparams crypto codec st id evt qy h1 h2 h3
  have hw : ((qy.fn w).getPrepareCertificate ()).isSome = true := by
    obtain ⟨hn, -, hp, -⟩ :=
        epoch_query_node pcall0 cparams crypto codec st id evt qy w h1 h2 h3
    obtain ⟨hw', hpw⟩ := h5
    have hpw' : (Dafny.IMap.get st.nodes[id]!.get! w hn).pcert.isSome = true :=
        hpw
    simp only [hp, hpw']
  clear h1 h2 h3 h5
  induction bound with
  | zero =>
    have hw0 : w = 0 := by omega
    subst hw0
    rw [SlotMultiviewImplementation.highestHelper]
    by_cases hc : ((qy.fn 0).getCommitCertificate ()).isSome = true
    · simp only [hc, ↓reduceIte, Option.isSome_some, Option.get!_some]
      exact ⟨trivial, ⟨le_refl _, le_refl _⟩, (hf 0).1 hc⟩
    · simp only [hc, hw, ↓reduceIte, Option.isSome_some, Option.get!_some,
          Bool.false_eq_true]
      exact ⟨trivial, ⟨le_refl _, le_refl _⟩, (hf 0).2 hw⟩
  | succ b ih =>
    rw [SlotMultiviewImplementation.highestHelper]
    by_cases hc : ((qy.fn (b + 1)).getCommitCertificate ()).isSome = true
    · simp only [hc, ↓reduceIte, Option.isSome_some, Option.get!_some]
      exact ⟨trivial, ⟨h4, le_refl _⟩, (hf _).1 hc⟩
    by_cases hp : ((qy.fn (b + 1)).getPrepareCertificate ()).isSome = true
    · simp only [hc, hp, ↓reduceIte, Option.isSome_some, Option.get!_some,
          Bool.false_eq_true]
      exact ⟨trivial, ⟨h4, le_refl _⟩, (hf _).2 hp⟩
    · simp only [hc, hp, ↓reduceIte, Bool.false_eq_true,
        Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel]
      have hwb : w ≤ b := by
        rcases Nat.lt_or_eq_of_le h4 with hl | hl
        · omega
        · subst hl; exact absurd hw hp
      obtain ⟨a, ⟨c, d⟩, e⟩ := ih hwb
      exact ⟨a, ⟨c, by omega⟩, e⟩

theorem csend_majority_helper {P : Type} (st : State P) (w : Nat)
    (x : ViewValue)
    (h1 : InvarAt st) (h2 : csend (interpretPrivate st) w = some x) :
    Quorum.majority (Partition.count (AbstractEphemeralBroadcast.seqHonest
            (nodesAt (interpretPrivate st) w)))
        (Partition.count (childFlagPart st.nodes w x)) = true ∧
    AbstractEphemeralBroadcast.seqHonest (nodesAt (interpretPrivate st) w) =
      AbstractSlotMultiview.seqHonest st.nodes := by
  have hns : nodesAt (interpretPrivate st) w =
      ProofBuilder.nodesOverNat st.nodes w := rfl
  have hlen : (ProofBuilder.nodesOverNat st.nodes w).length =
      st.nodes.length := by simp [ProofBuilder.nodesOverNat]
  obtain ⟨hw, -, hslot⟩ := epoch_nodes st w h1
  simp only [epochSt] at hslot
  have hhon : AbstractEphemeralBroadcast.seqHonest
      (ProofBuilder.nodesOverNat st.nodes w) =
      AbstractSlotMultiview.seqHonest st.nodes := by
    apply List.ext_getElem (by simp [AbstractEphemeralBroadcast.seqHonest,
                                EnumeratedNetwork.honestNodes,
      AbstractSlotMultiview.seqHonest, hlen])
    intro i hi hi'
    have hil : i < st.nodes.length := by
      simpa [AbstractSlotMultiview.seqHonest, EnumeratedNetwork.honestNodes] using hi'
    have := hslot i hil
    simp only [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes,
      AbstractSlotMultiview.seqHonest, List.getElem_map]
    rw [← getElem!_pos _ i (by omega), ← getElem!_pos _ i hil]
    split at this
    · rename_i hs; obtain ⟨_, he⟩ := this; rw [he, hs]; rfl
    · rename_i hs; rw [this]; simp at hs; simp [hs]
  rw [hns]
  refine ⟨?_, hhon⟩
  have hc : AbstractEphemeralBroadcast.computeCommitSend
      (ProofBuilder.nodesOverNat st.nodes w) = some x := h2
  set nodes := ProofBuilder.nodesOverNat st.nodes w with hnodes
  set sends := AbstractEphemeralBroadcast.nodesCommitSends nodes with hsends
  set hm := SpecLibrary.honestMajorities
    (Partition.count (AbstractEphemeralBroadcast.seqHonest nodes))
      sends with hhm
  have hslen : sends.length = nodes.length := by
    simp [hsends, AbstractEphemeralBroadcast.nodesCommitSends]
  have hmlen : hm.length =
      nodes.length := by simp [hhm, SpecLibrary.honestMajorities, hslen]
  rw [AbstractEphemeralBroadcast.computeCommitSend_eq] at hc
  dsimp only at hc
  rw [← hsends, ← hhm] at hc
  generalize hk : SeqUtil.find hm = k at hc
  split at hc
  next hcond =>
    obtain ⟨hkl, hks⟩ := hcond
    have hmk : hm[k]'(by omega) = true := by
      have := (SeqUtil.find_spec hm).2 (by omega); simpa [hk] using this
    simp only [hhm, SpecLibrary.honestMajorities, Dafny.Seq.getElem_gen,
      Fin.getElem_fin, Bool.and_eq_true] at hmk
    have hsk : sends[k]'(by omega) = some x := by
      rw [← getElem!_pos sends k (by omega), hsends,
          nodesCommitSends_at nodes k hkl]
      simp only [hks, ↓reduceIte]
      exact hc
    rw [hsk] at hmk
    have hseq : SpecLibrary.seqMatch sends (some x) =
        childFlagPart st.nodes w x := by
      apply List.ext_getElem
          (by simp [SpecLibrary.seqMatch, childFlagPart, hslen, hlen])
      intro i hi hi'
      have hil : i < st.nodes.length := by simpa [childFlagPart] using hi'
      have hin : i < nodes.length := by rw [hlen]; exact hil
      have hsi := nodesCommitSends_at nodes i hin
      rw [← hsends] at hsi
      have hsi' := (getElem!_pos sends i (by omega)).symm.trans hsi
      simp only [SpecLibrary.seqMatch, childFlagPart, Dafny.Seq.getElem_gen,
          Fin.getElem_fin]
      simp only [hsi', ← getElem!_pos st.nodes i hil]
      have := hslot i hil
      split at this
      next hs =>
        obtain ⟨hn, he⟩ := this
        rw [hnodes, he]
        obtain ⟨m, hm', -⟩ := some_of_honest st.nodes i ⟨hil, hs⟩
        simp only [hm', Option.get!_some] at hn he ⊢
        simp only [Option.isSome_some, Bool.true_and, flagsOf,
            Set.mem_ofPred_eq]
        rw [decide_eq_decide]
        exact ⟨fun hx => ⟨hn, hx⟩, fun ⟨_, hx⟩ => hx⟩
      next hs =>
        rw [hnodes, this]
        simp at hs
        simp [hs]
    rw [hseq] at hmk
    exact hmk.2
  · simp at hc

theorem ast_seqHonest {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) : AbstractSlotMultiview.seqHonest (aState codec st).nodes =
      AbstractSlotMultiview.seqHonest st.nodes := by
  apply List.ext_getElem (by simp [AbstractSlotMultiview.seqHonest,
                              EnumeratedNetwork.honestNodes, aState,
    ProofBuilder.semiInterpretStateExtra, semi_nodes_length])
  intro i hi hi'
  have hil : i < st.nodes.length := by
    simpa [AbstractSlotMultiview.seqHonest, EnumeratedNetwork.honestNodes] using hi'
  have hb := semi_nodes_bang codec st i
  rw [getElem!_pos _ i (by simpa [semi_nodes_length] using hil),
      getElem!_pos _ i hil] at hb
  simp only [AbstractSlotMultiview.seqHonest, EnumeratedNetwork.honestNodes, aState,
    ProofBuilder.semiInterpretStateExtra, hb, List.getElem_map]
  rcases st.nodes[i] <;> rfl

theorem ast_flag_part {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (w : Nat) (v : ViewValue) :
    AbstractSlotMultiview.flagPartition (aState codec st).nodes w v =
      childFlagPart st.nodes w v := by
  apply List.ext_getElem (by simp [AbstractSlotMultiview.flagPartition,
                              childFlagPart, aState,
    ProofBuilder.semiInterpretStateExtra, semi_nodes_length])
  intro i hi hi'
  have hil : i < st.nodes.length := by simpa [childFlagPart] using hi'
  have hb := semi_nodes_bang codec st i
  rw [getElem!_pos _ i (by simpa [semi_nodes_length] using hil),
      getElem!_pos _ i hil] at hb
  simp only [AbstractSlotMultiview.flagPartition, childFlagPart,
    Dafny.Seq.getElem_gen,
    Fin.getElem_fin, aState, ProofBuilder.semiInterpretStateExtra, hb]
  rcases st.nodes[i] <;> rfl

theorem flag_pcert_at {P : Type} (st : State P) (h : NodeID) (e : Nat)
    (v : ViewValue)
    (h1 : PI st) (h2 : HonestAt st h) (h3 : ¬ RetiredOf st.nodes[h]!.get!)
    (h4 : (e, v) ∈ flagsOf st.nodes[h]!.get!) :
    ∃ he : Dafny.IMap.Mem st.nodes[h]!.get! e,
      (Dafny.IMap.get st.nodes[h]!.get! e he).pcert.isSome = true ∧
      (Dafny.IMap.get st.nodes[h]!.get! e he).vproof.isSome = true := by
  obtain ⟨he, hcv⟩ := h4
  have hnr : ¬ (Dafny.IMap.get st.nodes[h]!.get! e he).retired = true :=
    fun hr => h3 ⟨e, he, hr⟩
  have hcf := h1.2.2.2.2.2.2 h e h2 he hnr (by rw [hcv]; rfl)
  rw [hcv] at hcf
  have hpc : (Dafny.IMap.get st.nodes[h]!.get! e he).pcert.isSome = true := by
    cases hq : (Dafny.IMap.get st.nodes[h]!.get! e he).pcert with
    | none => rw [hq] at hcf; cases hcf
    | some _ => rfl
  exact ⟨he, hpc, h1.2.2.2.2.1 h e h2 he hpc⟩

theorem query_new_clauses {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : HonestAt st id) :
    let apcall := interpretPrivateCall pcall0 codec
    let ast := aState codec st
    let anode := interpretNodeAt st.nodes[id]!.get!
    let iface := SlotMultiviewImplementation.interface codec evt qy
    AbstractSlotMultiview.PrivateCallPinned apcall ast id evt iface ∧
    AbstractSlotMultiview.CertifiedIsMajority apcall ast ∧
    (PI st ∧ anode.retired = false ∧ anode.flags ≠ ∅ →
        anode.vproof.isSome = true) ∧
    (PI st ∧ anode.retired = false →
      AbstractSlotMultiview.HighestCoversFlags apcall ast anode
        iface.highest) := by
  intro apcall ast anode iface
  refine
      ⟨pinned_at pcall0 cparams crypto codec st id evt qy h1 h2 h3, ?_, ?_, ?_⟩
  · intro w v hc
    obtain ⟨hm, hh⟩ := csend_majority_helper st w v h1 hc
    rw [hh] at hm
    rw [ast_seqHonest, ast_flag_part]
    exact hm
  · rintro ⟨hpi, hnr, hne⟩
    have hnr' : ¬ RetiredOf st.nodes[id]!.get! := by
      simpa [anode, interpretNodeAt] using hnr
    obtain ⟨⟨e, x⟩, hp⟩ := Set.nonempty_iff_ne_empty.2 hne
    obtain ⟨he, -, hv⟩ := flag_pcert_at st id e x hpi h3 hnr' hp
    exact ((vproofOf_is _).1).2 ⟨e, he, hv⟩
  · rintro ⟨hpi, hnr⟩ ⟨w, x⟩ bound ⟨hp, hb⟩
    have hnr' : ¬ RetiredOf st.nodes[id]!.get! := by
      simpa [anode, interpretNodeAt] using hnr
    obtain ⟨he, hpc, -⟩ := flag_pcert_at st id w x hpi h3 hnr' hp
    exact highest_covers pcall0 cparams crypto codec st id evt qy w bound h1 h2
        h3 hb ⟨he, hpc⟩

theorem flags_vproof_at {P : Type} (st : State P) (h : NodeID)
    (h1 : PI st) (h2 : HonestAt st h) :
    let anode := interpretNodeAt st.nodes[h]!.get!
    anode.retired = false ∧ anode.flags ≠ ∅ → anode.vproof.isSome = true := by
  intro anode
  rintro ⟨hnr, hne⟩
  have hnr' : ¬ RetiredOf st.nodes[h]!.get! := by
    simpa [anode, interpretNodeAt] using hnr
  obtain ⟨⟨e, x⟩, hp⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨he, -, hv⟩ := flag_pcert_at st h e x h1 h2 hnr' hp
  exact ((vproofOf_is _).1).2 ⟨e, he, hv⟩

theorem check_cert_extra {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (e : Nat) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : HonestAt st id)
    (h4 : PI st)
    (h5 : Dafny.IMap.Mem st.extra e)
    (h6 : (Dafny.IMap.get st.extra e h5).send.isSome = true) :
    let ast := aState codec st
    let v := (Dafny.IMap.get st.extra e h5).send.get!.1
    (∀ (h : NodeID) (node : AbstractSlotMultiview.Node) (y : ViewValue),
      HonestNode ast.nodes h node → (e, y) ∈ node.flags → y = v) ∧
    (AbstractSlotMultiview.NoneRetired ast →
      ∃ pf : ViewProof, (e, pf, v) ∈ ast.extra.pfs) := by
  intro ast v
  refine ⟨fun h node y hn hf => ?_, fun hnone => ?_⟩
  · obtain ⟨hl, hs, rfl⟩ := honestNode_iff_get!.1 hn
    simp only [ast, aState, ProofBuilder.semiInterpretStateExtra] at hl hs hf
    rw [semi_nodes_length] at hl
    rw [semi_nodes_bang] at hs hf
    rcases hm : st.nodes[h]! with _ | m
    · simp [hm] at hs
    · simp only [hm, Option.map_some, Option.get!_some, interpretNodeAt] at hf
      obtain ⟨hn, hcv⟩ := hf
      have := h4.1 h e ⟨hl, by rw [hm]; rfl⟩ h5
      simp only [hm, Option.get!_some] at this
      have hc := (this hn).2 (by rw [hcv]; rfl)
      rw [hcv] at hc
      exact hc.2
  · obtain ⟨⟨sv, sp⟩, hsend⟩ := Option.isSome_iff_exists.1 h6
    have hv : v = sv := by simp only [v, hsend, Option.get!_some]
    rw [hv]
    rw [AbstractSlotMultiview.noneRetired_iff] at hnone
    rcases sp with _ | pf
    ·
      obtain ⟨hk, hlen, -, hq⟩ :=
          epoch_query pcall0 cparams crypto codec st id evt qy e h1 h2
      obtain ⟨hk2, hlen2, hslot⟩ := epoch_nodes st e h1
      have hnr : AbstractEphemeralBroadcast.NoneRetiredNodes
          (epochSt st e hk).nodes := by
        rw [AbstractEphemeralBroadcast.noneRetiredNodes_iff]
        intro i ⟨hi, hsi⟩
        have hi' : i < st.nodes.length := by
          simpa [epochSt, ProofBuilder.nodesOverNat] using hi
        have hsl := hslot i hi'
        split at hsl
        next hsh =>
          obtain ⟨hn, hen⟩ := hsl
          simp only [epochSt] at hen ⊢
          rw [hen]
          simp only [Option.get!_some]
          intro hr
          have hai := hnone i ⟨by simpa [ast, aState,
                                   ProofBuilder.semiInterpretStateExtra,
              semi_nodes_length] using hi', by
            simp only [ast, aState, ProofBuilder.semiInterpretStateExtra]
            rw [semi_nodes_bang]; rcases hm : st.nodes[i]! with _ | m
            · rw [hm] at hsh; simp at hsh
            · rfl⟩
          apply hai
          simp only [ast, aState, ProofBuilder.semiInterpretStateExtra]
          rw [semi_nodes_bang]
          rcases hm : st.nodes[i]! with _ | m
          · rw [hm] at hsh; simp at hsh
          · simp only [Option.map_some, Option.get!_some, interpretNodeAt,
                decide_eq_true_eq]
            refine ⟨e, ?_, ?_⟩
            · simpa [hm] using hn
            · simp only [hm, Option.get!_some] at hr
              exact hr
        next hsh =>
          simp only [epochSt] at hsl hsi
          rw [hsl] at hsi; simp at hsi
      have hsph := (AbstractEphemeralBroadcast.sendProofHeld_iff _).1
        (hq.2.2.2.2.1 hnr)
      simp only [epochSt, hsend, Option.isSome_some,
        Option.get!_some, Option.isNone_none, and_self, true_implies] at hsph
      obtain ⟨h', hl', hs', hp', hv'⟩ := hsph
      have hl'' :
          h' < st.nodes.length := by simpa [ProofBuilder.nodesOverNat] using hl'
      have hsl := hslot h' hl''
      split at hsl
      next hsh =>
        obtain ⟨hn, hen⟩ := hsl
        simp only [epochSt] at hen
        rw [hen] at hp' hv'
        simp only [Option.get!_some] at hp' hv'
        obtain ⟨⟨pv, ppf⟩, hpr⟩ := Option.isSome_iff_exists.1 hp'
        rw [hpr] at hv'
        simp only [Option.get!_some] at hv'
        refine ⟨ppf, Or.inr ⟨h', ⟨hl'', hsh⟩, hn, Or.inr ?_⟩⟩
        rw [hpr, hv']
      next hsh =>
        simp only [epochSt] at hsl
        rw [hsl] at hs'
        simp at hs'
    · refine ⟨pf, Or.inl ⟨h5, hsend⟩⟩

theorem destEntered_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h5 : ¬ RetiringStep st tr) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ dest _ _ =>
      HonestAt st' dest ∧
      enteredOfNode st'.nodes[dest]!.get! =
        AbstractSlotMultiview.nextEntered (interpretPrivateCall pcall0 codec)
          (interpretPrivate st) (interpretNodeAt st.nodes[dest]!.get!)
            (aTr pcall0 cparams crypto codec st tr qy)
          (EnumeratedNetwork.transitionEvent crypto tr.base)
    | .global _ => True := by
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    dsimp only
    have h3' : HonestAt st dest := h3
    obtain ⟨hh', hmem, hnext⟩ :=
      node_map_next_early pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy dest h1 trivial h3'
    refine ⟨hh', ?_⟩
    have hde : (aTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).abs.entered = enteredOfNode
          (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
          qy).nodes[dest]!.get! := by
      simp only [aTr, interpretTransition, destEntered, hh', ↓reduceIte]
    have hb :
        (aTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy).base =
        .local_ dest ctx l := rfl
    simp only [AbstractSlotMultiview.nextEntered, hde, hb]
    ext e
    have hnret : ¬ RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy e :=
        fun hr => h5 hr.2
    obtain ⟨he, hn, -, k1, k2, k3, k4, k5⟩ :=
      epoch_step_vproof_early pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy e h1 h2 h3
    obtain ⟨hm', -, -⟩ := hmem e
    have hn' : Dafny.IMap.get
        (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).nodes[dest]!.get! e hm' =
          epochNodeNext pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, abs⟩ qy dest
            (Dafny.IMap.get st.nodes[dest]!.get! e hn) e he := by
      rw [Dafny.IMap.get_eq_get!, hnext e he, Dafny.IMap.get_eq_get!]
    simp only [Set.mem_union, interpretNodeAt, enteredOfNode, Set.mem_ofPred_eq]
    have hpers : EnteredAt st.nodes[dest]!.get! e →
        EnteredAt (simNext pcall0 cparams crypto codec
        st ⟨.local_ dest ctx l, abs⟩ qy).nodes[dest]!.get! e := by
      rintro ⟨hn0, hv⟩
      refine ⟨hm', ?_⟩
      rw [hn', k1 ⟨hv, hnret⟩]; exact hv
    constructor
    · intro h
      by_cases hold : EnteredAt st.nodes[dest]!.get! e
      · exact Or.inl hold
      · right
        refine ⟨h, ?_⟩
        obtain ⟨_, hv'⟩ := h
        rw [hn'] at hv'
        have hvn : (Dafny.IMap.get st.nodes[dest]!.get! e hn).vproof.isNone =
            true := by
          rcases hvv :
              (Dafny.IMap.get st.nodes[dest]!.get! e hn).vproof with _ | v
          · rfl
          · exact absurd ⟨hn, by rw [hvv]; rfl⟩ hold
        by_cases hpr : (match (generalizing := false)
            l with | .interrupt => True | _ => False) ∧
            (match (generalizing := false) ctx.interrupt () with
              | .propose _ _ => True | .noop => False) ∧ e = ctx.epoch
        · left
          obtain ⟨hl, hp, hep⟩ := hpr
          cases l with
          | interrupt => exact ⟨hp, hep.symm⟩
          | _ => exact absurd hl id
        · by_cases hms : (match (generalizing := false) l with
              | .message _ _ msg _ =>
                 (match (generalizing := false) codec.dec msg with
                | some m => m.1 = e | none => False)
              | _ => False)
          · right
            have k := k5 ⟨hms, hv', hvn⟩
            cases l with
            | message created src msg presigs => exact k
            | _ => exact absurd hms id
          · have := k2 ⟨hms, hpr, hnret⟩
            rw [this] at hv'
            rw [Option.isNone_iff_eq_none] at hvn
            rw [hvn] at hv'
            exact absurd hv' (by simp)
    · rintro (h | ⟨h, -⟩)
      · exact hpers h
      · exact h

theorem highest_checked {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (bound : Nat) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : HonestAt st id) :
    (let h := SlotMultiviewImplementation.highestHelper qy bound
     h.isSome = true → h.get!.1 ≤ bound ∧
      (privCertAt pcall0 codec (interpretPrivate st) h.get!.1 h.get!.2.1
        h.get!.2.2).isSome = true) ∧
    (let c := SlotMultiviewImplementation.commitCertHelper qy bound
     c.isSome = true → c.get!.1 ≤ bound ∧
      (privCertAt pcall0 codec (interpretPrivate st) c.get!.1 1
          c.get!.2).isSome = true) := by
  have hf : ∀ b, (((qy.fn b).getCommitCertificate ()).isSome = true →
      (privCertAt pcall0 codec (interpretPrivate st) b 1
        ((qy.fn b).getCommitCertificate ()).get!.1).isSome = true) ∧
      (((qy.fn b).getPrepareCertificate ()).isSome = true →
      (privCertAt pcall0 codec (interpretPrivate st) b 0
        ((qy.fn b).getPrepareCertificate ()).get!.1).isSome = true) := by
    intro b
    obtain ⟨hn, hc, hp, hpp, hcc⟩ :=
      epoch_query_node pcall0 cparams crypto codec st id evt qy b h1 h2 h3
    rw [hc, hp]
    exact ⟨fun hs => by rw [hcc hs]; rfl, fun hs => by rw [hpp hs]; rfl⟩
  clear h1 h2 h3
  induction bound with
  | zero =>
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [SlotMultiviewImplementation.highestHelper] at hs ⊢
      split_ifs at hs ⊢ with hc hp
      · exact ⟨le_refl _, (hf 0).1 hc⟩
      · exact ⟨le_refl _, (hf 0).2 hp⟩
      · simp at hs
      · rename_i hne; exact absurd rfl hne
    · rw [SlotMultiviewImplementation.commitCertHelper] at hs ⊢
      split_ifs at hs ⊢ with hc
      · exact ⟨le_refl _, (hf 0).1 hc⟩
      · simp at hs
      · rename_i hne; exact absurd rfl hne
  | succ b ih =>
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [SlotMultiviewImplementation.highestHelper] at hs ⊢
      split_ifs at hs ⊢ with hc hp
      · exact ⟨le_refl _, (hf _).1 hc⟩
      · exact ⟨le_refl _, (hf _).2 hp⟩
      · simp at hs
      · simp only [Nat.add_sub_cancel] at hs ⊢
        obtain ⟨a, b'⟩ := ih.1 hs
        exact ⟨by omega, b'⟩
    · rw [SlotMultiviewImplementation.commitCertHelper] at hs ⊢
      split_ifs at hs ⊢ with hc
      · exact ⟨le_refl _, (hf _).1 hc⟩
      · simp at hs
      · simp only [Nat.add_sub_cancel] at hs ⊢
        obtain ⟨a, b'⟩ := ih.2 hs
        exact ⟨by omega, b'⟩

theorem commitCert_mono (qy : Query) (b b' : Nat) (h1 : b ≤ b')
    (h2 : (SlotMultiviewImplementation.commitCertHelper qy b).isSome = true) :
    (SlotMultiviewImplementation.commitCertHelper qy b').isSome = true := by
  induction b' with
  | zero =>
    have : b = 0 := by omega
    subst this; exact h2
  | succ b' ih =>
    rcases Nat.lt_or_eq_of_le h1 with hl | hl
    · rw [SlotMultiviewImplementation.commitCertHelper]
      by_cases hc : ((qy.fn (b' + 1)).getCommitCertificate ()).isSome = true
      · simp [hc]
      · simp only [hc, ↓reduceIte, Bool.false_eq_true,
          Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel]
        exact ih (by omega)
    · subst hl; exact h2

theorem highest_entered {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (bound : Nat) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : HonestAt st id) (hpi : PI st)
    (h4 : (SlotMultiviewImplementation.highestHelper qy bound).isSome = true) :
    (SlotMultiviewImplementation.highestHelper qy bound).get!.1 ∈
      enteredOfNode st.nodes[id]!.get! := by
  have hf : ∀ b, ((qy.fn b).getCommitCertificate ()).isSome = true ∨
      ((qy.fn b).getPrepareCertificate ()).isSome = true →
      b ∈ enteredOfNode st.nodes[id]!.get! := by
    intro b hb
    obtain ⟨hn, hc, hp, -, -⟩ :=
      epoch_query_node pcall0 cparams crypto codec st id evt qy b h1 h2 h3
    rw [hc, hp] at hb
    refine ⟨hn, ?_⟩
    rcases hb with hb | hb
    · exact hpi.2.2.2.1 id b h3 hn hb
    · exact hpi.2.2.2.2.1 id b h3 hn hb
  clear h1 h2
  induction bound with
  | zero =>
    rw [SlotMultiviewImplementation.highestHelper] at h4 ⊢
    split_ifs at h4 ⊢ with hc hp
    · exact hf 0 (Or.inl hc)
    · exact hf 0 (Or.inr hp)
    · simp at h4
    · rename_i hne; exact absurd rfl hne
  | succ b ih =>
    rw [SlotMultiviewImplementation.highestHelper] at h4 ⊢
    split_ifs at h4 ⊢ with hc hp
    · exact hf _ (Or.inl hc)
    · exact hf _ (Or.inr hp)
    · simp at h4
    · simp only [Nat.add_sub_cancel] at h4 ⊢
      exact ih h4

theorem query_r3_clauses {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : HonestAt st id) :
    let apcall := interpretPrivateCall pcall0 codec
    let ast := aState codec st
    let anode := interpretNodeAt st.nodes[id]!.get!
    let iface := SlotMultiviewImplementation.interface codec evt qy
    AbstractSlotMultiview.HighestChecks apcall ast iface.highest ∧
    AbstractSlotMultiview.CommitCertMonotone iface.commitCert ∧
    AbstractSlotMultiview.CommitCertChecks apcall ast iface.commitCert ∧
    (PI st → AbstractSlotMultiview.CommitCertHeld anode iface.commitCert ∧
      AbstractSlotMultiview.HighestEntered anode iface.highest ∧
      AbstractSlotMultiview.SentIsCertified apcall ast) := by
  intro apcall ast anode iface
  have hc := highest_checked pcall0 cparams crypto codec st id evt qy
  refine ⟨fun b hb => (hc b h1 h2 h3).1 hb, fun b b' ⟨hbb, hb⟩ =>
    commitCert_mono qy b b' hbb hb, fun b hb => (hc b h1 h2 h3).2 hb, fun hpi =>
      ⟨fun hcc => ?_, fun b hb => highest_entered pcall0 cparams crypto codec st
        id evt qy b h1 h2 h3 hpi hb, fun e ⟨hse, hce⟩ => ?_⟩⟩
  · obtain ⟨-, hex⟩ := ccertOf_is st.nodes[id]!.get!
    obtain ⟨e, ⟨hn, hcn⟩, -⟩ := hex hcc
    have hv := hpi.2.2.2.1 id e h3 hn hcn
    refine ⟨e, ⟨hn, hv⟩, ?_⟩
    obtain ⟨hn', hgc, -⟩ :=
        epoch_query_node pcall0 cparams crypto codec st id evt qy e h1 h2 h3
    show (SlotMultiviewImplementation.commitCertHelper qy e).isSome = true
    rw [SlotMultiviewImplementation.commitCertHelper]
    have : ((qy.fn e).getCommitCertificate ()).isSome =
        true := by rw [hgc]; exact hcn
    simp [this]
  · change (sentOf st e).isSome = true at hse
    change (csend (interpretPrivate st) e).isSome = true at hce
    show csend (interpretPrivate st) e = some (sentOf st e).get!
    unfold sentOf at hse ⊢
    split at hse
    next hm =>
      split at hse
      next hls =>
        simp only [hm, dite_true, hls]
        exact (csend_is_proposal st e hm hpi.1 hce).2
      · simp at hse
    · simp at hse

theorem query_flag_clauses {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : HonestAt st id)
    (h4 : PI st) :
    let ast := aState codec st
    AbstractSlotMultiview.DecidedFlagged ast ∧
    AbstractSlotMultiview.FlagsSent ast ∧
    AbstractSlotMultiview.FlagsHeld ast ∧
    AbstractSlotMultiview.FlagsProposed ast := by
  intro ast
  have hflag : ∀ (h : NodeID) (f : Nat × ViewValue),
      h < ast.nodes.length ∧ ast.nodes[h]!.isSome = true ∧
        f ∈ ast.nodes[h]!.get!.flags →
      ∃ he : Dafny.IMap.Mem st.extra f.1,
        (Dafny.IMap.get st.extra f.1 he).send.isSome = true ∧
        f.2 = (Dafny.IMap.get st.extra f.1 he).send.get!.1 := by
    rintro h ⟨e, y⟩ ⟨hl, hs, hf⟩
    simp only [ast, aState, ProofBuilder.semiInterpretStateExtra] at hl hs hf
    rw [semi_nodes_length] at hl
    rw [semi_nodes_bang] at hs hf
    rcases hm : st.nodes[h]! with _ | m
    · simp [hm] at hs
    · simp only [hm, Option.map_some, Option.get!_some, interpretNodeAt] at hf
      obtain ⟨hn, hcv⟩ := hf
      have := h4.1 h e ⟨hl, by rw [hm]; rfl⟩ (h1.1 e)
      simp only [hm, Option.get!_some] at this
      obtain ⟨hse, hpv⟩ := (this hn).2 (by rw [hcv]; rfl)
      rw [hcv] at hpv
      exact ⟨h1.1 e, hse, hpv⟩
  refine ⟨fun hd => ?_,
    (AbstractSlotMultiview.flagsSent_iff _).2 fun h f ⟨hl, hs, hf, hlh, hlr⟩ =>
      ?_,
    (AbstractSlotMultiview.flagsHeld_iff _).2 fun hnone h f ⟨hl, hs, hf⟩ => ?_,
    (AbstractSlotMultiview.flagsProposed_iff _).2 fun h f ⟨hl, hs, hf⟩ => ?_⟩
  · change (decidedOf (interpretPrivate st)).isSome = true at hd
    have hdep : (depOf (interpretPrivate st)).isSome = true := by
      unfold decidedOf at hd
      dsimp only at hd
      split at hd
      · assumption
      · simp at hd
    obtain ⟨-, hdc⟩ := depOf_is (interpretPrivate st)
    obtain ⟨hcw, -⟩ := hdc hdep
    set w := (depOf (interpretPrivate st)).get!
    have hdw : decidedOf (interpretPrivate st) =
        csend (interpretPrivate st) w := by
      simp only [decidedOf, hdep, ↓reduceIte]; rfl
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hcw
    obtain ⟨hm, hh⟩ := csend_majority_helper st w x h1 hx
    refine ⟨w, ?_⟩
    show Quorum.majority (Partition.count
      (AbstractSlotMultiview.seqHonest (aState codec st).nodes))
      (Partition.count
        (AbstractSlotMultiview.flagPartition (aState codec st).nodes w
        (decidedOf (interpretPrivate st)).get!)) = true
    rw [ast_seqHonest, ast_flag_part, hdw, hx, ← hh]
    exact hm
  · obtain ⟨he, hse, hv⟩ := hflag h f ⟨hl, hs, hf⟩
    have hlo := (leaderHonest_ast codec st f.1).1 hlh
    have hnr : ¬ RoundLeaderRetired st f.1 :=
      fun hr => hlr (leaderRetired_is codec st f.1 h1 hr)
    have hrl : RoundLeaderOk st f.1 := ⟨hlo, hnr⟩
    show (sentOf st f.1).isSome = true ∧ (sentOf st f.1).get! = f.2
    simp only [sentOf, he, dite_true, hrl, hse, and_self, ite_true,
      Option.isSome_some, Option.get!_some, true_and]
    exact hv.symm
  · obtain ⟨he, hse, hv⟩ := hflag h f ⟨hl, hs, hf⟩
    obtain ⟨-, hpf⟩ :=
      check_cert_extra pcall0 cparams crypto codec st id evt qy f.1 h1
        h2 h3 h4 he hse
    rw [hv]
    exact hpf hnone
  · obtain ⟨he, hse, hv⟩ := hflag h f ⟨hl, hs, hf⟩
    show f ∈ propsOf st.extra
    exact ⟨he, hse, hv.symm⟩

theorem check_cert_send {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h4 : PI st)
    (e kind : Nat) (cert : ValueCertificate)
    (h5 : (SlotMultiviewImplementation.checkCertAt qy e kind cert ()).isSome =
        true) :
    let v := (SlotMultiviewImplementation.checkCertAt qy e kind cert ()).get!
    (Dafny.IMap.get st.extra e (h1.1 e)).send.isSome = true ∧
    v = (Dafny.IMap.get st.extra e (h1.1 e)).send.get!.1 ∧
    (kind = 1 → csend (interpretPrivate st) e = some v) := by
  intro v
  obtain ⟨h, -, -, hq⟩ :=
      epoch_query pcall0 cparams crypto codec st id evt qy e h1 h2
  have hps := hq.2.2.1 cert
  have hcs := hq.2.2.2.1 cert
  simp only [epochSt] at hps hcs
  have hsendv : ∀ o : Option ViewValue, o.isSome = true →
      o = (if (Dafny.IMap.get st.extra e h).send.isSome = true then
        some (Dafny.IMap.get st.extra e h).send.get!.1 else none) →
      (Dafny.IMap.get st.extra e h).send.isSome = true ∧
        o.get! = (Dafny.IMap.get st.extra e h).send.get!.1 := by
    intro o ho hoe
    split at hoe
    · rename_i hs; subst hoe; exact ⟨hs, rfl⟩
    · subst hoe; simp at ho
  simp only [v, SlotMultiviewImplementation.checkCertAt] at h5 ⊢
  split at h5
  next hk =>
    simp only [hk, ↓reduceIte] at h5 ⊢
    obtain ⟨-, hc⟩ := hps h5
    obtain ⟨hs, hv⟩ := hsendv _ h5 hc
    exact ⟨hs, hv, fun h1' => absurd h1' (by omega)⟩
  next hk =>
    simp only [hk, ↓reduceIte] at h5 ⊢
    obtain ⟨-, hc⟩ := hcs h5
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨hs, hv⟩ := hsendv _ h5 hc1
    refine ⟨hs, hv, fun _ => ?_⟩
    have : csend (interpretPrivate st) e =
        AbstractEphemeralBroadcast.computeCommitSend
          (ProofBuilder.nodesOverNat st.nodes e) := rfl
    rw [this, hc2]
    exact (Option.some_get! _ h5).symm

theorem query_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option SlotMultiviewAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query) :
    let spec := AbstractEphemeralBroadcast.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let vx := ProofBuilder.treeOverNatVertex SlotMultiviewImplementation.pp spec
    let avx := AbstractSlotMultiview.spec (Private := Private P)
      (Message := Message M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsQueryAt
      crypto codec (Invar pcall0) (vx.Qyp crypto codec pcall0)
        (avx.Qyp crypto codec (interpretPrivateCall pcall0))
      interpretExtra interpretNode SlotMultiviewImplementation.interface st
        id evt qy := by
  intro spec vx avx
  let cparams := ProofBuilder.mapParams Function_.identity aparams
  rintro ⟨⟨h1, h4⟩, h2⟩
  change InvarAt st at h1
  change
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
      st id evt qy at h2
  show AbstractSlotMultiview.QueryValid ((interpretPrivateCall pcall0) codec)
    codec (aState codec st) id evt
      (SlotMultiviewImplementation.interface codec evt qy)
  unfold AbstractSlotMultiview.QueryValid
  rw [ifHonest_eq_ite_get!]
  split
  next hid =>
    obtain ⟨hl, hs⟩ := hid
    have hlen : (aState codec st).nodes.length = st.nodes.length :=
        semi_nodes_length codec st
    have hb :
        (aState codec st).nodes[id]! = st.nodes[id]!.map interpretNodeAt :=
      semi_nodes_bang codec st id
    rcases hm : st.nodes[id]! with _ | m
    · rw [hb, hm] at hs; simp at hs
    have h3 : HonestAt st id := ⟨hlen ▸ hl, by rw [hm]; rfl⟩
    have hnode : (aState codec st).nodes[id]!.get! =
        interpretNodeAt st.nodes[id]!.get! := by rw [hb, hm]; rfl
    rw [hnode]
    obtain ⟨n1, n2, n3, n4⟩ :=
        query_new_clauses pcall0 cparams crypto codec st id evt qy h1 h2 h3
    obtain ⟨r1, r2, r3, r4⟩ :=
        query_r3_clauses pcall0 cparams crypto codec st id evt qy h1 h2 h3
    have hret : ¬ (interpretNodeAt st.nodes[id]!.get!).retired = true →
        (interpretNodeAt st.nodes[id]!.get!).retired = false := by simp
    refine ⟨n1, n2, fun ⟨hr, hf⟩ => n3 ⟨h4, hret hr, hf⟩,
      fun hr => n4 ⟨h4, hret hr⟩, r1, r2, r3, r4 h4, ?_⟩
    obtain ⟨c1, c2⟩ := certified_facts st h1 h4
    obtain ⟨f1, f2, f3, f4⟩ :=
      query_flag_clauses pcall0 cparams crypto codec st id evt qy h1 h2 h3 h4
    refine ⟨(AbstractSlotMultiview.certificateIsDecision_iff _ _).2 ?_, c2, c1, f1, f2, f3, f4, ?_, ?_,
      fun hnr checks => nowCommit_at pcall0 cparams crypto codec st id evt qy
        checks h1 h2 h3 h4
        (by
          rw [hm] at hnr ⊢; intro hr; apply hnr
          simp only [interpretNodeAt, Option.get!_some]
              at hr ⊢; exact decide_eq_true hr)⟩
    ·
      rintro ⟨-, -, hcc⟩
      rw [hnode] at hcc ⊢
      obtain ⟨-, hex⟩ := ccertOf_is st.nodes[id]!.get!
      obtain ⟨e, ⟨hn, hcn⟩, hce⟩ := hex hcc
      have hcs := h4.2.1 id e h3 hn hcn
      have hd := decided_is_csend (interpretPrivate st) e h4.2.2.1
          (by rw [hcs]; rfl)
      show (decidedOf (interpretPrivate st)).isSome = true ∧
        (ccertOf st.nodes[id]!.get!).get! =
          (decidedOf (interpretPrivate st)).get!
      rw [hd, hcs, hce]
      refine ⟨rfl, ?_⟩
      simp only [Option.get!_some]
      unfold Dafny.IMap.get
      rw [@Option.get_eq_get! _ _ (st.nodes[id]!.get! e) hn]
    ·
      intro h n hn ⟨hr', hf'⟩
      obtain ⟨hl', hs', rfl⟩ := honestNode_iff_get!.1 hn
      have hl'' : h < st.nodes.length := hlen ▸ hl'
      have hbh :
          (aState codec st).nodes[h]! = st.nodes[h]!.map interpretNodeAt :=
        semi_nodes_bang codec st h
      rcases hmh : st.nodes[h]! with _ | mh
      · rw [hbh, hmh] at hs'; simp at hs'
      have hh : HonestAt st h := ⟨hl'', by rw [hmh]; rfl⟩
      have hnh : (aState codec st).nodes[h]!.get! =
          interpretNodeAt st.nodes[h]!.get! := by rw [hbh, hmh]; rfl
      rw [hnh] at hr' hf' ⊢
      exact flags_vproof_at st h h4 hh ⟨by simpa using hr', hf'⟩
    ·
      intro e kind cert hck
      have hck' :
          (SlotMultiviewImplementation.checkCertAt qy e kind cert ()).isSome =
          true := hck
      obtain ⟨hse, hv, hk1⟩ :=
        check_cert_send pcall0 cparams crypto codec st id evt qy h1 h2 h4
          e kind cert hck'
      obtain ⟨x1, x2⟩ :=
        check_cert_extra pcall0 cparams crypto codec st id evt qy e h1 h2 h3
          h4 (h1.1 e) hse
      have hv' :
          ((SlotMultiviewImplementation.interface codec evt qy).checkCert e kind
          cert ()).get! = (Dafny.IMap.get st.extra e (h1.1 e)).send.get!.1 := hv
      dsimp only
      rw [hv']
      rw [hv] at hk1
      exact
        ⟨hk1, fun hvs => ⟨e, h1.1 e, hse, (Option.some_get! _ hvs).symm⟩, x1,
        x2, ⟨h1.1 e, hse, rfl⟩⟩
  · trivial

end SlotMultiviewRestriction
