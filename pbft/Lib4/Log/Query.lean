import Lib4.Log.State

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

attribute [-simp] List.getElem!_eq_getElem?_getD

namespace LogRestriction

theorem slot_query {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (key : SeqNum) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    ∃ hk : Dafny.IMap.Mem st.extra key, Dafny.IMap.Mem st.nodes[id]!.get! key ∧
      (slotSt st key hk).nodes.length = st.nodes.length ∧
      (slotSt st key hk).nodes[id]! = some (st.nodes[id]!.get! key).get! ∧
      AbstractSlotMultiview.QueryValid (pcall0 (JoinProgram.codecAt codec key))
        (JoinProgram.codecAt codec key) (slotSt st key hk) id
        (JoinProgram.eventFor key codec.dec evt) (qy.fn key) := by
  obtain ⟨hl, hs⟩ := h3
  obtain ⟨hk, hq⟩ := h2 key
  have hm : Dafny.IMap.Mem st.nodes[id]!.get! key := h1.2.1 id key ⟨hl, hs⟩
  refine ⟨hk, hm, ?_, ?_, hq⟩
  · simp [slotSt, ProofBuilder.nodesOverNat]
  · show (ProofBuilder.nodesOverNat st.nodes key)[id]! = _
    rw [nodesOverNat_get st.nodes key id hl]
    simp only [hs, hm, and_self, ↓reduceIte]

theorem slot_nowCommit_facts {P M : Type} (codec : Codec.Bytes M)
    (pcall : AbstractSlotMultiview.PrivateCall P)
    (st : AbstractSlotMultiview.State P) (id : NodeID)
    (evt : Event) (nowCommit : Option ViewValue)
    (checks : SlotMultiviewAPI.Checks)
    (h1 : AbstractSlotMultiview.NowCommitOkAt codec pcall st id evt
        nowCommit checks) : (nowCommit.isSome = true →
      match evt with
      | .message msg sigs =>
        pcall.commit checks st.extra.priv id msg sigs = some nowCommit.get! ∧
        AbstractSlotMultiview.CheckViewProof pcall checks st.extra.priv id evt ∧
        (nowCommit.get!.isSome = true → nowCommit.get!.get! ∈ st.extra.vals) ∧
        st.extra.decided = some nowCommit.get!
      | _ => False) ∧
    (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
        st.nodes[id]!.get!.ccert.isNone = true ∧
        AbstractSlotMultiview.CommitReceiveTransitionOk codec pcall
          st.extra.priv id evt checks →
      nowCommit.isSome = true) := by
  obtain ⟨a1, a2, a3, a4⟩ := h1
  refine ⟨fun hs => ?_, fun ⟨hl, hs, hc, hcrt⟩ =>
    a4 _ (honestNode_iff_get!.2 ⟨hl, hs, rfl⟩) ⟨hc, hcrt⟩⟩
  have b1 := a1 hs
  have b2 := a2
  cases evt with
  | message msg sigs => exact ⟨b1.1, b1.2, fun hv => b2 ⟨hs, hv⟩, a3 hs⟩
  | interrupt => exact b1
  | timeout _ => exact b1

theorem slotSt_extra {P : Type} (st : State P) (key : SeqNum)
    (hk : Dafny.IMap.Mem st.extra key) : st.extra key =
      some (slotSt st key hk).extra :=
  Dafny.IMap.get_eq _ _ hk

theorem ast_nodes_length {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) :
    (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).nodes.length = st.nodes.length := by
  simp [ProofBuilder.semiInterpretStateExtra, ProofBuilder.semiInterpretNodes]

theorem ast_is_some {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (h : Nat) (hl : h < st.nodes.length) :
    (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).nodes[h]!.isSome = st.nodes[h]!.isSome := by
  rw [ast_nodes_get codec st h hl]
  by_cases hs : st.nodes[h]!.isSome = true
  · simp only [hs, ↓reduceIte, Option.isSome_some]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]

theorem ast_flags {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (h : Nat)
    (hl : h < st.nodes.length) (hs : st.nodes[h]!.isSome = true)
    (num : SeqNum) (e : Nat) (y : ViewValue) : (num, e, y) ∈
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).nodes[h]!.get!.flags ↔ Dafny.IMap.Mem st.nodes[h]!.get! num ∧
        (e, y) ∈ (st.nodes[h]!.get! num).get!.flags := by
  rw [ast_nodes_get codec st h hl]
  simp only [hs, ↓reduceIte, Option.get!_some]
  constructor
  · rintro ⟨n0, p, ⟨hm, hp⟩, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    exact ⟨hm, hp⟩
  · rintro ⟨hm, hp⟩
    exact ⟨num, (e, y), ⟨hm, hp⟩, rfl⟩

theorem slotNode_at {P : Type} (st : State P) (num : SeqNum)
    (h : Nat) (hk : Dafny.IMap.Mem st.extra num) (hl : h < st.nodes.length)
    (hs : st.nodes[h]!.isSome = true)
    (hm : Dafny.IMap.Mem st.nodes[h]!.get! num) :
    (slotSt st num hk).nodes[h]! = some (st.nodes[h]!.get! num).get! := by
  show (ProofBuilder.nodesOverNat st.nodes num)[h]! = _
  rw [nodesOverNat_get st.nodes num h hl]
  simp only [hs, hm, and_self, ↓reduceIte]

theorem slot_is_some {P : Type} (st : State P) (key : SeqNum) (l : Nat)
    (hN : SlotsInNodes st.nodes) (hl : l < st.nodes.length) :
    (ProofBuilder.nodesOverNat st.nodes key)[l]!.isSome =
      st.nodes[l]!.isSome := by
  rw [nodesOverNat_get st.nodes key l hl]
  by_cases hs : st.nodes[l]!.isSome = true
  · have hm := hN l key ⟨hl, hs⟩
    simp only [hs, hm, and_self, ↓reduceIte, Option.isSome_some]
  · simp [hs]

theorem ast_retired {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (h : Nat)
    (hl : h < st.nodes.length) (hs : st.nodes[h]!.isSome = true)
    (num : SeqNum) : num ∈
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).nodes[h]!.get!.retired ↔ Dafny.IMap.Mem st.nodes[h]!.get! num ∧
        (st.nodes[h]!.get! num).get!.retired = true := by
  rw [ast_nodes_get codec st h hl]
  simp only [hs, ↓reduceIte, Option.get!_some]
  rfl

theorem retired_match_t {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (key : SeqNum) (h1 : InvarAt st) :
    ∃ hk : Dafny.IMap.Mem st.extra key, (AbstractLog.NoneRetired
          (ProofBuilder.semiInterpretStateExtra codec interpretExtra
              interpretNode st) key ↔
        AbstractSlotMultiview.NoneRetired (slotSt st key hk)) := by
  have hk := h1.1 key
  have hN := h1.2.1
  refine ⟨hk, ?_⟩
  rw [AbstractLog.noneRetired_iff, AbstractSlotMultiview.noneRetired_iff]
  refine ⟨fun H h ⟨hl, hs⟩ => ?_, fun H h ⟨hl, hs⟩ => ?_⟩
  · have hl' : h < st.nodes.length := by
      simpa [slotSt, ProofBuilder.nodesOverNat] using hl
    have hs' : st.nodes[h]!.isSome = true := by
      rw [← slot_is_some st key h hN hl']; exact hs
    have hm := hN h key ⟨hl', hs'⟩
    rw [slotNode_at st key h hk hl' hs' hm]
    simp only [Option.get!_some]
    intro hr
    exact H h
      ⟨by rw [ast_nodes_length]; exact hl', by
           rw [ast_is_some codec st h hl']; exact hs'⟩
      ((ast_retired codec st h hl' hs' key).2 ⟨hm, hr⟩)
  · rw [ast_nodes_length] at hl
    rw [ast_is_some codec st h hl] at hs
    intro hr
    rw [ast_retired codec st h hl hs] at hr
    obtain ⟨hm, hr⟩ := hr
    apply H h ⟨by simpa [slotSt, ProofBuilder.nodesOverNat] using hl, by
      show (ProofBuilder.nodesOverNat st.nodes key)[h]!.isSome = true
      rw [slot_is_some st key h hN hl]; exact hs⟩
    rw [slotNode_at st key h hk hl hs hm]
    exact hr

theorem nowCommit_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    AbstractLog.NowCommitOkAt codec (interpretPrivateCall pcall0 codec) ast id
      evt
      ((LogImplementation.interface codec evt qy).nowCommit u c m) u c m := by
  intro ast
  obtain ⟨hl, hs⟩ := h3
  have hpriv : ast.extra.priv = st.extra := rfl
  have hvals : ast.extra.vals = valsOf st.extra := propVals_propsOf st.extra
  have hlog : ast.extra.log = logOf st.extra := rfl
  have hnode : ast.nodes[id]! = some (interpretNodeAt st.nodes[id]!.get!) := by
    rw [ast_nodes_get codec st id hl]; simp only [hs, ↓reduceIte]
  change AbstractLog.NowCommitOkAt codec (interpretPrivateCall pcall0 codec) ast
    id evt (LogImplementation.nowCommitHelper codec evt qy u c m) u c m
  rw [AbstractLog.nowCommitOkAt_iff]
  dsimp only
  rw [hpriv, hvals, hlog]
  cases evt with
  | interrupt => simp [LogImplementation.nowCommitHelper, AbstractLog.commitAt]
  | timeout t => simp [LogImplementation.nowCommitHelper, AbstractLog.commitAt]
  | message msg sigs =>
    cases hd : codec.dec msg with
    | none =>
      simp [LogImplementation.nowCommitHelper, AbstractLog.commitAt,
        interpretPrivateCall, privateCommit, slotCommit, hd]
    | some v =>
      obtain ⟨k, mm⟩ := v
      obtain ⟨hk, hm, hlk, hnk, hq⟩ :=
        slot_query pcall0 cparams crypto codec st id (.message msg sigs) qy
          k h1 h2 ⟨hl, hs⟩
      have hev : JoinProgram.eventFor k codec.dec (.message msg sigs) =
          .message msg sigs := by simp [JoinProgram.eventFor, hd]
      rw [hev] at hq
      have hc : id < (slotSt st k hk).nodes.length ∧
          (slotSt st k hk).nodes[id]!.isSome = true :=
        ⟨by rw [hlk]; exact hl, by rw [hnk]; rfl⟩
      unfold AbstractSlotMultiview.QueryValid at hq
      rw [ifHonest_eq_ite_get!] at hq
      simp only [hc, and_self, ↓reduceIte] at hq
      have he := slotSt_extra st k hk
      have hslot : (interpretPrivateCall pcall0 codec).slotx msg = some k := by
        simp [interpretPrivateCall, privateSlotOf, hd]
      have hnow0 :
          LogImplementation.nowCommitHelper codec (.message msg sigs) qy u c m =
          if
            ((qy.fn k).nowCommit (LogImplementation.checks k u c m)).isSome then
            some (k,
                ((qy.fn k).nowCommit (LogImplementation.checks k u c m)).get!)
                else none := by
        simp [LogImplementation.nowCommitHelper, hd]
      refine ⟨fun hs1 => ?_, fun hnr => ?_⟩
      · show (interpretPrivateCall pcall0 codec).slotx msg = some _
        rw [hslot]
        rw [hnow0] at hs1 ⊢
        by_cases hsn :
            ((qy.fn k).nowCommit (LogImplementation.checks k u c m)).isSome =
            true
        · simp [hsn]
        · simp [hsn] at hs1
      have hnret : ¬ (slotSt st k hk).nodes[id]!.get!.retired = true := by
        rw [hnk]
        intro hr
        apply hnr
        refine
            ⟨by rw [ast_nodes_length]; exact hl, by
                 rw [ast_is_some codec st id hl]; exact hs, ?_⟩
        show ((interpretPrivateCall pcall0 codec).slotx msg).isSome = true ∧
          ((interpretPrivateCall pcall0 codec).slotx msg).get! ∈
            ast.nodes[id]!.get!.retired
        rw [hslot, hnode]
        exact ⟨rfl, hm, hr⟩
      have hnc := hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hnret
        (LogImplementation.checks k u c m)
      have hf := slot_nowCommit_facts _ _ _ _ _ _ _ hnc
      have hf1 :
          ((qy.fn k).nowCommit (LogImplementation.checks k u c m)).isSome =
          true → (pcall0 (JoinProgram.codecAt codec k)).commit
              (LogImplementation.checks k u c m)
              (slotSt st k hk).extra.priv id msg sigs =
            some ((qy.fn k).nowCommit (LogImplementation.checks k u c m)).get! ∧
          AbstractSlotMultiview.CheckViewProof
            (pcall0 (JoinProgram.codecAt codec k))
            (LogImplementation.checks k u c m) (slotSt st k hk).extra.priv id
              (.message msg sigs) ∧
          (((qy.fn k).nowCommit
            (LogImplementation.checks k u c m)).get!.isSome = true →
            ((qy.fn k).nowCommit (LogImplementation.checks k u c m)).get!.get! ∈
              (slotSt st k hk).extra.vals) ∧
          (slotSt st k hk).extra.decided = some
              ((qy.fn k).nowCommit (LogImplementation.checks k u c m)).get! :=
        fun h => hf.1 h
      have hf2 := hf.2
      clear hf hnc hq
      generalize hpc : pcall0 (JoinProgram.codecAt codec k) = pcall at hf1 hf2
      generalize hsnc : (qy.fn k).nowCommit (LogImplementation.checks k u c m) =
          snc at hf1 hf2
      have hnow :
          LogImplementation.nowCommitHelper codec (.message msg sigs) qy u c m =
          if snc.isSome then some (k, snc.get!) else none := by
        simp [LogImplementation.nowCommitHelper, hd, hsnc]
      have hres :
          AbstractLog.commitAt (interpretPrivateCall pcall0 codec) st.extra id
          (.message msg sigs) u c m =
          if (pcall.commit (LogImplementation.checks k u c m)
              (slotSt st k hk).extra.priv id msg sigs).isSome = true ∧
            AbstractSlotMultiview.CheckViewProof pcall
              (LogImplementation.checks k u c m)
              (slotSt st k hk).extra.priv id (.message msg sigs) then
            some (k, (pcall.commit (LogImplementation.checks k u c m)
              (slotSt st k hk).extra.priv id msg sigs).get!)
          else none := by
        simp only [AbstractLog.commitAt, interpretPrivateCall, privateCommit,
          slotCommit, hd, he, hpc]
        rfl
      rw [hnow, hres]
      by_cases hsn : snc.isSome = true
      · obtain ⟨hcm, hcvp, hval, hdec⟩ := hf1 hsn
        simp only [hsn, ↓reduceIte, hcm, Option.isSome_some, hcvp, and_self,
          Option.get!_some, true_implies, hd, Option.isSome_some, true_and]
        refine ⟨fun hv => ⟨k, ?_⟩, ?_, ?_⟩
        · show match st.extra k with | some e => _ ∈ e.vals | none => False
          rw [he]; exact hval hv
        · simp [logOf, he, hdec]
        · simp
      · simp only [hsn, Bool.false_eq_true, ↓reduceIte,
          Option.isSome_none, false_implies, false_and, true_and, imp_false]
        rintro ⟨hl', hs', hr, hnd⟩
        apply hsn
        by_cases hcond : (pcall.commit (LogImplementation.checks k u c m)
            (slotSt st k hk).extra.priv id msg sigs).isSome = true ∧
            AbstractSlotMultiview.CheckViewProof pcall
              (LogImplementation.checks k u c m)
              (slotSt st k hk).extra.priv id (.message msg sigs)
        · simp only [hcond, and_self, ↓reduceIte, Option.get!_some] at hnd
          rw [hnode] at hnd
          have hnd' : ¬ (Dafny.IMap.Mem st.nodes[id]!.get! k ∧
              ((st.nodes[id]!.get! k).get!.ccert.isSome = true)) := hnd
          apply hf2
          refine ⟨hc.1, hc.2, ?_, ?_⟩
          · rw [hnk]
            simp only [Option.get!_some, Option.isNone_iff_eq_none]
            cases hcc : (st.nodes[id]!.get! k).get!.ccert with
            | none => rfl
            | some _ => exact absurd ⟨hm, by simp [hcc]⟩ hnd'
          · refine ⟨?_, hcond.1, hcond.2⟩
            simp [JoinProgram.codecAt, JoinProgram.decoderAt, hd]
        · simp only [hcond, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
              at hr

theorem slot_queryValid_then {P Msg : Type}
    (pcall0 : Codec.Bytes Msg → AbstractSlotMultiview.PrivateCall P)
    (codec : Codec.Bytes Msg) (st : AbstractSlotMultiview.State P) (id : NodeID)
    (evt : Event) (query : SlotMultiviewAPI.Query)
    (h : AbstractSlotMultiview.QueryValid (pcall0 codec) codec st id evt query)
    (hc : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let pcall := pcall0 codec
    let node := st.nodes[id]!.get!
    AbstractSlotMultiview.PrivateCallPinned pcall st id evt query ∧
    AbstractSlotMultiview.CertifiedIsMajority pcall st ∧
    (¬ node.retired = true ∧ node.flags ≠ ∅ → node.vproof.isSome = true) ∧
    (¬ node.retired = true →
      AbstractSlotMultiview.HighestCoversFlags pcall st node query.highest) ∧
    AbstractSlotMultiview.HighestChecks pcall st query.highest ∧
    AbstractSlotMultiview.CommitCertMonotone query.commitCert ∧
    AbstractSlotMultiview.CommitCertChecks pcall st query.commitCert ∧
    (AbstractSlotMultiview.CommitCertHeld node query.commitCert ∧
      AbstractSlotMultiview.HighestEntered node query.highest ∧
      AbstractSlotMultiview.SentIsCertified pcall st) ∧
    (AbstractSlotMultiview.CertificateIsDecision st id ∧
      AbstractSlotMultiview.DecisionIsRequest st ∧
      AbstractSlotMultiview.CertifiedIsDecision pcall st ∧
      AbstractSlotMultiview.DecidedFlagged st ∧
      AbstractSlotMultiview.FlagsSent st ∧
      AbstractSlotMultiview.FlagsHeld st ∧
      AbstractSlotMultiview.FlagsProposed st ∧
      (∀ h : NodeID,
        h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
            ¬ st.nodes[h]!.get!.retired = true ∧ st.nodes[h]!.get!.flags ≠ ∅ →
          st.nodes[h]!.get!.vproof.isSome = true) ∧
      AbstractSlotMultiview.CheckCertSecure pcall st query.checkCert ∧
      (¬ node.retired = true → ∀ checks : SlotMultiviewAPI.Checks,
        AbstractSlotMultiview.NowCommitOkAt codec pcall st id evt
          (query.nowCommit checks) checks)) := by
  unfold AbstractSlotMultiview.QueryValid at h
  rw [ifHonest_eq_ite_get!] at h
  simp only [hc, and_self, ↓reduceIte] at h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h
  refine ⟨b1, b2, b3, b4, b5, b6, b7, b8, ?_⟩
  obtain ⟨c1, c2, c3, c5, c6, c7, c8, c9, c10, c11⟩ := b9
  exact ⟨c1, c2, c3, c5, c6, c7, c8,
    fun h' ⟨hl, hs, hr, hf⟩ => c9 h' _ (honestNode_iff_get!.2 ⟨hl, hs, rfl⟩)
      ⟨hr, hf⟩, c10, c11⟩

theorem slot_query_ctx {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (key : SeqNum) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    ∃ hk : Dafny.IMap.Mem st.extra key, Dafny.IMap.Mem st.nodes[id]!.get! key ∧
      (slotSt st key hk).nodes[id]! = some (st.nodes[id]!.get! key).get! ∧
      (let pcall := pcall0 (JoinProgram.codecAt codec key)
       let stk := slotSt st key hk
       let node := stk.nodes[id]!.get!
       let query := qy.fn key
       AbstractSlotMultiview.PrivateCallPinned pcall stk id
         (JoinProgram.eventFor key codec.dec evt) query ∧
       AbstractSlotMultiview.CertifiedIsMajority pcall stk ∧
       (¬ node.retired = true ∧ node.flags ≠ ∅ → node.vproof.isSome = true) ∧
       (¬ node.retired = true →
         AbstractSlotMultiview.HighestCoversFlags pcall stk node
           query.highest) ∧
       AbstractSlotMultiview.HighestChecks pcall stk query.highest ∧
       AbstractSlotMultiview.CommitCertMonotone query.commitCert ∧
       AbstractSlotMultiview.CommitCertChecks pcall stk query.commitCert ∧
       AbstractSlotMultiview.CommitCertHeld node query.commitCert ∧
       AbstractSlotMultiview.HighestEntered node query.highest ∧
       AbstractSlotMultiview.SentIsCertified pcall stk) ∧
      (let pcall := pcall0 (JoinProgram.codecAt codec key)
       let stk := slotSt st key hk
       let node := stk.nodes[id]!.get!
       let query := qy.fn key
       AbstractSlotMultiview.CertificateIsDecision stk id ∧
       AbstractSlotMultiview.DecisionIsRequest stk ∧
       AbstractSlotMultiview.CertifiedIsDecision pcall stk ∧
       AbstractSlotMultiview.DecidedFlagged stk ∧
       AbstractSlotMultiview.FlagsSent stk ∧
       AbstractSlotMultiview.FlagsHeld stk ∧
       AbstractSlotMultiview.FlagsProposed stk ∧
       (∀ h : NodeID,
         h < stk.nodes.length ∧ stk.nodes[h]!.isSome = true ∧
             ¬ stk.nodes[h]!.get!.retired = true ∧
               stk.nodes[h]!.get!.flags ≠ ∅ →
           stk.nodes[h]!.get!.vproof.isSome = true) ∧
       AbstractSlotMultiview.CheckCertSecure pcall stk query.checkCert ∧
       (¬ node.retired = true → ∀ checks : SlotMultiviewAPI.Checks,
         AbstractSlotMultiview.NowCommitOkAt
           (JoinProgram.codecAt codec key) pcall stk id
           (JoinProgram.eventFor key codec.dec evt)
             (query.nowCommit checks) checks)) := by
  obtain ⟨hk, hm, hlk, hnk, hq⟩ :=
      slot_query pcall0 cparams crypto codec st id evt qy key h1 h2 h3
  have hc : id < (slotSt st key hk).nodes.length ∧
      (slotSt st key hk).nodes[id]!.isSome = true :=
    ⟨by rw [hlk]; exact h3.1, by rw [hnk]; rfl⟩
  have hb := slot_queryValid_then _ _ _ _ _ _ hq hc
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hb
  obtain ⟨c1, c2, c3, c5, c6, c7, c8, c9, c10, c11⟩ := b9
  exact ⟨hk, hm, hnk, ⟨b1, b2, b3, b4, b5, b6, b7, b8.1, b8.2.1, b8.2.2⟩,
    ⟨c1, c2, c3, c5, c6, c7, c8, c9, c10, c11⟩⟩

theorem certifiedIsLog_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    AbstractLog.CertifiedIsLog (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) := by
  obtain ⟨hl, hs⟩ := h3
  have pre : ∀ num, ∃ hk : Dafny.IMap.Mem st.extra num,
      AbstractSlotMultiview.CertifiedIsDecision
        (pcall0 (JoinProgram.codecAt codec num)) (slotSt st num hk) := by
    intro num
    obtain ⟨hk, _, _, _, hb⟩ :=
      slot_query_ctx pcall0 cparams crypto codec st id evt qy num h1 h2
      ⟨hl, hs⟩
    exact ⟨hk, hb.2.2.1⟩
  intro num w v hv
  obtain ⟨hk, hdec⟩ := pre num
  have he := slotSt_extra st num hk
  change (match st.extra num with
    | some e => (pcall0 (JoinProgram.codecAt codec num)).certified e.priv w
    | none => none) = some v at hv
  rw [he] at hv
  obtain ⟨hd1, hd2, hd3⟩ := hdec w v hv
  refine ⟨?_, ?_, ?_⟩
  · show (logOf st.extra num).isSome = true
    simp [logOf, he, hd1]
  · show v = (logOf st.extra num).get!
    simp only [logOf, he, hd1, ↓reduceIte, Option.get!_some]
    exact hd2
  · intro hvs
    refine mem_vals_of num ?_
    show match st.extra num with | some e => _ ∈ e.vals | none => False
    rw [he]; exact hd3 hvs

theorem checkCertSecure_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    AbstractLog.CheckCertSecure (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st)
      (LogImplementation.interface codec evt qy).checkCert := by
  rw [AbstractLog.checkCertSecure_iff]
  intro num e kind cert hsome
  obtain ⟨hk, _, _, _, hb⟩ :=
      slot_query_ctx pcall0 cparams crypto codec st id evt qy num h1 h2 h3
  have he := slotSt_extra st num hk
  have hsec := hb.2.2.2.2.2.2.2.2.1 e kind cert hsome
  obtain ⟨s1, s2, s3, s4, s5⟩ := hsec
  refine ⟨fun hk1 => ?_, fun hv => ?_, fun h y ⟨hhl, hhs, hfl⟩ => ?_,
      fun hnr => ?_, ?_⟩
  · show (match st.extra num with
      | some x => (pcall0 (JoinProgram.codecAt codec num)).certified x.priv e
      | none => none) = _
    rw [he]; exact s1 hk1
  · refine mem_vals_of num ?_
    show match st.extra num with | some x => _ ∈ x.vals | none => False
    rw [he]; exact s2 hv
  · rw [ast_nodes_length] at hhl
    rw [ast_is_some codec st h hhl] at hhs
    rw [ast_flags codec st h hhl hhs] at hfl
    obtain ⟨hm, hf⟩ := hfl
    have hn := slotNode_at st num h hk hhl hhs hm
    have hg : h < (slotSt st num hk).nodes.length ∧
        (slotSt st num hk).nodes[h]!.isSome = true :=
      ⟨by simpa [slotSt, ProofBuilder.nodesOverNat] using hhl, by rw [hn]; rfl⟩
    refine s3 h _ y (honestNode_iff_get!.2 ⟨hg.1, hg.2, rfl⟩) ?_
    rw [hn]; exact hf
  · obtain ⟨hk', hNR⟩ := retired_match_t codec st num h1
    obtain ⟨pf, hpf⟩ := s4 (hNR.1 hnr)
    refine ⟨pf, num, (e, pf, _), ?_, rfl⟩
    show match st.extra num with | some x => _ ∈ x.pfs | none => False
    rw [he]; exact hpf
  · refine ⟨num, (e, _), ?_, rfl⟩
    show match st.extra num with | some x => _ ∈ x.props | none => False
    rw [he]; exact s5

theorem epochUnseal_ext (f : Nat → Nat → ValueCertificate → Option ViewValue)
    (g : Nat → Nat → ValueCertificate → Option ViewValue)
    (checks : SlotMultiviewAPI.Checks) (e : Nat) (pf : ViewProof)
    (h1 : ∀ (e0 : Nat) (k : Nat) (c : ValueCertificate),
        f e0 k c = g e0 k c) : SlotMultiviewAPI.epochUnseal f checks e pf =
      SlotMultiviewAPI.epochUnseal g checks e pf := by
  have : f = g := by funext e0 k c; exact h1 e0 k c
  rw [this]

theorem commitCongruent_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    AbstractLog.CommitCongruent (interpretPrivateCall pcall0 codec)
      st.extra id := by
  intro u c m u' c' m' msg sigs h
  obtain ⟨rfl, rfl, rfl⟩ := checksEquivalent_eq h
  rfl

theorem pinned_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    AbstractLog.PrivateCallPinned (interpretPrivateCall pcall0 codec) codec
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) id evt
      (LogImplementation.interface codec evt qy) := by
  have pre : ∀ num, ∃ hk : Dafny.IMap.Mem st.extra num,
      AbstractSlotMultiview.PrivateCallPinned
        (pcall0 (JoinProgram.codecAt codec num))
        (slotSt st num hk) id (JoinProgram.eventFor num codec.dec evt)
          (qy.fn num) := by
    intro num
    obtain ⟨hk, _, hlk, hnk, hq⟩ :=
        slot_query pcall0 cparams crypto codec st id evt qy num h1 h2 h3
    have hc : id < (slotSt st num hk).nodes.length ∧
        (slotSt st num hk).nodes[id]!.isSome = true :=
      ⟨by rw [hlk]; exact h3.1, by rw [hnk]; rfl⟩
    exact ⟨hk, (slot_queryValid_then _ _ _ _ _ _ hq hc).1⟩
  refine ⟨commitCongruent_at pcall0 cparams crypto codec st id evt qy h1 h2 h3,
    fun u c m msg sigs hc => ?_, fun num e kind cert =>
      ?_, fun u c m num e pf => ?_,
    fun u c m => ?_, fun u c m msg sigs hen => ?_, fun msg => rfl⟩
  ·
    change (slotCommit pcall0 codec u c m st.extra id msg sigs).isSome =
        true at hc
    change privateSlotOf codec msg =
        some (slotCommit pcall0 codec u c m st.extra id msg sigs).get!.1
    unfold slotCommit at hc ⊢
    unfold privateSlotOf
    cases hd : codec.dec msg with
    | none => simp [hd] at hc
    | some v =>
      simp only [hd] at hc ⊢
      cases hp : st.extra v.1 with
      | none => simp [hp] at hc
      | some e =>
        simp only [hp] at hc ⊢
        split_ifs at hc ⊢ <;> simp_all
  · obtain ⟨hk, hp⟩ := pre num
    have he := slotSt_extra st num hk
    show (qy.fn num).checkCert e kind cert () =
      (match st.extra num with
       | some x =>
          (pcall0 (JoinProgram.codecAt codec num)).certx x.priv e kind cert
       | none => none)
    rw [he]; exact hp.2.1 e kind cert
  · obtain ⟨hk, hp⟩ := pre num
    have he := slotSt_extra st num hk
    show (match st.extra num with
      | some x => (pcall0 (JoinProgram.codecAt codec num)).unseal_ x.priv
          (slotChecks u c m num) e pf
      | none => none) = _
    rw [he]; dsimp only; rw [hp.2.2.1]
    unfold AbstractLog.epochUnseal
    apply epochUnseal_ext
    intro e0 k cx
    show _ = (match st.extra num with
      | some x => (pcall0 (JoinProgram.codecAt codec num)).certx x.priv e0 k cx
      | none => none)
    rw [he]
  · show LogImplementation.nowEnteredHelper codec evt qy u c m = _
    cases evt with
    | interrupt => rfl
    | timeout t => rfl
    | message msg sigs =>
      cases hd : codec.dec msg with
      | none =>
        simp [LogImplementation.nowEnteredHelper, interpretPrivateCall,
            privateEntered, hd]
      | some v =>
        obtain ⟨k, mm⟩ := v
        obtain ⟨hk, hp⟩ := pre k
        have he := slotSt_extra st k hk
        have hev : JoinProgram.eventFor k codec.dec (.message msg sigs) =
            .message msg sigs := by simp [JoinProgram.eventFor, hd]
        rw [hev] at hp
        have h3' := hp.2.2.2.1 (LogImplementation.checks k u c m)
        simp only [LogImplementation.nowEnteredHelper, interpretPrivateCall,
            privateEntered, hd]
        rw [h3']
        change _ = (match st.extra k with
          | none => none
          | some e =>
            match (pcall0 (JoinProgram.codecAt codec k)).entered
              (slotChecks u c m k) e.priv id msg sigs with
            | some x => some (k, x.1, x.2)
            | none => none)
        rw [he]
        dsimp only
        rw [show slotChecks u c m k = LogImplementation.checks k u c m from rfl]
        cases (pcall0 (JoinProgram.codecAt codec k)).entered
          (LogImplementation.checks k u c m)
          (slotSt st k hk).extra.priv id msg sigs <;> rfl
  ·
    change (privateEntered pcall0 codec u c m st.extra id msg sigs).isSome =
        true at hen
    show (privateUnseal pcall0 codec st.extra u c m
      (privateEntered pcall0 codec u c m st.extra id msg sigs).get!.1
      (privateEntered pcall0 codec u c m st.extra id msg sigs).get!.2.1
      (privateEntered pcall0 codec u c m st.extra id msg
          sigs).get!.2.2).isSome = true
    unfold privateEntered at hen ⊢
    cases hd : codec.dec msg with
    | none => simp [hd] at hen
    | some v =>
      obtain ⟨hk, hp⟩ := pre v.1
      have he := slotSt_extra st v.1 hk
      simp only [hd, he] at hen ⊢
      cases hr : (pcall0 (JoinProgram.codecAt codec v.1)).entered
          (slotChecks u c m v.1) (slotSt st v.1 hk).extra.priv id msg sigs with
      | none => simp [hr] at hen
      | some x =>
        have hu := hp.2.2.2.2 (slotChecks u c m v.1) msg sigs (by rw [hr]; rfl)
        rw [hr] at hu
        simp only [Option.get!_some, privateUnseal, he]
        exact hu

theorem summaryHelper_step (qy : Query) (num hi : SeqNum) (bound : Nat)
    (h : num ≤ hi) : LogImplementation.summaryHelper qy num hi bound =
      (if ((qy.fn num).highest bound).isSome = true then
        [({ slot := num, epoch := ((qy.fn num).highest bound).get!.1,
            kind := ((qy.fn num).highest bound).get!.2.1,
            cert := ((qy.fn num).highest bound).get!.2.2 } :
              SummaryCodec.Entry)]
        else []) ++ LogImplementation.summaryHelper qy (num + 1) hi bound := by
  rw [LogImplementation.summaryHelper.eq_def qy num]
  have hn : ¬ num > hi := by unfold SeqNum at *; omega
  simp only [hn, ↓reduceDIte]

theorem summaryHelper_end (qy : Query) (num hi : SeqNum) (bound : Nat)
    (h : num > hi) : LogImplementation.summaryHelper qy num hi bound = [] := by
  rw [LogImplementation.summaryHelper.eq_def qy num]
  simp only [h, ↓reduceDIte]

theorem get_bang_append_right {α : Type} [Inhabited α]
    (l1 l2 : List α) (i : Nat)
    (h : i < l2.length) : (l1 ++ l2)[l1.length + i]! = l2[i]! := by
  rw [getElem!_pos (l1 ++ l2) (l1.length + i) (by simp; omega),
      getElem!_pos l2 i h]
  simp [List.getElem_append_right]

theorem summary_hasSlot (qy : Query) (num : SeqNum) (hi : SeqNum) (bound : Nat)
    (k : SeqNum)
    (h1 : num ≤ k ∧ k ≤ hi) (h2 : ((qy.fn k).highest bound).isSome = true) :
    ∃ i : Nat, (i < (LogImplementation.summaryHelper qy num hi bound).length ∧
       (LogImplementation.summaryHelper qy num hi bound)[i]!.slot = k ∧
       (LogImplementation.summaryHelper qy num hi bound)[i]!.epoch =
         ((qy.fn k).highest bound).get!.1) := by
  suffices hs : ∀ (d n : Nat), @HSub.hSub Nat Nat Nat _ (hi + 1) n = d → n ≤ k →
      ∃ i : Nat,
        (i < (LogImplementation.summaryHelper qy n hi bound).length ∧
         (LogImplementation.summaryHelper qy n hi bound)[i]!.slot = k ∧
         (LogImplementation.summaryHelper qy n hi bound)[i]!.epoch =
           ((qy.fn k).highest bound).get!.1) from hs _ num rfl h1.1
  have hk2 : k ≤ hi := h1.2
  intro d
  induction d with
  | zero =>
    intro n hd hn
    unfold SeqNum at *; omega
  | succ d ih =>
    intro n hd hn
    have hnh : n ≤ hi := by unfold SeqNum at *; omega
    rw [summaryHelper_step qy n hi bound hnh]
    by_cases hnk : n = k
    · subst hnk
      refine ⟨0, ?_, ?_, ?_⟩ <;> simp [h2]
    · obtain ⟨i, hi1, hi2, hi3⟩ := ih (n + 1) (by unfold SeqNum at *; omega)
        (by unfold SeqNum at *; omega)
      generalize hhere : (if ((qy.fn n).highest bound).isSome = true then
        [({ slot := n, epoch := ((qy.fn n).highest bound).get!.1,
            kind := ((qy.fn n).highest bound).get!.2.1,
            cert := ((qy.fn n).highest bound).get!.2.2 } : SummaryCodec.Entry)]
        else []) = here
      refine ⟨here.length + i, by simp; omega, ?_, ?_⟩
      · rw [get_bang_append_right _ _ _ hi1]; exact hi2
      · rw [get_bang_append_right _ _ _ hi1]; exact hi3

theorem summary_entry (qy : Query) (num : SeqNum)
    (hi : SeqNum) (bound : Nat) (i : Nat)
    (h1 : i < (LogImplementation.summaryHelper qy num hi bound).length) :
    let en := (LogImplementation.summaryHelper qy num hi bound)[i]!
    let h := (qy.fn en.slot).highest bound
    h.isSome = true ∧
    en.epoch = h.get!.1 ∧ en.kind = h.get!.2.1 ∧ en.cert = h.get!.2.2 ∧
    (num ≤ en.slot ∧ en.slot ≤ hi) := by
  intro en hh
  suffices hs : ∀ (d n i : Nat), @HSub.hSub Nat Nat Nat _ (hi + 1) n = d →
      i < (LogImplementation.summaryHelper qy n hi bound).length →
      let en := (LogImplementation.summaryHelper qy n hi bound)[i]!
      let h := (qy.fn en.slot).highest bound
      h.isSome = true ∧
      en.epoch = h.get!.1 ∧ en.kind = h.get!.2.1 ∧ en.cert = h.get!.2.2 ∧
      (n ≤ en.slot ∧ en.slot ≤ hi) from hs _ num i rfl h1
  intro d
  induction d with
  | zero =>
    intro n i hd hi1
    have hn : n > hi := by unfold SeqNum at *; omega
    rw [summaryHelper_end qy n hi bound hn] at hi1
    simp at hi1
  | succ d ih =>
    intro n i hd hi1
    have hnh : n ≤ hi := by unfold SeqNum at *; omega
    have ih' := fun i => ih (n + 1) i (by unfold SeqNum at *; omega)
    rw [summaryHelper_step qy n hi bound hnh] at hi1 ⊢
    by_cases hs : ((qy.fn n).highest bound).isSome = true
    · simp only [hs, ↓reduceIte] at hi1 ⊢
      cases i with
      | zero => simp [hs]; exact hnh
      | succ j =>
        simp only [List.singleton_append] at hi1 ⊢
        rw [List.getElem!_cons_succ]
        obtain ⟨a, b, c, d, e1, e2⟩ := ih' j (by simpa using hi1)
        exact ⟨a, b, c, d, by unfold SeqNum at *; omega, e2⟩
    · have hnil : (if ((qy.fn n).highest bound).isSome = true then
          [({ slot := n, epoch := ((qy.fn n).highest bound).get!.1,
              kind := ((qy.fn n).highest bound).get!.2.1,
              cert := ((qy.fn n).highest bound).get!.2.2 } :
                SummaryCodec.Entry)]
          else []) = [] := by simp [hs]
      rw [hnil, List.nil_append] at hi1 ⊢
      obtain ⟨a, b, c, d, e1, e2⟩ := ih' i hi1
      exact ⟨a, b, c, d, by unfold SeqNum at *; omega, e2⟩

theorem summary_sorted (qy : Query) (num : SeqNum) (hi : SeqNum) (bound : Nat)
    (i : Nat)
    (h1 : i + 1 < (LogImplementation.summaryHelper qy num hi bound).length) :
    (LogImplementation.summaryHelper qy num hi bound)[i]!.slot <
      (LogImplementation.summaryHelper qy num hi bound)[i + 1]!.slot := by
  suffices hs : ∀ (d n i : Nat), @HSub.hSub Nat Nat Nat _ (hi + 1) n = d →
      i + 1 < (LogImplementation.summaryHelper qy n hi bound).length →
      (LogImplementation.summaryHelper qy n hi bound)[i]!.slot <
        (LogImplementation.summaryHelper qy n hi bound)[i + 1]!.slot from
    hs _ num i rfl h1
  intro d
  induction d with
  | zero =>
    intro n i hd hi1
    have hn : n > hi := by unfold SeqNum at *; omega
    rw [summaryHelper_end qy n hi bound hn] at hi1
    simp at hi1
  | succ d ih =>
    intro n i hd hi1
    have hnh : n ≤ hi := by unfold SeqNum at *; omega
    have ih' := fun i => ih (n + 1) i (by unfold SeqNum at *; omega)
    rw [summaryHelper_step qy n hi bound hnh] at hi1 ⊢
    by_cases hs : ((qy.fn n).highest bound).isSome = true
    · simp only [hs, ↓reduceIte, List.singleton_append] at hi1 ⊢
      cases i with
      | zero =>
        rw [List.getElem!_cons_zero, List.getElem!_cons_succ]
        have hr : 0 < (LogImplementation.summaryHelper qy (n + 1) hi bound).length := by
          simpa using hi1
        have := (summary_entry qy (n + 1) hi bound 0 hr).2.2.2.2.1
        dsimp only
        unfold SeqNum at *; omega
      | succ j =>
        rw [List.getElem!_cons_succ, List.getElem!_cons_succ]
        exact ih' j (by simpa using hi1)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hi1 ⊢
      exact ih' i hi1

theorem new_query_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let apcall := interpretPrivateCall pcall0 codec
    let iface := LogImplementation.interface codec evt qy
    AbstractLog.SummaryChecks apcall ast iface.summary ∧
    AbstractLog.CommitCertMonotone iface.commitCert ∧
    AbstractLog.CommitCertChecks apcall ast iface.commitCert ∧
    (AbstractLog.CommitCertHeld (interpretNodeAt st.nodes[id]!.get!)
        iface.commitCert ∧
      AbstractLog.SummaryEntered (interpretNodeAt st.nodes[id]!.get!)
        iface.summary ∧
      AbstractLog.SummarySorted iface.summary ∧
      AbstractLog.SentIsCertified apcall ast) := by
  intro ast apcall iface
  have pre : ∀ num, ∃ hk : Dafny.IMap.Mem st.extra num,
      AbstractSlotMultiview.HighestChecks
        (pcall0 (JoinProgram.codecAt codec num))
        (slotSt st num hk) (qy.fn num).highest ∧
      AbstractSlotMultiview.CommitCertMonotone (qy.fn num).commitCert ∧
      AbstractSlotMultiview.CommitCertChecks
        (pcall0 (JoinProgram.codecAt codec num))
        (slotSt st num hk) (qy.fn num).commitCert := by
    intro num
    obtain ⟨hk, _, hlk, hnk, hq⟩ :=
        slot_query pcall0 cparams crypto codec st id evt qy num h1 h2 h3
    have hc : id < (slotSt st num hk).nodes.length ∧
        (slotSt st num hk).nodes[id]!.isSome = true :=
      ⟨by rw [hlk]; exact h3.1, by rw [hnk]; rfl⟩
    obtain ⟨_, _, _, _, b5, b6, b7, _⟩ := slot_queryValid_then _ _ _ _ _ _ hq hc
    exact ⟨hk, b5, b6, b7⟩
  have hcx : ∀ num (hk : Dafny.IMap.Mem st.extra num) e kind cert,
      apcall.certx ast.extra.priv num e kind cert =
        (pcall0 (JoinProgram.codecAt codec num)).certx
          (slotSt st num hk).extra.priv e kind cert := by
    intro num hk e kind cert
    show (match st.extra num with
      | some x =>
         (pcall0 (JoinProgram.codecAt codec num)).certx x.priv e kind cert
      | none => none) = _
    rw [slotSt_extra st num hk]
  refine ⟨fun lo hi bound i hi1 => ?_, fun num b b' hb => ?_, fun num b hb =>
      ?_, ?_⟩
  · have heq : iface.summary lo hi bound = LogImplementation.summaryHelper qy lo
        hi bound := rfl
    rw [heq] at hi1 ⊢
    have hen := summary_entry qy lo hi bound i hi1
    generalize (LogImplementation.summaryHelper qy lo hi bound)[i]! =
        en at hen ⊢
    obtain ⟨hs, he1, he2, he3, he4⟩ := hen
    obtain ⟨hk, hch, _, _⟩ := pre en.slot
    obtain ⟨c1, c2⟩ := hch bound hs
    rw [hcx en.slot hk, he1, he2, he3]
    exact ⟨c1, he4, c2⟩
  · obtain ⟨_, _, hm, _⟩ := pre num
    exact hm b b' hb
  · obtain ⟨hk, _, _, hcc⟩ := pre num
    obtain ⟨c1, c2⟩ := hcc b hb
    refine ⟨c1, ?_⟩
    rw [hcx num hk]
    exact c2
  · refine ⟨fun num hd => ?_, fun lo hi bound i hi1 => ?_,
      fun lo hi bound i hi1 => summary_sorted qy lo hi bound i hi1,
      fun k ⟨hks, hkc⟩ => ?_⟩
    · obtain ⟨hk, hm, hnk, hb, _⟩ :=
        slot_query_ctx pcall0 cparams crypto codec st id evt qy num h1 h2 h3
      have hheld := hb.2.2.2.2.2.2.2.1
      simp only [hnk, Option.get!_some] at hheld
      obtain ⟨_, hcc⟩ := hd
      obtain ⟨w, hw, hw2⟩ := hheld hcc
      exact ⟨w, ⟨hm, hw⟩, hw2⟩
    · have heq : iface.summary lo hi bound = LogImplementation.summaryHelper qy lo
          hi bound := rfl
      rw [heq] at hi1 ⊢
      have hen := summary_entry qy lo hi bound i hi1
      generalize (LogImplementation.summaryHelper qy lo hi bound)[i]! =
          en at hen ⊢
      obtain ⟨hs, he1, -⟩ := hen
      obtain ⟨hk, hm, hnk, hb, _⟩ :=
        slot_query_ctx pcall0 cparams crypto codec st id evt qy en.slot h1 h2 h3
      have hent := hb.2.2.2.2.2.2.2.2.1
      simp only [hnk, Option.get!_some] at hent
      refine ⟨hm, ?_⟩
      rw [he1]
      exact hent bound hs
    · obtain ⟨hk, _, _, hb, _⟩ :=
        slot_query_ctx pcall0 cparams crypto codec st id evt qy k.1 h1 h2 h3
      have hsic := hb.2.2.2.2.2.2.2.2.2
      have he := slotSt_extra st k.1 hk
      have hcert : apcall.certified ast.extra.priv k.1 k.2 =
          (pcall0 (JoinProgram.codecAt codec k.1)).certified
            (slotSt st k.1 hk).extra.priv k.2 := by
        show (match st.extra k.1 with
          | some x =>
             (pcall0 (JoinProgram.codecAt codec k.1)).certified x.priv k.2
          | none => none) = _
        rw [he]
      have hsent : ast.extra.sent k =
          if ((slotSt st k.1 hk).extra.sent k.2).isSome = true then
            some ((slotSt st k.1 hk).extra.sent k.2).get! else none := by
        show sentOf st.extra k = _
        unfold sentOf; rw [he]
      rw [hcert] at hkc ⊢
      rw [hsent] at hks ⊢
      by_cases hs : ((slotSt st k.1 hk).extra.sent k.2).isSome = true
      · simp only [hs, ↓reduceIte, Option.get!_some]
        exact hsic k.2 ⟨hs, hkc⟩
      · simp [hs] at hks

theorem leaderHonest_match {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (key : SeqNum) (e : Nat) (h1 : InvarAt st) :
    ∃ hk : Dafny.IMap.Mem st.extra key,
      (AbstractSlotMultiview.LeaderHonest (slotSt st key hk) e ↔
        AbstractLog.LeaderHonest
          (ProofBuilder.semiInterpretStateExtra codec interpretExtra
              interpretNode st) e) := by
  obtain ⟨hS, hN, ⟨h0, hagree⟩⟩ := h1
  have hk := hS key
  refine ⟨hk, ?_⟩
  have hp : (slotSt st key hk).extra.params =
      (slotSt st 0 h0).extra.params := by
    have := hagree key
    rw [slotSt_extra st key hk] at this
    exact this
  have hpa :
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).extra.params.leader0 = (slotSt st 0 h0).extra.params.leader0 := by
    show (interpretParams st.extra).leader0 = _
    unfold interpretParams
    rw [slotSt_extra st 0 h0]
  have hlen : (slotSt st key hk).nodes.length = st.nodes.length := by
    simp [slotSt, ProofBuilder.nodesOverNat]
  rw [AbstractSlotMultiview.leaderHonest_iff, AbstractLog.leaderHonest_iff]
  unfold AbstractLog.leaderOf AbstractSlotMultiview.leader
  rw [hp, hpa, hlen, ast_nodes_length]
  constructor
  · rintro ⟨hl, hs⟩
    refine ⟨hl, ?_⟩
    rw [ast_is_some codec st _ hl, ← slot_is_some st key _ hN hl]
    exact hs
  · rintro ⟨hl, hs⟩
    refine ⟨hl, ?_⟩
    rw [ast_is_some codec st _ hl, ← slot_is_some st key _ hN hl] at hs
    exact hs

theorem retired_match {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (key : SeqNum) (e : Nat) (h1 : InvarAt st) :
    ∃ hk : Dafny.IMap.Mem st.extra key, (AbstractLog.NoneRetired
          (ProofBuilder.semiInterpretStateExtra codec interpretExtra
              interpretNode st) key ↔
        AbstractSlotMultiview.NoneRetired (slotSt st key hk)) ∧
      (AbstractLog.LeaderHonest
          (ProofBuilder.semiInterpretStateExtra codec interpretExtra
              interpretNode st) e → (AbstractLog.LeaderRetired
            (ProofBuilder.semiInterpretStateExtra codec interpretExtra
                interpretNode st) key e ↔
          AbstractSlotMultiview.LeaderRetired (slotSt st key hk) e)) := by
  obtain ⟨hk, hNR⟩ := retired_match_t codec st key h1
  refine ⟨hk, hNR, fun hLH => ?_⟩
  obtain ⟨_, hN, ⟨h0, hagree⟩⟩ := h1
  have hp : (slotSt st key hk).extra.params =
      (slotSt st 0 h0).extra.params := by
    have := hagree key
    rw [slotSt_extra st key hk] at this
    exact this
  have hpa :
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st).extra.params.leader0 = (slotSt st 0 h0).extra.params.leader0 := by
    show (interpretParams st.extra).leader0 = _
    unfold interpretParams
    rw [slotSt_extra st 0 h0]
  have hlen : (slotSt st key hk).nodes.length = st.nodes.length := by
    simp [slotSt, ProofBuilder.nodesOverNat]
  rw [AbstractSlotMultiview.leaderRetired_iff, AbstractLog.leaderRetired_iff,
    AbstractLog.leaderHonest_iff]
  rw [AbstractLog.leaderHonest_iff] at hLH
  unfold AbstractLog.leaderOf AbstractSlotMultiview.leader
  unfold AbstractLog.leaderOf at hLH
  rw [hpa, ast_nodes_length] at hLH
  rw [hp, hpa, hlen, ast_nodes_length]
  generalize ProtocolDefinitions.leader (slotSt st 0 h0).extra.params.leader0
    st.nodes.length e = l at hLH ⊢
  obtain ⟨hl, hs⟩ := hLH
  dsimp only
  rw [ast_is_some codec st l hl] at hs
  have hm := hN l key ⟨hl, hs⟩
  rw [ast_retired codec st l hl hs, slotNode_at st key l hk hl hs hm,
      ast_is_some codec st l hl]
  simp only [hl, hs, hm, true_and, Option.get!_some, Option.isSome_some]

theorem flagPartition_match {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (key : SeqNum) (w : Nat) (x : ViewValue) (h1 : InvarAt st) :
    ∃ hk : Dafny.IMap.Mem st.extra key,
      AbstractSlotMultiview.flagPartition (slotSt st key hk).nodes w x =
        AbstractLog.flaggedAt
          (ProofBuilder.semiInterpretStateExtra codec interpretExtra
              interpretNode st) key w x := by
  have hk := h1.1 key
  have hN := h1.2.1
  refine ⟨hk, ?_⟩
  apply List.ext_getElem
  · simp [AbstractSlotMultiview.flagPartition, AbstractLog.flaggedAt, slotSt,
      ProofBuilder.nodesOverNat, ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes]
  · intro i ha hb
    have hi : i < st.nodes.length := by
      simpa [AbstractSlotMultiview.flagPartition, slotSt,
          ProofBuilder.nodesOverNat] using ha
    have hia : i < (slotSt st key hk).nodes.length := by
      simpa [slotSt, ProofBuilder.nodesOverNat] using hi
    have hib : i <
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).nodes.length := by rw [ast_nodes_length]; exact hi
    simp only [AbstractSlotMultiview.flagPartition, AbstractLog.flaggedAt,
      Dafny.Seq.getElem_gen, Fin.getElem_fin]
    have e1 := (getElem!_pos (slotSt st key hk).nodes i hia).symm
    have e2 :=
      (getElem!_pos (ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st).nodes i hib).symm
    simp only [e1, e2]
    by_cases hs : st.nodes[i]!.isSome = true
    · have hm := hN i key ⟨hi, hs⟩
      have has : (ProofBuilder.semiInterpretStateExtra codec
          interpretExtra interpretNode st).nodes[i]!.isSome =
            true := by rw [ast_is_some codec st i hi]; exact hs
      simp only [slotNode_at st key i hk hi hs hm, has, Option.isSome_some,
        Option.get!_some,
        Bool.true_and, decide_eq_decide, ast_flags codec st i hi hs]
      exact ⟨fun h => ⟨hm, h⟩, fun h => h.2⟩
    · have h1' : (slotSt st key hk).nodes[i]!.isSome = false := by
        show (ProofBuilder.nodesOverNat st.nodes key)[i]!.isSome = false
        rw [slot_is_some st key i hN hi]; simpa using hs
      have h2' : (ProofBuilder.semiInterpretStateExtra codec
          interpretExtra interpretNode st).nodes[i]!.isSome =
            false := by rw [ast_is_some codec st i hi]; simpa using hs
      rw [h1', h2']
      rfl

theorem flag_query_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    AbstractLog.LogFlagged ast ∧
    AbstractLog.FlagsSent ast ∧
    AbstractLog.FlagsHeld ast := by
  intro ast
  have hN := h1.2.1
  refine ⟨fun num hlog => ?_,
    (AbstractLog.flagsSent_iff _).2 fun h f ⟨hhl, hhs, hfl, hlh, hlr⟩ => ?_,
    (AbstractLog.flagsHeld_iff _).2 fun h f ⟨hhl, hhs, hfl, hnr⟩ => ?_⟩
  · obtain ⟨hk, _, _, _, hb⟩ :=
        slot_query_ctx pcall0 cparams crypto codec st id evt qy num h1 h2 h3
    have he := slotSt_extra st num hk
    have hl' : ast.extra.log num = logOf st.extra num := rfl
    rw [hl'] at hlog ⊢
    unfold logOf at hlog ⊢
    rw [he] at hlog ⊢
    dsimp only at hlog ⊢
    have hd : (slotSt st num hk).extra.decided.isSome = true := by
      by_contra hc; simp [hc] at hlog
    simp only [hd, ↓reduceIte, Option.get!_some]
    obtain ⟨w, hw⟩ := hb.2.2.2.1 hd
    refine ⟨w, ?_⟩
    obtain ⟨hk', hfp⟩ := flagPartition_match codec st num w
      (slotSt st num hk).extra.decided.get! h1
    rw [← seqHonest_at_key codec st num hN, ← hfp]
    exact hw
  · obtain ⟨n0, w, y⟩ := f
    rw [ast_nodes_length] at hhl
    rw [ast_is_some codec st h hhl] at hhs
    rw [ast_flags codec st h hhl hhs] at hfl
    obtain ⟨hm, hf⟩ := hfl
    obtain ⟨hk, _, _, _, hb⟩ :=
        slot_query_ctx pcall0 cparams crypto codec st id evt qy n0 h1 h2 h3
    have he := slotSt_extra st n0 hk
    have hn := slotNode_at st n0 h hk hhl hhs hm
    obtain ⟨hk', hlm⟩ := leaderHonest_match codec st n0 w h1
    obtain ⟨_, _, hRL⟩ := retired_match codec st n0 w h1
    have hsent :=
        (AbstractSlotMultiview.flagsSent_iff _).1 hb.2.2.2.2.1 h (w, y) ⟨by
      show h < (ProofBuilder.nodesOverNat st.nodes n0).length
      simpa [ProofBuilder.nodesOverNat] using hhl, by
        rw [hn]; rfl, by rw [hn]; exact hf,
      hlm.2 hlh, fun h' => hlr ((hRL hlh).2 h')⟩
    show (sentOf st.extra (n0, w)).isSome = true ∧
        (sentOf st.extra (n0, w)).get! = y
    unfold sentOf
    rw [he]
    dsimp only
    simp only [hsent.1, ↓reduceIte, Option.isSome_some,
        Option.get!_some, true_and]
    exact hsent.2
  · obtain ⟨n0, w, y⟩ := f
    rw [ast_nodes_length] at hhl
    rw [ast_is_some codec st h hhl] at hhs
    rw [ast_flags codec st h hhl hhs] at hfl
    obtain ⟨hm, hf⟩ := hfl
    obtain ⟨hk, _, _, _, hb⟩ :=
        slot_query_ctx pcall0 cparams crypto codec st id evt qy n0 h1 h2 h3
    have he := slotSt_extra st n0 hk
    have hn := slotNode_at st n0 h hk hhl hhs hm
    obtain ⟨_, hNR⟩ := retired_match_t codec st n0 h1
    obtain ⟨pf, hpf⟩ :=
        (AbstractSlotMultiview.flagsHeld_iff _).1 hb.2.2.2.2.2.1
        (hNR.1 hnr) h (w, y) ⟨by
      show h < (ProofBuilder.nodesOverNat st.nodes n0).length
      simpa [ProofBuilder.nodesOverNat] using hhl, by
        rw [hn]; rfl, by rw [hn]; exact hf⟩
    refine ⟨pf, n0, (w, pf, y), ?_, rfl⟩
    show match st.extra n0 with | some x => _ ∈ x.pfs | none => False
    rw [he]; exact hpf

theorem flagsProposed_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    AbstractLog.FlagsProposed
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) := by
  rw [AbstractLog.flagsProposed_iff]
  intro h f ⟨hhl, hhs, hfl⟩
  obtain ⟨n0, w, y⟩ := f
  rw [ast_nodes_length] at hhl
  rw [ast_is_some codec st h hhl] at hhs
  rw [ast_flags codec st h hhl hhs] at hfl
  obtain ⟨hm, hf⟩ := hfl
  obtain ⟨hk, _, _, _, hb⟩ :=
      slot_query_ctx pcall0 cparams crypto codec st id evt qy n0 h1 h2 h3
  have he := slotSt_extra st n0 hk
  have hn := slotNode_at st n0 h hk hhl hhs hm
  have hp :=
      (AbstractSlotMultiview.flagsProposed_iff _).1 hb.2.2.2.2.2.2.1 h (w, y)
      ⟨by
    show h < (ProofBuilder.nodesOverNat st.nodes n0).length
    simpa [ProofBuilder.nodesOverNat] using hhl, by
      rw [hn]; rfl, by rw [hn]; exact hf⟩
  refine ⟨n0, (w, y), ?_, rfl⟩
  show match st.extra n0 with | some x => _ ∈ x.props | none => False
  rw [he]; exact hp

theorem flagsActive_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    ∀ (h : NodeID) (f : SeqNum × Nat × ViewValue),
      h < ast.nodes.length ∧ ast.nodes[h]!.isSome = true ∧
          f ∈ ast.nodes[h]!.get!.flags ∧ f.1 ∉ ast.nodes[h]!.get!.retired →
        f.1 ∈ ast.nodes[h]!.get!.active := by
  intro ast h f ⟨hhl, hhs, hfl, hnr⟩
  rw [ast_nodes_length] at hhl
  rw [ast_is_some codec st h hhl] at hhs
  have hnode : ast.nodes[h]!.get! = interpretNodeAt st.nodes[h]!.get! := by
    rw [ast_nodes_get codec st h hhl]; simp
        only [hhs, ↓reduceIte, Option.get!_some]
  rw [hnode] at hfl hnr ⊢
  obtain ⟨n0, q, ⟨hm, hq⟩, rfl⟩ := hfl
  obtain ⟨hk, _, _, _, hb⟩ :=
      slot_query_ctx pcall0 cparams crypto codec st id evt qy n0 h1 h2 h3
  have hn := slotNode_at st n0 h hk hhl hhs hm
  have hv := hb.2.2.2.2.2.2.2.1 h ⟨by
    show h < (ProofBuilder.nodesOverNat st.nodes n0).length
    simpa [ProofBuilder.nodesOverNat] using hhl, by rw [hn]; rfl,
    by rw [hn]; exact fun hr => hnr ⟨hm, hr⟩,
    by rw [hn]; simp only [Option.get!_some]; intro he; rw [he] at hq; exact hq⟩
  rw [hn] at hv
  exact ⟨hm, hv⟩

theorem node_flags_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h2 :
        ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt qy)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let anode := interpretNodeAt st.nodes[id]!.get!
    (∀ f, f ∈ anode.flags ∧ f.1 ∉ anode.retired → f.1 ∈ anode.active) ∧
    AbstractLog.SummaryCoversFlags anode
      (LogImplementation.interface codec evt qy).summary := by
  intro anode
  have pre : ∀ n0, Dafny.IMap.Mem st.nodes[id]!.get! n0 →
      ¬ (st.nodes[id]!.get! n0).get!.retired = true →
      ((st.nodes[id]!.get! n0).get!.flags ≠ ∅ →
          (st.nodes[id]!.get! n0).get!.vproof.isSome = true) ∧
      ∃ hk : Dafny.IMap.Mem st.extra n0,
        AbstractSlotMultiview.HighestCoversFlags
          (pcall0 (JoinProgram.codecAt codec n0))
          (slotSt st n0 hk) (st.nodes[id]!.get! n0).get!
            (qy.fn n0).highest := by
    intro n0 _ hnr
    obtain ⟨hk, _, hnk, hb, _⟩ :=
        slot_query_ctx pcall0 cparams crypto codec st id evt qy n0 h1 h2 h3
    have b3 := hb.2.2.1
    have b4 := hb.2.2.2.1
    simp only [hnk, Option.get!_some] at b3 b4
    exact ⟨fun hne => b3 ⟨hnr, hne⟩, hk, b4 hnr⟩
  refine
      ⟨fun f ⟨hf, hfr⟩ => ?_, fun lo hi bound f ⟨hf, ⟨hflo, hfhi⟩, hfb, hfr⟩ =>
      ?_⟩
  · obtain ⟨n0, q, ⟨hm, hq⟩, rfl⟩ := hf
    refine ⟨hm, (pre n0 hm (fun hr => hfr ⟨hm, hr⟩)).1 ?_⟩
    intro he
    rw [he] at hq
    exact hq
  · obtain ⟨n0, q, ⟨hm, hq⟩, rfl⟩ := hf
    obtain ⟨_, hk, hcov⟩ := pre n0 hm (fun hr => hfr ⟨hm, hr⟩)
    obtain ⟨hs, ⟨hle, _⟩, _⟩ := hcov q bound ⟨hq, hfb⟩
    obtain ⟨i, hi1, hi2, hi3⟩ :=
        summary_hasSlot qy lo hi bound n0 ⟨hflo, hfhi⟩ hs
    refine ⟨i, hi1, hi2, ?_⟩
    show q.1 ≤ (LogImplementation.summaryHelper qy lo hi bound)[i]!.epoch
    rw [hi3]; exact hle

theorem query_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option LogAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query) :
    let spec := AbstractSlotMultiview.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let vx := ProofBuilder.treeOverNatVertex LogImplementation.pp spec
    let avx := AbstractLog.spec (Private := Private P) (M := M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsQueryAt
      crypto codec (Invar pcall0) (vx.Qyp crypto codec pcall0)
        (avx.Qyp crypto codec (interpretPrivateCall pcall0))
      interpretExtra interpretNode LogImplementation.interface st
        id evt qy := by
  intro spec vx avx ⟨hinv, hqy⟩
  let cparams := ProofBuilder.mapParams Function_.identity aparams
  have h1 : InvarAt st := hinv
  have h2 :
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
      st id evt qy := hqy
  show AbstractLog.QueryValid ((interpretPrivateCall pcall0) codec) codec
    (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st)
      id evt
    (LogImplementation.interface codec evt qy)
  unfold AbstractLog.QueryValid
  rw [ifHonest_eq_ite_get!]
  split
  next hc =>
    obtain ⟨hl, hs⟩ := hc
    rw [ast_nodes_length] at hl
    rw [ast_is_some codec st id hl] at hs
    have h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true := ⟨hl, hs⟩
    have hnode :
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).nodes[id]!.get! = interpretNodeAt st.nodes[id]!.get! := by
      rw [ast_nodes_get codec st id hl]; simp
          only [hs, ↓reduceIte, Option.get!_some]
    simp only [hnode]
    obtain ⟨q1, q2, q3, q4⟩ :=
        new_query_at pcall0 cparams crypto codec st id evt qy h1 h2 h3
    refine ⟨pinned_at pcall0 cparams crypto codec st id evt qy h1 h2 h3,
      (node_flags_at pcall0 cparams crypto codec st id evt qy h1 h2 h3).1,
      (node_flags_at pcall0 cparams crypto codec st id evt qy h1 h2 h3).2,
      q1, q2, q3, q4, ?_⟩
    obtain ⟨f1, f2, f3⟩ :=
        flag_query_at pcall0 cparams crypto codec st id evt qy h1 h2 h3
    refine ⟨(AbstractLog.doneInLog_iff _ _).2 fun _ num hd => ?_,
      fun num ⟨hl1, hl2⟩ => ?_,
      certifiedIsLog_at pcall0 cparams crypto codec st id evt qy h1 h2
        h3, f1, f2, f3,
      flagsProposed_at pcall0 cparams crypto codec st id evt qy h1 h2 h3,
      (fun h n f hn ⟨hfl, hnr⟩ => by
        obtain ⟨hl', hs', rfl⟩ := honestNode_iff_get!.1 hn
        exact flagsActive_at pcall0 cparams crypto codec st id evt qy
          h1 h2 h3 h f ⟨hl', hs', hfl, hnr⟩),
      checkCertSecure_at pcall0 cparams crypto codec st id evt qy h1 h2 h3,
      fun u c m => nowCommit_at pcall0 cparams crypto codec st id evt qy u
          c m h1 h2 h3⟩
    · rw [hnode] at hd
      obtain ⟨hm, hcc⟩ := hd
      obtain ⟨hk, _, hnk, _, hb⟩ :=
        slot_query_ctx pcall0 cparams crypto codec st id evt qy num h1 h2 h3
      have hlk : id < (slotSt st num hk).nodes.length := by
        simpa [slotSt, ProofBuilder.nodesOverNat] using hl
      obtain ⟨hdec, _⟩ :=
          (AbstractSlotMultiview.certificateIsDecision_iff _ _).1 hb.1
          ⟨hlk, by rw [hnk]; rfl, by rw [hnk]; exact hcc⟩
      show (logOf st.extra num).isSome = true
      unfold logOf
      rw [slotSt_extra st num hk]
      simp [hdec]
    · obtain ⟨hk, _, _, _, hb⟩ :=
        slot_query_ctx pcall0 cparams crypto codec st id evt qy num h1 h2 h3
      have he := slotSt_extra st num hk
      have hl' : (ProofBuilder.semiInterpretStateExtra codec
          interpretExtra interpretNode
          st).extra.log num = logOf st.extra num := rfl
      rw [hl'] at hl1 hl2 ⊢
      unfold logOf at hl1 hl2 ⊢
      rw [he] at hl1 hl2 ⊢
      dsimp only at hl1 hl2 ⊢
      have hd : (slotSt st num hk).extra.decided.isSome = true := by
        by_contra hc; simp [hc] at hl1
      simp only [hd, ↓reduceIte, Option.get!_some] at hl2 ⊢
      refine mem_vals_of num ?_
      show match st.extra num with | some x => _ ∈ x.vals | none => False
      rw [he]
      exact hb.2.1 ⟨hd, hl2⟩
  · trivial

end LogRestriction
