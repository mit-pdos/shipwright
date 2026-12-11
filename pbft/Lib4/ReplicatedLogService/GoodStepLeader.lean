import Lib4.ReplicatedLogService.GoodStep

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

theorem freeFrom_range (t : Finset Nat) (n fuel : Nat) :
    freeFrom t n fuel ≥ n ∧ (∀ m, n ≤ m ∧ m < freeFrom t n fuel → m ∈ t) := by
  induction fuel generalizing n with
  | zero =>
     simp only [freeFrom]; exact ⟨le_refl _, fun m hm => absurd hm.2 (by omega)⟩
  | succ f ih =>
    simp only [freeFrom]
    by_cases hn : n ∈ t
    · simp only [hn, not_true_eq_false, ↓reduceIte]
      obtain ⟨ih1, ih2⟩ := ih (n + 1)
      refine ⟨by omega, fun m hm => ?_⟩
      by_cases e : m = n
      · subst e; exact hn
      · exact ih2 m ⟨by omega, hm.2⟩
    · simp only [hn, not_false_eq_true, ↓reduceIte]
      exact ⟨le_refl _, fun m hm => absurd hm.2 (by omega)⟩

theorem freeFrom_free (t : Finset Nat) (n fuel : Nat)
    (h : fuel > (t.filter (fun x => x ≥ n)).card) : freeFrom t n fuel ∉ t := by
  induction fuel generalizing n with
  | zero => omega
  | succ f ih =>
    simp only [freeFrom]
    by_cases hn : n ∈ t
    · simp only [hn, not_true_eq_false, ↓reduceIte]
      apply ih
      have hb : t.filter (fun x => x ≥ n + 1) =
          (t.filter (fun x => x ≥ n)).erase n := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, by omega⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by omega⟩
      have hna : n ∈ t.filter (fun x => x ≥ n) :=
          Finset.mem_filter.2 ⟨hn, le_refl _⟩
      rw [hb, Finset.card_erase_of_mem hna]
      have := Finset.card_pos.2 ⟨n, hna⟩
      omega
    · simp only [hn, not_false_eq_true, ↓reduceIte]

theorem free_above (t : Finset Nat) (b x : Nat)
    (h : ∀ m, b ≤ m ∧ m ≤ x → m ∈ t) : freeFrom t b (t.card + 1) > x := by
  obtain ⟨hf1, -⟩ := freeFrom_range t b (t.card + 1)
  have hle : (t.filter (fun y => y ≥ b)).card ≤ t.card :=
      Finset.card_filter_le _ _
  have hfree := freeFrom_free t b (t.card + 1) (by omega)
  by_contra hc
  exact hfree (h _ ⟨hf1, by omega⟩)

theorem cgWinFacts_l_pure {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ : NodeID) (X : Finset SeqNum)
    (h1 : GBase st src at_ ∧ GBase st' src at_ ∧ ¬ GS5 st src ∧ ¬ GS5 st' src)
    (h2 : gLeader st' = gLeader st ∧ maxEpoch st' = maxEpoch st ∧
      st'.extra.first.second.second.params = st.extra.first.second.second.params)
    (h3 : CGWinFacts wf pcall0 codec st src at_) (h4 : maxEpoch st > 0 →
      (lMerge pcall0 codec st).isSome = true ∧ lMerge pcall0 codec st' =
        lMerge pcall0 codec st) (h5 : maxLow st' ≥ maxLow st)
    (h6 : let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
      let xl' := st'.nodes[gLeader st]!.get!.first.second.first.ledger
      xl.low ≤ xl'.low ∧ xl.exec ≤ xl'.exec ∧ xl.low ≤ xl.exec ∧
        xl'.low ≤ xl'.exec)
    (h7 : let ml := st.nodes[gLeader st]!.get!.first.second
      let ml' := st'.nodes[gLeader st]!.get!.first.second
      ml'.proposed = keptAbove (ml.proposed ∪ X) ml.ledger.low ml'.ledger.low)
    (h8 : ∀ n, n ∈ X → st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤ n)
    (h9 : let om := lMerge pcall0 codec st
      let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
      ∀ n, n ∈ X → (maxEpoch st > 0 ∧ om.isSome = true ∧ n ∈ om.get!.m) ∨
        (∀ m, xl.exec ≤ m ∧ m < n → m ∈ ReplicatedLogServiceRestriction.taken
            pcall0 codec st))
    (h10 : let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
      let xl' := st'.nodes[gLeader st]!.get!.first.second.first.ledger
      ∀ m, m ∈ xl.log ∧ m ≥ xl'.low → m ∈ xl'.log)
    (h11 : let om := lMerge pcall0 codec st
      let ml' := st'.nodes[gLeader st]!.get!.first.second
      ∀ n, n ∈ ml'.ledger.log → n ∈ ml'.proposed ∨
        (maxEpoch st > 0 ∧ om.isSome = true ∧ n ∈ om.get!.m))
    (h12 : ∀ n : SeqNum,
      Dafny.IMap.Mem st'.extra.first.first.sent (n, maxEpoch st) → n < win st)
    (h13 : let ml' := st'.nodes[gLeader st]!.get!.first.second
      ∀ k, k ∈ ml'.inflight → ml'.inflight.get! k ≥ ml'.ledger.low)
    (h14 : gMissing wf st' src at_ ⊆ gMissing wf st src at_) :
    CGWinFacts wf pcall0 codec st' src at_ := by
  obtain ⟨hL, hE, hP⟩ := h2
  have hLM : lMerge pcall0 codec st' = lMerge pcall0 codec st ∨
      maxEpoch st = 0 := by
    by_cases he : maxEpoch st > 0
    · exact Or.inl (h4 he).2
    · exact Or.inr (by omega)
  have hmg : ∀ n, (maxEpoch st' > 0 ∧ (lMerge pcall0 codec st').isSome = true ∧
      n ∈ (lMerge pcall0 codec st').get!.m) ↔
      (maxEpoch st > 0 ∧ (lMerge pcall0 codec st).isSome = true ∧
      n ∈ (lMerge pcall0 codec st).get!.m) := by
    intro n; rw [hE]
    rcases hLM with h | h
    · rw [h]
    · simp [h]
  dsimp only at h6 h7 h9 h10 h11 h13
  obtain ⟨l1, l2, l3, l4⟩ := h6
  unfold SeqNum at *
  have hGM : ∀ m, m ∈ gMissing wf st' src at_ →
      m ≥ st'.nodes[gLeader st]!.get!.first.second.first.ledger.low ∧
      m ∉ st'.nodes[gLeader st]!.get!.first.second.first.ledger.log := by
    intro m hm
    simp only [gMissing, hL, Finset.mem_filter, HasSlot, not_or, not_lt] at hm
    exact ⟨hm.2.2, hm.2.1⟩
  have hMH : mhOf pcall0 codec st' = mhOf pcall0 codec st := by
    simp only [mhOf, hE]
    rcases hLM with h | h
    · rw [h]
    · simp [h]
  have hRL : rLo st' ≥ rLo st := by simp only [rLo, hL]; exact l1
  have hWin : win st' ≥ win st := by simp only [win, rLo, hL, hP]; omega
  unfold CGWinFacts at h3 ⊢
  dsimp only at h3 ⊢
  obtain ⟨g1, g2, g3, g4, g6, g7, g8⟩ := h3
  simp only [fsOf, ReplicatedLogServiceRestriction.taken] at g6 ⊢
  rw [hL, hE] at ⊢
  rw [hMH, hP]
  generalize hom' : lMerge pcall0 codec st' = om' at *
  generalize hom : lMerge pcall0 codec st = om at *
  simp only [ReplicatedLogServiceRestriction.taken, hom] at h9
  set ml := st.nodes[gLeader st]!.get!.first.second with hml
  set ml' := st'.nodes[gLeader st]!.get!.first.second with hml'
  have hmo : maxEpoch st > 0 ∧ om'.isSome = true → om' = om :=
      fun h => (h4 h.1).2
  have hW4 : ∀ n, n ∈ ml'.proposed → n ≥ ml'.ledger.low := by
    intro n hn
    rw [h7, keptAbove] at hn
    split at hn
    · exact (Finset.mem_filter.1 hn).2
    · rcases Finset.mem_union.1 hn with h | h
      · have := g3 n h; unfold SeqNum at *; omega
      · have := h8 n h; unfold SeqNum at *; (leaf_norm at *; omega)
  have hkept : ∀ n, n ∈ ml.proposed ∪ X → n ≥ ml'.ledger.low →
      n ∈ ml'.proposed := by
    intro n hn hlo
    rw [h7, keptAbove]
    split
    · exact Finset.mem_filter.2 ⟨hn, hlo⟩
    · exact hn
  have hTT : ∀ m, m ∈ (ml.proposed ∪ ml.ledger.log.keys ∪
        if maxEpoch st > 0 ∧ om.isSome = true then om.get!.m.keys else ∅) →
      m ≥ ml'.ledger.low →
      m ∈ (ml'.proposed ∪ ml'.ledger.log.keys ∪
        if maxEpoch st > 0 ∧ om.isSome = true then om.get!.m.keys else ∅) := by
    intro m hm hlo
    simp only [Finset.mem_union, Dafny.Map.mem_keys] at hm ⊢
    rcases hm with (h | h) | h
    · exact Or.inl (Or.inl (hkept m (Finset.mem_union_left _ h) hlo))
    · exact Or.inl (Or.inr (h10 m ⟨h, hlo⟩))
    · exact Or.inr h
  have hB : ∀ x, ml.ledger.low ≤ x →
      (if maxEpoch st > 0 ∧ om.isSome = true ∧
          om.get!.low > x then om.get!.low else x) = x := by
    intro x hx
    split
    next hc =>
      have := (g1 ⟨hc.1, hc.2.1⟩).1
      unfold SeqNum at *; omega
    · rfl
  rw [hB _ (by omega)] at g6
  have hW5 : ∀ n, n ∈ ml'.proposed →
      ¬ (maxEpoch st > 0 ∧ om.isSome = true ∧ n ∈ om.get!.m) →
      n < freeFrom (ml'.proposed ∪ ml'.ledger.log.keys ∪
        if maxEpoch st > 0 ∧
          om.isSome = true then om.get!.m.keys else ∅) ml'.ledger.exec
        ((ml'.proposed ∪ ml'.ledger.log.keys ∪
        if maxEpoch st > 0 ∧
           om.isSome = true then om.get!.m.keys else ∅).card + 1) := by
    intro n hn hnm
    have hn0 : n ∈ ml.proposed ∪ X := by
      rw [h7, keptAbove] at hn
      split at hn
      · exact (Finset.mem_filter.1 hn).1
      · exact hn
    have hrun : ∀ m, ml.ledger.exec ≤ m ∧ m < n →
        m ∈ (ml.proposed ∪ ml.ledger.log.keys ∪
        if maxEpoch st > 0 ∧ om.isSome = true then om.get!.m.keys else ∅) := by
      rcases Finset.mem_union.1 hn0 with h | h
      · rcases g6 n h with h' | h'
        · intro m hm
          have hlt := lt_trans hm.2 h'
          have hr := (freeFrom_range _ _ _).2 m ⟨hm.1, hlt⟩
          convert hr using 3
        · exact absurd ⟨h'.1.1, h'.1.2, h'.2⟩ hnm
      · rcases h9 n h with h' | h'
        · exact absurd h' hnm
        · exact h'
    apply free_above
    intro m hm
    unfold SeqNum at *
    by_cases hmn : m < n
    · exact hTT m (hrun m ⟨by (leaf_norm at *; omega), hmn⟩) (by (leaf_norm at *; omega))
    · have : m = n := by omega
      subst this
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl hn)
  rw [hE] at hmg
  have hmg' : ∀ n, ((maxEpoch st > 0 ∧ om'.isSome = true) ∧ n ∈ om'.get!.m) ↔
      ((maxEpoch st > 0 ∧ om.isSome = true) ∧ n ∈ om.get!.m) := by
    intro n; simpa only [and_assoc] using hmg n
  have hK :
      (if maxEpoch st > 0 ∧ om'.isSome = true then om'.get!.m.keys else ∅) =
      (if maxEpoch st > 0 ∧ om.isSome = true then om.get!.m.keys else ∅) := by
    by_cases hc : maxEpoch st > 0 ∧ om'.isSome = true
    · rw [hmo hc]
    · have hc' : ¬ (maxEpoch st > 0 ∧ om.isSome = true) := fun h =>
        hc ⟨h.1, by rw [(h4 h.1).2]; exact h.2⟩
      simp only [hc, hc', ↓reduceIte]
  have hB' : (if maxEpoch st > 0 ∧ om'.isSome = true ∧
      om'.get!.low > ml'.ledger.exec then
      om'.get!.low else ml'.ledger.exec) = ml'.ledger.exec := by
    split
    next hc =>
      have he := hmo ⟨hc.1, hc.2.1⟩
      subst he
      have := (g1 ⟨hc.1, hc.2.1⟩).1
      unfold SeqNum at *; (leaf_norm at *; omega)
    · rfl
  simp only [hB', hK, hmg']
  refine ⟨?_, fun n hn => lt_of_lt_of_le (h12 n hn) hWin, hW4, h13,
      ?_, ?_, ?_⟩
  · intro h
    have he := hmo h
    subst he
    have := g1 h
    exact ⟨by unfold SeqNum at *; (leaf_norm at *; omega), this.2⟩
  · intro n hn
    by_cases hnm : maxEpoch st > 0 ∧ om.isSome = true ∧ n ∈ om.get!.m
    · exact Or.inr ⟨⟨hnm.1, hnm.2.1⟩, hnm.2.2⟩
    · exact Or.inl (hW5 n hn hnm)
  · intro n hn
    rcases h11 n hn with h | h
    · exact Or.inl h
    · exact Or.inr ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · omega

theorem adopting_above_gs {M : Type}
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (mc : CoreAPI.Query) (ep : EpochMultiviewAPI.Query)
    (cp : EpochMultiviewAPI.CheckPayloadAtQ)
    (ce : EpochMultiviewAPI.CheckEpochQ)
    (h : (ReplicatedLogServiceImplementation.adopting codec evt mc ep cp
        ce).isSome = true) :
    (ReplicatedLogServiceImplementation.adopting codec evt mc ep cp ce).get!.1 >
      mc.epoch () := by
  revert h
  simp only [ReplicatedLogServiceImplementation.adopting]
  generalize (if (ep.nowCertificate cp).isSome = true then ep.nowCertificate cp
    else ReplicatedLogServiceImplementation.learnedCert codec evt ce) = c
  split
  next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    intro _; exact hc.2
  · simp

private theorem inflight_held_gs {M P1 P2 P4 : Type}
    (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (h : NodeID) (hinv : InvarHelper wf pcall0 codec st)
    (hh : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    ∀ x, x ∈ st.nodes[h]!.get!.first.second.second.inflight →
      x ∈ st.nodes[h]!.get!.first.second.second.held := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hg, -⟩ := hinv
  exact (hg.2.1 h hh).2.2.2.2.2.2

theorem cr_installed_low {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (q : Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : match tr.base with
      | .local_ dest _ _ =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | .global _ => False)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    match tr.base with
    | .local_ id ctx _ =>
      let n := st.nodes[id]!.get!.first.second
      let n' := (nextState wf pcall0 cparams crypto codec st tr (some q)).nodes[id]!.get!.first.second
      let C := (ReplicatedLogServiceImplementation.contextJ wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx).first.second
      (C.second.installed () = none ∧ n'.first.ledger.low = n.first.ledger.low) ∨
      (C.second.installed () = some (n'.first.ledger.low,
          fun s => ExecutionLedger.expected n'.first.ledger s) ∧
        n'.first.ledger.low > n.first.ledger.low)
    | .global _ => True := by
  have hv := stepViewsL_at wf pcall0 cparams crypto codec st tr (some q) h1 rfl
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => trivial
  | local_ d ctx l =>
  simp only [StepViewsL] at hv
  simp only at h1 h2 h3 ⊢
  obtain ⟨-, -, hlm, -, -⟩ := hv
  have hP := (query_leaf_parts wf pcall0 crypto codec st d _ q h2 h1).1.2.1
  have hI := hP.2.2.2.2.2.2.2.2.2.2.1
  set C := (ReplicatedLogServiceImplementation.contextJ wf codec
    (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q ctx).first.second with hC
  set n := st.nodes[d]!.get!.first.second with hn
  rw [CoreView.tr1_eq] at hlm
  have hl1 := (CoreView.l1Of_timeout (coreCodec codec) (coreLabel codec l)).not.mpr
    ((coreLabel_timeout_iff codec l).not.mpr h3)
  have hpost := LeafStep.lm_post (lpc pcall0 codec) crypto
    (AbstractProtocol2Sum.codec1 (coreCodec codec)) (lmSt st) d C.first
    (CoreView.l1Of (coreCodec codec) (coreLabel codec l)) ab.first.second.first n.first hl1
  dsimp only at hpost
  rw [← hlm] at hpost
  obtain ⟨hled, hl5, -⟩ := hpost
  have hins : C.second.installed () = AbstractLogManager.installedOver (lpc pcall0 codec)
      (lmSt st).extra.priv (ExecutionLedger.step C.first.wellformed
        (lmSt st).extra.params.issuers (lmSt st).extra.params.period n.first.ledger
        (C.first.record) (C.first.run)).1 (C.first.stable) := hI _ _ _ _
  rw [LeafStep.installedOver_eq, ← hl5] at hins
  rw [hled]
  have hlow := LeafStep.step_low C.first.wellformed (lmSt st).extra.params.issuers
    (lmSt st).extra.params.period n.first.ledger (C.first.record) (C.first.run)
  rw [← hl5] at hlow
  by_cases hs : LeafStep.Stabilizes (lpc pcall0 codec) (lmSt st).extra.priv
      (LeafStep.lmNode5 (lpc pcall0 codec) crypto (lmSt st)
        ⟨.local_ d C.first (CoreView.l1Of (coreCodec codec) (coreLabel codec l)),
          ab.first.second.first⟩ n.first).ledger.low (C.first.stable)
  · right
    rw [ite_eq_left hs] at hins
    rw [LeafStep.ledgerAfter_stab _ _ _ _ hs, hins]
    refine ⟨?_, ?_⟩
    · simp only [LeafStep.ledgerAfter, ite_eq_left hs]
    · rw [← hlow]; exact hs.2.1
  · left
    rw [ite_eq_right hs] at hins
    refine ⟨hins, ?_⟩
    simp only [LeafStep.ledgerAfter, ite_eq_right hs]
    exact hlow

theorem crNode2_keeps {Nonce : Type} (st : AbstractCoreReq.State) (dest : NodeID)
    (ctx : CoreReqAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCoreReq.ExtraTransition) (node : AbstractCoreReq.Node)
    (h : (ctx.newCertificate).isNone = true ∨
      (ctx.newCertificate).get!.1 ≤ node.epoch) :
    (LeafStep.crNode2 st ⟨.local_ dest ctx l, abs⟩ node).epoch = node.epoch ∧
    (LeafStep.crNode2 st ⟨.local_ dest ctx l, abs⟩ node).ecert = node.ecert := by
  have hA : AbstractCoreReq.adopt node (ctx.newCertificate)
      (LeafStep.crNow st ⟨.local_ dest ctx l, abs⟩ node) = node := by
    simp only [AbstractCoreReq.adopt]
    split
    next c hc =>
      rw [hc] at h
      simp only [Option.isNone_some, Bool.false_eq_true, Option.get!_some,
          false_or] at h
      simp only [show ¬ c.1 > node.epoch by omega, ↓reduceIte]
    · rfl
  unfold LeafStep.crNode2
  dsimp only
  rw [hA]
  split
  · simp only [AbstractCoreReq.unflight]
    exact ⟨(LeafStep.cr_release_bounds _ _).2.2.1, (LeafStep.cr_release_bounds _ _).2.2.2.1⟩
  · exact ⟨(LeafStep.cr_release_bounds _ _).2.2.1, (LeafStep.cr_release_bounds _ _).2.2.2.1⟩

theorem good_l_no_adopt {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let l := gLeader st
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let mn := st.nodes[l]!.get!.first.second
    (match qy with
     | some q => (stepAdopting codec evt q).isNone = true
     | none => True) ∧
    (match qy with
     | some q =>
       let T2 := crTr wf crypto codec tr q
       (match T2.base with
        | .local_ mdest mctx ml =>
          ¬ (match ml with | .timeout _ => True | _ => False) ∧ mdest = l ∧
          (let nc := mctx.newCertificate
           nc.isNone = true ∨ nc.get!.1 ≤ mn.epoch)
        | .global _ => False) ∧
       (LeafStep.crNode4 (cpc pcall0 codec) crypto (crSt st) T2 mn.second).epoch =
         (LeafStep.crNode2 (crSt st) T2 mn.second).epoch ∧
       st'.nodes[l]!.get!.first.second.second =
         AbstractCoreReq.nextNodeLocal (cpc pcall0 codec) crypto
           (AbstractProtocol2Sum.codec2 (coreCodec codec)) (crSt st) T2 mn.second
     | none => True) ∧
    (∀ x, x ∈ mn.inflight → x ∈ mn.held) ∧
    st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
    mn.epoch = maxEpoch st := by
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  have hA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_
      cnt hctx hcg hloc
  dsimp only at hA
  obtain ⟨hlen, hsome, -, -, -, -, -, hme, -, -, -⟩ := hA
  obtain ⟨⟨hinv, hqv, -⟩, -, -⟩ := hctx
  obtain ⟨hqs, hq⟩ :=
      qy_local_gs wf pcall0 cparams crypto codec st tr qy hqv hloc
  have hb := hcg.1
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hb.2.2.1, hb.2.2.2.1⟩
  have hep : st.nodes[gLeader st]!.get!.first.second.second.epoch = maxEpoch st := by
    have := (maxEpoch_is st _ hl).1 _ hl
    have h5s := h2.2
    simp only [GS5, not_lt] at h5s
    omega
  have harr := inflight_held_gs wf pcall0 codec st (gLeader st) hinv hl
  have hle' := (maxEpoch_is _ (gLeader st)
    ⟨hlen ▸ hl.1, (hsome _ hl.1).trans hl.2⟩).1
    (gLeader st) ⟨hlen ▸ hl.1, (hsome _ hl.1).trans hl.2⟩
  rw [hme] at hle'
  obtain ⟨hd, -⟩ := h2
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => simp only at h3
  | local_ id ctx l =>
    cases qy with
    | none => simp at hqs
    | some q =>
      have hle := hle'
      simp only at hd h3
      subst hd
      have hq' := hq _ ctx l q rfl rfl
      have hcr := stepViewsL_cr wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx l, abs⟩ q hloc
      simp only at hcr
      have hcc :=
        cCtx_shape3 wf crypto codec (⟨.local_ (gLeader st) ctx l, abs⟩ :
        Transition P1 P2 P4 Nonce) q trivial
      dsimp only at hcc
      obtain ⟨l', hT, hl'⟩ := crTr_local wf crypto codec (gLeader st) ctx l abs q h3
      rw [hT] at hcr
      dsimp only
      rw [hT]
      dsimp only
      set C := (ReplicatedLogServiceImplementation.contextJ wf codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q
          ctx).first.second with hC
      set mn := st.nodes[gLeader st]!.get!.first.second with hmn
      have hnc : C.second.newCertificate = stepAdopting codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q :=
        hcc.2.2.2.2.1
      have hpost := LeafStep.cr_post (cpc pcall0 codec) crypto
        (AbstractProtocol2Sum.codec2 (coreCodec codec)) (crSt st) (gLeader st) C.second l'
        abs.first.second.second mn.second hl'
      have h4e := LeafStep.crNode4_epoch (cpc pcall0 codec) crypto (crSt st)
        (gLeader st) C.second l' abs.first.second.second mn.second
      have h2e := LeafStep.crNode2_epoch (crSt st) (gLeader st) C.second l'
        abs.first.second.second mn.second
      dsimp only at hpost h4e
      rw [hcr, hpost.1.2.2.1] at hle
      have hnone : (stepAdopting codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l))
          q).isNone = true := by
        by_contra hsm
        have hsome' : (stepAdopting codec
            (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l))
              q).isSome = true := by
          cases h : stepAdopting codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q
          · simp [h] at hsm
          · rfl
        obtain ⟨-, hqp⟩ :=
            query_parts wf pcall0 cparams crypto codec st _ _ q hq' hl
        have hqe := hqp.2.2.2.2.2.1.1
        have hgt : (stepAdopting codec
            (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l))
            q).get!.1 > mn.second.epoch := by
          rw [← hqe]
          exact adopting_above_gs _ _ _ _ _ _ hsome'
        rw [h2e, hnc, ite_eq_left ⟨hsome', hgt⟩] at h4e
        rcases h4e with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
      have h22 : (LeafStep.crNode2 (crSt st)
          ⟨.local_ (gLeader st) C.second l', abs.first.second.second⟩ mn.second).epoch =
          mn.second.epoch := by
        rw [h2e, hnc]
        have : ¬ ((stepAdopting codec (EnumeratedNetwork.transitionEvent crypto
            (.local_ (gLeader st) ctx l)) q).isSome = true) := by
          cases h : stepAdopting codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q
          · simp
          · simp [h] at hnone
        rw [ite_eq_right (fun h => this h.1)]
      have h44 : (LeafStep.crNode4 (cpc pcall0 codec) crypto (crSt st)
          ⟨.local_ (gLeader st) C.second l', abs.first.second.second⟩ mn.second).epoch =
          (LeafStep.crNode2 (crSt st)
          ⟨.local_ (gLeader st) C.second l', abs.first.second.second⟩ mn.second).epoch := by
        rcases h4e with ⟨e, -⟩ | ⟨e, -⟩
        · exact e
        · omega
      exact ⟨hnone, ⟨⟨hl', rfl, Or.inl (by rw [hnc]; exact hnone)⟩, h44, hcr⟩, harr, hlen,
        (hsome _ hl.1).trans hl.2, hep⟩

theorem lMerge_l {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let l := gLeader st
    let e := maxEpoch st
    let mn := st.nodes[l]!.get!.first.second
    qy.isSome = true ∧ LOk st' ∧ gLeader st' = l ∧ maxEpoch st' = e ∧
    st'.nodes[l]!.get!.first.second.second.ecert = mn.ecert ∧
      st'.nodes[l]!.get!.first.second.second.epoch = e ∧ mn.epoch = e ∧
    (e > 0 → (lMerge pcall0 codec st).isSome = true ∧ lMerge pcall0 codec st' =
        lMerge pcall0 codec st) ∧
    (e > 0 → match qy with
      | some q => edgeCheckEpoch q e mn.ecert () = true ∧
        edgeMerge q e mn.ecert = lMerge pcall0 codec st
      | none => False) := by
  have h1c := h1
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  have hA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_
      cnt hctx hcg hloc
  dsimp only at hA
  obtain ⟨hlen, hsome, -, -, -, -, -, hme, hgl, -, hgb'⟩ := hA
  obtain ⟨⟨hinv, hqv, -⟩, -, -⟩ := hctx
  obtain ⟨hqs, hq⟩ :=
      qy_local_gs wf pcall0 cparams crypto codec st tr qy hqv hloc
  have hSC := state_checks_step wf pcall0 cparams crypto codec st tr qy hloc hqs
    (qy_match_gs wf pcall0 cparams crypto codec st tr qy hloc hqs hq) hinv
  have hml := mc_lead_shape wf pcall0 cparams crypto codec st tr qy hloc hqs
    (qy_match_gs wf pcall0 cparams crypto codec st tr qy hloc hqs hq) hinv
  have hb := hcg.1
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hb.2.2.1, hb.2.2.2.1⟩
  have hep : st.nodes[gLeader st]!.get!.first.second.second.epoch = maxEpoch st := by
    have := (maxEpoch_is st _ hl).1 _ hl
    have h5s := h2.2
    simp only [GS5, not_lt] at h5s
    omega
  have hEC : EcertInvar pcall0 codec st := by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hinv; exact h
  have hEC' := hEC _ hl
  have hLOk := gBase_lOk _ _ _ hgb'
  dsimp only at hSC
  obtain ⟨-, hSM, -⟩ := hSC
  obtain ⟨hd, hn5⟩ := h2
  cases qy with
  | none => simp at hqs
  | some q =>
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => exact hloc.elim
  | local_ d ctx l =>
  simp only at hd hml
  subst hd
  have hq' := hq _ ctx l q rfl rfl
  obtain ⟨-, -, hTO, hNA, -⟩ := hml
  have hee : (nextState wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx l, abs⟩
        (some q)).nodes[gLeader st]!.get!.first.second.second.ecert =
          st.nodes[gLeader st]!.get!.first.second.second.ecert ∧
      (nextState wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx l, abs⟩
        (some q)).nodes[gLeader st]!.get!.first.second.second.epoch =
          st.nodes[gLeader st]!.get!.first.second.second.epoch := by
    cases l with
    | timeout t =>
      obtain ⟨e1, e2, -⟩ := hTO (by simp [EnumeratedNetwork.transitionEvent])
      exact ⟨e2, e1⟩
    | interrupt =>
      have hNo := good_l_no_adopt wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx .interrupt, abs⟩ (some q) src at_ cnt h1c
          ⟨rfl, hn5⟩ (by simp)
      obtain ⟨hna, -⟩ := hNo
      obtain ⟨e1, e2, -⟩ := hNA ⟨by simp [EnumeratedNetwork.transitionEvent], hna⟩
      exact ⟨e2, e1⟩
    | message a b c d =>
      have hNo := good_l_no_adopt wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx (.message a b c d), abs⟩ (some q) src at_ cnt h1c
          ⟨rfl, hn5⟩ (by simp)
      obtain ⟨hna, -⟩ := hNo
      obtain ⟨e1, e2, -⟩ := hNA ⟨by simp [EnumeratedNetwork.transitionEvent], hna⟩
      exact ⟨e2, e1⟩
  have hSP := step_checks_pointwise wf pcall0 cparams crypto codec st
      (gLeader st) _ q hq' hl
  dsimp only at hSP
  refine ⟨rfl, hLOk, hgl, hme, hee.1, hee.2.trans hep, hep, ?_, ?_⟩
  · intro he
    have hms := (hEC'.2 (by rw [hep]; exact he)).2
    rw [hep] at hms
    refine ⟨hms, ?_⟩
    simp only [lMerge, hme, hgl, hee.1]
    exact hSM _ _ hms
  · intro he
    have hce := hEC'.2 (by rw [hep]; exact he)
    rw [hep] at hce
    refine ⟨by rw [hSP.1]; exact hce.1, ?_⟩
    rw [hSP.2.1]
    rfl

theorem l_log_w9_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (n : SeqNum) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : CGSent wf st src ∧
      (maxEpoch st > 0 → (lMerge pcall0 codec st).isSome = true →
        n ≥ (lMerge pcall0 codec st).get!.low))
    (h4 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧
           st'.nodes[gLeader st]!.isSome = true ∧
      n ∈ st'.nodes[gLeader st]!.get!.first.second.first.ledger.log ∧
        n ≥ st'.nodes[gLeader st]!.get!.first.second.first.ledger.low ∧
      st'.nodes[gLeader st]!.get!.first.second.first.ledger.low ≥
        st.nodes[gLeader st]!.get!.first.second.first.ledger.low ∧
      (∀ m, m ∈ st.nodes[gLeader st]!.get!.first.second.second.proposed ∧
        m ≥ st'.nodes[gLeader st]!.get!.first.second.first.ledger.low →
        m ∈ st'.nodes[gLeader st]!.get!.first.second.second.proposed))
    (h5 : let e := maxEpoch st
      let mn := st.nodes[gLeader st]!.get!.first.second
      e > 0 → match qy with
        | some q => edgeCheckEpoch q e mn.ecert () = true ∧
          edgeMerge q e mn.ecert = lMerge pcall0 codec st
        | none => False)
    (h6 : maxEpoch st > 0 → (lMerge pcall0 codec st).isSome = true) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let om := lMerge pcall0 codec st
    n ∈ st'.nodes[gLeader st]!.get!.first.second.second.proposed ∨
        (maxEpoch st > 0 ∧ om.isSome = true ∧ n ∈ om.get!.m) := by
  have h5' : maxEpoch st > 0 → ∀ q, qy = some q → edgeCheckEpoch q (maxEpoch st)
        st.nodes[gLeader st]!.get!.first.second.second.ecert () = true ∧
      edgeMerge q (maxEpoch st) st.nodes[gLeader st]!.get!.first.second.second.ecert =
        lMerge pcall0 codec st := by
    intro he q hq; subst hq; exact h5 he
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  obtain ⟨⟨hinv, hqv, -⟩, -, -⟩ := hctx
  obtain ⟨hqs, hq⟩ :=
      qy_local_gs wf pcall0 cparams crypto codec st tr qy hqv hloc
  obtain ⟨hb, -, -, hvote, -⟩ := hcg
  obtain ⟨hsent, hlom⟩ := h3
  dsimp only
  have h4' := h4
  obtain ⟨hlen', hl', hn, hnlo, hlow, hprop⟩ := h4'
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hb.2.2.1, hb.2.2.2.1⟩
  have hrec :
      RecordedSomewhere (nextState wf pcall0 cparams crypto codec st tr qy) n :=
    ⟨gLeader st, hlen' ▸ hl.1, hl', Or.inl hn⟩
  have hlog := good_rec_log wf pcall0 cparams crypto codec st tr qy n hloc hqs
    (qy_match_gs wf pcall0 cparams crypto codec st tr qy hloc hqs hq) hinv hrec
  have hnlo0 : n ≥ st.nodes[gLeader st]!.get!.first.second.first.ledger.low :=
      le_trans hlow hnlo
  obtain ⟨hd, -⟩ := h2
  cases qy with
  | none => simp at hqs
  | some q =>
  revert hd hq hloc
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => intro h; exact h.elim
  | local_ d ctx l =>
      intro hloc hd hq
      simp only at hd
      subst hd
      have hq' := hq _ ctx l q rfl rfl
      have hdec := good_decided wf pcall0 cparams crypto codec st (gLeader st) _
        q n hq' hl hinv ⟨hvote, hb.2.2⟩ hlog hnlo0
      dsimp only at hdec
      rcases hdec with ⟨hm, -⟩ | ⟨he, hall⟩
      · left
        have := (hsent n hnlo0).1 hm
        exact hprop n ⟨this, hnlo⟩
      · right
        obtain ⟨hck, hmg⟩ := h5' he q rfl
        have hsome := h6 he
        refine ⟨he, hsome, ?_⟩
        have hlo := hlom he hsome
        rw [← hmg] at hsome hlo ⊢
        exact hall _ ⟨hck, hsome, hlo⟩

theorem remove_filter_gs (xs : List CoreAPI.Key)
    (key : CoreAPI.Key) :
    CoreAPI.remove xs key = xs.filter (fun x => x != key) := by
  induction xs with
  | nil => simp [CoreAPI.remove]
  | cons x xs ih =>
    rw [CoreAPI.remove]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero,
      List.drop_one, List.tail_cons, ih, List.filter_cons]
    by_cases h : x = key <;> simp [h]

theorem noDupK_iff_gs (arr : List CoreAPI.Key) : NoDupK arr ↔
    arr.Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem, NoDupK]
  constructor
  · intro h i j hi hj hij
    have := h i j ⟨hij, hj⟩
    simpa [getElem!_pos arr i hi, getElem!_pos arr j hj] using this
  · intro h i j ⟨hij, hj⟩
    have hi : i < arr.length := by omega
    rw [getElem!_pos arr i hi, getElem!_pos arr j hj]
    exact h i j hi hj hij

theorem aheadSet_cons_gs (x : CoreAPI.Key)
    (rest : List CoreAPI.Key) (key : CoreAPI.Key) :
    aheadSet (x :: rest) key = if x =
      key then ∅ else {x} ∪ aheadSet rest key := rfl

theorem good_ahead_in (arr : List CoreAPI.Key)
    (key : CoreAPI.Key) :
    ∀ x, x ∈ aheadSet arr key → x ∈ arr ∧ x ≠ key := by
  induction arr with
  | nil => intro x hx; simp [aheadSet] at hx
  | cons y rest ih =>
    intro x hx
    rw [aheadSet_cons_gs] at hx
    split at hx
    · simp at hx
    · rcases Finset.mem_union.1 hx with h | h
      · rw [Finset.mem_singleton] at h; subst h; exact ⟨List.mem_cons_self, ‹_›⟩
      · exact ⟨List.mem_cons_of_mem _ (ih x h).1, (ih x h).2⟩

theorem good_count_is (arr : List CoreAPI.Key) (key : CoreAPI.Key)
    (infl : Dafny.Map CoreAPI.Key SeqNum) (h : NoDupK arr) :
    countAhead arr key infl = (aheadSet arr key \ infl.keys).card := by
  rw [noDupK_iff_gs] at h
  induction arr with
  | nil => simp [countAhead, aheadSet]
  | cons x rest ih =>
    rw [List.nodup_cons] at h
    simp only [countAhead, aheadSet_cons_gs]
    split
    · simp
    · have hx : x ∉ aheadSet rest key :=
          fun hx => h.1 (good_ahead_in rest key x hx).1
      rw [ih h.2, Finset.union_sdiff_distrib]
      split
      · have : {x} \ infl.keys = ∅ := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_singleton,
              Dafny.Map.mem_keys]
          simp only [Finset.notMem_empty, iff_false, not_and, not_not]
          rintro rfl; assumption
        rw [this, Finset.empty_union]; omega
      · have : {x} \ infl.keys = {x} := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_singleton,
              Dafny.Map.mem_keys]
          constructor
          · exact fun h => h.1
          · rintro rfl; exact ⟨rfl, ‹_›⟩
        rw [this, Finset.card_union_of_disjoint]
        · simp
        · rw [Finset.disjoint_singleton_left]
          exact fun hh => hx (Finset.mem_sdiff.1 hh).1

theorem good_ahead_remove (arr : List CoreAPI.Key)
    (k key : CoreAPI.Key) (h : k ≠ key) :
    aheadSet (CoreAPI.remove arr k) key ⊆ aheadSet arr key ∧
    (key ∈ arr ↔ key ∈ CoreAPI.remove arr k) ∧
    (∀ x, x ∈ CoreAPI.remove arr k → x ∈ arr ∧ x ≠ k) := by
  rw [remove_filter_gs]
  refine ⟨?_, ?_, ?_⟩
  · induction arr with
    | nil => simp [aheadSet]
    | cons y rest ih =>
      rw [List.filter_cons]
      by_cases hy : y = k
      · subst hy
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        refine le_trans ih ?_
        rw [aheadSet_cons_gs]
        simp only [h, ↓reduceIte]
        exact Finset.subset_union_right
      · have : (y != k) = true := by simpa using hy
        simp only [this, ↓reduceIte, aheadSet_cons_gs]
        split
        · exact le_refl _
        · exact Finset.union_subset_union (le_refl _) ih
  · simp only [List.mem_filter, bne_iff_ne, ne_eq]
    exact ⟨fun h' => ⟨h', fun e => h e.symm⟩, fun h' => h'.1⟩
  · intro x hx
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hx
    exact ⟨hx.1, hx.2⟩

theorem good_ahead_append (arr : List CoreAPI.Key)
    (x key : CoreAPI.Key)
    (h : key ∈ arr) : aheadSet (arr ++ [x]) key = aheadSet arr key := by
  induction arr with
  | nil => simp at h
  | cons y rest ih =>
    simp only [List.cons_append, aheadSet_cons_gs]
    split
    · rfl
    · have : key ∈ rest := by
        rcases List.mem_cons.1 h with h' | h'
        · exact absurd h'.symm ‹_›
        · exact h'
      rw [ih this]

theorem poolKept_refl_gs (node : AbstractCoreReq.Node)
    (key : CoreAPI.Key) : PoolKept node node key :=
  ⟨id, le_refl _, fun _ h => h, fun _ h => h.2, fun _ h =>
    ⟨h, rfl⟩, fun h => h.1, fun _ h => ⟨h, rfl⟩, fun _ h => absurd h.1 h.2⟩

theorem good_releaseKey_pool (node : AbstractCoreReq.Node)
    (k key : CoreAPI.Key)
    (h1 : k ≠ key) (h2 : ∀ x, x ∈ node.inflight → x ∈ node.held) :
    PoolKept node (AbstractCoreReq.releaseKey node k) key ∧
    (∀ x, x ∈ (AbstractCoreReq.releaseKey node k).inflight →
      x ∈ (AbstractCoreReq.releaseKey node k).held) ∧
    (key ∈ node.held → key ∈ (AbstractCoreReq.releaseKey node k).held) := by
  by_cases hk : k ∈ node.held
  · have hr := good_ahead_remove node.arrivals k key h1
    have hrk : AbstractCoreReq.releaseKey node k = { node with
        held := node.held.erase k,
        arrivals := CoreAPI.remove node.arrivals k,
        inflight := node.inflight.erase k,
        since := node.since.erase k,
        load := if node.load > 0 then node.load - 1 else 0,
        allocation := node.allocation.insert k.1
          (if AbstractCoreReq.allocation node k.1 > 0 then
            AbstractCoreReq.allocation node k.1 - 1 else 0) } := by
      simp only [AbstractCoreReq.releaseKey, hk, ↓reduceIte]
    rw [hrk]
    refine ⟨⟨fun h => hr.2.1.1 h, hr.1, fun x hx => (hr.2.2 x hx).1, ?_, ?_, ?_,
        ?_, ?_⟩, ?_, ?_⟩
    · intro x ⟨hx, hxi⟩
      have hxr := good_ahead_in _ key x hx
      have := (hr.2.2 x hxr.1).2
      simp only [Dafny.Map.mem_erase]
      exact ⟨this, hxi⟩
    · intro k' hk'
      simp only [Dafny.Map.mem_erase] at hk'
      exact ⟨hk'.2, Dafny.Map.get!_erase_of_ne _ _ _ hk'.1⟩
    · rintro ⟨hki, -⟩
      simp only [Dafny.Map.mem_erase]
      exact ⟨fun e => h1 e.symm, hki⟩
    · intro k' hk'
      simp only [Dafny.Map.mem_erase] at hk'
      exact ⟨hk'.2, Dafny.Map.get!_erase_of_ne _ _ _ hk'.1⟩
    · rintro k' ⟨hk1, hk2⟩ hk3
      simp only [Dafny.Map.mem_erase, not_and] at hk2
      by_cases e : k' = k
      · subst e; exact (hr.2.2 _ hk3).2 rfl
      · exact hk2 e hk1
    · intro x hx
      simp only [Dafny.Map.mem_erase] at hx ⊢
      exact ⟨hx.1, h2 x hx.2⟩
    · intro hkh
      simp only [Dafny.Map.mem_erase]
      exact ⟨fun e => h1 e.symm, hkh⟩
  · have hrk : AbstractCoreReq.releaseKey node k = node := by
      simp only [AbstractCoreReq.releaseKey, hk, ↓reduceIte]
    rw [hrk]
    exact ⟨poolKept_refl_gs node key, h2, id⟩

theorem good_pool_trans (a b c : AbstractCoreReq.Node)
    (key : CoreAPI.Key)
    (h : PoolKept a b key ∧ PoolKept b c key) : PoolKept a c key := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩⟩ :=
      h
  refine ⟨fun h => b1 (a1 h), le_trans b2 a2, fun x hx => a3 x (b3 x hx), ?_,
      ?_, ?_, ?_, ?_⟩
  · intro x ⟨hx, hxi⟩
    exact b4 x ⟨hx, a4 x ⟨b2 hx, hxi⟩⟩
  · intro k hk
    obtain ⟨hb, hbe⟩ := b5 k hk
    obtain ⟨ha, hae⟩ := a5 k hb
    exact ⟨ha, hbe.trans hae⟩
  · intro ⟨hki, hkc⟩
    exact b6 ⟨a6 ⟨hki, (b7 key hkc).1⟩, hkc⟩
  · intro k hk
    obtain ⟨hb, hbe⟩ := b7 k hk
    obtain ⟨ha, hae⟩ := a7 k hb
    exact ⟨ha, hbe.trans hae⟩
  · intro k ⟨hka, hkc⟩ hkarr
    by_cases hkb : k ∈ b.held
    · exact b8 k ⟨hkb, hkc⟩ hkarr
    · exact a8 k ⟨hka, hkb⟩ (b3 k hkarr)

theorem good_release_pool (node : AbstractCoreReq.Node)
    (keys : List CoreAPI.Key)
    (key : CoreAPI.Key) (h1 : key ∉ keys)
    (h2 : ∀ x, x ∈ node.inflight → x ∈ node.held) :
    PoolKept node (AbstractCoreReq.release node keys) key ∧
    (key ∈ node.held → key ∈ (AbstractCoreReq.release node keys).held) ∧
    (∀ x, x ∈ (AbstractCoreReq.release node keys).inflight →
      x ∈ (AbstractCoreReq.release node keys).held) := by
  induction keys generalizing node with
  | nil =>
    simp only [AbstractCoreReq.release, List.length_nil, ↓reduceDIte]
    exact ⟨poolKept_refl_gs node key, id, h2⟩
  | cons k ks ih =>
    rw [AbstractCoreReq.release]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    have hk : k ≠ key := fun e => h1 (e ▸ List.mem_cons_self)
    have h1' : key ∉ ks := fun e => h1 (List.mem_cons_of_mem _ e)
    obtain ⟨p1, p2, p3⟩ := good_releaseKey_pool node k key hk h2
    obtain ⟨q1, q2, q3⟩ := ih (AbstractCoreReq.releaseKey node k) h1' p2
    exact ⟨good_pool_trans _ _ _ key ⟨p1, q1⟩, fun h => q2 (p3 h), q3⟩

private theorem mark_cons_gs (node : AbstractCoreReq.Node)
    (slot : SeqNum) (okey : Option CoreAPI.Key)
    (ms : List (SeqNum × Option CoreAPI.Key)) :
    ∃ node2 : AbstractCoreReq.Node,
      AbstractCoreReq.mark node ((slot, okey) :: ms) =
        AbstractCoreReq.mark node2 ms ∧
      node2.arrivals = node.arrivals ∧ node2.held = node.held ∧
      node2.since = node.since ∧ node2.epoch = node.epoch ∧
      ∀ k, (k ∈ node2.inflight ↔ k ∈ node.inflight ∨
        (okey = some k ∧ k ∈ node.held)) ∧ node2.inflight.get! k =
          if okey = some k ∧
            k ∈ node.held then slot else node.inflight.get! k := by
  rw [AbstractCoreReq.mark]
  simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
    List.getElem_cons_zero, List.drop_one, List.tail_cons]
  refine ⟨_, rfl, ?_⟩
  cases okey with
  | none => simp
  | some k0 =>
    dsimp only
    by_cases hk0 : k0 ∈ node.held
    · simp only [hk0, ↓reduceIte, Option.some.injEq, true_and]
      intro k
      simp only [Dafny.Map.mem_insert]
      by_cases e : k = k0
      · subst e; simp [hk0, Dafny.Map.get!_insert_self]
      · simp only [e, false_or, ↓reduceIte, Ne.symm e, false_and, or_false]
        exact ⟨trivial, Dafny.Map.get!_insert_of_ne _ _ _ _ e⟩
    · simp only [hk0, ↓reduceIte, Option.some.injEq, true_and]
      intro k
      refine ⟨⟨Or.inl, ?_⟩, ?_⟩
      · rintro (h | ⟨rfl, h⟩)
        · exact h
        · exact absurd h hk0
      · split
        · rename_i h; obtain ⟨rfl, h⟩ := h; exact absurd h hk0
        · rfl

theorem good_mark_pool (node : AbstractCoreReq.Node)
    (marks : List (SeqNum × Option CoreAPI.Key)) :
    let n' := AbstractCoreReq.mark node marks
    n'.arrivals = node.arrivals ∧ n'.held = node.held ∧
    (∀ k, k ∈ node.inflight → k ∈ n'.inflight ∧
      (n'.inflight.get! k = node.inflight.get! k ∨
        ∃ i : Nat, 0 ≤ i ∧ i < marks.length ∧ (marks[i]!).2 = some k)) ∧
    (∀ k, k ∈ n'.inflight →
      (k ∈ node.inflight ∧ n'.inflight.get! k = node.inflight.get! k) ∨
      ∃ i : Nat, 0 ≤ i ∧ i < marks.length ∧
        marks[i]! = (n'.inflight.get! k, some k)) ∧
    (∀ i : Nat, 0 ≤ i ∧ i < marks.length ∧ (marks[i]!).2.isSome = true ∧
      (marks[i]!).2.get! ∈ node.held → (marks[i]!).2.get! ∈ n'.inflight) ∧
    (∀ k, k ∈ n'.inflight → k ∈ node.inflight ∨ k ∈ node.held) := by
  induction marks generalizing node with
  | nil =>
    simp only [AbstractCoreReq.mark, List.length_nil, ↓reduceDIte]
    refine ⟨trivial, trivial, fun k hk => ⟨hk, Or.inl trivial⟩,
      fun k hk => Or.inl ⟨hk, trivial⟩,
      fun i hi => absurd hi.2.1 (Nat.not_lt_zero _), fun k hk => Or.inl hk⟩
  | cons m ms ih =>
    obtain ⟨slot, okey⟩ := m
    obtain ⟨node2, hm, h2a, h2h, -, -, h2i⟩ := mark_cons_gs node slot okey ms
    dsimp only
    rw [hm]
    obtain ⟨A, B, C, D, E, F⟩ := ih node2
    rw [h2a] at A; rw [h2h] at B E
    refine ⟨A, B, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hk2 : k ∈ node2.inflight := ((h2i k).1).2 (Or.inl hk)
      obtain ⟨c1, c2⟩ := C k hk2
      refine ⟨c1, ?_⟩
      rcases c2 with c2 | ⟨i, -, hi, hik⟩
      · rw [c2, (h2i k).2]
        split
        · rename_i h; exact Or.inr ⟨0, le_refl _,
              Nat.succ_pos _, by simp only [List.getElem!_cons_zero, h.1]⟩
        · exact Or.inl rfl
      · exact Or.inr ⟨i + 1, by omega, by simp only [List.length_cons]; omega,
          by simpa only [List.getElem!_cons_succ] using hik⟩
    · intro k hk
      rcases D k hk with ⟨d1, d2⟩ | ⟨i, -, hi, hik⟩
      · rw [d2, (h2i k).2]
        rcases ((h2i k).1).1 d1 with h | h
        · split
          next hh =>
            exact Or.inr ⟨0, le_refl _,
                Nat.succ_pos _, by simp only [List.getElem!_cons_zero, hh.1]⟩
          · exact Or.inl ⟨h, rfl⟩
        · simp only [h, and_self, ↓reduceIte]
          exact Or.inr ⟨0, le_refl _,
              Nat.succ_pos _, by simp only [List.getElem!_cons_zero]⟩
      · exact Or.inr ⟨i + 1, by omega, by simp only [List.length_cons]; omega,
          by simpa only [List.getElem!_cons_succ] using hik⟩
    · rintro i ⟨-, hi, hs, hh⟩
      cases i with
      | zero =>
        simp only [List.getElem!_cons_zero] at hs hh ⊢
        have hk2 : okey.get! ∈ node2.inflight := by
          refine ((h2i _).1).2 (Or.inr ⟨?_, hh⟩)
          cases okey with
          | none => simp at hs
          | some k => rfl
        exact (C _ hk2).1
      | succ i =>
        simp only [List.getElem!_cons_succ] at hs hh ⊢
        exact E i ⟨Nat.zero_le _, by
            simp only [List.length_cons] at hi; omega, hs, hh⟩
    · intro k hk
      rcases F k hk with h | h
      · rcases ((h2i k).1).1 h with h | h
        · exact Or.inl h
        · exact Or.inr h.2
      · rw [h2h] at h; exact Or.inr h

theorem good_unflight_noop (node : AbstractCoreReq.Node)
    (slot : SeqNum) (okey : List CoreAPI.Key)
    (h : ∀ k, k ∈ node.inflight ∧ node.inflight.get! k = slot → k ∈ okey) :
    AbstractCoreReq.unflight node slot okey = node := by
  simp only [AbstractCoreReq.unflight]
  have : node.inflight.filter
      (fun k => !(node.inflight.get! k == slot && !okey.contains k)) =
      node.inflight := by
    apply Dafny.Map.ext
    intro k
    rw [Dafny.Map.get?_filter]
    split
    · rfl
    next hk =>
      symm
      rw [Dafny.Map.get?_eq_none_iff]
      intro hm
      apply hk
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne, ne_eq] at hk ⊢
      by_cases hs : node.inflight.get! k = slot
      · exact Or.inr (by simp [h k ⟨hm, hs⟩])
      · exact Or.inl hs
  rw [this]

theorem track_pool_gs (node : AbstractCoreReq.Node) e v :
    (AbstractCoreReq.track node e v).arrivals = node.arrivals ∧
    (AbstractCoreReq.track node e v).inflight = node.inflight ∧
    (AbstractCoreReq.track node e v).held = node.held := by
  simp only [AbstractCoreReq.track]
  repeat' split
  all_goals simp

theorem admit_pool_gs
    (params : AbstractCoreReq.Parameters)
    (node : AbstractCoreReq.Node) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) (now : Time) :
    let nB := AbstractCoreReq.admit_ params node size expected wellformed oc now
    (∀ k, k ∈ node.held → k ∈ nB.held ∧ nB.held.get! k = node.held.get! k) ∧
    nB.inflight = node.inflight ∧ nB.epoch = node.epoch ∧
    (nB.arrivals = node.arrivals ∨ ∃ r, nB.arrivals =
        node.arrivals ++ [r]) := by
  simp only [AbstractCoreReq.admit_]
  split
  next hok =>
    cases oc with
    | none => exact ⟨fun k hk => ⟨hk, rfl⟩, rfl, rfl, Or.inl rfl⟩
    | some c =>
      dsimp only
      simp only [AbstractCoreReq.AdmitOk] at hok
      refine ⟨fun k hk => ?_, rfl, rfl, Or.inr ⟨_, rfl⟩⟩
      have hne : k ≠ c.key := by
        rintro rfl; exact hok.2.1 hk
      simp only [Dafny.Map.mem_insert]
      exact ⟨Or.inr hk, Dafny.Map.get!_insert_of_ne _ _ _ _ hne⟩
  · exact ⟨fun k hk => ⟨hk, rfl⟩, rfl, rfl, Or.inl rfl⟩

theorem learn_same_or_up_gs {Nonce : Type}
    (pcall : AbstractCoreReq.PrivateCall)
    (node : AbstractCoreReq.Node)
    (tr : AbstractCoreReq.Transition Nonce) (evt : Event) (now : Time) :
    AbstractCoreReq.learn pcall node tr evt now = node ∨
    (AbstractCoreReq.learn pcall node tr evt now).epoch > node.epoch := by
  simp only [AbstractCoreReq.learn]
  split
  next hok =>
    split
    · next msg sigs =>
      right
      simp only [AbstractCoreReq.LearnOk] at hok
      split at hok
      · obtain ⟨hs, hgt, -⟩ := hok
        simp only [AbstractCoreReq.adopt]
        revert hs hgt
        cases pcall.epochcert msg with
        | none => simp
        | some c =>
          intro _ hgt
          simp only [Option.get!_some] at hgt
          simp only [hgt, ↓reduceIte]
      · exact absurd hok id
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem poolKept_congr_gs (a a' c : AbstractCoreReq.Node)
    (key : CoreAPI.Key)
    (h1 : a'.arrivals = a.arrivals) (h2 : a'.inflight = a.inflight)
    (h3 : a'.held = a.held) (h : PoolKept a' c key) : PoolKept a c key := by
  simp only [PoolKept] at h ⊢
  rw [h1, h2, h3] at h
  exact h

private theorem crNode3_pool_gs {Nonce : Type}
    (pcall : AbstractCoreReq.PrivateCall)
    (crypto : Cryptosystem Nonce) (mst : AbstractCoreReq.State)
    (mtr : AbstractCoreReq.Transition Nonce)
    (node : AbstractCoreReq.Node)
    (h : (LeafStep.crNode3 pcall crypto mst mtr node).epoch =
        (LeafStep.crNode2 mst mtr node).epoch) : (∀ k, k ∈ (LeafStep.crNode2 mst mtr node).held →
      k ∈ (LeafStep.crNode3 pcall crypto mst mtr node).held ∧
      (LeafStep.crNode3 pcall crypto mst mtr node).held.get! k =
        (LeafStep.crNode2 mst mtr node).held.get! k) ∧
    (LeafStep.crNode3 pcall crypto mst mtr node).inflight =
      (LeafStep.crNode2 mst mtr node).inflight ∧
    ((LeafStep.crNode3 pcall crypto mst mtr node).arrivals =
      (LeafStep.crNode2 mst mtr node).arrivals ∨
      ∃ r, (LeafStep.crNode3 pcall crypto mst mtr node).arrivals =
        (LeafStep.crNode2 mst mtr node).arrivals ++ [r]) := by
  simp only [LeafStep.crNode3] at h ⊢
  generalize EnumeratedNetwork.transitionEvent crypto mtr.base = evt at h ⊢
  rcases hb : mtr.base with g | ⟨dest, ctx, l⟩
  · simp [hb, LeafStep.crNode2]
  · generalize LeafStep.crNode2 mst mtr node = node2 at h ⊢
    simp only [hb] at h ⊢
    cases l with
    | interrupt =>
      have hA := admit_pool_gs mst.extra.params node2
        mst.extra.params.issuers ctx.expected ctx.wellformed
          (AbstractCoreReq.offered pcall ctx evt) (LeafStep.crNow mst mtr node)
      dsimp only at hA ⊢
      exact ⟨hA.1, hA.2.1, hA.2.2.2⟩
    | _ =>
      simp only at h ⊢
      have hA := admit_pool_gs mst.extra.params node2
        mst.extra.params.issuers ctx.expected ctx.wellformed
          (AbstractCoreReq.offered pcall ctx evt) (LeafStep.crNow mst mtr node)
      dsimp only at hA
      generalize AbstractCoreReq.admit_
        mst.extra.params
        node2 mst.extra.params.issuers ctx.expected ctx.wellformed
          (AbstractCoreReq.offered pcall ctx evt)
        (LeafStep.crNow mst mtr node) = nB at h hA ⊢
      rcases learn_same_or_up_gs pcall nB mtr evt
          (LeafStep.crNow mst mtr node) with he | hgt
      · rw [he]; exact ⟨hA.1, hA.2.1, hA.2.2.2⟩
      · omega

theorem good_pool_step {Nonce : Type}
    (pcall : AbstractCoreReq.PrivateCall) (crypto : Cryptosystem Nonce)
        (mst : AbstractCoreReq.State)
    (mtr : AbstractCoreReq.Transition Nonce)
    (node : AbstractCoreReq.Node) (key : CoreAPI.Key)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h2 : match mtr.base with
      | .local_ _ ctx _ =>
        let nc := ctx.newCertificate
        nc.isNone = true ∨ nc.get!.1 ≤ node.epoch
      | .global _ => False)
    (h3 : (LeafStep.crNode4 pcall crypto mst mtr node).epoch =
        (LeafStep.crNode2 mst mtr node).epoch)
    (h4 : match mtr.base with
      | .local_ _ ctx _ => key ∉ ctx.executed
      | .global _ => False)
    (h5 : ∀ x, x ∈ node.inflight → x ∈ node.held)
    (h6 : match mtr.base with
      | .local_ _ ctx _ =>
        let d := ctx.decided
        d.isSome = true →
          ∀ k, k ∈ node.inflight ∧ node.inflight.get! k = d.get!.1 →
            k ∈ d.get!.2
      | .global _ => False) :
    match mtr.base with
    | .local_ _ ctx _ =>
      let n' := LeafStep.crNode4 pcall crypto mst mtr node
      let marks := ctx.proposed
      let node2 := LeafStep.crNode2 mst mtr node
      (key ∈ node.arrivals → aheadSet n'.arrivals key ⊆ aheadSet
          node2.arrivals key) ∧
      aheadSet node2.arrivals key ⊆ aheadSet node.arrivals key ∧
      (key ∈ node.arrivals →
        ∀ x, x ∈ aheadSet n'.arrivals key ∧ x ∈ node.inflight →
          x ∈ n'.inflight) ∧
      (∀ k, k ∈ n'.inflight →
        (k ∈ node.inflight ∧ n'.inflight.get! k = node.inflight.get! k) ∨
        ∃ i : Nat, 0 ≤ i ∧ i < marks.length ∧
          marks[i]! = (n'.inflight.get! k, some k)) ∧
      (key ∈ node.held → key ∈ n'.held) ∧
      (key ∈ node.inflight ∧ key ∈ node.held ∧
          (∀ i : Nat, 0 ≤ i ∧ i < marks.length → (marks[i]!).2 ≠ some key) →
        key ∈ n'.inflight ∧ n'.inflight.get! key = node.inflight.get! key) ∧
      (∀ i : Nat, 0 ≤ i ∧ i < marks.length ∧ (marks[i]!).2.isSome = true ∧
        (marks[i]!).2.get! ∈ node2.held → (marks[i]!).2.get! ∈ n'.inflight) ∧
      (∀ k, k ∈ node.held ∧ k ∉ node2.held → k ∉ node2.arrivals) ∧
      (∀ k, k ∈ node2.held → k ∈ node.held ∧ k ∈ n'.held ∧ n'.held.get! k =
          node.held.get! k) ∧
      (∀ k, k ∈ n'.inflight → k ∈ n'.held) ∧
      (∀ k, k ∈ n'.inflight ∧
          ¬ (∃ i : Nat, 0 ≤ i ∧ i < marks.length ∧ marks[i]! =
              (n'.inflight.get! k, some k)) →
        k ∈ node2.held ∧ k ∈ node.inflight ∧
          n'.inflight.get! k = node.inflight.get! k) ∧
      (key ∈ node.held → key ∈ node2.held)
    | .global _ => True := by
  rcases mtr with ⟨base, abs⟩
  cases base with
  | global _ => trivial
  | local_ dest ctx l =>
    simp only at h1 h2 h4 h6 ⊢
    have hA : AbstractCoreReq.adopt node (ctx.newCertificate)
        (LeafStep.crNow mst ⟨.local_ dest ctx l, abs⟩ node) = node := by
      simp only [AbstractCoreReq.adopt]
      split
      next c hc =>
        rw [hc] at h2
        simp only [Option.isNone_some, Bool.false_eq_true, Option.get!_some,
            false_or] at h2
        simp only [show ¬ c.1 > node.epoch by omega, ↓reduceIte]
      · rfl
    obtain ⟨R1', R2, R3⟩ := good_release_pool node (ctx.executed) key h4 h5
    generalize hn1 : AbstractCoreReq.release node (ctx.executed) =
        node1 at R1' R2 R3
    have hN2 : LeafStep.crNode2 mst ⟨.local_ dest ctx l, abs⟩ node = node1 := by
      simp only [LeafStep.crNode2, hA, hn1]
      split
      next dv hd =>
        apply good_unflight_noop
        intro k ⟨hk1, hk2⟩
        obtain ⟨hk3, hk4⟩ := R1'.2.2.2.2.1 k hk1
        have := h6 (by rw [hd]; rfl) k ⟨hk3, by rw [hd, ← hk4]; exact hk2⟩
        rw [hd] at this; exact this
      · rfl
    have hTe : ∀ (n : AbstractCoreReq.Node) e v,
        (AbstractCoreReq.track n e v).epoch = n.epoch := by
      intro n e v
      simp only [AbstractCoreReq.track]
      repeat' split
      all_goals simp
    have hN4 : LeafStep.crNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node =
        AbstractCoreReq.track
        (AbstractCoreReq.mark
          (LeafStep.crNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node)
          (ctx.proposed)) (ctx.entered) (ctx.voting) := by
      simp only [LeafStep.crNode4]
    have h3' : (LeafStep.crNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).epoch =
        (LeafStep.crNode2 mst ⟨.local_ dest ctx l, abs⟩ node).epoch := by
      rw [← h3, hN4, hTe, (LeafStep.cr_mark_bounds _ _).2.1]
    obtain ⟨F1, F2, F3⟩ :=
        crNode3_pool_gs pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node h3'
    rw [hN2] at F1 F2 F3
    rw [hN4, hN2]
    generalize LeafStep.crNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node =
        node3 at F1 F2 F3 ⊢
    have hM := good_mark_pool node3 (ctx.proposed)
    dsimp only at hM
    obtain ⟨M1, M2, M3, M4, M5, M6⟩ := hM
    have hT := track_pool_gs (AbstractCoreReq.mark node3 (ctx.proposed))
      (ctx.entered) (ctx.voting)
    rw [hT.1, hT.2.1, hT.2.2, M1, M2]
    have hkeyar : key ∈ node.arrivals → key ∈ node1.arrivals := R1'.1
    have hahead : key ∈ node.arrivals →
        aheadSet node3.arrivals key = aheadSet node1.arrivals key := by
      intro hk
      rcases F3 with e | ⟨r, e⟩
      · rw [e]
      · rw [e]; exact good_ahead_append _ _ _ (hkeyar hk)
    have hin3 : ∀ k, k ∈ node3.inflight → k ∈ node3.held := by
      intro k hk
      rw [F2] at hk
      exact (F1 k (R3 k hk)).1
    refine ⟨fun hk => (hahead hk).le, R1'.2.1, ?_, ?_, fun hk =>
      (F1 key (R2 hk)).1, ?_,
      fun i hi => M5 i ⟨hi.1, hi.2.1, hi.2.2.1, (F1 _ hi.2.2.2).1⟩,
        R1'.2.2.2.2.2.2.2, ?_, ?_, ?_,
      R2⟩
    · intro hk x ⟨hx, hxi⟩
      rw [hahead hk] at hx
      have := R1'.2.2.2.1 x ⟨hx, hxi⟩
      rw [← F2] at this
      exact (M3 x this).1
    · intro k hk
      rcases M4 k hk with ⟨d1, d2⟩ | h
      · rw [F2] at d1 d2
        obtain ⟨e1, e2⟩ := R1'.2.2.2.2.1 k d1
        exact Or.inl ⟨e1, d2.trans e2⟩
      · exact Or.inr h
    · intro ⟨hki, hkh, hm⟩
      have hk1 : key ∈ node1.inflight := R1'.2.2.2.2.2.1 ⟨hki, R2 hkh⟩
      have hk3 : key ∈ node3.inflight := by rw [F2]; exact hk1
      obtain ⟨c1, c2⟩ := M3 key hk3
      refine ⟨c1, ?_⟩
      rcases c2 with c2 | ⟨i, hi0, hi, hik⟩
      · rw [c2, F2]; exact (R1'.2.2.2.2.1 key hk1).2
      · exact absurd hik (hm i ⟨hi0, hi⟩)
    · intro k hk
      obtain ⟨e1, e2⟩ := R1'.2.2.2.2.2.2.1 k hk
      obtain ⟨f1, f2⟩ := F1 k hk
      exact ⟨e1, f1, f2.trans e2⟩
    · intro k hk
      rcases M6 k hk with h | h
      · exact hin3 k h
      · exact h
    · intro k ⟨hk, hnm⟩
      rcases M4 k hk with ⟨d1, d2⟩ | h
      · rw [F2] at d1 d2
        obtain ⟨e1, e2⟩ := R1'.2.2.2.2.1 k d1
        exact ⟨R3 k d1, e1, d2.trans e2⟩
      · exact absurd h hnm

theorem staleKeys_not (keys : List CoreAPI.Key)
    (e : CoreAPI.ExpectedQ)
    (key : CoreAPI.Key) (h : key.2 ≥ e key.1) :
    key ∉ AbstractCoreReq.staleKeys keys e := by
  induction keys with
  | nil => simp [AbstractCoreReq.staleKeys]
  | cons x xs ih =>
    rw [AbstractCoreReq.staleKeys]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero,
      List.drop_one, List.tail_cons, List.mem_append, not_or]
    refine ⟨?_, ih⟩
    split
    next hx =>
      simp only [List.mem_singleton]
      rintro rfl
      exact absurd h (not_le.2 hx)
    · simp

private theorem good_remove_in_gs (xs : List CoreAPI.Key)
    (key : CoreAPI.Key) :
    ∀ x, x ∈ CoreAPI.remove xs key → x ∈ xs ∧ x ≠ key := by
  intro x hx
  rw [remove_filter_gs] at hx
  simp only [List.mem_filter, bne_iff_ne, ne_eq] at hx
  exact ⟨hx.1, hx.2⟩

private theorem good_releaseKey_held_gs (node : AbstractCoreReq.Node)
    (k : CoreAPI.Key) (h : ∀ x, x ∈ node.inflight → x ∈ node.held) :
    let n1 := AbstractCoreReq.releaseKey node k
    (∀ x, x ∈ n1.held → x ∈ node.held ∧ n1.held.get! x = node.held.get! x) ∧
    (∀ x, x ∈ n1.inflight → x ∈ n1.held) ∧
    (∀ x, x ∈ n1.arrivals → x ∈ node.arrivals) ∧
    (∀ x, x ∈ node.held ∧ x ∉ n1.held → x ∉ n1.arrivals) := by
  intro n1
  by_cases hk : k ∈ node.held
  · have hrk : n1 = { node with
        held := node.held.erase k,
        arrivals := CoreAPI.remove node.arrivals k,
        inflight := node.inflight.erase k,
        since := node.since.erase k,
        load := if node.load > 0 then node.load - 1 else 0,
        allocation := node.allocation.insert k.1
          (if AbstractCoreReq.allocation node k.1 > 0 then
            AbstractCoreReq.allocation node k.1 - 1 else 0) } := by
      simp only [n1, AbstractCoreReq.releaseKey, hk, ↓reduceIte]
    rw [hrk]
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx =>
      (good_remove_in_gs _ _ x hx).1, fun x hx hxa => ?_⟩
    · simp only [Dafny.Map.mem_erase] at hx
      exact ⟨hx.2, Dafny.Map.get!_erase_of_ne _ _ _ hx.1⟩
    · simp only [Dafny.Map.mem_erase] at hx ⊢
      exact ⟨hx.1, h x hx.2⟩
    · simp only [Dafny.Map.mem_erase, not_and] at hx
      exact (good_remove_in_gs _ _ x hxa).2
          (Classical.not_not.1 fun hne => hx.2 hne hx.1)
  · have hrk : n1 = node := by
      simp only [n1, AbstractCoreReq.releaseKey, hk, ↓reduceIte]
    rw [hrk]
    exact ⟨fun x hx => ⟨hx, rfl⟩, h, fun _ hx => hx,
        fun _ hx => absurd hx.1 hx.2⟩

private theorem good_release_held_gs (node : AbstractCoreReq.Node)
    (keys : List CoreAPI.Key)
    (h : ∀ x, x ∈ node.inflight → x ∈ node.held) :
    (∀ k, k ∈ (AbstractCoreReq.release node keys).held →
      k ∈ node.held ∧ (AbstractCoreReq.release node keys).held.get! k =
        node.held.get! k) ∧
    (∀ k, k ∈ (AbstractCoreReq.release node keys).inflight →
        k ∈ (AbstractCoreReq.release node keys).held) ∧
    (∀ x, x ∈ (AbstractCoreReq.release node keys).arrivals →
        x ∈ node.arrivals) ∧
    (∀ k, k ∈ node.held ∧ k ∉ (AbstractCoreReq.release node keys).held →
      k ∉ (AbstractCoreReq.release node keys).arrivals) := by
  induction keys generalizing node with
  | nil =>
    simp only [AbstractCoreReq.release, List.length_nil, ↓reduceDIte]
    exact ⟨fun k hk => ⟨hk, by simp⟩, h, fun _ hx => hx,
        fun _ hk => absurd hk.1 hk.2⟩
  | cons k ks ih =>
    rw [AbstractCoreReq.release]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    obtain ⟨a1, a2, a3, a4⟩ := good_releaseKey_held_gs node k h
    obtain ⟨b1, b2, b3, b4⟩ := ih (AbstractCoreReq.releaseKey node k) a2
    refine ⟨fun x hx => ?_, b2, fun x hx => a3 x (b3 x hx), fun x hx hxa => ?_⟩
    · obtain ⟨c1, c2⟩ := b1 x hx
      obtain ⟨d1, d2⟩ := a1 x c1
      exact ⟨d1, c2.trans d2⟩
    · by_cases hx1 : x ∈ (AbstractCoreReq.releaseKey node k).held
      · exact b4 x ⟨hx1, hx.2⟩ hxa
      · exact a4 x ⟨hx.1, hx1⟩ (b3 x hxa)

private theorem release_inflight_gs (node : AbstractCoreReq.Node)
    (keys : List CoreAPI.Key) :
    ∀ k, k ∈ (AbstractCoreReq.release node keys).inflight →
      k ∈ node.inflight ∧
      (AbstractCoreReq.release node keys).inflight.get! k =
        node.inflight.get! k := by
  induction keys generalizing node with
  | nil =>
    simp only [AbstractCoreReq.release, List.length_nil, ↓reduceDIte]
    exact fun k hk => ⟨hk, by simp⟩
  | cons x xs ih =>
    rw [AbstractCoreReq.release]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    intro k hk
    obtain ⟨a1, a2⟩ := ih _ k hk
    rw [a2]
    by_cases hx : x ∈ node.held
    · simp only [AbstractCoreReq.releaseKey, hx, ↓reduceIte,
          Dafny.Map.mem_erase] at a1 ⊢
      exact ⟨a1.2, Dafny.Map.get!_erase_of_ne _ _ _ a1.1⟩
    · simp only [AbstractCoreReq.releaseKey, hx, ↓reduceIte] at a1 ⊢
      exact ⟨a1, by simp⟩

theorem good_stab_pool (nd : AbstractCoreReq.Node)
    (installed : Option (SeqNum × CoreAPI.ExpectedQ)) (low0 low1 : SeqNum)
    (ex : CoreAPI.ExpectedQ) (key : CoreAPI.Key)
    (hI : (installed = none ∧ low1 = low0) ∨
      (installed = some (low1, ex) ∧ low1 > low0))
    (h1 : ∀ x, x ∈ nd.inflight → x ∈ nd.held) :
    let n1 := AbstractCoreReq.install nd installed
    low1 ≥ low0 ∧
    (low1 > low0 → ∀ k, k ∈ n1.inflight → n1.inflight.get! k ≥ low1) ∧
    (low1 = low0 → n1 = nd) ∧
    n1.epoch = nd.epoch ∧ n1.ecert = nd.ecert ∧
    (∀ k, k ∈ n1.inflight → k ∈ nd.inflight ∧ n1.inflight.get! k =
        nd.inflight.get! k) ∧
    (∀ k, k ∈ n1.held → k ∈ nd.held ∧ n1.held.get! k = nd.held.get! k) ∧
    (∀ k, k ∈ n1.inflight → k ∈ n1.held) ∧
    (∀ x, x ∈ n1.arrivals → x ∈ nd.arrivals) ∧
    (∀ k, k ∈ nd.held ∧ k ∉ n1.held → k ∉ n1.arrivals) ∧
    (key.2 ≥ ex key.1 →
      (key ∈ nd.arrivals → key ∈ n1.arrivals) ∧
      aheadSet n1.arrivals key ⊆ aheadSet nd.arrivals key ∧
      (key ∈ nd.held → key ∈ n1.held) ∧
      (key ∈ nd.inflight ∧ nd.inflight.get! key ≥ low1 →
        key ∈ n1.inflight ∧ n1.inflight.get! key = nd.inflight.get! key)) := by
  intro n1
  rcases hI with ⟨hn, he⟩ | ⟨hs, hgt⟩
  · have hn1 : n1 = nd := by simp only [n1, hn, AbstractCoreReq.install]
    rw [hn1]
    exact ⟨le_of_eq he.symm, fun h => absurd he (by unfold SeqNum at *; omega), fun _ => rfl, rfl, rfl,
      fun k hk => ⟨hk, rfl⟩, fun k hk => ⟨hk, rfl⟩, h1, fun _ hx => hx,
      fun _ hk => absurd hk.1 hk.2, fun _ => ⟨id, le_refl _, id, fun h => ⟨h.1, rfl⟩⟩⟩
  · set node1 : AbstractCoreReq.Node := { nd with
          proposed := nd.proposed.filter (fun n => n ≥ low1),
          inflight :=
              nd.inflight.filter (fun k => decide (nd.inflight.get! k ≥ low1)) } with hnode1
    have hn1 : n1 = AbstractCoreReq.release node1
        (AbstractCoreReq.staleKeys nd.arrivals ex) := by
      simp only [n1, hs, AbstractCoreReq.install]; rfl
    obtain ⟨-, -, r2, r3, -⟩ := LeafStep.cr_release_bounds node1
        (AbstractCoreReq.staleKeys nd.arrivals ex)
    have hfl : ∀ k, k ∈ node1.inflight → k ∈ nd.inflight ∧
        nd.inflight.get! k ≥ low1 ∧
        node1.inflight.get! k = nd.inflight.get! k := by
      intro k hk
      simp only [hnode1, Dafny.Map.mem_filter, decide_eq_true_eq] at hk
      refine ⟨hk.1, hk.2, ?_⟩
      simp only [hnode1, Dafny.Map.get!, Dafny.Map.get?_filter]
      simp only [Dafny.Map.get!] at hk
      simp [hk.2]
    have hin1 : ∀ x, x ∈ node1.inflight → x ∈ node1.held :=
        fun x hx => h1 x (hfl x hx).1
    obtain ⟨q1, q2, q3, q4⟩ := good_release_held_gs node1
      (AbstractCoreReq.staleKeys nd.arrivals ex) hin1
    have hri := release_inflight_gs node1
        (AbstractCoreReq.staleKeys nd.arrivals ex)
    rw [hn1]
    refine ⟨le_of_lt hgt, fun _ => ?_, fun h => absurd h (by unfold SeqNum at *; omega), r2, r3, ?_,
      q1, q2, q3, q4, ?_⟩
    · intro k hk
      obtain ⟨a1, a2⟩ := hri k hk
      rw [a2, (hfl k a1).2.2]
      exact (hfl k a1).2.1
    · intro k hk
      obtain ⟨a1, a2⟩ := hri k hk
      exact ⟨(hfl k a1).1, a2.trans (hfl k a1).2.2⟩
    · intro hkey
      have hns := staleKeys_not nd.arrivals ex key hkey
      obtain ⟨⟨p1, p2, -, -, p5, p6, -, -⟩, p7, -⟩ := good_release_pool node1
          (AbstractCoreReq.staleKeys nd.arrivals ex) key hns hin1
      refine ⟨p1, p2, p7, ?_⟩
      rintro ⟨hk1, hk2⟩
      have hk1' : key ∈ node1.inflight := by
        simp only [hnode1, Dafny.Map.mem_filter, decide_eq_true_eq]
        exact ⟨hk1, hk2⟩
      have hk3 := p6 ⟨hk1', p7 (h1 key hk1)⟩
      exact ⟨hk3, (p5 key hk3).2.trans (hfl key hk1').2.2⟩

theorem good_pool_post {Nonce : Type}
    (pcall : AbstractCoreReq.PrivateCall) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes AbstractCoreReq.Message)
    (mst : AbstractCoreReq.State)
    (mtr : AbstractCoreReq.Transition Nonce)
    (node : AbstractCoreReq.Node) (key : CoreAPI.Key) (low0 low1 : SeqNum)
    (ex : CoreAPI.ExpectedQ)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (hI : match mtr.base with
      | .local_ _ ctx _ => (ctx.installed () = none ∧ low1 = low0) ∨
          (ctx.installed () = some (low1, ex) ∧ low1 > low0)
      | .global _ => False)
    (h2 : ∀ x, x ∈ (LeafStep.crNode4 pcall crypto mst mtr node).inflight →
      x ∈ (LeafStep.crNode4 pcall crypto mst mtr node).held) :
    let n' := AbstractCoreReq.nextNodeLocal pcall crypto codec mst mtr node
    let n4 := LeafStep.crNode4 pcall crypto mst mtr node
    low1 ≥ low0 ∧
    (low1 > low0 → ∀ k, k ∈ n'.inflight → n'.inflight.get! k ≥ low1) ∧
    (low1 = low0 →
      n'.held = n4.held ∧ n'.arrivals = n4.arrivals ∧
        n'.inflight = n4.inflight) ∧
    n'.epoch = n4.epoch ∧ n'.ecert = n4.ecert ∧
    (∀ k, k ∈ n'.inflight → k ∈ n4.inflight ∧ n'.inflight.get! k =
        n4.inflight.get! k) ∧
    (∀ k, k ∈ n'.held → k ∈ n4.held ∧ n'.held.get! k = n4.held.get! k) ∧
    (∀ k, k ∈ n'.inflight → k ∈ n'.held) ∧
    (∀ x, x ∈ n'.arrivals → x ∈ n4.arrivals) ∧
    (∀ k, k ∈ n4.held ∧ k ∉ n'.held → k ∉ n'.arrivals) ∧
    (key.2 ≥ ex key.1 →
      (key ∈ n4.arrivals → key ∈ n'.arrivals) ∧
      aheadSet n'.arrivals key ⊆ aheadSet n4.arrivals key ∧
      (key ∈ n4.held → key ∈ n'.held) ∧
      (key ∈ n4.inflight ∧ n4.inflight.get! key ≥ low1 →
        key ∈ n'.inflight ∧ n'.inflight.get! key = n4.inflight.get! key)) := by
  rcases mtr with ⟨base, abs⟩
  cases base with
  | global _ => exact absurd h1 id
  | local_ dest ctx l =>
    intro n' n4
    have hstep := LeafStep.cr_step pcall crypto codec mst ⟨.local_ dest ctx l, abs⟩ node h1
    simp only at hstep hI
    have hn' : n' = { AbstractCoreReq.install (AbstractCoreReq.raise n4 (ctx.certified))
        (ctx.installed ()) with awake := true } :=
      hstep
    have h2' : ∀ x, x ∈ (AbstractCoreReq.raise n4 (ctx.certified)).inflight →
        x ∈ (AbstractCoreReq.raise n4 (ctx.certified)).held := by
      simp only [AbstractCoreReq.raise_inflight, AbstractCoreReq.raise_held]; exact h2
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ :=
      good_stab_pool (AbstractCoreReq.raise n4 (ctx.certified)) (ctx.installed ()) low0
        low1 ex key hI h2'
    simp only [AbstractCoreReq.raise_held, AbstractCoreReq.raise_arrivals,
      AbstractCoreReq.raise_inflight, AbstractCoreReq.raise_epoch,
      AbstractCoreReq.raise_ecert] at g4 g5 g6 g7 g9 g10 g11
    rw [hn']
    exact ⟨g1, g2, fun h => by
      rw [g3 h]
      exact ⟨AbstractCoreReq.raise_held _ _, AbstractCoreReq.raise_arrivals _ _,
        AbstractCoreReq.raise_inflight _ _⟩, g4, g5, g6, g7, g8, g9, g10, g11⟩

theorem good_l_not_run {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    match tr.base, qy with
    | .local_ _ _ _, some q =>
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
          src) ∉ (cCtx wf crypto codec tr q).first.second.executed
    | _, _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨hctx, hcg, hloc, -, hnf⟩ := h1
  obtain ⟨hlen, hsome, -, -, -, hinv', -, -, hexp, -, -⟩ :=
    p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ hctx
  have hsrcN := p1_src_lt wf pcall0 cparams crypto codec st tr qy src cnt at_ hctx.1
  obtain ⟨⟨hinv, hqv, -, hsrc, hsrcs, -⟩, -, -⟩ := hctx
  obtain ⟨hqs, hq⟩ :=
      qy_local_gs wf pcall0 cparams crypto codec st tr qy hqv hloc
  have hsx := stepViewsX_at (hcore := hcore) wf pcall0 cparams crypto codec st tr qy hloc hqs
  have hb := hcg.1
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hb.2.2.1, hb.2.2.2.1⟩
  have hl' : gLeader st <
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
          st]!.isSome = true :=
    ⟨hlen ▸ hl.1, (hsome _ hl.1).trans hl.2⟩
  have hsrc' :
      at_ < (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[at_]!.isSome =
        true :=
    ⟨hlen ▸ hsrc, (hsome _ hsrc).trans hsrcs⟩
  obtain ⟨hd, -⟩ := h2
  revert hnf hl' hsrc' hexp hlen hsome hinv' h3 hd hsx hq hqs hloc
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => intro h3; simp only at h3
  | local_ id ctx l =>
    cases qy with
    | none => intros; trivial
    | some q =>
      intro h3 hloc hnf hlen hsome hinv' hexp hqs hq hsx hl' hsrc' hd
      simp only at hd h3 hloc ⊢
      subst hd
      have hq' := hq _ ctx l q rfl rfl
      have hge := stepLedger_ge wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) hloc rfl hq' hinv h3
      simp only at hge
      simp only [StepViewsX] at hsx
      obtain ⟨-, -, hxid, -⟩ := hsx
      intro hex
      apply hnf
      have hcc :=
        cCtx_shape3 wf crypto codec (⟨.local_ (gLeader st) ctx l, abs⟩ :
        Transition P1 P2 P4 Nonce) q trivial
      dsimp only at hcc
      rw [hcc.2.1] at hex
      obtain ⟨-, hqp⟩ :=
          query_parts wf pcall0 cparams crypto codec st _ _ q hq' hl
      have hlq := hqp.2.2.2.2.2.2.1
      generalize hev :
        EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l) = evt
        at hex hxid hge
      cases evt with
      | message msg sigs =>
        simp only [↓reduceIte] at hex
        rw [hlq.2.1 wf] at hex
        have hab := executed_above wf (issuers st) (gLeader st)
          (ExecutionLedger.record
            st.nodes[gLeader st]!.get!.first.second.first.ledger
            (decision codec (.message msg sigs) q ctx.checkRequest))
          (ExecutionLedger.record
            st.nodes[gLeader st]!.get!.first.second.first.ledger
            (decision codec (.message msg sigs) q ctx.checkRequest)).log.size
          (ExecutionLedger.boundary (ExecutionLedger.record
            st.nodes[gLeader st]!.get!.first.second.first.ledger
            (decision codec (.message msg sigs) q ctx.checkRequest)).exec (period st)
            (ExecutionLedger.record
              st.nodes[gLeader st]!.get!.first.second.first.ledger
              (decision codec (.message msg sigs) q ctx.checkRequest)).log.size) _ hex
        simp only at hab
        have hx' : ExecutionLedger.expected
            (nextState wf pcall0 cparams crypto codec st
              ⟨.local_ (gLeader st) ctx l, abs⟩
              (some q)).nodes[gLeader st]!.get!.first.second.first.ledger src ≥
            ExecutionLedger.expected
              (stepLedger0 wf codec st (gLeader st) (.message msg sigs) q ctx.checkRequest)
              src := by
          rw [hxid]
          simp only [Bool.not_false, ↓reduceIte]
          exact hge src hsrcN
        have hs0 :
            stepLedger0 wf codec st (gLeader st) (.message msg sigs) q ctx.checkRequest =
            (ExecutionLedger.execute wf (issuers st)
              (ExecutionLedger.record
                st.nodes[gLeader st]!.get!.first.second.first.ledger
                (decision codec (.message msg sigs) q ctx.checkRequest))
              (ExecutionLedger.record
                st.nodes[gLeader st]!.get!.first.second.first.ledger
                (decision codec (.message msg sigs) q ctx.checkRequest)).log.size
              (ExecutionLedger.boundary (ExecutionLedger.record
                st.nodes[gLeader st]!.get!.first.second.first.ledger
                (decision codec (.message msg sigs) q ctx.checkRequest)).exec (period st)
                (ExecutionLedger.record
                  st.nodes[gLeader st]!.get!.first.second.first.ledger
                  (decision codec (.message msg sigs) q ctx.checkRequest)).log.size)).1 := by
          simp only [stepLedger0, ExecutionLedger.step,
              ExecutionLedger.run, ↓reduceIte]
        rw [hs0] at hx'
        exact not_ahead wf _ src at_ (gLeader st) hinv'.2.2.2.1
          (by rw [issuers_step]; exact hsrcN) hsrc' hl'
          (by rw [hexp]; exact lt_of_lt_of_le hab hx')
      | _ => simp at hex

theorem cCtx_decided_gs {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P2 P4)
    (q : Query) : (cCtx wf crypto codec
      (⟨.local_ dest ctx l, abs⟩ : Transition P1 P2 P4 Nonce)
      q).first.second.decided
      = match decision codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx.checkRequest with
        | some d => some (d.1, ReplicatedLogServiceImplementation.keysOf d.2)
        | none => none := by
  rfl

theorem good_l_unflight {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let mn := st.nodes[gLeader st]!.get!.first.second
    match tr.base, qy with
    | .local_ _ _ _, some q =>
      let d := (cCtx wf crypto codec tr q).first.second.decided
      d.isSome = true →
        ∀ k, k ∈ mn.inflight ∧ mn.inflight.get! k = d.get!.1 → k ∈ d.get!.2
    | _, _ => True := by
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  obtain ⟨⟨hinv, hqv, -⟩, -, -⟩ := hctx
  obtain ⟨hqs, hq⟩ :=
      qy_local_gs wf pcall0 cparams crypto codec st tr qy hqv hloc
  have hdf := decision_facts wf pcall0 cparams crypto codec st tr qy hloc hqs
    (qy_match_gs wf pcall0 cparams crypto codec st tr qy hloc hqs hq) hinv
  have hcg' := hcg
  obtain ⟨hb, -, -, hvote, -, -, hstages, -⟩ := hcg'
  have h5 := h2.2
  have hflight := (cgStages_sf hstages h5).2
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hb.2.2.1, hb.2.2.2.1⟩
  have harr := inflight_held_gs wf pcall0 codec st (gLeader st) hinv hl
  have hemp : GSC pcall0 codec st src →
      st.nodes[gLeader st]!.get!.first.second.second.inflight = Dafny.Map.empty :=
    fun hC => (r11_stages_c hstages hC).2.2.2.2.2.1
  have hwin : ¬ GSC pcall0 codec st src → CGWinFacts wf pcall0 codec st src at_ :=
    fun hC => (r11_stages hstages h5 hC).2.2
  have hlow : ¬ GSC pcall0 codec st src →
      ∀ k, k ∈ st.nodes[gLeader st]!.get!.first.second.second.inflight →
      st.nodes[gLeader st]!.get!.first.second.second.inflight.get! k ≥
        st.nodes[gLeader st]!.get!.first.second.first.ledger.low :=
    fun hC => (hwin hC).2.2.2.1
  have hheld : HeldSubAt st (gLeader st) := hinv.2.2.2.2.2.2.2.2.2.2.2.1 _ hl
  obtain ⟨hd, -⟩ := h2
  revert hd hdf hq hqs hloc h3
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => intro h3; simp only at h3
  | local_ id ctx l =>
    cases qy with
    | none => intros; trivial
    | some q =>
      intro h3 hloc hqs hq hdf hd
      simp only at hd hdf ⊢
      subst hd
      have hq' := hq _ ctx l q rfl rfl
      rw [cCtx_decided_gs]
      intro hs k ⟨hk, hkn⟩
      by_cases hC : GSC pcall0 codec st src
      · have hk' : k ∈ st.nodes[gLeader st]!.get!.first.second.second.inflight := hk
        rw [hemp hC] at hk'; exact absurd hk' (Dafny.Map.not_mem_empty k)
      obtain ⟨-, -, -, -, hdlog, -⟩ := hdf
      revert hs hkn hdlog
      cases hdec : ReplicatedLogServiceRestriction.decision codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q ctx.checkRequest with
      | none => simp
      | some dv =>
        intro _ hkn hdlog
        simp only [Option.isSome_some, Option.get!_some, true_and]
            at hdlog hkn ⊢
        have hge := hlow hC k hk
        rw [hkn] at hge
        obtain ⟨hm, hv⟩ := hdlog hge
        rw [← hkn] at hm hv
        have hid := good_inflight_decided wf pcall0 cparams crypto codec st
          (gLeader st) _ q src at_ k
          hq' hl hinv ⟨hb, hvote, h5, hflight⟩ (hwin hC) ⟨hk, harr k hk⟩ hm
        dsimp only at hid
        obtain ⟨x, hx, hxm⟩ := hid
        rw [hv, hx]
        have hkey := (hheld _ (harr k hk)).1
        simp only [ReplicatedLogServiceImplementation.keysOf, List.mem_map]
        exact ⟨_, ClientValueCodec.mem_decodeBatch_of_mem _ _ hxm, hkey⟩

end ReplicatedLogServiceRestriction
