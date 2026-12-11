import Lib4.ReplicatedLogService.WinVh
import Lib4.ReplicatedLogService.SpecFold
import Lib4.ReplicatedLogService.WinGSC

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewValue ViewProof Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

theorem good_gMax_ge (xs : Finset Nat) (y : Nat) (h : y ∈ xs) :
    y ≤ gMax xs := by
  have he : xs ≠ ∅ := by rintro rfl; simp at h
  exact ((gMax_spec xs).2 he).2 y h

theorem good_no_dup_len (arr : List CoreAPI.Key)
    (s : Finset CoreAPI.Key)
    (h1 : ∀ i j : Nat, i < j ∧ j < arr.length → arr[i]! ≠ arr[j]!)
    (h2 : ∀ i : Nat, i < arr.length → arr[i]! ∈ s) : arr.length ≤ s.card := by
  have hnd : arr.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have := h1 i j ⟨hij, hj⟩
    simpa [getElem!_pos arr i hi, getElem!_pos arr j hj] using this
  have hsub : arr.toFinset ⊆ s := by
    intro x hx
    rw [List.mem_toFinset, List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have := h2 i hi
    rwa [getElem!_pos arr i hi] at this
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card hsub

theorem good_count_le (arr : List CoreAPI.Key) (key : CoreAPI.Key)
    (inflight : Dafny.Map CoreAPI.Key SeqNum) :
    countAhead arr key inflight ≤ arr.length := by
  induction arr with
  | nil => simp [countAhead]
  | cons x rest ih =>
    simp only [countAhead, List.length_cons]
    split <;> [omega; split <;> omega]

theorem r11_ih_nodes {M P1 P2 P4 : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4}
    (h : InvarHelper wf pcall0 codec st) : NodesOk wf st := h.2.2.2.1

theorem r11_ih_live {M P1 P2 P4 : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4}
    (h : InvarHelper wf pcall0 codec st) : LiveInvar pcall0 codec st :=
  h.2.2.2.2.2.2.2.2.2.2.1

theorem r11_ih_good {M P1 P2 P4 : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4} (h : InvarHelper wf pcall0 codec st) : GoodInvar st :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem r11_ih_time {M P1 P2 P4 : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4} (h : InvarHelper wf pcall0 codec st) : TimeInvar st :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem good_held_below_cap {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (h : NodeID) (key : CoreAPI.Key)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : st.extra.first.second.second.params.allotment * issuers st <
        st.extra.first.second.second.params.capacity)
    (h3 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    countAhead st.nodes[h]!.get!.first.second.second.arrivals key
      st.nodes[h]!.get!.first.second.second.inflight <
      st.extra.first.second.second.params.capacity := by
  have hl := (r11_ih_live h1 h h3).1
  have hroom := LeafStep.load_room _ _ _ _ hl h2
  have harr := ((r11_ih_good h1).2.1 h h3).2.2.2
  have hlen := good_no_dup_len st.nodes[h]!.get!.first.second.second.arrivals
    st.nodes[h]!.get!.first.second.second.held.keys
    harr.2.2.1 (fun i hi => (Dafny.Map.mem_keys _ _).2 (harr.1 i hi))
  have hc := good_count_le st.nodes[h]!.get!.first.second.second.arrivals key
      st.nodes[h]!.get!.first.second.second.inflight
  rw [hl.2.2.2] at hroom
  omega

theorem good_done_rec {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (h : NodeID) (m : SeqNum) (h1 : NodesOk wf st)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true)
    (h3 : AllDone st m) : RecordedSomewhere st m :=
  ⟨h, h2.1, h2.2, (h1 h h2).2 m (h3 h h2)⟩

theorem r11_gDl5_min {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (h : ∃ c, GLearnOk pcall0 codec st c) :
    GLearnMin pcall0 codec st (gDl5 pcall0 codec st) := by
  obtain ⟨c, hc⟩ := h
  have hv := good_learn_min_exists pcall0 codec st c hc
  unfold gDl5
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨c, hc⟩),
      dite_eq_left_of_eq_true (eq_true hv)]
  exact Classical.choose_spec hv

theorem good_bounds5 {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (h1 : GoodInvar st)
    (h2 : CGS5 pcall0 codec st) : st.time ≤ gDl5 pcall0 codec st + 1 ∧
      gDl5 pcall0 codec st ≤ st.time + st.delay := by
  obtain ⟨c, hc, hcv⟩ := (r11_gDl5_min pcall0 codec st h2.1).1
  have hle := h1.2.2.2.1 _ hc.1
  simp only [gLv] at hcv
  unfold Time at *
  split at hcv <;> omega

theorem gMax_bounds_gs (xs : Finset Nat) (lo hi y : Nat) (hy : y ∈ xs)
    (h : ∀ x, x ∈ xs → lo ≤ x ∧ x ≤ hi) : lo ≤ gMax xs ∧ gMax xs ≤ hi := by
  have he : xs ≠ ∅ := by rintro rfl; simp at hy
  have hm := ((gMax_spec xs).2 he).1
  exact h _ hm

theorem good_bounds_n {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (src at_ : NodeID) (h : GoodInvar st ∧ GBase st src at_)
    (hfe : ClocksFresh st ∧ TimeInvar st) :
    st.time ≤ gn st src ∧ gn st src ≤ st.time + gp st :=
  bounds_n st src ⟨h.1, hfe.1, hfe.2, gBase_lOk st src at_ h.2⟩

theorem good_bounds0 {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h1 : NodesOk wf st)
    (h2 : GBase st src at_ ∧ CGWin st ∧ CGSent wf st src ∧
        CGFlight pcall0 codec st src at_)
    (h3 : CGWinFacts wf pcall0 codec st src at_) (h4 : ¬ GS1 st src at_) :
    st.time ≤ gDl0 st src at_ + 1 ∧ gDl0 st src at_ ≤ st.time + 5 * st.delay + 6 := by
  obtain ⟨hb, hwin, hsent, hfl⟩ := h2
  obtain ⟨hsrc, hsrcs, -⟩ := hb
  have hin :
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
      src) ∈ st.nodes[gLeader st]!.get!.first.second.second.inflight := by
    simp only [GS1, not_not] at h4; exact h4
  obtain ⟨-, -, hrec, ⟨m0, hm0, hm0r⟩⟩ := hfl.2.2 hin
  have hprop := h3.2.2.1
  have key : ∀ m : SeqNum,
      m ≤ st.nodes[gLeader st]!.get!.first.second.second.inflight.get!
        (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
            src) →
      ¬ RecordedSomewhere st m →
      Dafny.IMap.Mem st.extra.first.first.deadlines (m, maxEpoch st) ∧
      st.time ≤ (st.extra.first.first.deadlines (m, maxEpoch st)).get! + 1 ∧
      (st.extra.first.first.deadlines (m, maxEpoch st)).get! ≤ st.time +
        5 * st.delay + 6 := by
    intro m hm hnr
    have hp := (hrec m hm).resolve_left hnr
    have hlow : m ≥ maxLow st := by
      rcases (maxLow_is st).2 with h0 | ⟨h, hh, hhs, hhl⟩
      · rw [h0]; exact Nat.zero_le _
      · by_contra hlt
        exact hnr ⟨h, hh, hhs,
            Or.inr (Nat.lt_of_lt_of_eq (Nat.lt_of_not_le hlt) hhl.symm)⟩
    apply hwin m
    refine ⟨(hsent m (hprop m hp)).2 hp, ?_, hlow⟩
    intro hall
    exact hnr (good_done_rec wf st at_ m h1 ⟨hsrc, hsrcs⟩ hall)
  simp only [gDl0, hin, ↓reduceIte]
  have hb := gMax_bounds_gs
        (((Finset.range (st.nodes[gLeader st]!.get!.first.second.second.inflight.get!
        (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
            src) + 1)).filter
      (fun m => ¬ RecordedSomewhere st m ∧
        Dafny.IMap.Mem st.extra.first.first.deadlines (m, maxEpoch st))).image
      (fun m => (st.extra.first.first.deadlines (m, maxEpoch st)).get!))
    (st.time - 1) (st.time + 5 * st.delay + 6)
    ((st.extra.first.first.deadlines (m0, maxEpoch st)).get!)
    (Finset.mem_image.2
      ⟨m0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hm0),
      hm0r, (key m0 hm0 hm0r).1⟩, rfl⟩)
    (by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hm1, hm2, -⟩ := Finset.mem_filter.1 hm
      have := key m (Nat.le_of_lt_succ (Finset.mem_range.1 hm1)) hm2
      unfold Time at *
      omega)
  unfold Time at *
  (leaf_norm at *; omega)

theorem freeFrom_le (taken : Finset Nat) (n fuel x : Nat)
    (h1 : n ≤ x ∧ x ∉ taken) : freeFrom taken n fuel ≤ x := by
  induction fuel generalizing n with
  | zero => simp only [freeFrom]; exact h1.1
  | succ fuel ih =>
    simp only [freeFrom]
    split
    · exact h1.1
    next hn =>
      have hne : n ≠ x := by rintro rfl; exact h1.2 (not_not.1 hn)
      exact ih (n + 1) ⟨by omega, h1.2⟩

theorem r11_missing {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4)
    (src at_ : NodeID) (m : Nat) (h : m ∈ gMissing wf st src at_) :
    m < srcSlot wf st src at_ ∧
      m ∉ st.nodes[gLeader st]!.get!.first.second.first.ledger.log ∧
      st.nodes[gLeader st]!.get!.first.second.first.ledger.low ≤ m := by
  simp only [gMissing, Finset.mem_filter, Finset.mem_range, HasSlot,
      not_or, not_lt] at h
  exact h

theorem gMissing_empty_of_caughtUp {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID) (hN : NodesOk wf st)
    (hL : gLeader st < st.nodes.length ∧ st.nodes[gLeader st]!.isSome = true)
    (hcu : CaughtUp st src at_ (gLeader st)) :
    gMissing wf st src at_ = ∅ := by
  obtain ⟨⟨-, -, -, -, hlog, -, hexp⟩, -⟩ := hN (gLeader st) hL
  have hslot : srcSlot wf st src at_ ≤
      st.nodes[gLeader st]!.get!.first.second.first.ledger.exec := by
    unfold srcSlot
    simp only
    split
    · omega
    next hne =>
      have hs := leastOf_spec _ hne
      by_cases hle : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤
          st.nodes[at_]!.get!.first.second.first.ledger.exec
      · apply hs.2
        have hsrc : src < issuers st := by
          obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.2 hne
          have := (Finset.mem_filter.1 hk).2.1
          rw [AbstractReplicatedLogService.fold_length] at this; exact this
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hle), ?_, ?_⟩
        · rw [AbstractReplicatedLogService.fold_length]; exact hsrc
        · rw [← hexp src hsrc]; exact hcu.1
      · have := Finset.mem_range.1 (Finset.mem_filter.1 hs.1).1
        exact Nat.le_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_succ_iff.1 this |> Nat.lt_succ_of_le) (Nat.not_le.1 hle))
  apply Finset.eq_empty_of_forall_notMem
  intro m hm
  have h := r11_missing wf st src at_ m hm
  exact h.2.1 (hlog m ⟨h.2.2, by omega⟩)

theorem not_gs32_of_caughtUp {P1 P2 P4 : Type} (st : State P1 P2 P4) (src at_ : NodeID)
    (hcu : CaughtUp st src at_ (gLeader st)) : ¬ GS32 st src at_ := by
  simp only [CaughtUp] at hcu
  simp only [GS32, not_or, not_lt, not_not]
  exact ⟨le_of_eq hcu.1.symm, hcu.2⟩

theorem dead_stages_of_p1Ctx {M P1 P2 P4 Nonce : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {cparams : List (Option Parameters3)}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4} {tr : Transition P1 P2 P4 Nonce} {qy : Option Query}
    {src : NodeID} {cnt : Counter} {at_ : NodeID}
    (h1 : P1Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (hL : gLeader st < st.nodes.length ∧ st.nodes[gLeader st]!.isSome = true) :
    gMissing wf st src at_ = ∅ ∧ ¬ GS32 st src at_ := by
  have hcu := h1.2.2.2.2.2.2.1 (gLeader st) hL
  exact ⟨gMissing_empty_of_caughtUp wf st src at_ h1.1.2.2.2.1 hL hcu,
    not_gs32_of_caughtUp st src at_ hcu⟩

theorem r11_mhOf_merged {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (h : maxEpoch st > 0 ∧ (lMerge pcall0 codec st).isSome = true) :
    mhOf pcall0 codec st = (lMerge pcall0 codec st).get!.hi := by
  simp only [mhOf, h.1, h.2, and_self, ↓reduceIte]

theorem r11_max2_le (a b c : Nat) : max2 a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  simp only [max2]; split <;> omega

theorem r1_bound {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h1 : NodesOk wf st)
    (h2 : GBase st src at_ ∧ ¬ GS5 st src)
    (h3 : CGSent wf st src ∧ CGWinFacts wf pcall0 codec st src at_) :
    fsOf pcall0 codec st ≤ max2 (mhOf pcall0 codec st) (win st) ∧
    r1 pcall0 codec st src at_ ≤ caOf st src at_ + 1 := by
  obtain ⟨hb, hns5⟩ := h2
  obtain ⟨hsent, hwf⟩ := h3
  have hmh : mhOf pcall0 codec st ≤ rLo st +
      2 * st.extra.first.second.second.params.window := by
    have := hwf.2.2.2.2.2.2; omega
  have hlok := h1 (gLeader st) (gBase_lOk st src at_ hb)
  obtain ⟨-, -, -, hlowexec, hlogr, -, -⟩ := hlok.1
  have hwin : win st ≤ max2 (mhOf pcall0 codec st) (win st) := by
    simp only [max2]; split <;> omega
  have hmhx : mhOf pcall0 codec st ≤ max2 (mhOf pcall0 codec st) (win st) := by
    simp only [max2]; split <;> omega
  have hwinr : win st = rLo st + st.extra.first.second.second.params.window := rfl
  have hrlo : rLo st = st.nodes[gLeader st]!.get!.first.second.first.ledger.low := rfl
  have hprop : ∀ n : Nat, n ∈ st.nodes[gLeader st]!.get!.first.second.second.proposed →
      n < max2 (mhOf pcall0 codec st) (win st) := by
    intro n hn
    have hs := (hsent n (hwf.2.2.1 n hn)).2 hn
    have h4 : n < win st := hwf.2.1 _ hs
    unfold SeqNum at *
    omega
  have hmerged : ∀ n :
      Nat, (maxEpoch st > 0 ∧ (lMerge pcall0 codec st).isSome = true) →
      n ∈ (lMerge pcall0 codec st).get!.m →
        n < max2 (mhOf pcall0 codec st) (win st) := by
    intro n hmg hn
    have h1 : n < (lMerge pcall0 codec st).get!.hi := (hwf.1 hmg).2 _ hn
    have h2 := r11_mhOf_merged pcall0 codec st hmg
    unfold SeqNum at *
    omega
  have hlog : ∀ n :
      Nat, n ∈ st.nodes[gLeader st]!.get!.first.second.first.ledger.log →
      n < max2 (mhOf pcall0 codec st) (win st) := by
    intro n hn
    rcases hwf.2.2.2.2.2.1 n hn with hp | ⟨hmg, hmm⟩
    · exact hprop n hp
    · exact hmerged n hmg hmm
  have hfs : fsOf pcall0 codec st ≤ max2 (mhOf pcall0 codec st) (win st) := by
    simp only [fsOf]
    apply freeFrom_le
    constructor
    · split
      next hc =>
        have : (lMerge pcall0 codec st).get!.low ≤
            st.nodes[gLeader st]!.get!.first.second.first.ledger.low :=
          (hwf.1 ⟨hc.1, hc.2.1⟩).1
        unfold SeqNum at *
        omega
      · unfold SeqNum at *
        by_cases hgt :
            @LT.lt Nat _ st.nodes[gLeader st]!.get!.first.second.first.ledger.low
            st.nodes[gLeader st]!.get!.first.second.first.ledger.exec
        · have := hlog _
              (hlogr (st.nodes[gLeader st]!.get!.first.second.first.ledger.exec - 1)
              (by omega))
          (leaf_norm at *; omega)
        · (leaf_norm at *; omega)
    · intro hx
      simp only [taken, Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact absurd (hprop _ hx) (Nat.lt_irrefl _)
      · exact absurd (hlog _ ((Dafny.Map.mem_keys _ _).1 hx)) (Nat.lt_irrefl _)
      · split at hx
        next hc =>
          exact absurd (hmerged _ hc ((Dafny.Map.mem_keys _ _).1 hx))
              (Nat.lt_irrefl _)
        · simp at hx
  refine ⟨hfs, ?_⟩
  have hm2 : max2 (mhOf pcall0 codec st) (fsOf pcall0 codec st) ≤ win st := by
    rw [r11_max2_le]
    have : max2 (mhOf pcall0 codec st) (win st) ≤ win st :=
      (r11_max2_le _ _ _).2 ⟨hwf.2.2.2.2.2.2, by omega⟩
    omega
  simp only [r1, sat]
  split <;> omega

theorem lag_cands {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h1 : LOk st ∧ TimeInvar st ∧ period st > 0 ∧ Lag st) :
    cands st (rb st) ≠ ∅ := by
  obtain ⟨hlok, hti, hp, hlag⟩ := h1
  simp only [Lag] at hlag
  rcases (maxLow_is st).2 with h0 | ⟨h, hh, hhs, hhl⟩
  · rw [h0] at hlag; exact absurd hlag (Nat.not_lt_zero _)
  · have h1 := (l_node_time st h hti ⟨hh, hhs⟩).2 hp
    have h2 := (l_node_time st (gLeader st) hti hlok).2 hp
    have h3 := aligned_above (maxLow st) (rLo st) (period st)
      ⟨hp, by rw [← hhl]; exact h1, h2, hlag⟩
    intro hc
    have hm : h ∈ cands st (rb st) := by
      simp only [cands, Finset.mem_filter, Finset.mem_range]
      refine ⟨hh, hhs, ?_⟩
      rw [hhl]; exact h3
    rw [hc] at hm; simp at hm

theorem round_in_g {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h1 : RoundFacts wf pcall0 codec st src at_ ∧ CGVotes st ∧ CastsAgreeR st ∧
        period st > 0) : st.time ≤ roundD pcall0 codec st src ∧
      roundD pcall0 codec st src ≤ st.time + tr st - 1 := by
  obtain ⟨hrf, hvotes, hagree, hp⟩ := h1
  have hti := r11_ih_time hrf.1.1
  have hlok := gBase_lOk st src at_ hrf.1.2.1
  apply round_in wf pcall0 codec st src at_ hrf
  intro hc
  by_cases hlag : Lag st
  · exact absurd hc (lag_cands st ⟨hlok, hti, hp, hlag⟩)
  · refine ⟨by simp only [Lag, gt_iff_lt, not_lt] at hlag; exact hlag, ?_⟩
    obtain ⟨h, hh, hhs, hv⟩ :=
        hvotes hagree (rb st) (Nat.lt_add_of_pos_right hp)
    exact ⟨h, hh, hhs, hv⟩

theorem r11_gMul_le (a b c : Nat) (h1 : a ≤ b) : gMul a c ≤ gMul b c := by
  simp only [gMul]; exact Nat.mul_le_mul_right c h1

theorem r11_gMul_pred (a c : Nat) (h1 : a > 0) :
    gMul (a - 1) c + c = gMul a c := by
  simp only [gMul]
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  simp [Nat.add_mul]

theorem r11_stages {M P1 P2 P4 : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4} {src at_ : NodeID}
    (h1 : CGStages wf pcall0 codec st src at_) (h2 : ¬ GS5 st src)
    (hC : ¬ GSC pcall0 codec st src) :
    CGSent wf st src ∧ CGFlight pcall0 codec st src at_ ∧
      CGWinFacts wf pcall0 codec st src at_ := by
  simp only [CGStages, h2, hC, ↓reduceIte] at h1; exact h1

theorem r11_stages_c {M P1 P2 P4 : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4} {src at_ : NodeID}
    (h1 : CGStages wf pcall0 codec st src at_) (hC : GSC pcall0 codec st src) :
    CGSent wf st src ∧ CGFlight pcall0 codec st src at_ ∧
      CGFactsC wf pcall0 codec st src at_ := by
  simp only [CGStages, hC.1, hC, ↓reduceIte] at h1; exact h1

theorem gsc_inflight {M P1 P2 P4 : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4} {src at_ : NodeID}
    (h1 : CGStages wf pcall0 codec st src at_) (hC : GSC pcall0 codec st src) :
    st.nodes[gLeader st]!.get!.first.second.second.inflight = Dafny.Map.empty :=
  (r11_stages_c h1 hC).2.2.2.2.2.1

theorem cgStages_sf {M P1 P2 P4 : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4} {src at_ : NodeID}
    (h1 : CGStages wf pcall0 codec st src at_) (h2 : ¬ GS5 st src) :
    CGSent wf st src ∧ CGFlight pcall0 codec st src at_ := by
  by_cases hC : GSC pcall0 codec st src
  · exact ⟨(r11_stages_c h1 hC).1, (r11_stages_c h1 hC).2.1⟩
  · exact ⟨(r11_stages h1 h2 hC).1, (r11_stages h1 h2 hC).2.1⟩

theorem low_of_not_gsc {M P1 P2 P4 : Type}
    {pcall0 : PrePrivateCall M P1 P2 P4} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4} {src : NodeID}
    (h2 : ¬ GS5 st src) (hC : ¬ GSC pcall0 codec st src)
    (h3 : maxEpoch st > 0 ∧ (lMerge pcall0 codec st).isSome = true) :
    (lMerge pcall0 codec st).get!.low ≤ rLo st := by
  by_contra hlt
  exact hC ⟨h2, h3.1, h3.2, Nat.lt_of_not_le hlt⟩

theorem gdTotal_5 {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h : GS5 st src) :
    gdTotal wf pcall0 codec st src at_ = gDl5 pcall0 codec st + gk st + bLate st := by
  simp only [gdTotal, h, ↓reduceIte]

theorem gdTotal_c {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h : GSC pcall0 codec st src) :
    gdTotal wf pcall0 codec st src at_ = dC pcall0 codec st + 1 + bPost st := by
  simp only [gdTotal, h.1, h, ↓reduceIte]

theorem gdTotal_1 {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h : ¬ GS5 st src ∧ ¬ GSC pcall0 codec st src ∧ GS1 st src at_) :
    gdTotal wf pcall0 codec st src at_ = d1 pcall0 codec st src at_ := by
  simp only [gdTotal, h.1, h.2.1, h.2.2, ↓reduceIte]

theorem gdTotal_0 {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h : ¬ GS5 st src ∧ ¬ GSC pcall0 codec st src ∧ ¬ GS1 st src at_) :
    gdTotal wf pcall0 codec st src at_ = gDl0 st src at_ := by
  simp only [gdTotal, h.1, h.2.1, h.2.2, ↓reduceIte]

theorem r11_d1_upper_pure {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h2 : caOf st src at_ < st.extra.first.second.second.params.capacity ∧
        r1 pcall0 codec st src at_ < rmax1 st)
    (h3 : fsOf pcall0 codec st ≥ win st → roundD pcall0 codec st src ≤
        st.time + tr st - 1)
    (h4 : gn st src ≤ st.time + gp st) : d1 pcall0 codec st src at_ ≤
      st.time + gMul st.extra.first.second.second.params.capacity (gp st) + gk st +
        gMul (rmax1 st - 1) (uu st) ∧
    d1 pcall0 codec st src at_ ≤ st.time + bPost st := by
  obtain ⟨hca, hr1⟩ := h2
  have hU : uu st = tr st + qb st + tshmax st + 2 := rfl
  have hR : rmax1 st = st.extra.first.second.second.params.capacity + 1 := rfl
  have hB : bPost st = gBud4 st + gMul (rmax1 st) (uu st) := rfl
  have hbud : gBud4 st ≥ gp st + gMul st.extra.first.second.second.params.capacity
      (gp st) + gk st + 1 := by
    have := r11_gMul_le st.extra.first.second.second.params.capacity
      (st.extra.first.second.second.params.window +
          st.extra.first.second.second.params.capacity) (gp st) (by omega)
    simp only [gBud4]; simp only [gMul] at this ⊢; omega
  have hm1 := r11_gMul_pred (rmax1 st) (uu st) (by omega)
  have hm2 := r11_gMul_pred (rmax1 st - 1) (uu st) (by omega)
  have hcaP := r11_gMul_pred (caOf st src at_ + 1) (gp st) (by omega)
  have hcaP' :=
      r11_gMul_le (caOf st src at_ + 1) st.extra.first.second.second.params.capacity
      (gp st) (by omega)
  simp only [Nat.add_sub_cancel] at hcaP
  have hgoal :
      st.time + gMul st.extra.first.second.second.params.capacity (gp st) + gk st +
      gMul (rmax1 st - 1) (uu st) + uu st ≤ st.time + bPost st := by
    unfold Time at *; omega
  have hd1 : d1 pcall0 codec st src at_ ≤
      st.time + gMul st.extra.first.second.second.params.capacity (gp st) + gk st +
        gMul (rmax1 st - 1) (uu st) := by
    simp only [d1]
    split
    next hfs =>
      have hrd := h3 hfs
      have hs : sat ((r1 pcall0 codec st src at_ : Int) - 1) ≤
          rmax1 st - 1 - 1 := by simp only [sat]; split <;> omega
      have := r11_gMul_le _ _ (uu st) hs
      unfold Time at *
      omega
    · have :=
          r11_gMul_le (r1 pcall0 codec st src at_) (rmax1 st - 1) (uu st) (by omega)
      unfold Time at *
      omega
  exact ⟨hd1, by unfold Time at *; omega⟩

theorem good_bounds1_stage {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : st.extra.first.second.second.params.allotment * issuers st <
        st.extra.first.second.second.params.capacity)
    (h3 : GoodPre wf pcall0 codec st src at_ ∧ CastsAgreeR st ∧ period st > 0)
    (h4 : ¬ GS5 st src ∧ GS1 st src at_) (hC : ¬ GSC pcall0 codec st src) :
    st.time ≤ gdTotal wf pcall0 codec st src at_ + 1 ∧
    gdTotal wf pcall0 codec st src at_ ≤ st.time + bPost st := by
  obtain ⟨hns5, hs1⟩ := h4
  obtain ⟨⟨hb, -, hcf, -, -, hwin, hstg, hvotes⟩, hagree, hp⟩ := h3
  obtain ⟨hsent, -, hwf⟩ := r11_stages hstg hns5 hC
  have hnodes := r11_ih_nodes h1
  have hD : gdTotal wf pcall0 codec st src at_ = d1 pcall0 codec st src at_ :=
    gdTotal_1 wf pcall0 codec st src at_ ⟨hns5, hC, hs1⟩
  have hlok := gBase_lOk st src at_ hb
  have hca : caOf st src at_ < st.extra.first.second.second.params.capacity :=
    good_held_below_cap wf pcall0 codec st (gLeader st) _ h1 h2 hlok
  have hr1 :=
      (r1_bound wf pcall0 codec st src at_ hnodes ⟨hb, hns5⟩ ⟨hsent, hwf⟩).2
  have hR : rmax1 st = st.extra.first.second.second.params.capacity + 1 := rfl
  have hround : fsOf pcall0 codec st ≥ win st →
      st.time ≤ roundD pcall0 codec st src ∧
      roundD pcall0 codec st src ≤ st.time + tr st - 1 := fun _ =>
    round_in_g wf pcall0 codec st src at_
        ⟨⟨⟨h1, hb, hcf⟩, hwin⟩, hvotes, hagree, hp⟩
  have hN := good_bounds_n st src at_ ⟨r11_ih_good h1, hb⟩ ⟨hcf, r11_ih_time h1⟩
  have hup := r11_d1_upper_pure pcall0 codec st src at_ ⟨hca, by omega⟩
      (fun h => (hround h).2) hN.2
  rw [hD]
  refine ⟨?_, hup.2⟩
  simp only [d1]
  split
  next hfs =>
    have := (hround hfs).1
    unfold Time at *; omega
  · unfold Time at *; omega

theorem d1_upper_pure {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h1 : GBase st src at_)
    (h2 : caOf st src at_ < st.extra.first.second.second.params.capacity ∧
        r1 pcall0 codec st src at_ < rmax1 st)
    (h3 : fsOf pcall0 codec st ≥ win st → roundD pcall0 codec st src ≤
        st.time + tr st - 1)
    (h4 : gn st src ≤ st.time + gp st) : d1 pcall0 codec st src at_ ≤
      st.time + gMul st.extra.first.second.second.params.capacity (gp st) + gk st +
        gMul (rmax1 st - 1) (uu st) ∧
    d1 pcall0 codec st src at_ ≤ st.time + bPost st :=
  r11_d1_upper_pure pcall0 codec st src at_ h2 h3 h4

theorem r11_bud4 {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    gBud4 st = gp st + gMul st.extra.first.second.second.params.capacity
    (gp st) + gk st + 1 := by
  simp only [gBud4, gMul]

theorem good_bounds {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : st.extra.first.second.second.params.allotment * issuers st <
        st.extra.first.second.second.params.capacity)
    (h3 : GoodPre wf pcall0 codec st src at_ ∧ CastsAgreeR st ∧ period st > 0) :
    st.time ≤ gdTotal wf pcall0 codec st src at_ + 1 ∧
    gdTotal wf pcall0 codec st src at_ ≤ st.time + bStar st := by
  obtain ⟨⟨hb, hstab, hcf, hvote, hcst, hwin, hstg, hvotes⟩, hagree, hp⟩ := h3
  have hnodes := r11_ih_nodes h1
  have hgood := r11_ih_good h1
  have hti := r11_ih_time h1
  have hlok := gBase_lOk st src at_ hb
  have hbs : bStar st =
      (st.delay + 1) + gk st + bLate st := rfl
  have hbl : bLate st = cC st + 1 + bPost st := rfl
  have hB : bPost st = gBud4 st + gMul (rmax1 st) (uu st) := rfl
  have hbud := r11_bud4 st
  have hK : gk st = 5 * st.delay + 7 := rfl
  by_cases h5 : GS5 st src
  · have hc5 : CGS5 pcall0 codec st := by
      simpa only [CGStages, h5, ↓reduceIte] using hstg
    have := good_bounds5 pcall0 codec st hgood hc5
    have hD := gdTotal_5 wf pcall0 codec st src at_ h5
    rw [hD]; unfold Time at *; exact ⟨by omega, by omega⟩
  by_cases hC : GSC pcall0 codec st src
  · have := dC_in wf pcall0 codec st src at_ ⟨h1, hb, hcf⟩
    have hD := gdTotal_c wf pcall0 codec st src at_ hC
    rw [hD]; unfold Time at *; exact ⟨by omega, by omega⟩
  obtain ⟨hsent, hfl, hwf⟩ := r11_stages hstg h5 hC
  by_cases h1' : GS1 st src at_
  · have := good_bounds1_stage wf pcall0 codec st src at_ h1 h2
      ⟨⟨hb, hstab, hcf, hvote, hcst, hwin, hstg, hvotes⟩, hagree, hp⟩
        ⟨h5, h1'⟩ hC
    unfold Time at *; exact ⟨by omega, by omega⟩
  · have := good_bounds0 wf pcall0 codec st src at_ hnodes
        ⟨hb, hwin, hsent, hfl⟩ hwf h1'
    have hD := gdTotal_0 wf pcall0 codec st src at_ ⟨h5, hC, h1'⟩
    rw [hD]; unfold Time at *; exact ⟨by omega, by omega⟩

theorem round_upper {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h1 : RoundFacts wf pcall0 codec st src at_ ∧ period st > 0) :
    roundD pcall0 codec st src ≤ st.time + tr st - 1 := by
  obtain ⟨hrf, hp⟩ := h1
  have hTR : tr st = tamax st + tbmax st + tshmax st + 3 := rfl
  by_cases hc : cands st (rb st) ≠ ∅
  · have := tsh_in wf pcall0 codec st src at_ (rb st) hrf.1 hc
    simp only [roundD, hc, ne_eq, not_false_eq_true, ↓reduceIte]
    unfold Time at *; omega
  · have hc' : cands st (rb st) = ∅ := not_not.1 hc
    have hlag : ¬ Lag st := fun hl =>
      lag_cands st ⟨gBase_lOk st src at_ hrf.1.2.1, r11_ih_time hrf.1.1, hp, hl⟩ hc'
    have hv := (trvb_in wf pcall0 codec st src at_ hrf.1).1
    simp only [roundD, hc', ne_eq, not_true_eq_false, ↓reduceIte, trv]
    split
    next hx =>
      have := ta_in wf pcall0 codec st src at_ hrf
        (by simp only [Lag, gt_iff_lt, not_lt] at hlag; exact hlag) hx
      unfold Time at *; omega
    · unfold Time at *; omega

theorem good_upper1 {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : st.extra.first.second.second.params.allotment * issuers st <
        st.extra.first.second.second.params.capacity)
    (h3 : GoodPre wf pcall0 codec st src at_ ∧ period st > 0)
    (h4 : ¬ GS5 st src ∧ GS1 st src at_) (hC : ¬ GSC pcall0 codec st src) :
    gdTotal wf pcall0 codec st src at_ ≤ st.time + bPost st ∧
    gdTotal wf pcall0 codec st src at_ ≤ st.time +
      gMul st.extra.first.second.second.params.capacity (gp st) + gk st +
      gMul (rmax1 st - 1) (uu st) := by
  obtain ⟨hns5, hs1⟩ := h4
  obtain ⟨⟨hb, -, hcf, -, -, hwin, hstg, -⟩, hp⟩ := h3
  obtain ⟨hsent, -, hwf⟩ := r11_stages hstg hns5 hC
  have hnodes := r11_ih_nodes h1
  have hD : gdTotal wf pcall0 codec st src at_ = d1 pcall0 codec st src at_ :=
    gdTotal_1 wf pcall0 codec st src at_ ⟨hns5, hC, hs1⟩
  have hlok := gBase_lOk st src at_ hb
  have hca : caOf st src at_ < st.extra.first.second.second.params.capacity :=
    good_held_below_cap wf pcall0 codec st (gLeader st) _ h1 h2 hlok
  have hr1 :=
      (r1_bound wf pcall0 codec st src at_ hnodes ⟨hb, hns5⟩ ⟨hsent, hwf⟩).2
  have hR : rmax1 st = st.extra.first.second.second.params.capacity + 1 := rfl
  have hround := round_upper wf pcall0 codec st src at_ ⟨⟨⟨h1, hb, hcf⟩, hwin⟩, hp⟩
  have hN := good_bounds_n st src at_ ⟨r11_ih_good h1, hb⟩ ⟨hcf, r11_ih_time h1⟩
  have hup := d1_upper_pure pcall0 codec st src at_ hb ⟨hca, by omega⟩
      (fun _ => hround) hN.2
  rw [hD]
  exact ⟨hup.2, hup.1⟩

theorem good_bounds_late {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : st.extra.first.second.second.params.allotment * issuers st <
        st.extra.first.second.second.params.capacity)
    (h3 : GoodPre wf pcall0 codec st src at_ ∧ period st > 0)
    (h4 : ¬ GS5 st src) (hC : ¬ GSC pcall0 codec st src) :
    gdTotal wf pcall0 codec st src at_ ≤ st.time + bPost st := by
  have h5 := h4
  obtain ⟨⟨hb, hstab, hcf, hvote, hcst, hwin, hstg, hvotes⟩, hp⟩ := h3
  obtain ⟨hsent, hfl, hwf⟩ := r11_stages hstg h5 hC
  have hnodes := r11_ih_nodes h1
  have hB : bPost st = gBud4 st + gMul (rmax1 st) (uu st) := rfl
  have hbud := r11_bud4 st
  have hK : gk st = 5 * st.delay + 7 := rfl
  by_cases h1' : GS1 st src at_
  · exact (good_upper1 wf pcall0 codec st src at_ h1 h2
      ⟨⟨hb, hstab, hcf, hvote, hcst, hwin, hstg, hvotes⟩, hp⟩
        ⟨h5, h1'⟩ hC).1
  · have := good_bounds0 wf pcall0 codec st src at_ hnodes
        ⟨hb, hwin, hsent, hfl⟩ hwf h1'
    have hD := gdTotal_0 wf pcall0 codec st src at_ ⟨h5, hC, h1'⟩
    rw [hD]; unfold Time at *; omega

theorem good_bounds_late_c {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : st.extra.first.second.second.params.allotment * issuers st <
        st.extra.first.second.second.params.capacity)
    (h3 : GoodPre wf pcall0 codec st src at_ ∧ period st > 0)
    (h4 : ¬ GS5 st src) :
    gdTotal wf pcall0 codec st src at_ ≤ st.time + bLate st := by
  have hbl : bLate st = cC st + 1 + bPost st := rfl
  by_cases hC : GSC pcall0 codec st src
  · have := dC_in wf pcall0 codec st src at_ ⟨h1, h3.1.1, h3.1.2.2.1⟩
    rw [gdTotal_c wf pcall0 codec st src at_ hC]
    unfold Time at *; omega
  · have := good_bounds_late wf pcall0 codec st src at_ h1 h2 h3 h4 hC
    unfold Time at *; omega

theorem maxEpoch_nodes_gs {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : st'.nodes = st.nodes) : maxEpoch st' = maxEpoch st := by
  simp only [maxEpoch, h]; exact maxEpoch_same_nodes st st' _ h

theorem good_tick_eq_gs {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : GoodTickRel st st') : st' = { st with time := st.time + 1 } := by
  obtain ⟨hn, hv, hc, hs, hd, ht, -⟩ := h
  rcases st with ⟨s, d, t, ⟨ev, ec⟩, n⟩
  rcases st' with ⟨s', d', t', ⟨ev', ec'⟩, n'⟩
  simp_all

theorem good_frame_eq_gs {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : GoodFrameRel st st') : st' = st := by
  obtain ⟨hn, hv, hc, hs, hd, ht⟩ := h
  rcases st with ⟨s, d, t, ⟨ev, ec⟩, n⟩
  rcases st' with ⟨s', d', t', ⟨ev', ec'⟩, n'⟩
  simp_all

theorem good_dl5_is {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (v : Nat)
    (h : GLearnMin pcall0 codec st v) : gDl5 pcall0 codec st = v := by
  have hw := r11_gDl5_min pcall0 codec st (let ⟨c, hc, _⟩ := h.1; ⟨c, hc⟩)
  obtain ⟨c, hc, hcv⟩ := h.1
  obtain ⟨cw, hcw, hcwv⟩ := hw.1
  have := h.2 cw hcw
  have := hw.2 c hc
  omega

theorem good_tick_learn {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st st' : State P1 P2 P4)
    (h : GoodTickRel st st') :
    (∀ c, GLearnOk pcall0 codec st' c ↔ GLearnOk pcall0 codec st c) ∧
    gDl5 pcall0 codec st' = gDl5 pcall0 codec st := by
  have hst := good_tick_eq_gs st st' h
  have hl := h.2.2.2.2.2.2.2.1
  have hn : st'.nodes = st.nodes := by rw [hst]
  have hx : st'.extra = st.extra := by rw [hst]
  have ht : st'.time = st.time + 1 := by rw [hst]
  have hme : maxEpoch st' = maxEpoch st := maxEpoch_nodes_gs _ _ hn
  have hgl :
      gLeader st' = gLeader st := by simp only [gLeader]; rw [hme, hn, hx]
  have hok : ∀ c, GLearnOk pcall0 codec st' c ↔ GLearnOk pcall0 codec st c := by
    intro c; simp only [GLearnOk]; rw [hgl, hme, hx]
  have hv : ∀ c, GLearnOk pcall0 codec st c → gLv st' c = gLv st c := by
    intro c hc
    have := hl _ hc.1
    simp only [gLv]
    rw [hgl, hme, hx, ht]
    unfold Time at *
    split_ifs <;> first | rfl | omega
  refine ⟨hok, ?_⟩
  by_cases hex : ∃ c, GLearnOk pcall0 codec st c
  · have hm := r11_gDl5_min pcall0 codec st hex
    apply good_dl5_is
    obtain ⟨⟨c, hc, hcv⟩, hmin⟩ := hm
    refine ⟨⟨c, (hok c).2 hc, by rw [hv c hc, hcv]⟩, fun c' hc' => ?_⟩
    rw [hv c' ((hok c').1 hc')]
    exact hmin c' ((hok c').1 hc')
  · have hex' : ¬ ∃ c, GLearnOk pcall0 codec st' c := by
      simpa only [hok] using hex
    simp only [gDl5, hex, hex', ↓reduceIte]

theorem maxEpoch_time_gs {P1 P2 P4 : Type} (st : State P1 P2 P4) (t : Time) :
    maxEpoch { st with time := t } = maxEpoch st := maxEpoch_nodes_gs _ _ rfl

theorem gLeader_time_gs {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (t : Time) : gLeader { st with time := t } =
      gLeader st := by simp only [gLeader, maxEpoch_time_gs]

theorem gs5_time_gs {P1 P2 P4 : Type} (st : State P1 P2 P4) (t : Time)
    (src : NodeID) : GS5 { st with time := t } src ↔ GS5 st src := by
  simp only [GS5, gLeader_time_gs, maxEpoch_time_gs]

theorem gs1_time_gs {P1 P2 P4 : Type} (st : State P1 P2 P4) (t : Time)
    (src at_ : NodeID) : GS1 { st with time := t } src at_ ↔ GS1 st src at_ := by
  simp only [GS1, gLeader_time_gs]

theorem gMissing_time_gs {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (t : Time) (src at_ : NodeID) :
    gMissing wf { st with time := t } src at_ = gMissing wf st src at_ := by
  simp only [gMissing, srcSlot, gLeader_time_gs, issuers]; rfl

theorem gDl0_time_gs {P1 P2 P4 : Type} (st : State P1 P2 P4) (t : Time)
    (src at_ : NodeID) : gDl0 { st with time := t } src at_ = gDl0 st src at_ := by
  simp only [gDl0, gLeader_time_gs, maxEpoch_time_gs]; rfl

theorem cgSent_time_gs {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (t : Time) (src : NodeID) :
    CGSent wf { st with time := t } src ↔ CGSent wf st src := by
  simp only [CGSent, gLeader_time_gs, maxEpoch_time_gs]

theorem cgFlight_time_gs {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (t : Time)
    (src at_ : NodeID) : CGFlight pcall0 codec { st with time := t } src at_ ↔
      CGFlight pcall0 codec st src at_ := by
  simp only [CGFlight, RecordedSomewhere, gLeader_time_gs, maxEpoch_time_gs]

theorem gLearnOk_time_gs {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (t : Time)
    (c : ViewProof) : GLearnOk pcall0 codec { st with time := t } c ↔
      GLearnOk pcall0 codec st c := by
  simp only [GLearnOk, gLeader_time_gs, maxEpoch_time_gs]

theorem cgs5_time_gs {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (t : Time) :
    CGS5 pcall0 codec { st with time := t } ↔ CGS5 pcall0 codec st := by
  simp only [CGS5, gLearnOk_time_gs, maxEpoch_time_gs]

theorem cgVote_time_gs {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (t : Time) : CGVote { st with time := t } ↔ CGVote st := by
  simp only [CGVote, maxEpoch_time_gs]

theorem gn_tick_gs {P1 P2 P4 : Type} (st : State P1 P2 P4) (src at_ : NodeID)
    (h1 : ∀ k, Dafny.IMap.Mem st.extra.first.second.first.fetchreach k → st.time ≤
        (st.extra.first.second.first.fetchreach k).get!)
    (h2 : st.time ≤ dueBound st (gLeader st) + 1) :
    gn { st with time := st.time + 1 } src = gn st src ∧
      st.time ≤ gn st src := by
  have hraw : hbNext { st with time := st.time + 1 } (gLeader st) =
      hbNext st (gLeader st) := rfl
  have hge : hbNext st (gLeader st) ≥ st.time + 1 := by
    unfold hbNext
    split_ifs with ha
    · obtain ⟨⟨b, hm, hv⟩, -⟩ := hbDl_spec st (gLeader st) ha
      have := h1 _ hm
      rw [hv] at this
      unfold Time at *
      omega
    · unfold Time at *
      omega
  simp only [gn, gLeader_time_gs, hraw]
  unfold Time at *
  split_ifs <;> omega

theorem r11_frame_rec {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : st'.nodes = st.nodes ∧ st'.extra.second = st.extra.second ∧
      st'.extra.first = st.extra.first ∧ st'.delay = st.delay) :
    st' = { st with time := st'.time, stable := st'.stable } := by
  obtain ⟨hn, hc, hv, hd⟩ := h
  rcases st with ⟨s, d, t, ⟨ev, ec⟩, n⟩
  rcases st' with ⟨s', d', t', ⟨ev', ec'⟩, n'⟩
  simp_all

theorem r11_params_same {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h1 : st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
        st'.delay = st.delay) :
    (bStar st' = bStar st ∧ gk st' = gk st ∧ gp st' = gp st) ∧
    (uu st' = uu st ∧ bPost st' = bPost st ∧ rmax1 st' = rmax1 st) ∧
    (qb st' = qb st ∧ tshmax st' = tshmax st ∧ tr st' = tr st ∧
        gBud4 st' = gBud4 st) ∧
    (tbmax st' = tbmax st ∧ tamax st' = tamax st ∧ cm st' = cm st ∧
      cf2 st' = cf2 st ∧ period st' = period st) := by
  obtain ⟨hp, hd⟩ := h1
  simp only [bStar, bLate, cC, tsgmax, gk, gp, uu, bPost, rmax1, qb, tshmax, tr,
    gBud4, tbmax, tamax, cm, cf2, period, askmax, cf, vm, k5, hp, hd, and_self]

theorem params_same_c {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h1 : st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
        st'.delay = st.delay) :
    tsgmax st' = tsgmax st ∧ cC st' = cC st ∧ bLate st' = bLate st := by
  obtain ⟨hp, hd⟩ := h1
  simp only [bLate, cC, tsgmax, gk, gp, uu, bPost, rmax1, qb, tshmax, tr,
    gBud4, tbmax, tamax, cm, cf2, period, askmax, cf, vm, k5, hp, hd, and_self]

theorem gsc_time_gs {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (t : Time)
    (src : NodeID) :
    GSC pcall0 codec { st with time := t } src ↔
      GSC pcall0 codec st src := by
  simp only [GSC, gs5_time_gs, maxEpoch_time_gs, lMerge, gLeader_time_gs, rLo]

theorem cgFactsC_time_gs {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (t : Time)
    (src at_ : NodeID) :
    CGFactsC wf pcall0 codec { st with time := t } src at_ ↔
      CGFactsC wf pcall0 codec st src at_ := by
  simp only [CGFactsC, maxEpoch_time_gs, lMerge, gLeader_time_gs]

theorem r11_maxEpoch_time {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (t : Time) (s : Bool) :
    maxEpoch { st with time := t, stable := s } = maxEpoch st :=
      maxEpoch_nodes_gs _ _ rfl

theorem r11_gLeader_rec {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (t : Time) (s : Bool) :
    gLeader { st with time := t, stable := s } = gLeader st := by
  simp only [gLeader, r11_maxEpoch_time]

theorem r11_d1_same {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ : NodeID) (hlok : LOk st)
    (h2 : st'.nodes = st.nodes ∧ st'.extra.second = st.extra.second ∧
      st'.extra.first = st.extra.first ∧
      st'.delay = st.delay) (h3 : gn st' src = gn st src)
    (h4 : roundD pcall0 codec st' src = roundD pcall0 codec st src) :
    d1 pcall0 codec st' src at_ = d1 pcall0 codec st src at_ := by
  obtain ⟨t, s, rfl⟩ : ∃ t s, st' = { st with time := t, stable := s } :=
    ⟨_, _, r11_frame_rec st st' h2⟩
  have hl := r11_gLeader_rec st t s
  have hme := r11_maxEpoch_time st t s
  have e1 : caOf { st with time := t, stable := s } src at_ = caOf st src at_ := by
    simp only [caOf, hl]
  have e2 : win { st with time := t, stable := s } =
      win st := by simp only [win, rLo, hl]
  have hls := l_stage_same pcall0 codec st { st with time := t, stable := s }
      ⟨rfl, rfl, rfl⟩ hlok
  have e3 : fsOf pcall0 codec { st with time := t, stable := s } =
      fsOf pcall0 codec st := hls.2.2.2.2.2
  have e4 : mhOf pcall0 codec { st with time := t, stable := s } =
      mhOf pcall0 codec st := hls.2.2.2.1
  have e5 : r1 pcall0 codec { st with time := t, stable := s } src at_ =
      r1 pcall0 codec st src at_ := by simp only [r1, e1, e2, e3, e4]
  have hp := r11_params_same st { st with time := t, stable := s } ⟨rfl, rfl⟩
  simp only [d1]
  rw [h3, h4, e1, e2, e3, e5, hp.2.1.1, hp.1.2.2, hp.1.2.1]

theorem r11_d_same {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ : NodeID) (hlok : LOk st)
    (h2 : st'.nodes = st.nodes ∧ st'.extra.second = st.extra.second ∧
      st'.extra.first = st.extra.first ∧ st'.delay = st.delay)
    (h3 : gDl5 pcall0 codec st' = gDl5 pcall0 codec st)
    (h4 : gDl0 st' src at_ = gDl0 st src at_ ∧ gn st' src = gn st src)
    (h5 : roundD pcall0 codec st' src = roundD pcall0 codec st src)
    (h6 : dC pcall0 codec st' = dC pcall0 codec st) :
    gdTotal wf pcall0 codec st' src at_ = gdTotal wf pcall0 codec st src at_ := by
  have hd1 := r11_d1_same pcall0 codec st st' src at_ hlok h2 h4.2 h5
  obtain ⟨t, s, rfl⟩ : ∃ t s, st' = { st with time := t, stable := s } :=
    ⟨_, _, r11_frame_rec st st' h2⟩
  have hls := l_stage_same pcall0 codec st { st with time := t, stable := s }
      ⟨rfl, rfl, rfl⟩ hlok
  have hl := r11_gLeader_rec st t s
  have hme := r11_maxEpoch_time st t s
  have e1 : GS5 { st with time := t, stable := s } src =
      GS5 st src := by simp only [GS5, hl, hme]
  have e5 : GS1 { st with time := t, stable := s } src at_ =
      GS1 st src at_ := by simp only [GS1, hl]
  have hp := r11_params_same st { st with time := t, stable := s } ⟨rfl, rfl⟩
  have e6 : GSC pcall0 codec { st with time := t, stable := s } src =
      GSC pcall0 codec st src := by
    simp only [GSC, GS5, lMerge, rLo, hl, hme]
  simp only [gdTotal]
  rw [h3, hd1, h4.1, e1, e5, e6, h6]; rfl

theorem r11_gDl0_lo {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (lo : Nat)
    (h0 : ∀ k, Dafny.IMap.Mem st.extra.first.first.deadlines k → lo ≤
        (st.extra.first.first.deadlines k).get!) (h1 : NodesOk wf st)
    (h2 : GBase st src at_ ∧ CGWin st ∧ CGSent wf st src ∧
        CGFlight pcall0 codec st src at_)
    (h3 : CGWinFacts wf pcall0 codec st src at_) (h4 : ¬ GS1 st src at_) :
    lo ≤ gDl0 st src at_ := by
  obtain ⟨hb, hwin, hsent, hfl⟩ := h2
  obtain ⟨hsrc, hsrcs, -⟩ := hb
  have hin :
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
      src) ∈ st.nodes[gLeader st]!.get!.first.second.second.inflight := by
    simp only [GS1, not_not] at h4; exact h4
  obtain ⟨-, -, hrec, ⟨m0, hm0, hm0r⟩⟩ := hfl.2.2 hin
  have hp := (hrec m0 hm0).resolve_left hm0r
  have hlow : m0 ≥ maxLow st := by
    rcases (maxLow_is st).2 with h0 | ⟨h, hh, hhs, hhl⟩
    · rw [h0]; exact Nat.zero_le _
    · by_contra hlt
      exact hm0r ⟨h, hh, hhs,
          Or.inr (Nat.lt_of_lt_of_eq (Nat.lt_of_not_le hlt) hhl.symm)⟩
  have hmem :
      Dafny.IMap.Mem st.extra.first.first.deadlines (m0, maxEpoch st) := by
    refine (hwin m0 ⟨(hsent m0 (h3.2.2.1 m0 hp)).2 hp, ?_, hlow⟩).1
    intro hall
    exact hm0r (good_done_rec wf st at_ m0 h1 ⟨hsrc, hsrcs⟩ hall)
  simp only [gDl0, hin, ↓reduceIte]
  exact le_trans (h0 _ hmem) (good_gMax_ge _ _
    (Finset.mem_image.2
      ⟨m0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hm0),
      hm0r, hmem⟩, rfl⟩))

theorem r11_good_tick_low {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : CurrentGoodAt wf pcall0 codec st src at_ ∧ CastsAgreeR st ∧ period st > 0)
    (h3 : ∀ k, Dafny.IMap.Mem st.extra.first.first.deadlines k →
      st.time ≤ (st.extra.first.first.deadlines k).get!)
    (h4 : ∀ k, Dafny.IMap.Mem st.extra.first.second.second.learn k → st.time ≤
        (st.extra.first.second.second.learn k).get!) :
    st.time ≤ gdTotal wf pcall0 codec st src at_ := by
  obtain ⟨⟨hb, -, hcf, -, -, hwin, hstg, -, hvotes⟩, hagree, hp⟩ := h2
  have hnodes := r11_ih_nodes h1
  have hgood := r11_ih_good h1
  have hti := r11_ih_time h1
  have hlok := gBase_lOk st src at_ hb
  have hround := (round_in_g wf pcall0 codec st src at_
        ⟨⟨⟨h1, hb, hcf⟩, hwin⟩, hvotes, hagree, hp⟩).1
  have hN := (good_bounds_n st src at_ ⟨hgood, hb⟩ ⟨hcf, r11_ih_time h1⟩).1
  by_cases h5 : GS5 st src
  · have hc5 : CGS5 pcall0 codec st := by
      simpa only [CGStages, h5, ↓reduceIte] using hstg
    obtain ⟨c, hc, hcv⟩ := (r11_gDl5_min pcall0 codec st hc5.1).1
    have := h4 _ hc.1
    have hv : st.time ≤ gDl5 pcall0 codec st := by
      rw [← hcv]; simp only [gLv]; unfold Time at *; split <;> omega
    simp only [gdTotal, h5, ↓reduceIte]
    unfold Time at *; omega
  by_cases hC : GSC pcall0 codec st src
  · have := (dC_in wf pcall0 codec st src at_ ⟨h1, hb, hcf⟩).1
    rw [gdTotal_c wf pcall0 codec st src at_ hC]
    unfold Time at *; omega
  obtain ⟨hsent, hfl, hwf⟩ := r11_stages hstg h5 hC
  by_cases h1' : GS1 st src at_
  · rw [gdTotal_1 wf pcall0 codec st src at_ ⟨h5, hC, h1'⟩]
    simp only [d1]
    split
    · unfold Time at *; omega
    · unfold Time at *; omega
  · rw [gdTotal_0 wf pcall0 codec st src at_ ⟨h5, hC, h1'⟩]
    exact r11_gDl0_lo wf pcall0 codec st src at_ st.time h3 hnodes
        ⟨hb, hwin, hsent, hfl⟩ hwf h1'

theorem good_tick_d {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ : NodeID) (h1 : GoodTickRel st st')
    (h2 : InvarHelper wf pcall0 codec st)
    (h3 : CurrentGoodAt wf pcall0 codec st src at_ ∧ CastsAgreeR st ∧
        period st > 0) : GBase st' src at_ ∧
    (GS5 st' src ↔ GS5 st src) ∧ (GS1 st' src at_ ↔ GS1 st src at_) ∧
    gdTotal wf pcall0 codec st' src at_ = gdTotal wf pcall0 codec st src at_ ∧
    st.time ≤ gdTotal wf pcall0 codec st src at_ := by
  have hst := good_tick_eq_gs st st' h1
  have hlr := good_tick_learn pcall0 codec st st' h1
  have hrel := h1
  obtain ⟨hn, hv, hc, -, hd, -, hdl, hlearn, -, hfr, -, -, hclk⟩ := hrel
  have hcg := h3.1
  obtain ⟨hb, -, hcf, -, -, -, -, -, -⟩ := hcg
  have hlok := gBase_lOk st src at_ hb
  have hb' : GBase st' src at_ := by
    rw [hst]
    have hp := r11_params_same st { st with time := st.time + 1 } ⟨rfl, rfl⟩
    simp only [GBase, GoodStatic, hp.1.1, maxEpoch_time_gs]; exact hb
  have hN := gn_tick_gs st src at_ hfr
    (dueBound_in st (gLeader st) ⟨r11_ih_good h2, hcf⟩ hlok).1
  have hN' : gn st' src = gn st src := by rw [hst]; exact hN.1
  have hround :=
      round_tick wf pcall0 codec st st' src at_ ⟨h2, hb, hcf⟩ ⟨h1, hb'⟩ hN'
  have hdl0 :
      gDl0 st' src at_ = gDl0 st src at_ := by rw [hst]; exact gDl0_time_gs _ _ _ _
  refine ⟨hb', ?_, ?_, ?_, ?_⟩
  · rw [hst]; exact gs5_time_gs _ _ _
  · rw [hst]; exact gs1_time_gs _ _ _ _
  · exact r11_d_same wf pcall0 codec st st' src at_ hlok ⟨hn, hc, hv, hd⟩
      hlr.2 ⟨hdl0, hN'⟩ hround (dC_tick wf pcall0 codec st st' src at_ ⟨h2, hb, hcf⟩ h1)
  · exact r11_good_tick_low wf pcall0 codec st src at_ h2 h3 hdl hlearn

theorem params_same {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h1 : st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
        st'.delay = st.delay) :
    (bStar st' = bStar st ∧ gk st' = gk st ∧ gp st' = gp st) ∧
    (uu st' = uu st ∧ bPost st' = bPost st ∧ rmax1 st' = rmax1 st) ∧
    (qb st' = qb st ∧ tshmax st' = tshmax st ∧ tr st' = tr st ∧
        gBud4 st' = gBud4 st) ∧
    (tbmax st' = tbmax st ∧ tamax st' = tamax st ∧ cm st' = cm st ∧
      cf2 st' = cf2 st ∧ period st' = period st) :=
  r11_params_same st st' h1

theorem good_tick_cg {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ : NodeID) (h1 : GoodTickRel st st')
    (h2 : InvarHelper wf pcall0 codec st)
    (h3 : CurrentGoodAt wf pcall0 codec st src at_ ∧ CastsAgreeR st ∧ period st > 0)
    (h4 : ClocksFresh st') : CurrentGoodAt wf pcall0 codec st' src at_ := by
  have hst := good_tick_eq_gs st st' h1
  have hD := good_tick_d wf pcall0 codec st st' src at_ h1 h2 h3
  have hlr := good_tick_learn pcall0 codec st st' h1
  have hdl := h1.2.2.2.2.2.2.1
  have hs : st'.stable = st.stable := h1.2.2.2.1
  subst hst
  obtain ⟨hb, hstab, -, hvote, hstable, hwin, hstages, hlife, hvotes⟩ := h3.1
  have hlok := gBase_lOk st src at_ hb
  have hls := l_stage_same pcall0 codec st { st with time := st.time + 1 }
      ⟨rfl, rfl, rfl⟩ hlok
  have hml : maxLow { st with time := st.time + 1 } = maxLow st := hls.2.1
  have hp := r11_params_same st { st with time := st.time + 1 } ⟨rfl, rfl⟩
  refine ⟨hD.1, hstab, h4, (cgVote_time_gs _ _).2 hvote, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [maxEpoch_time_gs]
    rw [hml] at hn
    exact hstable n hn
  · intro n hn
    rw [maxEpoch_time_gs] at hn ⊢
    rw [hml] at hn
    obtain ⟨hm, hlo, hhi⟩ := hwin n hn
    have := hdl _ hm
    refine ⟨hm, ?_, ?_⟩ <;> (simp only; unfold Time at *; omega)
  · by_cases h5 : GS5 st src
    · simp only [CGStages, gs5_time_gs, h5, ↓reduceIte, cgs5_time_gs]
          at hstages ⊢
      exact hstages
    by_cases hC : GSC pcall0 codec st src
    · have hstc := r11_stages_c hstages hC
      simp only [CGStages, gs5_time_gs, h5, ↓reduceIte, cgSent_time_gs,
          cgFlight_time_gs, gsc_time_gs, hC, cgFactsC_time_gs]
      exact hstc
    · obtain ⟨hsent, hfl, hwf⟩ := r11_stages hstages h5 hC
      simp only [CGStages, gs5_time_gs, h5, ↓reduceIte, cgSent_time_gs,
          cgFlight_time_gs, gsc_time_gs, hC]
      refine ⟨hsent, hfl, ?_⟩
      simp only [CGWinFacts, maxEpoch_time_gs, gLeader_time_gs,
        win, rLo,
        hls.2.2.1, hls.2.2.2.2.2, hls.2.2.2.1]
      exact hwf
  · intro h k hk
    rw [maxEpoch_time_gs] at hk
    have := hlife h k hk
    rw [hD.2.2.2.1, hp.1.1]
    exact this
  · intro hagree c hc
    simp only [rLo, gLeader_time_gs] at hc ⊢
    exact hvotes hagree c hc

theorem good_frame_cg {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ : NodeID) (h1 : GoodFrameRel st st')
    (h2 : CurrentGoodAt wf pcall0 codec st src at_) :
    CurrentGoodAt wf pcall0 codec st' src at_ ∧
    gdTotal wf pcall0 codec st' src at_ = gdTotal wf pcall0 codec st src at_ := by
  rw [good_frame_eq_gs st st' h1]
  exact ⟨h2, rfl⟩

theorem qy_local_gs {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h2 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    qy.isSome = true ∧
    ∀ (dest : NodeID) ctx l q, tr.base = .local_ dest ctx l → qy = some q →
       ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
         crypto codec pcall0) st
         dest (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => simp at h2
  | local_ dest ctx l =>
    obtain ⟨hiff, hq⟩ := h1
    simp only at hiff hq h2 ⊢
    have hs : qy.isSome = true := hiff.1 h2
    refine ⟨hs, ?_⟩
    intro dest' ctx' l' q hb hqq
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    exact hq q hqq

theorem qy_match_gs {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true) :
    (∀ (dest : NodeID) ctx l q, tr.base = .local_ dest ctx l → qy = some q →
       ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
         crypto codec pcall0) st
         dest (EnumeratedNetwork.transitionEvent crypto tr.base) q) →
    match tr.base, qy with
    | .local_ dest _ _, some q =>
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
    | _, _ => False := by
  intro hq
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => simp at h1
  | local_ dest ctx l =>
    cases qy with
    | none => simp at h2
    | some q => exact hq dest ctx l q rfl rfl

theorem local_of_honest_gs {P1 P2 P4 Nonce : Type} (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce)
    (h : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    match tr.base with | .local_ _ _ _ => True | .global _ => False := by
  revert h; cases tr.base <;> simp

theorem good_done_grows {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ (h : NodeID) (n : SeqNum), h < st.nodes.length ∧
      st.nodes[h]!.isSome = true ∧ n ∈ st.nodes[h]!.get!.first.first.done ∧
        n ≥ maxLow st →
      h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true ∧
        n ∈ st'.nodes[h]!.get!.first.first.done) ∧
    (∀ n : SeqNum, AllDone st n ∧ n ≥ maxLow st → AllDone st' n) := by
  have hloc := local_of_honest_gs st tr h1
  obtain ⟨-, -, -, -, -, -, hlen, hsome, -⟩ :=
    child_step_frame wf pcall0 cparams crypto codec st tr qy hloc
  have hll := log_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hkeep : ∀ (h : NodeID) (n : SeqNum),
      h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        n ∈ st.nodes[h]!.get!.first.first.done ∧ n ≥ maxLow st →
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[h]!.isSome =
        true ∧
      n ∈
        (nextState wf pcall0 cparams crypto codec st tr
          qy).nodes[h]!.get!.first.first.done := by
    intro h n ⟨hh, hhs, hn, hlo⟩
    rcases tr with ⟨base, abs⟩
    cases base with
    | global _ => simp at h1
    | local_ dest ctx l =>
      cases qy with
      | none => simp at h2
      | some q =>
        simp only at hll h3 h1
        obtain ⟨-, -, -, -, -, -, hnodes⟩ := hll
        have hck := (query_leaf_parts wf pcall0 crypto codec st dest _ q h3 h1).1.2.1
        have hqlow : q.first.second.first.low () ≤ maxLow st := by
          rw [hck.1]; exact (maxLow_is st).1 dest h1
        obtain ⟨hs', -, hin⟩ := hnodes h ⟨hh, hhs⟩
        refine ⟨hs', hin n ⟨?_, le_trans hqlow hlo⟩⟩
        split
        · exact Set.mem_union_left _ hn
        · exact hn
  refine ⟨hlen, hsome, ?_, ?_⟩
  · intro h n hh
    exact ⟨hlen ▸ hh.1, hkeep h n hh⟩
  · intro n ⟨hall, hlo⟩ h ⟨hh1, hh2⟩
    have hh1' : h < st.nodes.length := hlen ▸ hh1
    have hs : st.nodes[h]!.isSome = true := by rw [← hsome h hh1']; exact hh2
    exact (hkeep h n ⟨hh1', hs, hall h ⟨hh1', hs⟩, hlo⟩).2

theorem maxLow_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ h : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      st'.nodes[h]!.get!.first.second.first.ledger.low ≥
        st.nodes[h]!.get!.first.second.first.ledger.low) ∧
    maxLow st' ≥ maxLow st := by
  obtain ⟨-, -, hlen, hsome, -⟩ :=
      step_frame wf pcall0 cparams crypto codec st tr qy
  have hdest := step_low_grows (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1
  have hlow : ∀ h : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      (nextState wf pcall0 cparams crypto codec st tr
        qy).nodes[h]!.get!.first.second.first.ledger.low ≥
        st.nodes[h]!.get!.first.second.first.ledger.low := by
    intro h hh
    have hoth :=
        fun hne => mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h h1
        ⟨hh.1, hh.2, hne⟩
    revert hdest hoth
    rcases tr with ⟨base, abs⟩
    cases base with
    | global _ => intro _ _; simp at h1
    | local_ dest ctx l =>
      intro hdest hoth
      simp only at hdest hoth
      by_cases hd : h = dest
      · subst hd; exact hdest.2.2
      · rw [(hoth hd).2.2.1]
  exact ⟨hlen, hsome, hlow, maxLow_mono st _ hlen hsome hlow⟩

theorem good_common_a {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : CurrentGoodAt wf pcall0 codec st src at_)
    (h3 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let e := maxEpoch st
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    st'.time = st.time ∧ st'.delay = st.delay ∧ st'.stable = true ∧
        ClocksFresh st' ∧
    InvarHelper wf pcall0 codec st' ∧
    maxEpoch st' = e ∧ gLeader st' = gLeader st ∧ bStar st' = bStar st ∧
    GBase st' src at_ := by
  have hinv := h1.1.1
  have hqv := h1.1.2.1
  obtain ⟨hlen, hsome, hstab, hfresh, hdel, hinv', -, hpar, -, -, -⟩ :=
    p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1
  obtain ⟨-, -, -, -, htime⟩ :=
      step_frame wf pcall0 cparams crypto codec st tr qy
  have htime' :
      (nextState wf pcall0 cparams crypto codec st tr qy).time = st.time := by
    revert htime h3; cases tr.base <;> simp
  have hme := good_epoch_kept wf pcall0 cparams crypto codec st tr qy hinv hqv
    (fun h hh => (h2.2.2.2.1 h hh).2)
  have hgl : gLeader (nextState wf pcall0 cparams crypto codec st tr qy) =
      gLeader st := by simp only [gLeader, hme, hpar, hlen]
  have hbs : bStar (nextState wf pcall0 cparams crypto codec st tr qy) =
      bStar st := (r11_params_same st _ ⟨hpar, hdel⟩).1.1
  obtain ⟨hgs, -⟩ :=
    good_same st (nextState wf pcall0 cparams crypto codec st tr qy)
    (maxEpoch st) ⟨hlen, hsome⟩ ⟨hpar, hdel⟩
  obtain ⟨hs1, hs2, hstat⟩ := h2.1
  refine ⟨hlen, hsome, htime', hdel, hstab, hfresh, hinv', hme, hgl, hbs, ?_⟩
  refine ⟨hlen ▸ hs1, (hsome at_ hs1).trans hs2, ?_⟩
  rw [hme]
  exact (hgs _).2 hstat

theorem good_common_v {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (dt : Nat) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h3 : qy.isSome = true)
    (h4 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h5 : CGVote st ∧ GoodStatic st (maxEpoch st))
    (h6 : st.time ≤ dt + 1)
    (h7 : match tr.base with
      | .local_ dest _ _ =>
        st.nodes[dest]!.get!.first.second.second.epoch = maxEpoch st →
          ∀ k, k ∈ st.nodes[dest]!.get!.first.second.second.since →
            st.nodes[dest]!.get!.first.second.second.since.get! k + bStar st +
              st.delay + 1 ≥ dt
      | .global _ => False)
    (h8 : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) =
        maxEpoch st) :
    CGVote (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hsk := good_suspect_kept (hcore := hcore) wf pcall0 cparams crypto codec st tr qy dt
    (r11_ih_good h1) h2 h3 h5 h6 h7
  obtain ⟨-, hvk⟩ :=
      good_voted_kept wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4 h5.1
  obtain ⟨hlen, hsome⟩ := live_nodes_frame wf pcall0 cparams crypto codec st tr qy
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => simp at h2
  | local_ id ctx l =>
    cases qy with
    | none => simp at h3
    | some q =>
      simp only at hsk
      obtain ⟨-, -, hsid⟩ := hsk
      intro h ⟨hh1, hh2⟩
      rw [h8]
      refine ⟨?_, hvk h ⟨hh1, hh2⟩⟩
      have hh1' : h < st.nodes.length := hlen ▸ hh1
      have hh2' : st.nodes[h]!.isSome = true := (hsome h hh1').symm.trans hh2
      by_cases e : h = id
      · subst e; exact hsid
      · rw [childStepOtherCore wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ (some q)
          id ctx l rfl h ⟨hh1', hh2'⟩ e]
        exact (h5.1 h ⟨hh1', hh2'⟩).1

theorem r11_leaderOf_lSt {P1 P2 P4 : Type} (st : State P1 P2 P4) (e : Nat)
    (h : GoodInvar st) : AbstractLog.leaderOf (lSt st) e =
      ProtocolDefinitions.leader st.extra.first.second.second.params.leader0
        st.nodes.length e := by
  simp only [AbstractLog.leaderOf, lSt_length]
  rw [← h.1]
  rfl

theorem r11_cgWin_step {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h1 : maxEpoch st' = maxEpoch st ∧ st'.time = st.time ∧
        st'.delay = st.delay) (h2 : CGWin st ∧ maxLow st' ≥ maxLow st)
    (h3 : ∀ n : SeqNum, AllDone st n ∧ n ≥ maxLow st → AllDone st' n)
    (h4 : let e := maxEpoch st
      let L := st.extra.first.first
      let L' := st'.extra.first.first
      (∀ n : SeqNum, n ≥ maxLow st ∧ Dafny.IMap.Mem L.sent (n, e) ∧
          Dafny.IMap.Mem L.deadlines (n, e) ∧ ¬ AllDone st' n →
        Dafny.IMap.Mem L'.deadlines (n, e) ∧
        (L'.deadlines (n, e)).get! ≤ (L.deadlines (n, e)).get! ∧
        (st.time ≤ (L.deadlines (n, e)).get! + 1 → st.time ≤
            (L'.deadlines (n, e)).get! + 1)) ∧
      (∀ n : SeqNum, n ≥ maxLow st ∧ Dafny.IMap.Mem L'.sent (n, e) ∧
          ¬ Dafny.IMap.Mem L.sent (n, e) ∧ ¬ AllDone st' n →
        Dafny.IMap.Mem L'.deadlines (n, e) ∧
          st.time ≤ (L'.deadlines (n, e)).get! + 1 ∧
        (L'.deadlines (n, e)).get! ≤ st.time + 5 * st.delay + 6)) :
    CGWin st' := by
  obtain ⟨hme, ht, hd⟩ := h1
  obtain ⟨hwin, hml⟩ := h2
  obtain ⟨h4a, h4b⟩ := h4
  intro n ⟨hs', hnd', hlo'⟩
  rw [hme] at hs' ⊢
  rw [ht, hd]
  have hlo : n ≥ maxLow st := le_trans hml hlo'
  by_cases ho : Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st)
  · have hnd : ¬ AllDone st n := fun hall => hnd' (h3 n ⟨hall, hlo⟩)
    obtain ⟨d1, d2, d3⟩ := hwin n ⟨ho, hnd, hlo⟩
    obtain ⟨e1, e2, e3⟩ := h4a n ⟨hlo, ho, d1, hnd'⟩
    exact ⟨e1, e3 d2, le_trans e2 d3⟩
  · exact h4b n ⟨hlo, hs', ho, hnd'⟩

theorem r11_cgStable_step {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h1 : maxEpoch st' = maxEpoch st ∧ maxLow st' ≥ maxLow st)
    (h2 : ∀ n : SeqNum, n ≥ maxLow st →
      (n, maxEpoch st) ∉ st'.extra.first.first.unstable) : CGStable st' := by
  intro n hn
  rw [h1.1]
  exact h2 n (le_trans h1.2 hn)

theorem good_common_b {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : CurrentGoodAt wf pcall0 codec st src at_)
    (h3 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h4 : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) =
        maxEpoch st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let e := maxEpoch st
    let lpcall := pcall0.first.first (logCodec codec)
    let ltr := lTr wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    CGStable st' ∧ CGWin st' ∧ maxLow st' ≥ maxLow st ∧
    (∀ n, AllDone st n ∧ n ≥ maxLow st → AllDone st' n) ∧
    (∀ n : SeqNum,
      n ≥ maxLow st ∧ Dafny.IMap.Mem st.extra.first.first.sent (n, e) ∧
        ¬ AllDone st' n →
      Dafny.IMap.Mem st.extra.first.first.deadlines (n, e) ∧
        Dafny.IMap.Mem st'.extra.first.first.deadlines (n, e) ∧
      (st'.extra.first.first.deadlines (n, e)).get! ≤
        (st.extra.first.first.deadlines (n, e)).get!) ∧
    (∀ k, Dafny.IMap.Mem st.extra.first.first.sent k ∧ k.1 ≥ maxLow st →
      Dafny.IMap.Mem st'.extra.first.first.sent k ∧
        (st'.extra.first.first.sent k).get! =
        (st.extra.first.first.sent k).get!) ∧
    (∀ n : SeqNum, Dafny.IMap.Mem st'.extra.first.first.sent (n, e) ∧
        ¬ Dafny.IMap.Mem st.extra.first.first.sent (n, e) →
      AbstractLog.HonestProposeAt lpcall (lSt st) ltr n e) ∧
    (∀ n : SeqNum, Dafny.IMap.Mem st'.extra.first.first.sent (n, e) ∧
        ¬ Dafny.IMap.Mem st.extra.first.first.sent (n, e) →
      match tr.base with
      | .local_ dest _ _ => dest = gLeader st
      | .global _ => True) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hinv := h1.1.1
  have hqv := h1.1.2.1
  have hstab := h1.1.2.2.1
  obtain ⟨hqs, hq⟩ := qy_local_gs wf pcall0 cparams crypto codec st tr qy hqv h3
  have hqm := qy_match_gs wf pcall0 cparams crypto codec st tr qy h3 hqs hq
  obtain ⟨hb, -, -, hvote, hstable, hwin, -, -, -⟩ := h2
  obtain ⟨L1, L2, L3, L4, L5⟩ :=
    good_log_step wf pcall0 cparams crypto codec st tr qy h3 hqs hqm
    hinv ⟨hstab, hvote, hstable⟩
  obtain ⟨hlen, -, -, hgrow⟩ :=
      good_done_grows wf pcall0 cparams crypto codec st tr qy h3 hqs hqm hinv
  obtain ⟨-, -, -, hml⟩ :=
      maxLow_step (hcore := hcore) wf pcall0 cparams crypto codec st tr qy ⟨h3, hqs⟩
  obtain ⟨-, hdel, -, -, htime⟩ :=
      step_frame wf pcall0 cparams crypto codec st tr qy
  have htime' :
      (nextState wf pcall0 cparams crypto codec st tr qy).time = st.time := by
    revert htime h3; cases tr.base <;> simp
  have hgood : GoodInvar st := r11_ih_good hinv
  refine ⟨hlen, r11_cgStable_step st _ ⟨h4, hml⟩ L1,
    r11_cgWin_step st _ ⟨h4, htime', hdel⟩ ⟨hwin, hml⟩ hgrow ⟨L4, L5⟩, hml,
      hgrow, ?_, L2, L3, ?_⟩
  · intro n ⟨hlo, hs, hnd⟩
    have hnd0 : ¬ AllDone st n := fun hall => hnd (hgrow n ⟨hall, hlo⟩)
    obtain ⟨d1, -, -⟩ := hwin n ⟨hs, hnd0, hlo⟩
    obtain ⟨e1, e2, -⟩ := L4 n ⟨hlo, hs, d1, hnd⟩
    exact ⟨d1, e1, e2⟩
  · intro n hn
    obtain ⟨-, hd, -⟩ := L3 n hn
    obtain ⟨-, -, hshape⟩ :=
        good_log_is wf pcall0 cparams crypto codec st tr qy h3 hqs hqm hinv
    clear L1 L2 L3 L4 L5 htime' htime hgrow hlen h4 hqv hml
    rcases tr with ⟨base, abs⟩
    cases base with
    | global _ => trivial
    | local_ dest ctx l =>
      cases qy with
      | none => simp at hqs
      | some q =>
        simp only at hshape ⊢
        rw [hshape] at hd
        simp only at hd
        rw [hd, r11_leaderOf_lSt st _ hgood]
        rfl

theorem good_common {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : CurrentGoodAt wf pcall0 codec st src at_)
    (h3 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let e := maxEpoch st
    let lpcall := pcall0.first.first (logCodec codec)
    let ltr := lTr wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    st'.time = st.time ∧ st'.delay = st.delay ∧ st'.stable = true ∧
        ClocksFresh st' ∧
    InvarHelper wf pcall0 codec st' ∧
    maxEpoch st' = e ∧ gLeader st' = gLeader st ∧ bStar st' = bStar st ∧
    GBase st' src at_ ∧
    CGVote st' ∧ CGStable st' ∧ CGWin st' ∧ maxLow st' ≥ maxLow st ∧
    (∀ n, AllDone st n ∧ n ≥ maxLow st → AllDone st' n) ∧
    (∀ n : SeqNum,
      n ≥ maxLow st ∧ Dafny.IMap.Mem st.extra.first.first.sent (n, e) ∧
        ¬ AllDone st' n →
      Dafny.IMap.Mem st.extra.first.first.deadlines (n, e) ∧
        Dafny.IMap.Mem st'.extra.first.first.deadlines (n, e) ∧
      (st'.extra.first.first.deadlines (n, e)).get! ≤
        (st.extra.first.first.deadlines (n, e)).get!) ∧
    (∀ k, Dafny.IMap.Mem st.extra.first.first.sent k ∧ k.1 ≥ maxLow st →
      Dafny.IMap.Mem st'.extra.first.first.sent k ∧
        (st'.extra.first.first.sent k).get! =
        (st.extra.first.first.sent k).get!) ∧
    (∀ n : SeqNum, Dafny.IMap.Mem st'.extra.first.first.sent (n, e) ∧
        ¬ Dafny.IMap.Mem st.extra.first.first.sent (n, e) →
      AbstractLog.HonestProposeAt lpcall (lSt st) ltr n e) ∧
    (∀ n : SeqNum, Dafny.IMap.Mem st'.extra.first.first.sent (n, e) ∧
        ¬ Dafny.IMap.Mem st.extra.first.first.sent (n, e) →
      match tr.base with
      | .local_ dest _ _ => dest = gLeader st
      | .global _ => True) := by
  have hA :=
      good_common_a wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  dsimp only at hA
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hA
  have hB :=
      good_common_b wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3 a8
  dsimp only at hB
  obtain ⟨-, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hB
  obtain ⟨⟨hinv, hqv, -, -, -, -, -, -, hcap, hp, -, hagree, -⟩, -, -⟩ := h1
  obtain ⟨hqs, hq⟩ := qy_local_gs wf pcall0 cparams crypto codec st tr qy hqv h3
  obtain ⟨hb, hst, hcf, hvote, hcs, hwin, hstg, hlife, hvotes⟩ := h2
  have hbd := good_bounds wf pcall0 codec st src at_ hinv hcap
    ⟨⟨hb, hst, hcf, hvote, hcs, hwin, hstg, hvotes⟩, hagree, hp⟩
  have hV := good_common_v wf pcall0 cparams crypto codec st tr qy
    (gdTotal wf pcall0 codec st src at_) hinv h3 hqs
    (qy_match_gs wf pcall0 cparams crypto codec st tr qy h3 hqs hq)
      ⟨hvote, hb.2.2⟩ hbd.1
    (by
      revert h3
      cases tr.base with
      | global _ => simp
      | local_ dest _ _ =>
        intro h3 he k hk
        exact hlife dest k ⟨h3.1, h3.2, he, hk⟩)
    a8
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hV, b2, b3, b4, b5,
      b6, b7, b8, b9⟩

theorem good_ready {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ l : NodeID) (ns : SeqNum)
    (h1 : NodesOk wf st ∧ LogAuthentic st st.extra.first.first.log)
    (h2 : at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true)
    (h3 : l < st.nodes.length ∧ st.nodes[l]!.isSome = true)
    (h4 : (fold wf st.extra.first.first.log (issuers st) ns).done.length =
        issuers st)
    (h5 : ((fold wf st.extra.first.first.log (issuers st)
      ns).done[src]!).length ≥
      ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src)
    (h6 : Dafny.IMap.Mem st.extra.first.first.log ns ∧
        (st.extra.first.first.log ns).get!.isSome = true)
    (h7 : ∃ cv ∈ ClientValueCodec.decodeBatch
      (st.extra.first.first.log ns).get!.get!, ClientValueCodec.keyOf cv =
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
          src) ∧ cv.src < issuers st ∧ wf cv.pay = true)
    (h8 : ∀ m : SeqNum, m ≤ ns → RecordedSomewhere st m) :
    FetchReady wf st src at_ := by
  obtain ⟨cv, hcv, hk, hcs, hwf⟩ := h7
  simp only [ClientValueCodec.keyOf, Prod.mk.injEq] at hk
  obtain ⟨hks, hkc⟩ := hk
  have hsrc : src < issuers st := by rw [← hks]; exact hcs
  refine ⟨h2.1, h2.2, ?_⟩
  by_cases heq :
    ((fold wf st.extra.first.first.log (issuers st) ns).done[src]!).length =
    ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src
  · refine ⟨ns, h8, h6.1, ?_⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h6.2
    rw [hx] at hcv
    have hp := foldl_passes wf (issuers st) cv hcs hwf
      _ (fold wf st.extra.first.first.log (issuers st) ns) hcv
      (fold_size _ _ _ _) (by rw [hks, hkc, heq])
    rw [hks, hkc] at hp
    obtain ⟨pre, cv', post, hc, hs, hcn, hA⟩ :=
      batch_crossing wf (issuers st) src _ _ _ (le_of_eq heq) hp
    exact ⟨x, pre, cv', post, hx, hc, hs, hcn, hA⟩
  · obtain ⟨k, hk1, hk2, hk3⟩ :=
      fold_crossing wf st.extra.first.first.log (issuers st) src
      (ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src) ns
        hsrc
      ⟨by rw [h4]; exact hsrc, by omega⟩
    exact ⟨k, fun m hm => h8 m (by unfold SeqNum at *; omega), hk2, hk3⟩

theorem good_fold_at {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (lg' : SeqNum → Option ViewValue)
    (src l : NodeID) (ns : SeqNum) (h1 : NodesOk wf st)
    (h2 : src < issuers st ∧ l < st.nodes.length ∧
        st.nodes[l]!.isSome = true)
    (h3 : st.nodes[l]!.get!.first.second.first.ledger.exec ≤ ns)
    (h4 : LogExtends st.extra.first.first.log lg') :
    let f := ReplicatedLogServiceRestriction.fold wf lg' (issuers st) ns
    f.done.length = issuers st ∧
    (f.done[src]!).length ≥ ExecutionLedger.expected
      st.nodes[l]!.get!.first.second.first.ledger src := by
  obtain ⟨hsrc, hl, hls⟩ := h2
  obtain ⟨-, -, -, -, -, hbelow, hexp⟩ := (h1 l ⟨hl, hls⟩).1
  have hagree : LogsAgreeBelow st.extra.first.first.log lg'
      st.nodes[l]!.get!.first.second.first.ledger.exec := by
    intro n hn
    have hm := hbelow n hn
    have he := h4 n hm
    exact ⟨⟨fun _ => he.1, fun _ => hm⟩, fun _ => he.2.symm⟩
  have hfa :=
      fold_agree wf st.extra.first.first.log lg' (issuers st) _ hagree
  obtain ⟨-, hlen, hmono⟩ := fold_monotone wf lg' (issuers st) _ ns h3
  refine ⟨hlen, ?_⟩
  rw [hexp src hsrc, hfa]
  exact (hmono src hsrc).1

theorem r11_stable_caster {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : StepStabilizes wf pcall0 codec st id evt qy chk)
    (hci : CoreInvar codec st := by core_invar) :
    let s := (stepStable codec evt qy chk).get!
    ∃ h2 : NodeID, h2 < st.nodes.length ∧ st.nodes[h2]!.isSome = true ∧
      Dafny.IMap.Mem st.extra.first.second.first.ckcast s.1 ∧
        h2 ∈ (st.extra.first.second.first.ckcast s.1).get! := by
  obtain ⟨⟨-, hck, -⟩, -⟩ := query_leaf_parts wf pcall0 crypto codec st id evt qy h1 h2
  have hsec :=
      (AbstractLogManager.ckcheckSecure_iff _ _).1 hck.2.2.2.2.2.2.2.1
  obtain ⟨hs, hgt, hcheck⟩ := h3
  have hne : (stepStable codec evt qy chk).get!.1 ≠ 0 := by
    intro h0; rw [h0] at hgt; exact absurd hgt (Nat.not_lt_zero _)
  have := hsec _ _ _ hcheck
  simp only [hne, ↓reduceIte] at this
  obtain ⟨hm, h, hh, hhs, hin, -⟩ := this
  have hh' : h < st.nodes.length := by rw [lmSt_length] at hh; exact hh
  refine ⟨h, hh', by rw [lmSt_getElem!, Option.isSome_map] at hhs; exact hhs, hm, ?_⟩
  have hg : Dafny.IMap.get st.extra.first.second.first.ckcast
      (stepStable codec evt qy chk).get!.1 hm =
      (st.extra.first.second.first.ckcast (stepStable codec evt qy chk).get!.1).get! := by
    simp only [Dafny.IMap.get]
    exact Option.get_eq_get! _
  rw [← hg]; exact hin

theorem r11_step_shape (wf : Runtime.Message → Bool) (size : Nat)
    (period : SeqNum) (xn : ExecutionLedger.Ledger)
    (d : ExecutionLedger.Decision) (run : Bool) :
    (ExecutionLedger.step wf size period xn d run).1.low = xn.low ∧
    ∀ m : SeqNum, m ∈ (ExecutionLedger.step wf size period xn d run).1.log →
      m ∈ xn.log ∨ (d.isSome = true ∧ m = d.get!.1) := by
  have hrec : (ExecutionLedger.record xn d).low = xn.low ∧
      ∀ m : SeqNum, m ∈ (ExecutionLedger.record xn d).log →
        m ∈ xn.log ∨ (d.isSome = true ∧ m = d.get!.1) := by
    simp only [ExecutionLedger.record]
    split
    next hc =>
      refine ⟨rfl, fun m hm => ?_⟩
      simp only [Dafny.Map.mem_insert] at hm
      rcases hm with hm | hm
      · simp only [Bool.and_eq_true] at hc
        exact Or.inr ⟨hc.1.1, hm⟩
      · exact Or.inl hm
    · exact ⟨rfl, fun m hm => Or.inl hm⟩
  simp only [ExecutionLedger.step]
  split
  · simp only [ExecutionLedger.run]
    obtain ⟨hl, -, hlo⟩ := execute_shape wf size 0 (ExecutionLedger.record xn d)
      (ExecutionLedger.record xn d).log.size
      (ExecutionLedger.boundary (ExecutionLedger.record xn d).exec period
        (ExecutionLedger.record xn d).log.size)
    refine ⟨hlo.trans hrec.1, fun m hm => hrec.2 m ?_⟩
    rw [hl] at hm; exact hm
  · exact hrec

theorem r11_ledgerAfter_low {P2 : Type}
    (mpcall : AbstractLogManager.PrivateCall P2) (mpriv : P2)
    (l : ExecutionLedger.Ledger) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message)) :
    (LeafStep.ledgerAfter mpcall mpriv l stable).low = l.low ∨
    (LeafStep.Stabilizes mpcall mpriv l.low stable ∧
      (LeafStep.ledgerAfter mpcall mpriv l stable).low = stable.get!.1) := by
  simp only [LeafStep.ledgerAfter]
  split
  next hs =>
    refine Or.inr ⟨hs, ?_⟩
    have hgt := hs.2.1
    simp only [ExecutionLedger.install]
    split
    · simp only [ExecutionLedger.compact]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hgt))]
    · simp only [ExecutionLedger.compact]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hgt)]
  · exact Or.inl rfl

theorem good_rec_log {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (m : SeqNum)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (h5 : RecordedSomewhere (nextState wf pcall0 cparams crypto codec st tr qy)
        m) :
    Dafny.IMap.Mem st.extra.first.first.log m := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨h, hh1, hh2, hm⟩ := h5
  have hsx := stepViewsX_at (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1 h2
  have hdf := decision_facts wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hnodes := r11_ih_nodes h4
  have hcb : CastsBelow st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hold : ∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      HasSlot st.nodes[i]!.get!.first.second.first.ledger m →
        Dafny.IMap.Mem st.extra.first.first.log m := by
    intro i hi hs
    obtain ⟨-, hlog, -, hle, -, hbelow, -⟩ := (hnodes i hi).1
    rcases hs with hs | hs
    · exact (hlog m hs).1
    · exact hbelow m (by unfold SeqNum at *; omega)
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => simp at h1
  | local_ id ctx l =>
    cases qy with
    | none => simp at h2
    | some q =>
      simp only [StepViewsX] at hsx
      simp only at hdf h3 h1
      obtain ⟨hlen, hsome, hid, hother⟩ := hsx
      have hh1' : h < st.nodes.length := hlen ▸ hh1
      have hh2' : st.nodes[h]!.isSome = true := (hsome h hh1').symm.trans hh2
      by_cases e : h = id
      · subst e
        rw [hid] at hm
        split at hm
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
          exact hold h ⟨hh1', hh2'⟩ hm
        · simp only [Bool.not_false, ↓reduceIte, stepLedger] at hm
          have hsh := r11_step_shape wf (issuers st) (period st)
            st.nodes[h]!.get!.first.second.first.ledger
            (decision codec (EnumeratedNetwork.transitionEvent crypto
                (EnumeratedNetwork.Transition.local_ h ctx l)) q ctx.checkRequest)
            (match EnumeratedNetwork.transitionEvent crypto
                (EnumeratedNetwork.Transition.local_ h ctx l) with
              | .message _ _ => true | _ => false)
          rcases hm with hm | hm
          · have hm0 := ((ledgerAfter_grows _ _ _ _).2.2.2.2.1 m hm).1
            rcases hsh.2 m hm0 with hx | ⟨hd, rfl⟩
            · exact hold h ⟨hh1', hh2'⟩ (Or.inl hx)
            · by_cases hge : (decision codec (EnumeratedNetwork.transitionEvent crypto
                  (EnumeratedNetwork.Transition.local_ h ctx l)) q ctx.checkRequest).get!.1 ≥
                    st.nodes[h]!.get!.first.second.first.ledger.low
              · exact (hdf.2.2.2.2.1 ⟨hd, hge⟩).1
              · exact hold h ⟨hh1', hh2'⟩ (Or.inr (Nat.lt_of_not_le hge))
          · rcases r11_ledgerAfter_low (lpc pcall0 codec)
                st.extra.first.second.first.priv
                (stepLedger0 wf codec st h
                  (EnumeratedNetwork.transitionEvent crypto
                      (EnumeratedNetwork.Transition.local_ h ctx l)) q ctx.checkRequest)
                (stepStable codec (EnumeratedNetwork.transitionEvent crypto
                  (EnumeratedNetwork.Transition.local_ h ctx l))
                  q ctx.checkRequest) with hlo | ⟨hstab, hlo⟩
            · rw [hlo] at hm
              have : (stepLedger0 wf codec st h
                  (EnumeratedNetwork.transitionEvent crypto
                      (EnumeratedNetwork.Transition.local_ h ctx l)) q ctx.checkRequest).low =
                  st.nodes[h]!.get!.first.second.first.ledger.low := hsh.1
              rw [this] at hm
              exact hold h ⟨hh1', hh2'⟩ (Or.inr hm)
            · rw [hlo] at hm
              have h0 : (stepLedger0 wf codec st h
                  (EnumeratedNetwork.transitionEvent crypto
                      (EnumeratedNetwork.Transition.local_ h ctx l)) q ctx.checkRequest).low =
                  st.nodes[h]!.get!.first.second.first.ledger.low := hsh.1
              rw [h0] at hstab
              obtain ⟨h2', hh2a, hh2b, hmem, hin⟩ :=
                r11_stable_caster wf pcall0 cparams crypto codec
                st h _ q ctx.checkRequest h3 h1 hstab
              have hle := hcb.2 _ h2' ⟨hh2a, hh2b, hin⟩
              obtain ⟨-, -, -, -, -, hbelow, -⟩ := (hnodes h2' ⟨hh2a, hh2b⟩).1
              exact hbelow m (by unfold SeqNum at *; omega)
      · rw [hother h ⟨hh1', e, hh2'⟩] at hm
        exact hold h ⟨hh1', hh2'⟩ hm

theorem good_inflight_decided {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (q : Query)
    (src at_ : NodeID) (k : CoreAPI.Key)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st)
    (h4 : GBase st src at_ ∧ CGVote st ∧ ¬ GS5 st src ∧
        CGFlight pcall0 codec st src at_)
    (h4b : CGWinFacts wf pcall0 codec st src at_)
    (h5 : k ∈ st.nodes[gLeader st]!.get!.first.second.second.inflight ∧
        k ∈ st.nodes[gLeader st]!.get!.first.second.second.held)
    (h6 : Dafny.IMap.Mem st.extra.first.first.log
        (st.nodes[gLeader st]!.get!.first.second.second.inflight.get! k)) :
    let ml := st.nodes[gLeader st]!.get!.first.second
    ∃ x, (st.extra.first.first.log (ml.inflight.get! k)).get! = some x ∧
      (ml.held.get! k).1 ∈ ClientValueCodec.batchValues x := by
  obtain ⟨hb, hvote, h5s, hfl⟩ := h4
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hb.2.2.1, hb.2.2.2.1⟩
  have hep : st.nodes[gLeader st]!.get!.first.second.second.epoch = maxEpoch st := by
    have := (maxEpoch_is st _ hl).1 _ hl
    simp only [GS5, not_lt] at h5s
    omega
  obtain ⟨-, hsent, hsv, hom⟩ := hfl.1 k h5.1
  have hlow : st.nodes[gLeader st]!.get!.first.second.second.inflight.get! k ≥
      st.nodes[gLeader st]!.get!.first.second.first.ledger.low := h4b.2.2.2.1 k h5.1
  have hd := good_decided wf pcall0 cparams crypto codec st id evt q
    (st.nodes[gLeader st]!.get!.first.second.second.inflight.get! k) h1 h2 h3
      ⟨hvote, hb.2.2⟩ h6 hlow
  dsimp only
  rcases hd with ⟨-, hx⟩ | ⟨he, hm⟩
  · rw [← hx]; exact hsv
  · exfalso
    obtain ⟨hce, hmerge⟩ := (h3.2.2.2.2.2.2.2.1 _ hl).2 (hep ▸ he)
    obtain ⟨pc, pm, -⟩ :=
        step_checks_pointwise wf pcall0 cparams crypto codec st id evt q h1 h2
    rw [hep] at hce hmerge
    have hmg : maxEpoch st > 0 ∧ (lMerge pcall0 codec st).isSome = true :=
        ⟨he, hmerge⟩
    have holow : (lMerge pcall0 codec st).get!.low ≤
        st.nodes[gLeader st]!.get!.first.second.first.ledger.low := (h4b.1 hmg).1
    have := hm st.nodes[gLeader st]!.get!.first.second.second.ecert
      ⟨by rw [pc]; exact hce, by rw [pm]; exact hmerge, by
        rw [pm]; exact le_trans holow hlow⟩
    rw [pm] at this
    exact hom ⟨he, hmerge⟩ this

theorem vh_l_setup {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False))
    (h3 : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) =
        maxEpoch st)
    (h4 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      gLeader st < st'.nodes.length ∧ st'.nodes[gLeader st]!.isSome = true ∧
      st'.nodes[gLeader st]!.get!.first.second.first.ledger.low = rLo st)
    (h5 : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≥ rb st) :
    VhLFacts wf pcall0 codec st
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  have hC :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx hcg hloc
  dsimp only at hC h4
  obtain ⟨hlen, hsome, htime, hdel, -, hcf', hinv', -, hgl, -, hb', -⟩ := hC
  have hinv := hctx.1.1
  have hqv := hctx.1.2.1
  have hst := hctx.1.2.2.1
  have hp0 := hctx.1.2.2.2.2.2.2.2.2.2.1
  have hpw := hctx.1.2.2.2.2.2.2.2.2.2.2.1
  have hcf := hctx.2.1
  have hb := hcg.1
  have hqs :=
      (query_at_local wf pcall0 cparams crypto codec st tr qy hqv hloc).1
  have hlok : LOk st := ⟨hb.2.2.1, hb.2.2.2.1⟩
  have hpar : (nextState wf pcall0 cparams crypto codec st tr
      qy).extra.first.second.second.params = st.extra.first.second.second.params := by
    have := mc_local wf pcall0 cparams crypto codec st tr qy hloc hqs
    split at this
    · exact this.1
    · rename_i heq; rw [heq] at hloc; exact hloc.elim
  have hlok' : LOk (nextState wf pcall0 cparams crypto codec st tr qy) := by
    unfold LOk; rw [hgl]; exact ⟨h4.1, h4.2.1⟩
  have hrlo :
      rLo (nextState wf pcall0 cparams crypto codec st tr qy) = rLo st := by
    unfold rLo; rw [hgl]; exact h4.2.2
  have hti := r11_ih_time hinv
  have hgi := r11_ih_good hinv
  have hmod := rb_mod st ⟨hti, hlok, hp0⟩
  have hexec : (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
      st]!.get!.first.second.first.ledger.exec ≥
      st.nodes[gLeader st]!.get!.first.second.first.ledger.exec := by
    have hsx := stepViewsX_at (hcore := hcore) wf pcall0 cparams crypto codec st tr qy
      hloc hqs
    rcases tr with ⟨base, abs⟩
    cases base with
    | global _ => exact h2.elim
    | local_ dest ctx l =>
    cases qy with
    | none => simp at hqs
    | some q =>
    simp only at h2
    subst h2
    simp only [StepViewsX] at hsx
    obtain ⟨-, -, hid, -⟩ := hsx
    have hg : (stepLedger wf pcall0 codec st (gLeader st)
        (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q
          ctx.checkRequest).exec ≥
        st.nodes[gLeader st]!.get!.first.second.first.ledger.exec := by
      unfold stepLedger
      exact le_trans (x_step_exec_grows _ _ _ (gLeader st) _ _ _)
        (ledgerAfter_grows _ _ _ _).1
    rw [hid]
    split_ifs
    · exact hg
    · exact le_rfl
  refine ⟨⟨hlok, hlok', hgl, hrlo, htime, hdel, hpar⟩, hlen, hsome, hp0, hpw,
    ⟨hinv, hb, hcf⟩, ⟨hinv', hb', hcf'⟩, hgi, r11_ih_good hinv', hti,
      r11_ih_time hinv', hcf, hcf',
    hst, fun h hh => (dueBound_in st h ⟨hgi, hcf⟩ hh).1,
    decOk_step wf pcall0 cparams crypto codec st tr qy hqv hloc hinv, h5,
      le_trans h5 hexec,
    hmod.1, hmod.2, ?_⟩
  intro h hh
  have hk :=
    mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h ⟨hloc, hqs⟩
    ⟨hh.1, hh.2.1, by revert h2; cases tr.base with
      | global _ => simp
      | local_ d _ _ => intro h2; simp only at h2 ⊢; rw [h2]; exact hh.2.2⟩
  exact ⟨hk.2.2.1, hk.2.2.2.2.2⟩

end ReplicatedLogServiceRestriction
