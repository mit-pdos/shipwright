import Lib4.ReplicatedLogService.Live

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep
open CoreWindow

namespace ReplicatedLogServiceRestriction

macro "bad_unab" : tactic => `(tactic| (
  try leaf_norm at *
  try unfold CoreAPI.Key at *
  try unfold ExecutionLedger.Key at *
  try unfold CoreAPI.Counter at *
  try unfold ReplicatedLogServiceAPI.Counter at *
  try unfold ExecutionLedger.Counter at *
  try unfold Counter at *
  try unfold SeqNum at *
  try unfold NodeID at *
  try unfold Time at *))

theorem maxEpochUpTo_is {P1 P2 P4 : Type} (st : State P1 P2 P4) (n : Nat) :
    (∀ h : Nat, h < n ∧ h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      st.nodes[h]!.get!.first.second.second.epoch ≤ maxEpochUpTo st n) ∧
    (maxEpochUpTo st n = 0 ∨
      ∃ h : Nat, h < n ∧ h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        st.nodes[h]!.get!.first.second.second.epoch = maxEpochUpTo st n) := by
  induction n with
  | zero => refine ⟨fun h hh => by omega, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    by_cases hc : n < st.nodes.length ∧ st.nodes[n]!.isSome = true ∧
        st.nodes[n]!.get!.first.second.second.epoch > maxEpochUpTo st n
    · have he :
          maxEpochUpTo st (n + 1) = st.nodes[n]!.get!.first.second.second.epoch := by
        simp only [maxEpochUpTo]; rw [ite_eq_left hc]
      rw [he]
      refine ⟨?_, Or.inr ⟨n, by omega, hc.1, hc.2.1, rfl⟩⟩
      intro h ⟨hh1, hh2, hh3⟩
      by_cases hn : h = n
      · subst hn; exact le_refl _
      · have := ih1 h ⟨by omega, hh2, hh3⟩; omega
    · have he : maxEpochUpTo st (n + 1) = maxEpochUpTo st n := by
        simp only [maxEpochUpTo]; rw [ite_eq_right hc]
      rw [he]
      refine ⟨?_, ?_⟩
      · intro h ⟨hh1, hh2, hh3⟩
        by_cases hn : h = n
        · subst hn
          by_contra hlt
          exact hc ⟨hh2, hh3, by omega⟩
        · exact ih1 h ⟨by omega, hh2, hh3⟩
      · rcases ih2 with h0 | ⟨h, hh1, hh2, hh3, hh4⟩
        · exact Or.inl h0
        · exact Or.inr ⟨h, by omega, hh2, hh3, hh4⟩

theorem maxEpoch_is {P1 P2 P4 : Type} (st : State P1 P2 P4) (h0 : NodeID)
    (h : h0 < st.nodes.length ∧ st.nodes[h0]!.isSome = true) :
    (∀ h : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      st.nodes[h]!.get!.first.second.second.epoch ≤ maxEpoch st) ∧
    (∃ h : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
      st.nodes[h]!.get!.first.second.second.epoch = maxEpoch st) := by
  obtain ⟨h1, h2⟩ := maxEpochUpTo_is st st.nodes.length
  refine ⟨fun h hh => h1 h ⟨hh.1, hh.1, hh.2⟩, ?_⟩
  rcases h2 with hz | ⟨h', hh1, hh2, hh3, hh4⟩
  · refine ⟨h0, h.1, h.2, ?_⟩
    have := h1 h0 ⟨h.1, h.1, h.2⟩
    unfold maxEpoch; omega
  · exact ⟨h', hh2, hh3, hh4⟩

theorem maxLowUpTo_is {P1 P2 P4 : Type} (st : State P1 P2 P4) (n : Nat) :
    (∀ h : Nat, h < n ∧ h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      st.nodes[h]!.get!.first.second.first.ledger.low ≤ maxLowUpTo st n) ∧
    (maxLowUpTo st n = 0 ∨
      ∃ h : Nat, h < n ∧ h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        st.nodes[h]!.get!.first.second.first.ledger.low = maxLowUpTo st n) := by
  induction n with
  | zero => refine ⟨fun h hh => by omega, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    by_cases hc : n < st.nodes.length ∧ st.nodes[n]!.isSome = true ∧
        st.nodes[n]!.get!.first.second.first.ledger.low > maxLowUpTo st n
    · have he : maxLowUpTo st (n + 1) =
          st.nodes[n]!.get!.first.second.first.ledger.low := by
        simp only [maxLowUpTo]; rw [ite_eq_left hc]
      rw [he]
      refine ⟨?_, Or.inr ⟨n, by omega, hc.1, hc.2.1, rfl⟩⟩
      intro h ⟨hh1, hh2, hh3⟩
      by_cases hn : h = n
      · subst hn; exact le_refl _
      · have := ih1 h ⟨by omega, hh2, hh3⟩; bad_unab; omega
    · have he : maxLowUpTo st (n + 1) = maxLowUpTo st n := by
        simp only [maxLowUpTo]; rw [ite_eq_right hc]
      rw [he]
      refine ⟨?_, ?_⟩
      · intro h ⟨hh1, hh2, hh3⟩
        by_cases hn : h = n
        · subst hn
          by_contra hlt
          exact hc ⟨hh2, hh3, by bad_unab; omega⟩
        · exact ih1 h ⟨by omega, hh2, hh3⟩
      · rcases ih2 with h0 | ⟨h, hh1, hh2, hh3, hh4⟩
        · exact Or.inl h0
        · exact Or.inr ⟨h, by omega, hh2, hh3, hh4⟩

theorem maxLow_is {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    (∀ h : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      st.nodes[h]!.get!.first.second.first.ledger.low ≤ maxLow st) ∧ (maxLow st = 0 ∨
      ∃ h : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        st.nodes[h]!.get!.first.second.first.ledger.low = maxLow st) := by
  obtain ⟨h1, h2⟩ := maxLowUpTo_is st st.nodes.length
  refine ⟨fun h hh => h1 h ⟨hh.1, hh.1, hh.2⟩, ?_⟩
  rcases h2 with hz | ⟨h', _, hh2, hh3, hh4⟩
  · exact Or.inl hz
  · exact Or.inr ⟨h', hh2, hh3, hh4⟩

private theorem bad_maxEpoch_same_nodes {P1 P2 P4 : Type}
    (st st' : State P1 P2 P4) (n : Nat)
    (h : st'.nodes = st.nodes) : maxEpochUpTo st' n = maxEpochUpTo st n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [maxEpochUpTo, ih, h]

private theorem bad_maxLow_same_nodes {P1 P2 P4 : Type}
    (st st' : State P1 P2 P4) (n : Nat)
    (h : st'.nodes = st.nodes) : maxLowUpTo st' n = maxLowUpTo st n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [maxLowUpTo, ih, h]

theorem l_stage_same {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st st' : State P1 P2 P4)
    (h1 : st'.nodes = st.nodes ∧ st'.extra.second = st.extra.second ∧
        st'.extra.first = st.extra.first) (h2 : LOk st) :
    (LOk st' ∧ gLeader st' = gLeader st ∧ maxEpoch st' = maxEpoch st) ∧
    maxLow st' = maxLow st ∧ lMerge pcall0 codec st' = lMerge pcall0 codec st ∧
    mhOf pcall0 codec st' = mhOf pcall0 codec st ∧
    taken pcall0 codec st' = taken pcall0 codec st ∧
    fsOf pcall0 codec st' = fsOf pcall0 codec st := by
  obtain ⟨hn, hc, hv⟩ := h1
  have he : maxEpoch st' = maxEpoch st := by
    unfold maxEpoch; rw [bad_maxEpoch_same_nodes st st' _ hn, hn]
  have hl : maxLow st' = maxLow st := by
    unfold maxLow; rw [bad_maxLow_same_nodes st st' _ hn, hn]
  have hg : gLeader st' = gLeader st := by unfold gLeader; rw [he, hn, hv]
  have hm : lMerge pcall0 codec st' = lMerge pcall0 codec st := by
    unfold lMerge; rw [he, hg, hn, hc]
  have hmh : mhOf pcall0 codec st' = mhOf pcall0 codec st := by
    unfold mhOf; rw [hm, he]
  have ht : taken pcall0 codec st' = taken pcall0 codec st := by
    unfold taken; rw [hm, he, hg, hn]
  refine ⟨⟨?_, hg, he⟩, hl, hm, hmh, ht, ?_⟩
  · unfold LOk at h2 ⊢; rw [hg, hn]; exact h2
  · unfold fsOf; rw [ht, hm, he, hg, hn]

theorem maxLow_same {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h1 : st'.nodes = st.nodes) : maxLow st' = maxLow st := by
  unfold maxLow; rw [bad_maxLow_same_nodes st st' _ h1, h1]

theorem maxLow_mono {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h1 : st'.nodes.length = st.nodes.length)
    (h2 : ∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome)
    (h3 : ∀ h : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      st'.nodes[h]!.get!.first.second.first.ledger.low ≥
        st.nodes[h]!.get!.first.second.first.ledger.low) :
    maxLow st' ≥ maxLow st := by
  obtain ⟨_, hs2⟩ := maxLow_is st
  obtain ⟨hs'1, _⟩ := maxLow_is st'
  rcases hs2 with hz | ⟨h, hh1, hh2, hh3⟩
  · omega
  · have := h3 h ⟨hh1, hh2⟩
    have := hs'1 h ⟨by omega, by rw [h2 h hh1]; exact hh2⟩
    bad_unab; omega

theorem duration_ge (d0 size v : Nat) :
    ProtocolDefinitions.duration d0 size v ≥ v := by
  induction v with
  | zero => exact Nat.zero_le _
  | succ v ih => rw [ProtocolDefinitions.duration_succ]; omega

theorem duration_mono (d0 size a b : Nat) (h : a ≤ b) :
    ProtocolDefinitions.duration d0 size a ≤
      ProtocolDefinitions.duration d0 size b :=
  ProtocolDefinitions.duration_grows d0 size a b h

theorem leader_below (l0 size v : Nat) (h : size > 0 ∧ v ≥ 1) :
    ProtocolDefinitions.leader l0 size v < size := by
  obtain ⟨hs, hv⟩ := h
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  rw [ProtocolDefinitions.leader_succ]
  split
  · exact hs
  · omega

theorem bad_leaderDist_is (l h size : Nat) (hl : l < size) :
    leaderDist l h size = if l ≤ h then h - l else h + size - l := by
  unfold leaderDist sat
  split
  · rfl
  · rw [ite_eq_left (by omega)]; omega

theorem leader_hits (l0 size v h : Nat) (h1 : size > 0 ∧ v ≥ 1 ∧ h < size) :
    ∃ e' : Nat, e' ≥ v ∧ ProtocolDefinitions.leader l0 size e' = h := by
  obtain ⟨hs, hv, hh⟩ := h1
  suffices H : ∀ d v, v ≥ 1 →
      leaderDist (ProtocolDefinitions.leader l0 size v) h size = d →
      ∃ e' : Nat, e' ≥ v ∧ ProtocolDefinitions.leader l0 size e' = h by
    exact H _ v hv rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro v hv hd
    have hl := leader_below l0 size v ⟨hs, hv⟩
    by_cases heq : ProtocolDefinitions.leader l0 size v = h
    · exact ⟨v, le_refl _, heq⟩
    · have hl' : ProtocolDefinitions.leader l0 size (v + 1) =
          if ProtocolDefinitions.leader l0 size v + 1 ≥ size then 0
          else ProtocolDefinitions.leader l0 size v + 1 :=
                                                                   ProtocolDefinitions.leader_succ _ _ _
      have hlt :
          leaderDist (ProtocolDefinitions.leader l0 size (v + 1)) h size <
          d := by
        rw [← hd, hl']
        generalize ProtocolDefinitions.leader l0 size v = l at hl heq
        rw [bad_leaderDist_is _ _ _ (by split <;> omega),
            bad_leaderDist_is _ _ _ hl]
        split <;> split <;> split <;> omega
      obtain ⟨e', he1, he2⟩ := ih _ hlt (v + 1) (Nat.le_add_left 1 v) rfl
      exact ⟨e', by omega, he2⟩

theorem good_exists {P1 P2 P4 : Type} (st : State P1 P2 P4) (e : Nat)
    (h : NodeID) (h1 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    ∃ e' : Nat, e' > e ∧ GoodStatic st e' := by
  have hs : st.nodes.length > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) h1.1
  let bound := 2 * bStar st + st.delay + 2
  let v : Nat := e + bound + 2
  obtain ⟨e2, he2, hl⟩ :=
    leader_hits st.extra.first.second.second.params.leader0 st.nodes.length v h
    ⟨hs, Nat.succ_le_of_lt (Nat.zero_lt_succ _), h1.1⟩
  have hd1 :=
      duration_ge st.extra.first.second.second.params.vduration st.nodes.length v
  have hd2 := duration_mono st.extra.first.second.second.params.vduration
      st.nodes.length v e2 he2
  refine ⟨e2, by omega, ?_⟩
  unfold GoodStatic
  simp only
  rw [hl]
  exact ⟨h1.1, h1.2, by omega⟩

theorem fold_crossing (wf : Runtime.Message → Bool)
    (lg : SeqNum → Option ViewValue)
    (size : Nat) (s : NodeID) (j : Nat) (b : SeqNum) (h1 : s < size)
    (h2 : s < (ReplicatedLogServiceRestriction.fold wf lg size b).done.length ∧
        j <
        ((ReplicatedLogServiceRestriction.fold wf lg size b).done[s]!).length) :
    ∃ k : SeqNum,
      k < b ∧ Dafny.IMap.Mem lg k ∧
        AppliesKey wf size (ReplicatedLogServiceRestriction.fold wf lg size k)
          (lg k).get! s j := by
  unfold NodeID SeqNum at *
  induction b with
  | zero =>
    exfalso
    have hz : ReplicatedLogServiceRestriction.fold wf lg size 0 =
        initLogged size := rfl
    rw [hz] at h2
    simp [initLogged, Dafny.Seq.gen, h1] at h2
  | succ b ih =>
    have hsz := fold_size wf lg size b
    by_cases hj : j <
        ((ReplicatedLogServiceRestriction.fold wf lg size b).done[s]!).length
    · obtain ⟨k, hk1, hk⟩ := ih ⟨by omega, hj⟩
      exact ⟨k, by omega, hk⟩
    · have hf : ReplicatedLogServiceRestriction.fold wf lg size (b + 1) =
          (if Dafny.IMap.Mem lg b then applyValue wf size
                                        (ReplicatedLogServiceRestriction.fold wf
                                        lg size b) (lg b).get!
           else ReplicatedLogServiceRestriction.fold wf lg size b) := rfl
      by_cases hm : Dafny.IMap.Mem lg b
      · rw [ite_eq_left hm] at hf
        rw [hf] at h2
        obtain ⟨_, h22⟩ := h2
        refine ⟨b, by omega, hm, ?_⟩
        unfold applyValue at h22
        split at h22
        · exact absurd h22 hj
        · next x hx =>
          obtain ⟨pre, cv, post, hc, hs, hcn, hA⟩ :=
            batch_crossing wf size s j _ _ (by omega) h22
          exact ⟨x, pre, cv, post, hx, hc, hs, hcn, hA⟩
      · exfalso
        rw [ite_eq_right hm] at hf
        rw [hf] at h2; exact hj h2.2

theorem not_ahead {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ h : NodeID) (h1 : NodesOk wf st)
    (hsrc : src < issuers st)
    (h2 : at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true)
    (h3 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true)
    (h4 : ExecutionLedger.expected st.nodes[h]!.get!.first.second.first.ledger src >
      ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src) :
    FetchReady wf st src at_ := by
  have hok := h1 h h3
  obtain ⟨⟨hlen, _, _, _, hrange, _, hexp⟩, _⟩ := hok
  rw [hexp src hsrc] at h4
  obtain ⟨k, hk1, hk2, hk3⟩ :=
    fold_crossing wf st.extra.first.first.log (issuers st) src
    (ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src)
    st.nodes[h]!.get!.first.second.first.ledger.exec hsrc
      ⟨by rw [hlen]; exact hsrc, h4⟩
  refine ⟨h2.1, h2.2, k, ?_, hk2, hk3⟩
  · intro m hm
    refine ⟨h, h3.1, h3.2, ?_⟩
    by_cases hl : m < st.nodes[h]!.get!.first.second.first.ledger.low
    · exact Or.inr hl
    · exact Or.inl (hrange m ⟨by bad_unab; omega, by bad_unab; omega⟩)

theorem srcSlot_is {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID) (h1 : NodesOk wf st)
    (hsrc : src < issuers st)
    (h2 : at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true) :
    let s0 := srcSlot wf st src at_
    let lg := st.extra.first.first.log
    let f := ReplicatedLogServiceRestriction.fold wf lg (issuers st) s0
    s0 ≤ st.nodes[at_]!.get!.first.second.first.ledger.exec ∧
    src < f.done.length ∧
    (f.done[src]!).length =
      ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src := by
  intro s0 lg f
  obtain ⟨⟨hlen, _, _, _, _, _, hexp⟩, _⟩ := h1 at_ h2
  have hmem : st.nodes[at_]!.get!.first.second.first.ledger.exec ∈
      (Finset.range (st.nodes[at_]!.get!.first.second.first.ledger.exec + 1)).filter
        (fun k =>
        src < (ReplicatedLogServiceRestriction.fold wf st.extra.first.first.log
            (issuers st) k).done.length ∧
        ((ReplicatedLogServiceRestriction.fold wf st.extra.first.first.log
            (issuers st) k).done[src]!).length =
          ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
            src) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_self _, by rw [hlen]; exact hsrc, (hexp src hsrc).symm⟩
  have hne :
      ((Finset.range (st.nodes[at_]!.get!.first.second.first.ledger.exec + 1)).filter
      (fun k =>
        src < (ReplicatedLogServiceRestriction.fold wf st.extra.first.first.log
            (issuers st) k).done.length ∧
        ((ReplicatedLogServiceRestriction.fold wf st.extra.first.first.log
            (issuers st) k).done[src]!).length =
          ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
            src)) ≠ ∅ := by
    intro he; rw [he] at hmem; simp at hmem
  have hs0 : s0 = leastOf
      ((Finset.range (st.nodes[at_]!.get!.first.second.first.ledger.exec + 1)).filter
      (fun k => src <
        (ReplicatedLogServiceRestriction.fold wf st.extra.first.first.log
        (issuers st) k).done.length ∧
        ((ReplicatedLogServiceRestriction.fold wf st.extra.first.first.log
          (issuers st) k).done[src]!).length =
          ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
            src)) := by
    show srcSlot wf st src at_ = _
    unfold srcSlot
    simp only
    rw [ite_eq_right hne]
  have hl := (leastOf_spec _ hne).1
  rw [← hs0] at hl
  simp only [Finset.mem_filter, Finset.mem_range] at hl
  exact ⟨by omega, hl.2.1, hl.2.2⟩

theorem bad_srcSlot_min {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID) (k : Nat)
    (hk : k ≤ st.nodes[at_]!.get!.first.second.first.ledger.exec ∧
      src < (fold wf st.extra.first.first.log (issuers st) k).done.length ∧
      ((fold wf st.extra.first.first.log (issuers st) k).done[src]!).length =
        ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src) :
    srcSlot wf st src at_ ≤ k := by
  have hmem : k ∈
      (Finset.range (st.nodes[at_]!.get!.first.second.first.ledger.exec + 1)).filter
        (fun k =>
        src < (fold wf st.extra.first.first.log (issuers st) k).done.length ∧
        ((fold wf st.extra.first.first.log (issuers st)
            k).done[src]!).length =
          ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
            src) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hk.1, hk.2⟩
  have hne :
      ((Finset.range (st.nodes[at_]!.get!.first.second.first.ledger.exec + 1)).filter
      (fun k =>
        src < (fold wf st.extra.first.first.log (issuers st) k).done.length ∧
        ((fold wf st.extra.first.first.log (issuers st)
            k).done[src]!).length =
          ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
            src)) ≠ ∅ := by
    intro he; rw [he] at hmem; simp at hmem
  unfold srcSlot
  simp only
  rw [ite_eq_right hne]
  exact (leastOf_spec _ hne).2 k hmem

theorem srcSlot_kept {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st st' : State P1 P2 P4) (src at_ : NodeID)
    (h1 : NodesOk wf st ∧ NodesOk wf st') (hsrc : src < issuers st)
    (h2 : at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true)
    (h3 : st'.nodes.length = st.nodes.length ∧ st'.nodes[at_]!.isSome = true)
    (h4 : ExecutionLedger.expected st'.nodes[at_]!.get!.first.second.first.ledger
      src =
      ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src)
    (h5 : st'.nodes[at_]!.get!.first.second.first.ledger.exec ≥
        st.nodes[at_]!.get!.first.second.first.ledger.exec)
    (h6 : LogExtends st.extra.first.first.log st'.extra.first.first.log)
    (h7 : issuers st' = issuers st) :
    srcSlot wf st' src at_ = srcSlot wf st src at_ := by
  obtain ⟨hs1, hs2, hs3⟩ := srcSlot_is wf st src at_ h1.1 hsrc h2
  obtain ⟨hs1', hs2', hs3'⟩ := srcSlot_is wf st' src at_ h1.2 (h7 ▸ hsrc)
    ⟨h3.1 ▸ h2.1, h3.2⟩
  obtain ⟨⟨_, _, _, _, _, hmem, _⟩, _⟩ := h1.1 at_ h2
  have hlen := h3.1
  have hagree : ∀ k : Nat, k ≤ st.nodes[at_]!.get!.first.second.first.ledger.exec →
      fold wf st'.extra.first.first.log (issuers st') k =
        fold wf st.extra.first.first.log (issuers st) k := by
    intro k hk
    rw [h7]
    refine (fold_agree wf _ _ _ k ?_).symm
    intro n hn
    have hn1 := hmem n (by bad_unab; omega)
    have hn2 := h6 n hn1
    exact ⟨⟨fun _ => hn2.1, fun _ => hn1⟩, fun _ => hn2.2.symm⟩
  have hle' : srcSlot wf st' src at_ ≤ srcSlot wf st src at_ := by
    apply bad_srcSlot_min
    rw [hagree _ hs1, h4]
    exact ⟨by bad_unab; omega, hs2, hs3⟩
  have hle : srcSlot wf st src at_ ≤ srcSlot wf st' src at_ := by
    apply bad_srcSlot_min
    have hk :
        srcSlot wf st' src at_ ≤ st.nodes[at_]!.get!.first.second.first.ledger.exec := by
      bad_unab; omega
    rw [← hagree _ hk, ← h4]
    exact ⟨hk, hs2', hs3'⟩
  omega

theorem mc_suspected_grows {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
        node).suspected ≥ node.suspected
    := by
  cases hb : mtr.base with
  | global g => rw [hb] at h1; exact absurd h1 id
  | local_ dest ctx l =>
    cases l with
    | timeout t =>
      unfold AbstractCore.nextNodeLocal AbstractCore.suspect
      rw [hb]
      dsimp only
      split_ifs <;> (try dsimp only) <;> omega
    | interrupt =>
      have := (bad_non_timeout_keeps pcall crypto codec mst mtr node
          (by rw [hb]; simp)).1
      omega
    | message a b c d =>
      have := (bad_non_timeout_keeps pcall crypto codec mst mtr node
          (by rw [hb]; simp)).1
      omega

private theorem bad_step_frame {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let cvx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    (st.stable = true → st'.stable = true) ∧
    st'.delay = st.delay ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (if (match tr.base with | .global .tick => True | _ => False) ∧
        cvx.Tickp st then
      st'.time = st.time + 1
    else st'.time = st.time) := by
  intro st' cvx
  rcases hb : tr.base with g | ⟨dest, ctx, l⟩
  · have hst :
        st' = ProofBuilder.next cvx.Tickp (cvx.extra' crypto codec pcall0)
        (cvx.node' crypto codec pcall0) st
        (rTr wf pcall0 cparams crypto codec tr qy) := rfl
    have hr : (rTr wf pcall0 cparams crypto codec tr qy).base = .global g := by
      simp only [rTr, ProofBuilder.restrictTransition, hb]
    cases g <;> by_cases ht : cvx.Tickp st <;>
      simp [hst, ProofBuilder.next, hr, ht]
  · have hc := child_step_frame wf pcall0 cparams crypto codec st tr qy
        (by rw [hb]; trivial)
    obtain ⟨h1, h2, h3, -, -, -, h7, h8, -⟩ := hc
    refine ⟨fun h => h1.trans h, h3, h7, h8, ?_⟩
    simp only [false_and, ↓reduceIte]
    exact h2

theorem bad_ep_voted_grows {P4 Nonce : Type}
    (pcall0 : Codec.Bytes EpochMessage → AbstractEpochs.PrivateCall P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes EpochMessage)
    (est : AbstractEpochs.State P4) (etr : AbstractEpochs.Transition P4 Nonce)
    (i : NodeID) (node : AbstractEpochs.Node) :
    node.voted ⊆ (AbstractEpochs.nextNode (pcall0 codec) crypto codec est etr i
        node).voted := by
  unfold AbstractEpochs.nextNode
  split
  · split
    · unfold AbstractEpochs.nextNodeLocal AbstractEpochs.nextVoted
      dsimp only
      split
      · split
        · exact Set.subset_union_left
        · split
          · split
            · split
              · exact Set.subset_union_left
              · exact subset_refl _
            · exact subset_refl _
          · exact subset_refl _
      · exact subset_refl _
    · exact subset_refl _
  · exact subset_refl _

theorem nodes_grow {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ h : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      st'.nodes[h]!.get!.first.second.second.epoch ≥
        st.nodes[h]!.get!.first.second.second.epoch ∧
      st'.nodes[h]!.get!.first.second.second.suspected ≥
        st.nodes[h]!.get!.first.second.second.suspected ∧
      st.nodes[h]!.get!.second.voted ⊆ st'.nodes[h]!.get!.second.voted ∧
      (∀ s : NodeID, s < issuers st →
        ExecutionLedger.expected st'.nodes[h]!.get!.first.second.first.ledger s ≥
          ExecutionLedger.expected st.nodes[h]!.get!.first.second.first.ledger
            s)) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨-, -, hlen, hsome, -⟩ :=
      bad_step_frame wf pcall0 cparams crypto codec st tr qy
  refine ⟨hlen, hsome, ?_⟩
  intro h hh
  have hcg :=
      (counts_grow wf pcall0 cparams crypto codec st tr qy h h1 h2 hh).2.2
  obtain ⟨hqv1, hqv2⟩ := h2
  cases hb : tr.base with
  | global g =>
    have hn := (child_step_global wf pcall0 cparams crypto codec st tr qy
        (by rw [hb]; trivial)).1
    rw [hn]
    exact ⟨le_refl _, le_refl _, subset_refl _, fun s _ => le_refl _⟩
  | local_ dest ctx l =>
    by_cases hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · have hq : qy.isSome = true := hqv1.1 (by rw [hb]; exact hd)
      obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.1 hq
      have hqp := hqv2 q rfl
      rw [hb] at hqp
      have hC := (child_step_frame wf pcall0 cparams crypto codec st tr (some q)
        (by rw [hb]; trivial)).2.2.2.2.2.2.2.2 h hh
      have hM := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st tr (some q)
        (by rw [hb]; exact hd) rfl
      have hX := stepViewsX_at (hcore := hcore) wf pcall0 cparams crypto codec st tr (some q)
        (by rw [hb]; exact hd) rfl
      unfold StepViewsM at hM
      unfold StepViewsX at hX
      simp only [hb] at hM hX
      obtain ⟨-, -, hmb, hmn, -, -, hmo⟩ := hM
      obtain ⟨-, -, hxn, hxo⟩ := hX
      have hvot : st.nodes[h]!.get!.second.voted ⊆
          (nextState wf pcall0 cparams crypto codec st tr
              (some q)).nodes[h]!.get!.second.voted := by
        rw [hC.2.2]; exact bad_ep_voted_grows _ _ _ _ _ _ _
      by_cases hhd : h = dest
      · subst hhd
        have hE := mc_epoch_after wf pcall0 cparams crypto codec st tr (some q)
          (by rw [hb]; exact hd) rfl (by rw [hb]; exact hqp) h1
        simp only [hb] at hE
        obtain ⟨-, -, hE⟩ := hE
        have hep : (nextState wf pcall0 cparams crypto codec st tr
            (some q)).nodes[h]!.get!.first.second.second.epoch
            ≥ st.nodes[h]!.get!.first.second.second.epoch := by
          rcases hE with ⟨he, -⟩ | ⟨he, -⟩
          · leaf_norm at he
            rw [he]
          · exact le_of_lt he
        have hsus : (nextState wf pcall0 cparams crypto codec st tr
            (some q)).nodes[h]!.get!.first.second.second.suspected
            ≥ st.nodes[h]!.get!.first.second.second.suspected := by
          merge_norm
          rw [hmn]
          apply mc_suspected_grows
          cases hmt :
              (mTr wf pcall0 cparams crypto codec st tr (some q)).base with
          | local_ => trivial
          | global => rw [hmt] at hmb; exact hmb.elim
        exact ⟨hep, hsus, hvot, hcg⟩
      · have he := hmo h ⟨hh.1, hhd, hh.2⟩
        rw [he]
        exact ⟨le_refl _, le_refl _, hvot, fun s _ => le_refl _⟩
    · have hn := (byzantine_local wf pcall0 cparams crypto codec st tr qy
        (by rw [hb]; exact hd)).2.2.2
      rw [hn]
      exact ⟨le_refl _, le_refl _, subset_refl _, fun s _ => le_refl _⟩

theorem bad_executeOne_above
    (wf : Runtime.Message → Bool) (size : Nat) (xn : ExecutionLedger.Ledger) :
    ∀ k, k ∈ (ExecutionLedger.executeOne wf size xn).2.2 →
      ExecutionLedger.expected (ExecutionLedger.executeOne wf size xn).1
        k.1 > k.2 := by
  intro k hk
  unfold ExecutionLedger.executeOne at hk ⊢
  dsimp only at hk ⊢
  split at hk
  · simp at hk
  · next hc =>
    rw [ite_eq_right hc]
    exact ExecutionLedger.executeBatch_keys_below wf size _ _ k hk

theorem executed_above (wf : Runtime.Message → Bool) (size : Nat)
    (id : NodeID) (xn : ExecutionLedger.Ledger) (budget : Nat) (stop : SeqNum) :
    let r := ExecutionLedger.execute wf size xn budget stop
    let xn' := r.1
    let ks := r.2.2
    ∀ k, k ∈ ks → ExecutionLedger.expected xn' k.1 > k.2 := by
  induction budget generalizing xn with
  | zero =>
    intro r xn' ks k hk
    have : ks = [] := by
      show (ExecutionLedger.execute wf size xn 0 stop).2.2 = []
      rw [ExecutionLedger.execute, dite_eq_left (Or.inl rfl)]
    rw [this] at hk; simp at hk
  | succ b ih =>
    intro r xn' ks k hk
    by_cases hx : xn.exec ∈ xn.log ∧ xn.exec < stop
    · have hu : ExecutionLedger.execute wf size xn (b + 1) stop =
          ((ExecutionLedger.execute wf size
           (ExecutionLedger.executeOne wf size xn).1 b stop).1,
           (ExecutionLedger.executeOne wf size xn).2.1 ++
             (ExecutionLedger.execute wf size
                 (ExecutionLedger.executeOne wf size xn).1 b stop).2.1,
           (ExecutionLedger.executeOne wf size xn).2.2 ++
             (ExecutionLedger.execute wf size
                 (ExecutionLedger.executeOne wf size xn).1 b stop).2.2)
          := by
        rw [ExecutionLedger.execute, dite_eq_right (fun hc => by
          rcases hc with h0 | h0 | h0
          · omega
          · exact h0 hx.1
          · bad_unab; omega)]
        rfl
      have hks : ks = (ExecutionLedger.executeOne wf size xn).2.2 ++
          (ExecutionLedger.execute wf size
              (ExecutionLedger.executeOne wf size xn).1 b stop).2.2 := by
        show (ExecutionLedger.execute wf size xn (b + 1) stop).2.2 = _
        rw [hu]
      have hxn : xn' =
          (ExecutionLedger.execute wf size
              (ExecutionLedger.executeOne wf size xn).1 b stop).1 := by
        show (ExecutionLedger.execute wf size xn (b + 1) stop).1 = _
        rw [hu]
      rw [hks, List.mem_append] at hk
      rw [hxn]
      rcases hk with hk | hk
      · have h1 := bad_executeOne_above wf size xn k hk
        have h2 :=
          (execute_keys wf size id (ExecutionLedger.executeOne wf size xn).1 b
              stop).1 k.1
        bad_unab
        omega
      · exact ih _ k hk
    · have : ks = [] := by
        show (ExecutionLedger.execute wf size xn (b + 1) stop).2.2 = []
        rw [ExecutionLedger.execute, dite_eq_left (by
          by_cases h0 : xn.exec ∈ xn.log
          · exact Or.inr (Or.inr (Nat.le_of_not_lt (fun hl => hx ⟨h0, hl⟩)))
          · exact Or.inr (Or.inl h0))]
      rw [this] at hk; simp at hk

theorem bad_query_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (hb : tr.base = .local_ dest ctx l)
    (hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    ∃ q, qy = some q ∧
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st dest
        (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
  obtain ⟨hqv1, hqv2⟩ := h1
  have hq : qy.isSome = true := hqv1.1 (by rw [hb]; exact hd)
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.1 hq
  have hqp := hqv2 q rfl
  rw [hb] at hqp
  exact ⟨q, rfl, by rw [hb]; exact hqp⟩

theorem bad_record_expected (l : ExecutionLedger.Ledger)
    (d : ExecutionLedger.Decision) (s : NodeID) :
    ExecutionLedger.expected (ExecutionLedger.record l d) s =
      ExecutionLedger.expected l s := by
  unfold ExecutionLedger.record
  split <;> rfl

private theorem bad_held_run_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (q : Query) (h : NodeID)
    (key : CoreAPI.Key) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ h ctx l)
    (h4 : key ∈ st.nodes[h]!.get!.first.second.second.held)
    (hlive : LiveNodeOk (pcall0.first.first (logCodec codec))
      st.extra.first.first.priv st.extra.first.second.second.params
      (issuers st) h st.nodes[h]!.get!.first.first
        st.nodes[h]!.get!.first.second st.nodes[h]!.get!.first.second.first.ledger)
    (hlq : AbstractCore.LedgerQueryValid (issuers st)
      (period st) (mqy q) st.nodes[h]!.get!.first.second.first.ledger)
    (hmlen : (mSt st).nodes.length = st.nodes.length)
    (hmpar : (mSt st).extra.params = st.extra.first.second.second.params)
    (hxn : (nextState wf pcall0 cparams crypto codec st tr
      (some q)).nodes[h]!.get!.first.second.first.ledger =
      stepLedger wf pcall0 codec st h
        (EnumeratedNetwork.transitionEvent crypto (.local_ h ctx l)) q ctx.checkRequest)
    (hge : ExecutionLedger.expected (stepLedger wf pcall0 codec st h
            (EnumeratedNetwork.transitionEvent crypto (.local_ h ctx l)) q ctx.checkRequest) key.1 ≥
      ExecutionLedger.expected (stepLedger0 wf codec st h
            (EnumeratedNetwork.transitionEvent crypto (.local_ h ctx l)) q ctx.checkRequest) key.1)
    (hmn : CoreView.mergeNode (nextState wf pcall0 cparams crypto codec st tr
      (some q)).nodes[h]!.get!.first.second = AbstractCore.nextNodeLocal
        (mpc pcall0 codec) crypto
        (coreCodec codec) (mSt st)
        (mTr wf pcall0 cparams crypto codec st tr (some q))
        (CoreView.mergeNode st.nodes[h]!.get!.first.second))
    (mdest : NodeID) (mctx : CoreAPI.Context)
    {ml : EnumeratedNetwork.LocalTransition Nonce}
    (hmt : (mTr wf pcall0 cparams crypto codec st tr (some q)).base =
        .local_ mdest mctx ml)
    (hmctx : mctx = (cCtx wf crypto codec tr q).first.second)
    (hto : ∀ t, ml ≠ .timeout t)
    (hk : key ∉ (nextState wf pcall0 cparams crypto codec st tr
        (some q)).nodes[h]!.get!.first.second.second.held) :
    ExecutionLedger.expected (nextState wf pcall0 cparams crypto codec st tr
          (some q)).nodes[h]!.get!.first.second.first.ledger key.1 > key.2 := by
  by_contra hle
  have hle' : key.2 ≥ ExecutionLedger.expected
      (nextState wf pcall0 cparams crypto codec st tr
          (some q)).nodes[h]!.get!.first.second.first.ledger key.1 := by
    bad_unab; omega
  by_cases hex : key ∈ mctx.executed
  ·
    rw [hmctx] at hex
    have hS := (cCtx_shape3 wf crypto codec tr q (by rw [hb]; trivial)).2.1
    rw [hS, hb] at hex
    cases l with
    | timeout t => simp [EnumeratedNetwork.transitionEvent] at hex
    | interrupt => simp [EnumeratedNetwork.transitionEvent] at hex
    | message a b c d =>
      obtain ⟨m, sg, hev⟩ : ∃ m sg, EnumeratedNetwork.transitionEvent crypto
          (.local_ h ctx (.message a b c d) : EnumeratedNetwork.Transition _ Nonce) =
            .message m sg :=
        ⟨_, _, rfl⟩
      rw [hev] at hex hge hxn
      have hsc : stepCheck tr = ctx.checkRequest := by unfold stepCheck; rw [hb]
      rw [hsc] at hex
      simp only [↓reduceIte] at hex
      leaf_norm at hlq
      rw [hlq.2.1 wf] at hex
      let x0 := ExecutionLedger.record st.nodes[h]!.get!.first.second.first.ledger
          (decision codec (.message m sg) q ctx.checkRequest)
      have hab := executed_above wf (issuers st) h x0 x0.log.size
        (ExecutionLedger.boundary x0.exec (period st) x0.log.size) key hex
      exact hle (by rw [hxn]; exact Nat.lt_of_lt_of_le hab hge)
  ·
    have h3' :=
      mc_live3 (mSt st) (mTr wf pcall0 cparams crypto codec st tr (some q))
      (CoreView.mergeNode st.nodes[h]!.get!.first.second) (by rw [hmt]; trivial)
        (by rw [hmpar]; exact hlive.1)
    rw [hmt] at h3'
    obtain ⟨hA3, -, hkeep3, -⟩ := h3'
    have h4' :=
      mc_live4 (mpc pcall0 codec) crypto (mSt st)
      (mTr wf pcall0 cparams crypto codec st tr (some q))
        (CoreView.mergeNode st.nodes[h]!.get!.first.second)
      (by rw [hmt]; trivial) hA3
    rw [hmt] at h4'
    obtain ⟨-, -, hkeep4, -⟩ := h4'
    have hin4 := hkeep4 key (hkeep3 key ⟨h4, hex⟩)
    have hK := mc_held_keep (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      (mTr wf pcall0 cparams crypto codec st tr (some q))
        (CoreView.mergeNode st.nodes[h]!.get!.first.second) key
      (by rw [hmt]; cases ml with | timeout t => exact hto t rfl | _ => trivial)
        hin4
      (by rw [← hmn]; exact hle')
    exact hk (by have h0 := hK.1; rw [← hmn] at h0; leaf_norm at h0; exact h0)

theorem held_kept_unless_run {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (h : NodeID)
    (key : CoreAPI.Key) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true)
    (h4 : key ∈ st.nodes[h]!.get!.first.second.second.held) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧ st'.nodes[h]!.isSome = true ∧
    (key ∈ st'.nodes[h]!.get!.first.second.second.held ∨
      ExecutionLedger.expected st'.nodes[h]!.get!.first.second.first.ledger
        key.1 > key.2) := by
  obtain ⟨-, -, hlen, hsome, -⟩ :=
      bad_step_frame wf pcall0 cparams crypto codec st tr qy
  refine ⟨hlen, by rw [hsome h h3.1]; exact h3.2, ?_⟩
  cases hb : tr.base with
  | global g =>
    have hn := (child_step_global wf pcall0 cparams crypto codec st tr qy
        (by rw [hb]; trivial)).1
    rw [hn]; exact Or.inl h4
  | local_ dest ctx l =>
    by_cases hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · obtain ⟨q, rfl, hqp⟩ :=
          bad_query_at wf pcall0 cparams crypto codec st tr qy
          dest ctx l h2 hb hd
      have hM := stepViewsM_at (hcore := by core_step_ok) wf pcall0 cparams crypto codec st tr (some q)
        (by rw [hb]; exact hd) rfl
      have hX := stepViewsX_at (hcore := by core_step_ok) wf pcall0 cparams crypto codec st tr (some q)
        (by rw [hb]; exact hd) rfl
      unfold StepViewsM at hM
      unfold StepViewsX at hX
      simp only [hb] at hM hX
      obtain ⟨-, -, hmb, hmn, hmlen, hmpar, hmo⟩ := hM
      obtain ⟨-, -, hxn, hxo⟩ := hX
      by_cases hhd : h = dest
      · subst hhd
        rw [hb] at hqp
        have hlive :=
            liveInvar_at pcall0 codec st h h1.2.2.2.2.2.2.2.2.2.2.1 h3
        have hQ := query_parts wf pcall0 cparams crypto codec st h _ q hqp hd
        have hlq := hQ.2.2.2.2.2.2.2.1
        have hkey : key.1 < issuers st :=
            (h1.2.2.2.2.2.2.2.2.2.2.2.2.1 h h3 key h4).1
        by_cases hk : key ∈ (nextState wf pcall0 cparams crypto codec st tr
            (some q)).nodes[h]!.get!.first.second.second.held
        · exact Or.inl hk
        · right
          cases hmt :
              (mTr wf pcall0 cparams crypto codec st tr (some q)).base with
          | global g => rw [hmt] at hmb; exact hmb.elim
          | local_ mdest mctx ml =>
            rw [hmt] at hmb
            obtain ⟨-, hflag, hmctx⟩ := hmb
            have hgeOf : (∀ t, l ≠ .timeout t) →
                ExecutionLedger.expected (stepLedger wf pcall0 codec st h
                  (EnumeratedNetwork.transitionEvent crypto (.local_ h ctx l)) q ctx.checkRequest) key.1 ≥
                ExecutionLedger.expected (stepLedger0 wf codec st h
                  (EnumeratedNetwork.transitionEvent crypto (.local_ h ctx l)) q ctx.checkRequest)
                    key.1 := by
              intro hnt
              obtain ⟨base, ab⟩ := tr
              simp only at hb; subst hb
              exact stepLedger_ge wf pcall0 cparams crypto codec st
                ⟨.local_ h ctx l, ab⟩ (some q) hd rfl hqp h1
                  (by cases
                       l with | timeout t =>
                                 exact absurd rfl (hnt t) | _ => exact id)
                key.1 hkey
            cases l with
            | timeout t =>
              exfalso
              cases ml with
              | timeout t' =>
                have hT :=
                  (mc_live_timeout (mpc pcall0 codec)
                  crypto
                  (coreCodec codec) (mSt st) _ (CoreView.mergeNode st.nodes[h]!.get!.first.second)
                    (by rw [hmt]; trivial)).1
                merge_norm at hk
                rw [hmn] at hk
                exact hk (hT ▸ h4)
              | _ => simp [EnumeratedNetwork.transitionEvent] at hflag
            | interrupt =>
              cases ml with
              | timeout t' => simp [EnumeratedNetwork.transitionEvent] at hflag
              | _ =>
                have hge' := hgeOf (by intro t ht; cases ht)
                exact bad_held_run_aux wf pcall0 cparams crypto codec st tr q h
                  key ctx _ hb h4 hlive hlq hmlen hmpar
                    (by rw [hxn]; simp [EnumeratedNetwork.transitionEvent]) hge' hmn
                  _ _ hmt hmctx (by intro t ht; cases ht) hk
            | message a b c d =>
              cases ml with
              | timeout t' => simp [EnumeratedNetwork.transitionEvent] at hflag
              | _ =>
                have hge' := hgeOf (by intro t ht; cases ht)
                exact bad_held_run_aux wf pcall0 cparams crypto codec st tr q h
                  key ctx _ hb h4 hlive hlq hmlen hmpar
                    (by rw [hxn]; simp [EnumeratedNetwork.transitionEvent]) hge' hmn
                  _ _ hmt hmctx (by intro t ht; cases ht) hk
      · have hn := (mc_held_step wf pcall0 cparams crypto codec st tr (some q)
          (by rw [hb]; exact hd) rfl h1.2.2.2.2.2.2.2.2.2.2.1)
        simp only [hb] at hn
        exact Or.inl ((hn.2.2.1 h ⟨h3.1, h3.2, hhd⟩) ▸ h4)
    · have hn := (byzantine_local wf pcall0 cparams crypto codec st tr qy
        (by rw [hb]; exact hd)).2.2.2
      rw [hn]; exact Or.inl h4

theorem bad_mc_not_log {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) (h : IsMCMsg codec msg) : ¬ IsLogMsg codec msg := by
  unfold IsMCMsg at h
  unfold IsLogMsg
  dsimp only at h ⊢
  split at h
  next hd => rw [hd]; simp
  · exact h.elim

private theorem no_commit_off_log_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : match evt with | .message msg _ => ¬ IsLogMsg codec msg
                          | _ => False)
    (hci : CoreInvar codec st := by core_invar) :
    (decision0 qy chk).isNone = true := by
  cases evt with
  | message msg sigs =>
    have hQ := query_parts wf pcall0 cparams crypto codec st id _ qy h1 h2
    have hNC := hQ.2.2.2.2.2.1.2.2.2.2 (edgeUnseal chk) (edgeCheckW qy)
        (edgeMergeW qy)
    have hslot :=
        (logNode_clauses wf pcall0 cparams crypto codec st id _ qy h1 h2).2.2
        msg
    have hkey : logKey codec msg = none := by
      unfold logKey
      cases hd : (logCodec codec).dec msg with
      | none => rfl
      | some uv => exact absurd ((logCodec_is codec msg).1 (by rw [hd]; rfl)) h4
    cases hc : decision0 qy chk with
    | none => rfl
    | some d =>
      exfalso
      have h0 := hNC.1
      unfold decision0 at hc
      rw [hc] at h0
      have h0' := h0 rfl
      simp only at h0'
      rw [hslot, hkey] at h0'
      exact absurd h0' (by simp)
  | _ => exact h4.elim

theorem bad_fetch_decision {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (q : Query)
    (asker : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (a : Time) (b : NodeID) (msg : Runtime.Message)
    (e : List (Runtime.Message × Nonce)) (num : SeqNum) (f1 : Nat)
    (f2 : ValueCertificate)
    (hb : tr.base = .local_ asker ctx (.message a b msg e))
    (hd : asker < st.nodes.length ∧ st.nodes[asker]!.isSome = true) (hqp :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st
        asker (EnumeratedNetwork.transitionEvent crypto tr.base) q)
    (hmc : IsMCMsg codec msg)
    (hdec : (mpc pcall0 codec).decision msg =
        some (num, f1, f2))
    (hcx :
        (certX (pcall0.first.first (logCodec codec)) st.extra.first.first.priv
        num f1 1 f2).isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    ∃ v, decision codec (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx.checkRequest =
      some (num, v) := by
  have hd0 : (decision0 q ctx.checkRequest).isSome = false := by
    have hqp' := hqp
    rw [hb] at hqp'
    have := no_commit_off_log_aux wf pcall0 cparams crypto codec st asker
      _ q ctx.checkRequest hqp' hd
      (by simp only [EnumeratedNetwork.transitionEvent]; exact
           bad_mc_not_log codec msg hmc)
    simpa using this
  have hQ2 := query_parts2 wf pcall0 cparams crypto codec st asker _ q hqp hd
  have hdecOf := hQ2.2.2.2.2.2 msg
  rw [hdec] at hdecOf
  unfold AbstractCore.decisionOf at hdecOf
  rw [coreCodec_is, ite_eq_left hmc] at hdecOf
  have hPin :=
      (query_parts wf pcall0 cparams crypto codec st asker _ q hqp hd).2.1.2.2.1
  unfold decision
  rw [ite_eq_right (by rw [hd0]; simp)]
  unfold ReplicatedLogServiceImplementation.fetchedDecision
    ReplicatedLogServiceImplementation.fetched
    ReplicatedLogServiceImplementation.clientMessage
  rw [hb]
  simp only [EnumeratedNetwork.transitionEvent]
  dsimp only at hdecOf
  generalize codec.dec msg = u at hdecOf ⊢
  rcases u with _ | ((_ | c) | _)
  · simp at hdecOf
  · simp at hdecOf
  · rcases c with c | c
    swap
    · cases c <;> simp at hdecOf
    cases c with
    | decision n' e' dcert =>
      dsimp only at hdecOf ⊢
      cases hdv : ProtocolDefinitions.decodeValueCertificate dcert with
      | none => simp [hdv] at hdecOf
      | some c' =>
        simp only [hdv, Option.some.injEq, Prod.mk.injEq] at hdecOf ⊢
        obtain ⟨rfl, rfl, rfl⟩ := hdecOf
        rw [hPin]
        unfold certX at hcx
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hcx
        exact ⟨v, by
            rw
             [show (lSt st).extra.priv = st.extra.first.first.priv from rfl,
               hv]⟩
    | _ => simp at hdecOf
  · simp at hdecOf

theorem no_commit_off_log {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : match evt with | .message msg _ => ¬ IsLogMsg codec msg
                          | _ => False)
    (hci : CoreInvar codec st := by core_invar) :
    (decision0 qy chk).isNone = true :=
  no_commit_off_log_aux wf pcall0 cparams crypto codec st id evt qy chk h1 h2 h4

theorem admitOk_mono
    (params : AbstractCoreReq.Parameters)
    (n n3 : AbstractCoreReq.Node) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate)
    (h1 : LeafStep.AllocOk n size params.allotment ∧ LeafStep.AllocOk n3 size params.allotment)
    (h2 : ∀ k, k ∈ n3.held → k ∈ n.held)
    (h3 : AbstractCoreReq.AdmitOk params n size expected wellformed oc) :
    AbstractCoreReq.AdmitOk params n3 size expected wellformed oc := by
  have hsub : n3.held.keys ⊆ n.held.keys := by
    intro k hk
    rw [Dafny.Map.mem_keys] at hk ⊢
    exact h2 k hk
  have hload : n3.load ≤ n.load := by
    rw [h1.1.2.2.2, h1.2.2.2.2]
    exact Finset.card_le_card hsub
  have halloc : ∀ s, AbstractCoreReq.allocation n3 s ≤
      AbstractCoreReq.allocation n s := by
    intro s
    rw [h1.1.2.1 s, h1.2.2.1 s]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  unfold AbstractCoreReq.AdmitOk at h3 ⊢
  cases oc with
  | some c =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h3
    exact ⟨a1, fun hm => a2 (h2 _ hm), a3, a4, by omega,
      Nat.lt_of_le_of_lt (halloc _) a6, a7⟩
  | none => exact h3

theorem bad_ctx_expected_le {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (ab : ExtraTransition P1 P2 P4)
    (q : Query) (s : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) (hqp :
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
      crypto codec pcall0) st
      dest (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q)
    (hs : s < issuers st) :
    let tr : Transition P1 P2 P4 Nonce := ⟨.local_ dest ctx l, ab⟩
    let st' := nextState wf pcall0 cparams crypto codec st tr (some q)
    st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
    ExecutionLedger.expected st.nodes[dest]!.get!.first.second.first.ledger s ≤
      ExecutionLedger.expected st'.nodes[dest]!.get!.first.second.first.ledger s ∧
    (match (mTr wf pcall0 cparams crypto codec st tr (some q)).base with
     | .local_ _ mctx _ =>
       ExecutionLedger.expected st.nodes[dest]!.get!.first.second.first.ledger s ≤
           mctx.expected s ∧
       mctx.expected s ≤
           ExecutionLedger.expected st'.nodes[dest]!.get!.first.second.first.ledger
           s ∧
       mctx.wellformed = wf
     | .global _ => False) := by
  intro tr st'
  have hM := stepViewsM_at (hcore := by core_step_ok) wf pcall0 cparams crypto codec st tr (some q) hd rfl
  have hX := stepViewsX_at (hcore := by core_step_ok) wf pcall0 cparams crypto codec st tr (some q) hd rfl
  unfold StepViewsM at hM
  unfold StepViewsX at hX
  obtain ⟨-, -, hmb, -⟩ := hM
  obtain ⟨hxlen, hxsome, hxn, -⟩ := hX
  have hlq := (query_parts wf pcall0 cparams crypto codec st dest _ q hqp
      hd).2.2.2.2.2.2.2.1
  have hS := cCtx_shape3 wf crypto codec tr q trivial
  have hF := xc_step_facts wf (issuers st) (period st) dest
    st.nodes[dest]!.get!.first.second.first.ledger
    (decision codec (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx.checkRequest)
    (match EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) with
      | .message _ _ => true | _ => false) q hlq
  have hge : ExecutionLedger.expected
      (ExecutionLedger.step wf (issuers st) (period st)
      st.nodes[dest]!.get!.first.second.first.ledger
      (decision codec (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx.checkRequest)
      (match EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) with
        | .message _ _ => true | _ => false)).1 s ≤
      ExecutionLedger.expected st'.nodes[dest]!.get!.first.second.first.ledger s := by
    have hxn' : st'.nodes[dest]!.get!.first.second.first.ledger = _ := hxn
    rw [hxn']
    cases l with
    | timeout t =>
      simp only [tr, EnumeratedNetwork.transitionEvent, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
      unfold ExecutionLedger.step
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [bad_record_expected]
    | interrupt =>
      have hG := stepLedger_ge wf pcall0 cparams crypto codec st tr (some q) hd
          rfl hqp h1 id s hs
      simp only [tr, EnumeratedNetwork.transitionEvent, Bool.not_false, ↓reduceIte]
      exact hG
    | message a b c e =>
      have hG := stepLedger_ge wf pcall0 cparams crypto codec st tr (some q) hd
          rfl hqp h1 id s hs
      simp only [tr, EnumeratedNetwork.transitionEvent, Bool.not_false, ↓reduceIte]
      exact hG
  refine
      ⟨hxlen, by rw [hxsome dest hd.1]; exact hd.2,
                  Nat.le_trans (hF.1 s) hge, ?_⟩
  cases hmt : (mTr wf pcall0 cparams crypto codec st tr (some q)).base with
  | global g => rw [hmt] at hmb; exact hmb
  | local_ mdest mctx ml =>
    rw [hmt] at hmb
    obtain ⟨-, -, hmctx⟩ := hmb
    have he : mctx.expected s =
        ExecutionLedger.expected (ExecutionLedger.step wf (issuers st)
        (period st) st.nodes[dest]!.get!.first.second.first.ledger
        (decision codec (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx.checkRequest)
        (match EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) with
          | .message _ _ => true | _ => false)).1 s := by
      rw [hmctx, hS.1]; exact hF.2.1 s
    refine ⟨by rw [he]; exact hF.1 s, by rw [he]; exact hge, ?_⟩
    rw [hmctx]; exact hS.2.2.2.2.2.2.2.1

theorem mc3_epoch_is {P2 Nonce : Type} (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    match mtr.base with
    | .local_ _ ctx _ =>
      let node3 := mcNode2 mst mtr node
      node3.epoch = (if (ctx.newCertificate).isSome = true ∧
         (ctx.newCertificate).get!.1 > node.epoch
         then (ctx.newCertificate).get!.1 else node.epoch)
    | .global _ => True := by
  have _ := h1
  cases hb : mtr.base with
  | global g => trivial
  | local_ dest ctx l =>
    dsimp only
    unfold mcNode2
    rw [hb]
    dsimp only
    split
    · rw [(bad_unflight_keeps _ _ _).2.2, (release_bounds _ _).2.2.1,
        (bad_store_keeps _ _).2.2, bad_adopt_epoch]
    · rw [(release_bounds _ _).2.2.1, (bad_store_keeps _ _).2.2,
          bad_adopt_epoch]

theorem mc_gossip_served {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h2 : (match mtr.base with
        | .local_ _ ctx _ =>
          (ctx.newCertificate).isSome = true ∧
              (ctx.newCertificate).get!.1 > node.epoch
        | .global _ => False) ∨
      AbstractCore.LearnOk pcall node mtr
          (EnumeratedNetwork.transitionEvent crypto mtr.base)) :
    (AbstractCore.nextNodeLocal pcall crypto codec mst mtr node).epoch >
        node.epoch := by
  have hD := (mc_decompose pcall crypto codec mst mtr node h1).2.2.1
  rw [hD]
  cases hb : mtr.base with
  | global g => rw [hb] at h1; exact h1.elim
  | local_ dest ctx l =>
    have h4 := mcNode4_epoch pcall crypto mst mtr node (by rw [hb]; trivial)
    have h3 := mc3_epoch_is mst mtr node (by rw [hb]; trivial)
    have hL0 : ((ctx.newCertificate).isSome = true ∧
        (ctx.newCertificate).get!.1 > node.epoch) ∨
        AbstractCore.LearnOk pcall node mtr
          (EnumeratedNetwork.transitionEvent crypto mtr.base) := by
      rw [hb] at h2; rw [hb]; exact h2
    rw [hb] at h3 h4 h1
    dsimp only at h3 h4
    have h4' : (mcNode4 pcall crypto mst mtr node).epoch ≥
        (mcNode2 mst mtr node).epoch := by
      rcases h4 with ⟨he, -⟩ | ⟨he, -⟩
      · rw [he]
      · exact le_of_lt he
    by_cases hc : (ctx.newCertificate).isSome = true ∧
        (ctx.newCertificate).get!.1 > node.epoch
    · rw [ite_eq_left hc] at h3
      omega
    · rw [ite_eq_right hc] at h3
      have hL : AbstractCore.LearnOk pcall node mtr
          (EnumeratedNetwork.transitionEvent crypto mtr.base) := by
        rcases hL0 with h2 | h2
        · exact absurd h2 hc
        · exact h2
      cases l with
      | timeout t => exact (h1 trivial).elim
      | interrupt =>
        unfold AbstractCore.LearnOk at hL
        simp [hb, EnumeratedNetwork.transitionEvent] at hL
      | message a b msg d =>
        have hL3 : AbstractCore.LearnOk pcall (mcNode2 mst mtr node) mtr
            (EnumeratedNetwork.transitionEvent crypto mtr.base) := by
          unfold AbstractCore.LearnOk at hL ⊢
          rw [h3]; exact hL
        have :=
            mc4_learn_raises pcall crypto mst mtr node (by rw [hb]; simp) hL3
        omega

theorem mc_gossip_learns {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (E : Nat)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h2 : AbstractCore.LearnOk pcall node mtr
      (EnumeratedNetwork.transitionEvent crypto mtr.base))
    (h3 : match EnumeratedNetwork.transitionEvent crypto mtr.base with
      | .message msg _ => (pcall.epochcert msg).get!.1 ≥ E
      | _ => False) :
    (AbstractCore.nextNodeLocal pcall crypto codec mst mtr node).epoch ≥ E := by
  have hD := (mc_decompose pcall crypto codec mst mtr node h1).2.2.1
  rw [hD]
  cases hb : mtr.base with
  | global g => rw [hb] at h1; exact h1.elim
  | local_ dest ctx l =>
    have h4 := mcNode4_epoch pcall crypto mst mtr node (by rw [hb]; trivial)
    rw [hb] at h4 h1
    dsimp only at h4
    have h4' : (mcNode4 pcall crypto mst mtr node).epoch ≥
        (mcNode2 mst mtr node).epoch := by
      rcases h4 with ⟨he, -⟩ | ⟨he, -⟩
      · rw [he]
      · exact le_of_lt he
    cases l with
    | timeout t => exact (h1 trivial).elim
    | interrupt =>
      unfold AbstractCore.LearnOk at h2
      simp [hb, EnumeratedNetwork.transitionEvent] at h2
    | message a b msg d =>
      have hS := mc4_learn_sets pcall crypto mst mtr node (by rw [hb]; simp)
      by_cases hL3 : AbstractCore.LearnOk pcall (mcNode2 mst mtr node) mtr
          (EnumeratedNetwork.transitionEvent crypto mtr.base)
      · have hS := hS hL3
        simp only [hb, EnumeratedNetwork.transitionEvent] at hS h3
        omega
      · unfold AbstractCore.LearnOk at h2 hL3
        simp only [hb, EnumeratedNetwork.transitionEvent] at h2 hL3 h3
        have : ¬ ((pcall.epochcert msg).get!.1 > (mcNode2 mst mtr node).epoch) :=
          fun h => hL3 ⟨h2.1, h, h2.2.2⟩
        omega

theorem gossip_owed {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (n y : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : st.stable = true)
    (h4 : n < st.nodes.length ∧ st.nodes[n]!.isSome = true ∧
      y < st.nodes.length ∧ st.nodes[y]!.isSome = true)
    (h5 : st.nodes[y]!.get!.first.second.second.epoch <
        st.nodes[n]!.get!.first.second.second.epoch)
    (h6 : st.nodes[n]!.get!.first.second.second.held.size > 0) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let _rtr := rTr wf pcall0 cparams crypto codec tr qy
    let e := st.nodes[n]!.get!.first.second.second.epoch
    st'.nodes.length = st.nodes.length ∧ st'.nodes[y]!.isSome = true ∧
    (FairV wf pcall0 cparams crypto codec (.extraF (.view (.client (.view (.gossipF n y e))))) st tr qy →
      st'.nodes[y]!.get!.first.second.second.epoch ≥ e) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hI := h1
  obtain ⟨-, -, -, hNO, -, -, -, hEC, hSC, -, hLI, hHS, -, -⟩ := hI
  obtain ⟨hn1, hn2, hy1, hy2⟩ := h4
  obtain ⟨-, -, hlen, hsome, -⟩ :=
      bad_step_frame wf pcall0 cparams crypto codec st tr qy
  refine ⟨hlen, by rw [hsome y hy1]; exact hy2, ?_⟩
  intro hfair
  have hfair' :=
      fair_cr_m wf pcall0 cparams crypto codec st tr qy h2 _ hfair
  obtain ⟨hshape1, hshape2, -⟩ :=
      mTr_shape wf pcall0 cparams crypto codec st tr qy
  obtain ⟨hNlen, hNsome, hNH⟩ := nodes_honest_m st
  have hyn := (hNH y ⟨hy1, hy2⟩).2.1
  have hnn := (hNH n ⟨hn1, hn2⟩).2.1
  have hGE : CoreView.GossipEnabled (mSt st)
      (mTr wf pcall0 cparams crypto codec st tr qy) n y
        st.nodes[n]!.get!.first.second.second.epoch := by
    rw [CoreView.gossipEnabled_iff]
    refine ⟨by rw [hNlen.2.1]; exact hn1, by rw [(hNsome n hn1).2.1]; exact hn2,
      by rw [hNlen.2.1]; exact hy1, by rw [(hNsome y hy1).2.1]; exact hy2,
      by (rw [hnn]); rfl, by rw [hyn]; exact h5, by rw [hnn]; exact h6, ?_, h3⟩
    cases hmt : (mTr wf pcall0 cparams crypto codec st tr qy).base with
    | global g => trivial
    | local_ d mctx ml =>
      intro hdy
      cases hb : tr.base with
      | global g => rw [hb, hmt] at hshape1; simp at hshape1
      | local_ dest ctx l =>
        rw [hb, hmt] at hshape2
        subst hdy; subst hshape2
        obtain ⟨q, rfl, hqp⟩ :=
          bad_query_at wf pcall0 cparams crypto codec st tr qy d ctx l h2 hb
          ⟨hy1, hy2⟩
        have hM := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st tr (some q)
          (by rw [hb]; exact ⟨hy1, hy2⟩) rfl
        unfold StepViewsM at hM
        simp only [hb, hmt] at hM
        obtain ⟨-, -, ⟨-, -, hmctx⟩, -⟩ := hM
        rw [hmctx, hnn]
        have hce : (cCtx wf crypto codec tr q).first.second.checkEpoch =
            edgeCheckEpoch q := by simp only [cCtx, hb]; rfl
        rw [hce, (step_checks_pointwise wf pcall0 cparams crypto codec st d _ q
            hqp ⟨hy1, hy2⟩).1]
        exact ((hEC n ⟨hn1, hn2⟩).2 (by omega)).1
  have hF := hfair' hGE
  cases hmt : (mTr wf pcall0 cparams crypto codec st tr qy).base with
  | global g => rw [hmt] at hF; exact hF.elim
  | local_ d mctx ml =>
    rw [hmt] at hF
    cases ml with
    | interrupt => exact hF.elim
    | timeout t => exact hF.elim
    | message a b c e =>
      obtain ⟨hdy, hcond⟩ := hF
      subst hdy
      cases hb : tr.base with
      | global g => rw [hb, hmt] at hshape1; simp at hshape1
      | local_ dest ctx l =>
        rw [hb, hmt] at hshape2
        subst hshape2
        obtain ⟨q, rfl, hqp⟩ :=
          bad_query_at wf pcall0 cparams crypto codec st tr qy d ctx l h2 hb
          ⟨hy1, hy2⟩
        have hM := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st tr (some q)
          (by rw [hb]; exact ⟨hy1, hy2⟩) rfl
        unfold StepViewsM at hM
        simp only [hb] at hM
        obtain ⟨-, -, -, hmn, -⟩ := hM
        merge_norm
        rw [hmn]
        rw [hyn] at hcond
        obtain ⟨hcL, hcE⟩ := hcond
        apply mc_gossip_learns
        · rw [hmt]; simp
        · rw [hmt]; exact hcL
        · rw [hmt]; exact hcE

theorem stepExpected_pinned {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (s : NodeID)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (h2 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h3 : InvarHelper wf pcall0 codec st)
    (h4 : s < issuers st)
    (h5 : match tr.base with
      | .local_ dest _ _ =>
        let st' := nextState wf pcall0 cparams crypto codec st tr qy
        st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
        ExecutionLedger.expected st'.nodes[dest]!.get!.first.second.first.ledger s ≤
          ExecutionLedger.expected st.nodes[dest]!.get!.first.second.first.ledger s
      | .global _ => False) :
    match tr.base, (mTr wf pcall0 cparams crypto codec st tr qy).base with
    | .local_ dest _ _, .local_ _ mctx _ =>
      mctx.expected s =
          ExecutionLedger.expected st.nodes[dest]!.get!.first.second.first.ledger s
    | _, _ => True := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.1.elim
  | local_ dest ctx l =>
    cases qy with
    | none => exact absurd h1.2 (by simp)
    | some q =>
      have hC :=
          bad_ctx_expected_le wf pcall0 cparams crypto codec st dest ctx l ab q
          s h3 h1.1 h2 h4
      obtain ⟨-, -, -, hC⟩ := hC
      have h5' :
          ExecutionLedger.expected (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx l, ab⟩
            (some q)).nodes[dest]!.get!.first.second.first.ledger s ≤
          ExecutionLedger.expected st.nodes[dest]!.get!.first.second.first.ledger s :=
            h5.2.2
      cases hmt :
          (mTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, ab⟩
          (some q)).base with
      | global g => trivial
      | local_ mdest mctx ml =>
        rw [hmt] at hC
        obtain ⟨hc1, hc2, -⟩ := hC
        show mctx.expected s = _
        bad_unab
        omega

private theorem suspect_ctx_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (y : NodeID)
    (key : CoreAPI.Key) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : y < st.nodes.length ∧ st.nodes[y]!.isSome = true)
    (h4 : key ∈ st.nodes[y]!.get!.first.second.second.held)
    (h5 : ExecutionLedger.expected st.nodes[y]!.get!.first.second.first.ledger key.1 =
        key.2)
    (h6 : match tr.base with | .local_ dest _ _ => dest =
                              y | .global _ => False)
    (h7 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧ st'.nodes[y]!.isSome = true ∧
      ExecutionLedger.expected st'.nodes[y]!.get!.first.second.first.ledger key.1 ≤
        key.2) :
    let mtr := mTr wf pcall0 cparams crypto codec st tr qy
    match mtr.base with
    | .local_ _ mctx _ => mctx.expected key.1 = key.2 ∧ key ∉ mctx.executed
    | .global _ => False := by
  have hkey : key.1 < issuers st :=
      (h1.2.2.2.2.2.2.2.2.2.2.2.2.1 y h3 key h4).1
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h6.elim
  | local_ dest ctx l =>
    have hdy : dest = y := h6
    subst hdy
    obtain ⟨q, rfl, hqp⟩ :=
        bad_query_at wf pcall0 cparams crypto codec st _ qy dest ctx l h2 rfl h3
    have hP := stepExpected_pinned wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, ab⟩ (some q)
      key.1 ⟨h3, rfl⟩ hqp h1 hkey ⟨h7.1, h7.2.1, by rw [h5]; exact h7.2.2⟩
    have hM :=
        stepViewsM_at (hcore := by core_step_ok) wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, ab⟩
        (some q) h3 rfl
    unfold StepViewsM at hM
    obtain ⟨-, -, hmb, -⟩ := hM
    have hlq := (query_parts wf pcall0 cparams crypto codec st dest _ q hqp
        h3).2.2.2.2.2.2.2.1
    have hS := cCtx_shape3 wf crypto codec ⟨.local_ dest ctx l, ab⟩ q trivial
    have hF := xc_step_facts wf (issuers st) (period st) dest
      st.nodes[dest]!.get!.first.second.first.ledger
      (decision codec (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx.checkRequest)
      (match EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) with
        | .message _ _ => true | _ => false) q hlq
    intro mtr
    show match (mTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, ab⟩
        (some q)).base with
      | .local_ _ mctx _ => mctx.expected key.1 = key.2 ∧ key ∉ mctx.executed
      | .global _ => False
    cases hmt : (mTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, ab⟩
        (some q)).base with
    | global g => rw [hmt] at hmb; exact hmb
    | local_ mdest mctx ml =>
      rw [hmt] at hmb hP
      obtain ⟨-, -, hmctx⟩ := hmb
      have hexp : mctx.expected key.1 = key.2 := by rw [hP, h5]
      refine ⟨hexp, fun hex => ?_⟩
      have he : mctx.expected key.1 =
          ExecutionLedger.expected (ExecutionLedger.step wf
          (issuers st) (period st) st.nodes[dest]!.get!.first.second.first.ledger
          (decision codec (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
              q ctx.checkRequest)
          (match EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) with
            | .message _ _ => true | _ => false)).1 key.1 := by
        rw [hmctx, hS.1]; exact hF.2.1 _
      rw [hmctx, hS.2.1] at hex
      cases l with
      | timeout t => simp [EnumeratedNetwork.transitionEvent] at hex
      | interrupt => simp [EnumeratedNetwork.transitionEvent] at hex
      | message a b c e =>
        obtain ⟨m, sg, hev⟩ : ∃ m sg, EnumeratedNetwork.transitionEvent crypto
            (.local_ dest ctx (.message a b c e) : EnumeratedNetwork.Transition _ Nonce) =
              .message m sg :=
          ⟨_, _, rfl⟩
        simp only [hev] at hex he
        simp only [↓reduceIte] at hex
        rw [hlq.2.1 wf] at hex
        let x0 :=
          ExecutionLedger.record st.nodes[dest]!.get!.first.second.first.ledger
          (decision codec (.message m sg) q ctx.checkRequest)
        have hab := executed_above wf (issuers st) dest x0 x0.log.size
          (ExecutionLedger.boundary x0.exec (period st) x0.log.size) key hex
        have : ExecutionLedger.expected
            (ExecutionLedger.step wf (issuers st) (period st)
            st.nodes[dest]!.get!.first.second.first.ledger
              (decision codec (.message m sg) q ctx.checkRequest) true).1 key.1 >
            key.2 := hab
        rw [← he, hexp] at this
        exact lt_irrefl _ this

private theorem mc_suspect_fair_aux {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce) (y : NodeID)
    (key : CoreAPI.Key) (e : Nat)
    (h1 : CoreView.SuspectEnabled mst mtr y key e)
    (h2 : CoreView.CRFairM pcall crypto (.suspectF y key e) mst mtr) :
    (match mtr.base with | .local_ dest _ _ => dest = y | .global _ => False) ∧
    (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
        mst.nodes[y]!.get!).suspected = e + 1 := by
  have hF' := h2 h1
  rw [CoreView.suspectEnabled_iff] at h1
  obtain ⟨-, -, hep, -, hkey, -, -⟩ := h1
  have hcl : AbstractCore.Clocked mst.nodes[y]!.get! := by
    left
    rw [Dafny.Map.size_eq_card_keys]
    exact Finset.card_pos.2 ⟨key, by rw [Dafny.Map.mem_keys]; exact hkey⟩
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact hF'.elim
  | local_ d ctx l =>
    cases l with
    | timeout lt =>
      obtain ⟨hdy, hlt, hsus⟩ := hF'
      refine ⟨hdy, ?_⟩
      subst hdy
      unfold AbstractCore.nextNodeLocal
      dsimp only
      rw [ite_eq_right (fun hc => hc.elim (fun h' => h' (Or.inl hcl))
        (fun h' => absurd hlt (Nat.not_le_of_lt h')))]
      rw [← hep]
      exact hsus
    | _ => exact hF'.elim

theorem suspect_owed {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (y : NodeID) (key : CoreAPI.Key)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : st.stable = true)
    (h4 : y < st.nodes.length ∧ st.nodes[y]!.isSome = true)
    (h5 : st.nodes[y]!.get!.first.second.second.suspected ≤
        st.nodes[y]!.get!.first.second.second.epoch)
    (h6 : key ∈ st.nodes[y]!.get!.first.second.second.held)
    (h7 : ExecutionLedger.expected st.nodes[y]!.get!.first.second.first.ledger
        key.1 = key.2) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let _rtr := rTr wf pcall0 cparams crypto codec tr qy
    let e := st.nodes[y]!.get!.first.second.second.epoch
    st'.nodes.length = st.nodes.length ∧ st'.nodes[y]!.isSome = true ∧
    (FairV wf pcall0 cparams crypto codec (.extraF (.view (.client (.view (.suspectF y key e))))) st tr qy →
      st'.nodes[y]!.get!.first.second.second.suspected = e + 1 ∨
        ExecutionLedger.expected st'.nodes[y]!.get!.first.second.first.ledger
          key.1 > key.2) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨-, -, hlen, hsome, -⟩ :=
      bad_step_frame wf pcall0 cparams crypto codec st tr qy
  refine ⟨hlen, by rw [hsome y h4.1]; exact h4.2, ?_⟩
  intro hfair
  have hfair' :=
      fair_cr_m wf pcall0 cparams crypto codec st tr qy h2 _ hfair
  by_cases hesc : ExecutionLedger.expected
      (nextState wf pcall0 cparams crypto codec st tr
          qy).nodes[y]!.get!.first.second.first.ledger key.1 > key.2
  · exact Or.inr hesc
  left
  obtain ⟨hshape1, hshape2, -⟩ :=
      mTr_shape wf pcall0 cparams crypto codec st tr qy
  obtain ⟨hNlen, hNsome, hNH⟩ := nodes_honest_m st
  have hyn := (hNH y h4).2.1
  have hSE : CoreView.SuspectEnabled (mSt st)
      (mTr wf pcall0 cparams crypto codec st tr qy) y key
        st.nodes[y]!.get!.first.second.second.epoch := by
    rw [CoreView.suspectEnabled_iff]
    refine ⟨by rw [hNlen.2.1]; exact h4.1, by rw [(hNsome y h4.1).2.1]; exact
                                               h4.2,
      by (rw [hyn]); rfl, by rw [hyn]; exact h5, by rw [hyn]; exact h6, ?_, h3⟩
    cases hmt : (mTr wf pcall0 cparams crypto codec st tr qy).base with
    | global g => trivial
    | local_ d mctx ml =>
      intro hdy
      subst hdy
      rw [hmt] at hshape1 hshape2
      have hC := suspect_ctx_aux wf pcall0 cparams crypto codec st tr qy d
          key h1 h2 h4 h6 h7
      obtain ⟨base, ab⟩ := tr
      cases base with
      | global g => exact (hshape1.1 trivial).elim
      | local_ dest ctx l =>
        have hdd : d = dest := hshape2
        subst hdd
        have hC' := hC rfl
            ⟨hlen, by rw [hsome d h4.1]; exact h4.2, Nat.le_of_not_lt hesc⟩
        dsimp only at hC'
        rw [hmt] at hC'
        exact ⟨hC'.1.symm, hC'.2⟩
  have hMF :=
    mc_suspect_fair_aux (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    (mTr wf pcall0 cparams crypto codec st tr qy) y key _ hSE hfair'
  obtain ⟨hMF1, hMF2⟩ := hMF
  rw [hyn] at hMF2
  cases hmt : (mTr wf pcall0 cparams crypto codec st tr qy).base with
  | global g => rw [hmt] at hMF1; exact hMF1.elim
  | local_ d mctx ml =>
    rw [hmt] at hMF1 hshape1 hshape2
    subst hMF1
    obtain ⟨base, ab⟩ := tr
    cases base with
    | global g => exact (hshape1.1 trivial).elim
    | local_ dest ctx l =>
      have hdd : d = dest := hshape2
      subst hdd
      obtain ⟨q, rfl, hqp⟩ :=
          bad_query_at wf pcall0 cparams crypto codec st _ qy d ctx l h2 rfl h4
      have hM :=
          stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
          (some q) h4 rfl
      unfold StepViewsM at hM
      obtain ⟨-, -, -, hmn, -⟩ := hM
      merge_norm
      rw [hmn]
      exact hMF2

theorem hbDl_spec {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID)
    (ha : HbArmed st h) :
    (∃ b : SeqNum, Dafny.IMap.Mem st.extra.first.second.first.fetchreach (h, h, b) ∧
      (st.extra.first.second.first.fetchreach (h, h, b)).get! = hbDl st h) ∧
    (∀ b : SeqNum, Dafny.IMap.Mem st.extra.first.second.first.fetchreach (h, h, b) →
      hbDl st h ≤ (st.extra.first.second.first.fetchreach (h, h, b)).get!) :=
  CoreWindow.hbDlC_spec (mSt st) h ha

theorem hb_kept {P1 P2 P4 : Type} (st st' : State P1 P2 P4) (h : NodeID)
    (hk : ∀ b : SeqNum, Dafny.IMap.Mem st.extra.first.second.first.fetchreach (h, h, b) →
      Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (h, h, b) ∧
      (st'.extra.first.second.first.fetchreach (h, h, b)).get! ≤
        (st.extra.first.second.first.fetchreach (h, h, b)).get!)
    (ha : HbArmed st h) : HbArmed st' h ∧ hbDl st' h ≤ hbDl st h :=
  CoreWindow.hbC_kept (mSt st) (mSt st') h hk ha

theorem dueBound_core {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID)
    (h4 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    dueBound st h = CoreWindow.dueBoundC (mSt st) h := by
  obtain ⟨-, -, hn⟩ := nodes_honest_m st
  unfold dueBound CoreWindow.dueBoundC
  rw [(hn h h4).2.1]
  rfl

theorem isSelfFetch_mc {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) (y : NodeID) (h : IsSelfFetch codec msg y) :
    IsMCMsg codec msg := by
  obtain ⟨b, hb⟩ := h
  simp only [IsMCMsg, hb]

theorem isSelfFetch_of_fetch {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) (y : NodeID) (b : SeqNum)
    (h : AbstractCore.fetchOf (coreCodec codec) msg = some (y, b)) :
    IsSelfFetch codec msg y := by
  refine ⟨b, ?_⟩
  unfold AbstractCore.fetchOf at h
  rw [coreCodec_dec] at h
  revert h
  rcases codec.dec msg with _ | ((_ | (c | c)) | _) <;> (try cases c) <;> simp

theorem hb_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h : NodeID)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : st.stable = true)
    (h4 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true)
    (h5 : st.nodes[h]!.get!.first.second.second.held.size > 0)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    (match tr.base with
      | .local_ dest _ (.message _ _ msg _) => dest = h ∧ IsSelfFetch codec msg h
      | _ => False) ∨
    ((HbArmed st h → HbArmed st' h ∧ hbDl st' h ≤ hbDl st h) ∧
     (¬ HbArmed st' h → ¬ HbArmed st h ∧ dueBound st' h ≤ dueBound st h)) := by
  intro st'
  obtain ⟨-, hdel, -, -, -⟩ :=
      bad_step_frame wf pcall0 cparams crypto codec st tr qy
  suffices H : (match tr.base with
      | .local_ dest _ (.message _ _ msg _) => dest = h ∧ IsSelfFetch codec msg h
      | _ => False) ∨
      ((∀ b : SeqNum, Dafny.IMap.Mem st.extra.first.second.first.fetchreach (h, h, b) →
        Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (h, h, b) ∧
        (st'.extra.first.second.first.fetchreach (h, h, b)).get! ≤
          (st.extra.first.second.first.fetchreach (h, h, b)).get!) ∧
       (¬ HbArmed st' h → dueBound st' h ≤ dueBound st h)) by
    rcases H with H | ⟨hk, hd⟩
    · exact Or.inl H
    · right
      refine ⟨hb_kept st st' h hk, fun hn => ⟨fun ha => hn (hb_kept st st' h hk ha).1,
        hd hn⟩⟩
  have hsame : st'.extra.first.second = st.extra.first.second →
      st'.nodes = st.nodes →
      ((∀ b : SeqNum, Dafny.IMap.Mem st.extra.first.second.first.fetchreach (h, h, b) →
        Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (h, h, b) ∧
        (st'.extra.first.second.first.fetchreach (h, h, b)).get! ≤
          (st.extra.first.second.first.fetchreach (h, h, b)).get!) ∧
       (¬ HbArmed st' h → dueBound st' h ≤ dueBound st h)) := by
    intro hx hn
    refine ⟨fun b hm => ?_, fun _ => ?_⟩
    · rw [hx]; exact ⟨hm, le_refl _⟩
    · unfold dueBound; rw [hx, hn, hdel]
  cases hb : tr.base with
  | global g =>
    right
    have hG := child_step_global wf pcall0 cparams crypto codec st tr qy
        (by rw [hb]; trivial)
    exact hsame hG.2.2.2.1 hG.1
  | local_ dest ctx l =>
    by_cases hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    swap
    · right
      have hn := byzantine_local wf pcall0 cparams crypto codec st tr qy
        (by rw [hb]; exact hd)
      exact hsame hn.2.1 hn.2.2.2
    by_cases hdel' : dest = h ∧
        (match l with | .message _ _ msg _ => IsSelfFetch codec msg h | _ => False)
    · left
      obtain ⟨hdy, hm⟩ := hdel'
      cases l with
      | message a b msg e => exact ⟨hdy, hm⟩
      | timeout t => exact hm.elim
      | interrupt => exact hm.elim
    right
    obtain ⟨q, rfl, hqp⟩ :=
        bad_query_at wf pcall0 cparams crypto codec st tr qy dest ctx l h2 hb hd
    have hM := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st tr (some q)
      ⟨by rw [hb]; exact hd, rfl⟩
    obtain ⟨⟨hmx, hmt, hmd, hms⟩, hmlen, hmn, hM⟩ := hM
    have hCL := child_labels wf pcall0 cparams crypto codec st tr (some q)
      (by rw [hb]; trivial) (by rw [hb]; exact hd) rfl
    rw [hb] at hCL
    obtain ⟨-, hmtr, -⟩ := hCL
    generalize hmb : (mTr wf pcall0 cparams crypto codec st tr (some q)).base = mb
      at hM
    have hmb' := hmb
    rw [hmtr] at hmb'
    simp only at hmb'
    subst hmb'
    rw [hb] at hM
    obtain ⟨-, -, -, hfr, -, -, hcl, -, -, hnode, -, -⟩ := hM
    set mtr := mTr wf pcall0 cparams crypto codec st tr (some q) with hmtrdef
    set mpcall := mpc pcall0 codec
    have hh : h < (mSt st).nodes.length ∧ (mSt st).nodes[h]!.isSome = true :=
      ⟨by rw [hmlen]; exact h4.1, by rw [(hmn h h4.1).1]; exact h4.2⟩
    have hfe : ∀ m, mpcall.fetch m = AbstractCore.fetchOf (coreCodec codec) m := by
      have hM := (query_children wf pcall0 cparams crypto codec st dest _ q hqp).2.1
      have hm : dest < (mSt st).nodes.length ∧ (mSt st).nodes[dest]!.isSome = true :=
        ⟨by rw [hmlen]; exact hd.1, by rw [(hmn dest hd.1).1]; exact hd.2⟩
      simp only [AbstractCore.queryValid_eq, hm, and_self, ↓reduceDIte] at hM
      exact hM.2.2.2.1
    have hmh : (mSt st).nodes[h]!.get! = CoreView.mergeNode st.nodes[h]!.get!.first.second :=
      (hmn h h4.1).2 h4.2
    have hnd : ∀ b : SeqNum, ¬ (match mtr.base,
        EnumeratedNetwork.transitionEvent crypto mtr.base with
      | .local_ dest _ _, .message msg _ => dest = (h, h, b).2.1 ∧
          mpcall.fetch msg = some ((h, h, b).1, (h, h, b).2.2)
      | _, _ => False) := by
      intro b
      rw [hmb]
      cases l with
      | timeout t => simp [coreLabel_timeout, EnumeratedNetwork.transitionEvent]
      | interrupt => simp [coreLabel_interrupt, EnumeratedNetwork.transitionEvent]
      | message a b' msg e =>
        by_cases hmc : IsMCMsg codec msg
        · rw [coreLabel_keep codec a b' msg e hmc]
          simp only [EnumeratedNetwork.transitionEvent]
          rintro ⟨hdh, hf⟩
          exact hdel' ⟨hdh, isSelfFetch_of_fetch codec msg h b
            (by rw [← hfe msg]; exact hf)⟩
        · rw [coreLabel_drop codec a b' msg e hmc]; simp [EnumeratedNetwork.transitionEvent]
    have hK := fun b => hb_fetch_kept mpcall crypto (coreCodec codec) (mSt st) mtr
      (h, h, b) hh (hnd b)
    rw [hmx] at hK
    refine ⟨fun b hm => ?_, fun hn => ?_⟩
    · rw [hfr]; exact (hK b).1 hm
    by_cases hdh : h = dest
    swap
    · exact le_of_eq (mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st tr (some q) h
        ⟨by rw [hb]; exact hd, rfl⟩ ⟨h4.1, h4.2, by rw [hb]; exact hdh⟩).2.2.2.2.2
    subst hdh
    have hpar := (mc_local wf pcall0 cparams crypto codec st tr (some q)
      (by rw [hb]; exact hd) rfl)
    rw [hb] at hpar
    have hpar' := hpar.1
    unfold dueBound
    rw [hcl, hpar', hdel]
    merge_norm
    rw [hnode, ← hmh, ← hmx]
    have hmb2 : ∃ l', mtr.base =
        .local_ h (cCtx wf crypto codec tr q).first.second l' := by
      cases l with
      | timeout lt => exact ⟨_, by rw [hmb, coreLabel_timeout]⟩
      | interrupt => exact ⟨_, by rw [hmb, coreLabel_interrupt]⟩
      | message a b' msg e =>
        by_cases hmc : IsMCMsg codec msg
        · exact ⟨_, by rw [hmb, coreLabel_keep codec a b' msg e hmc]⟩
        · exact ⟨_, by rw [hmb, coreLabel_drop codec a b' msg e hmc]⟩
    obtain ⟨l', hmb2⟩ := hmb2
    have hC := CoreWindow.hb_core_step_at mpcall crypto (coreCodec codec) (mSt st)
      mtr h _ l' hmb2 hh (by rw [hms]; exact h3) (by rw [hmh]; exact h5) hnd
    exact hC.2 (fun ⟨b, hm'⟩ => hn ⟨b, by
      show Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (h, h, b)
      rw [hfr]; exact hm'⟩)

theorem hb_enabled_m {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID)
    (hstab : st.stable = true)
    (hh : h < st.nodes.length ∧ st.nodes[h]!.isSome = true)
    (hheld : st.nodes[h]!.get!.first.second.second.held.size > 0) :
    CoreView.HeartbeatEnabled (mSt st) h := by
  obtain ⟨hl, hs, hn⟩ := nodes_honest_m st
  refine ⟨(mSt st).nodes[h]!.get!,
    honestNode_iff_get!.2 ⟨by rw [hl.2.1]; exact hh.1, by rw [(hs h hh.1).2.1]; exact hh.2, rfl⟩,
    ?_, hstab⟩
  rw [(hn h hh).2.1]
  exact hheld

theorem hb_unfair {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h : NodeID)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : st.stable = true)
    (h4 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true)
    (h5 : st.nodes[h]!.get!.first.second.second.held.size > 0)
    (hn : ¬ (match tr.base with
      | .local_ dest _ (.message _ _ msg _) => dest = h ∧ IsSelfFetch codec msg h
      | _ => False))
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    ¬ FairV wf pcall0 cparams crypto codec (.extraF (.view (.client (.client (.heartbeatF h))))) st tr qy := by
  intro hF
  have hF' : CoreView.HeartbeatFair (mpc pcall0 codec) crypto h
      (mSt st) (mTr wf pcall0 cparams crypto codec st tr qy) :=
    fair_lm_m wf pcall0 cparams crypto codec st tr qy hcore _ hF
  have hE := hF' (hb_enabled_m st h h3 h4 h5)
  apply hn
  rcases hb : tr.base with g | ⟨dest, ctx, l⟩
  · simp only [mTr, hb] at hE
  · cases l with
    | timeout t => simp [mTr, hb, coreLabel_timeout, EnumeratedNetwork.transitionEvent] at hE
    | interrupt => simp [mTr, hb, coreLabel_interrupt, EnumeratedNetwork.transitionEvent] at hE
    | message a b' msg e =>
      dsimp only
      by_cases hmc : IsMCMsg codec msg
      · simp only [mTr, hb, coreLabel_keep codec a b' msg e hmc,
          EnumeratedNetwork.transitionEvent] at hE
        obtain ⟨hdh, b, hf⟩ := hE
        subst hdh
        obtain ⟨q, -, hqp⟩ :=
          bad_query_at wf pcall0 cparams crypto codec st tr qy dest ctx _ h2 hb h4
        have hfe : ∀ m, (mpc pcall0 codec).fetch m = AbstractCore.fetchOf (coreCodec codec) m := by
          obtain ⟨hmlen, hmn⟩ : (mSt st).nodes.length = st.nodes.length ∧
              ∀ i, i < st.nodes.length → (mSt st).nodes[i]!.isSome = st.nodes[i]!.isSome :=
            ⟨(nodes_honest_m st).1.2.1, fun i hi => ((nodes_honest_m st).2.1 i hi).2.1⟩
          have hM := (query_children wf pcall0 cparams crypto codec st dest _ q hqp).2.1
          have hm : dest < (mSt st).nodes.length ∧ (mSt st).nodes[dest]!.isSome = true :=
            ⟨by rw [hmlen]; exact h4.1, by rw [hmn dest h4.1]; exact h4.2⟩
          simp only [AbstractCore.queryValid_eq, hm, and_self, ↓reduceDIte] at hM
          exact hM.2.2.2.1
        exact ⟨rfl, isSelfFetch_of_fetch codec msg dest b (by rw [← hfe msg]; exact hf)⟩
      · simp [mTr, hb, coreLabel_drop codec a b' msg e hmc,
          EnumeratedNetwork.transitionEvent] at hE

theorem bad_record_exec (l : ExecutionLedger.Ledger)
    (d : ExecutionLedger.Decision) :
    (ExecutionLedger.record l d).exec = l.exec := by
  unfold ExecutionLedger.record
  split <;> rfl

theorem x_step_exec_moves (wf : Runtime.Message → Bool) (size : Nat)
    (period : SeqNum) (id : NodeID)
    (xn : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool)
    (s : NodeID) (h : ExecutionLedger.expected
      (ExecutionLedger.step wf size period xn d run).1 s ≠
      ExecutionLedger.expected xn s) :
    (ExecutionLedger.step wf size period xn d run).1.exec > xn.exec := by
  have hc := step_counts wf size period xn d run
  have hx0e : (ExecutionLedger.record xn d).exec = xn.exec :=
      bad_record_exec xn d
  have hx0c : (ExecutionLedger.record xn d).cnts = xn.cnts := by
    unfold ExecutionLedger.record; split <;> rfl
  cases run with
  | false =>
    exfalso; apply h
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    exact live_expected_cnts _ _ s hc.1
  | true =>
    simp only [↓reduceIte] at hc
    rw [hc.2]
    let x0 := ExecutionLedger.record xn d
    have hrun : runOf wf size period xn d =
        ExecutionLedger.execute wf size x0 x0.log.size
        (ExecutionLedger.boundary x0.exec period x0.log.size) := rfl
    by_cases hl : xn.exec ∈ x0.log
    · have hpos : x0.log.size > 0 := by
        rw [Dafny.Map.size_eq_card_keys]
        exact Finset.card_pos.2 ⟨xn.exec, by rw [Dafny.Map.mem_keys]; exact hl⟩
      have hB := LeafStep.boundary_above x0.exec period x0.log.size
      have := (execute_exec wf size id x0 x0.log.size
        (ExecutionLedger.boundary x0.exec period x0.log.size)).2
        ⟨hpos, by rw [hx0e]; exact hl, hB⟩
      rw [hrun]
      exact Nat.lt_of_le_of_lt (le_of_eq hx0e.symm) this
    · exfalso; apply h
      rw [live_expected_cnts _ _ s hc.1, hrun,
        execute_idle wf size id x0 _ _ (by rw [hx0e]; exact hl)]
      exact live_expected_cnts _ _ s hx0c

private theorem bad_stepLedger_moves {M P1 P2 P4 : Type}
    (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (h : NodeID) (evt : Event) (q : Query) (s : NodeID)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (hne : ExecutionLedger.expected (stepLedger wf pcall0 codec st h evt q chk) s ≠
      ExecutionLedger.expected st.nodes[h]!.get!.first.second.first.ledger s) :
    (stepLedger wf pcall0 codec st h evt q chk).exec >
      st.nodes[h]!.get!.first.second.first.ledger.exec := by
  have hG := ledgerAfter_grows (lpc pcall0 codec)
    st.extra.first.second.first.priv
    (stepLedger0 wf codec st h evt q chk) (stepStable codec evt q chk)
  show (LeafStep.ledgerAfter _ _ (stepLedger0 wf codec st h evt q chk) _).exec > _
  change ExecutionLedger.expected
    (LeafStep.ledgerAfter _ _ (stepLedger0 wf codec st h evt q chk) _) s ≠ _ at hne
  have hgrow' : (stepLedger0 wf codec st h evt q chk).exec ≥
      st.nodes[h]!.get!.first.second.first.ledger.exec :=
    x_step_exec_grows wf _ _ h _ _ _
  by_cases heq : (LeafStep.ledgerAfter (lpc pcall0 codec)
      st.extra.first.second.first.priv
      (stepLedger0 wf codec st h evt q chk) (stepStable codec evt q chk)).exec =
      (stepLedger0 wf codec st h evt q chk).exec
  · rw [live_expected_cnts _ _ s (hG.2.2.2.2.2.2.1 heq)] at hne
    have h' : (stepLedger0 wf codec st h evt q chk).exec >
        st.nodes[h]!.get!.first.second.first.ledger.exec :=
      x_step_exec_moves wf _ _ h _ _ _ s hne
    bad_unab; omega
  · have := hG.1
    bad_unab; omega

theorem exec_moves_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h s : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧ st'.nodes[h]!.isSome = true ∧
    (ExecutionLedger.expected st'.nodes[h]!.get!.first.second.first.ledger s ≠
        ExecutionLedger.expected st.nodes[h]!.get!.first.second.first.ledger s →
      st'.nodes[h]!.get!.first.second.first.ledger.exec >
        st.nodes[h]!.get!.first.second.first.ledger.exec) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨-, -, hlen, hsome, -⟩ :=
      bad_step_frame wf pcall0 cparams crypto codec st tr qy
  refine ⟨hlen, by rw [hsome h h3.1]; exact h3.2, ?_⟩
  intro hne
  cases hb : tr.base with
  | global g =>
    have hn := (child_step_global wf pcall0 cparams crypto codec st tr qy
        (by rw [hb]; trivial)).1
    rw [hn] at hne; exact absurd rfl hne
  | local_ dest ctx l =>
    by_cases hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · obtain ⟨q, rfl, hqp⟩ :=
          bad_query_at wf pcall0 cparams crypto codec st tr qy
          dest ctx l h2 hb hd
      have hX := stepViewsX_at (hcore := hcore) wf pcall0 cparams crypto codec st tr (some q)
        (by rw [hb]; exact hd) rfl
      unfold StepViewsX at hX
      simp only [hb] at hX
      obtain ⟨-, -, hxn, hxo⟩ := hX
      by_cases hhd : h = dest
      · subst hhd
        rw [hxn] at hne ⊢
        split_ifs at hne ⊢
        · exact bad_stepLedger_moves wf pcall0 codec st h _ q s _ hne
        · exact absurd rfl hne
      · rw [hxo h ⟨h3.1, hhd, h3.2⟩] at hne; exact absurd rfl hne
    · have hn := (byzantine_local wf pcall0 cparams crypto codec st tr qy
        (by rw [hb]; exact hd)).2.2.2
      rw [hn] at hne; exact absurd rfl hne

theorem bad_mc_not_ep {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) (h : IsMCMsg codec msg) : ¬ IsEPMsg codec msg := by
  unfold IsMCMsg at h
  unfold IsEPMsg
  dsimp only at h ⊢
  split at h
  next hd => rw [hd]; simp
  · exact h.elim

theorem bad_adopting_gt {M : Type}
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (mc : CoreAPI.Query)
    (ep : EpochMultiviewAPI.Query) (cp : EpochMultiviewAPI.CheckPayloadAtQ)
    (ce : EpochMultiviewAPI.CheckEpochQ)
    (h : (ReplicatedLogServiceImplementation.adopting codec evt mc ep cp
        ce).isSome = true) :
    (ReplicatedLogServiceImplementation.adopting codec evt mc ep cp ce).get!.1 >
      mc.epoch () := by
  unfold ReplicatedLogServiceImplementation.adopting at h ⊢
  dsimp only at h ⊢
  generalize (if (ep.nowCertificate cp).isSome = true then ep.nowCertificate cp
    else ReplicatedLogServiceImplementation.learnedCert codec evt ce) = c at h ⊢
  by_cases hc : (c.isSome && decide (c.get!.1 > mc.epoch ())) = true
  · rw [ite_eq_left hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2
  · rw [ite_eq_right hc] at h
    simp at h

theorem delivery_votes {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h4 : match tr.base with
      | .local_ _ _ (.message _ _ msg _) => ¬ IsEPMsg codec msg
      | _ => False)
    (h5 : match tr.base with
      | .local_ dest _ _ => st.nodes[dest]!.get!.first.second.second.suspected >
          st.nodes[dest]!.get!.first.second.second.epoch
      | .global _ => False)
    (h6 : match tr.base with
      | .local_ dest _ _ => st.nodes[dest]!.get!.first.second.second.epoch ∉
          st.nodes[dest]!.get!.second.voted
      | .global _ => False) :
    match tr.base with
    | .local_ y _ _ =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧ st'.nodes[y]!.isSome = true ∧
      (st.nodes[y]!.get!.first.second.second.epoch ∈ st'.nodes[y]!.get!.second.voted ∨
        st'.nodes[y]!.get!.first.second.second.epoch >
          st.nodes[y]!.get!.first.second.second.epoch)
    | .global _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have _ := h1
  cases hb : tr.base with
  | global g => trivial
  | local_ y ctx l =>
    rw [hb] at h3 h4 h5 h6
    cases l with
    | timeout t => exact h4.elim
    | interrupt => exact h4.elim
    | message a b msg e =>
      dsimp only
      obtain ⟨-, -, hlen, hsome, -⟩ :=
          bad_step_frame wf pcall0 cparams crypto codec st tr qy
      refine ⟨hlen, by rw [hsome y h3.1]; exact h3.2, ?_⟩
      obtain ⟨q, rfl, hqp⟩ :=
          bad_query_at wf pcall0 cparams crypto codec st tr qy y ctx _ h2 hb h3
      rw [hb] at hqp
      have hQ := query_parts wf pcall0 cparams crypto codec st y _ q hqp h3
      have hMV := hQ.2.2.2.2.2.2.1
      have hEV := hQ.2.2.2.2.2.2.2.2
      obtain ⟨hNlen, hNsome, hNH⟩ := nodes_honest st
      have hdE : y < (eSt st).nodes.length ∧ (eSt st).nodes[y]!.isSome = true :=
        ⟨by rw [hNlen.2.2]; exact h3.1, by rw [(hNsome y h3.1).2.2]; exact h3.2⟩
      unfold AbstractEpochs.QueryValid at hEV
      rw [ifHonest_eq_ite_get!] at hEV
      rw [ite_eq_left hdE, (hNH y h3).2.2] at hEV
      by_cases hA : (stepAdopting codec (EnumeratedNetwork.transitionEvent crypto
          (.local_ y ctx (.message a b msg e))) q).isSome = true
      · right
        have hM := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st tr (some q)
          (by rw [hb]; exact h3) rfl
        unfold StepViewsM at hM
        simp only [hb] at hM
        obtain ⟨-, -, hmb, hmn, -⟩ := hM
        merge_norm
        rw [hmn]
        have hS := cCtx_shape3 wf crypto codec tr q (by rw [hb]; trivial)
        rw [hb] at hS
        cases hmt :
            (mTr wf pcall0 cparams crypto codec st tr (some q)).base with
        | global g => rw [hmt] at hmb; exact hmb.elim
        | local_ md mctx ml =>
          rw [hmt] at hmb
          obtain ⟨-, hflag, hmctx⟩ := hmb
          have hgt : (stepAdopting codec (EnumeratedNetwork.transitionEvent crypto
              (.local_ y ctx (.message a b msg e))) q).get!.1 >
                st.nodes[y]!.get!.first.second.second.epoch := by
            rw [← hMV.1]
            unfold stepAdopting at hA ⊢
            exact bad_adopting_gt _ _ _ _ _ _ hA
          apply mc_gossip_served
          · rw [hmt]
            cases ml with
            | timeout t => simp [EnumeratedNetwork.transitionEvent] at hflag
            | interrupt => simp
            | message a' b' c' e' => simp
          · left
            rw [hmt]
            dsimp only
            rw [hmctx, hS.2.2.2.2.1]
            exact ⟨hA, hgt⟩
      · left
        have hC :=
          (child_step_frame wf pcall0 cparams crypto codec st tr (some q)
          (by rw [hb]; trivial)).2.2.2.2.2.2.2.2 y h3
        rw [hC.2.2]
        have hL := child_labels_le wf pcall0 cparams crypto codec st tr (some q)
          (by rw [hb]; trivial) (by rw [hb]; exact h3) rfl
        simp only [hb] at hL
        obtain ⟨-, hetr⟩ := hL
        have hnep : ¬ IsEPMsg codec msg := h4
        have hrl : relabel (.message a b msg e : EnumeratedNetwork.LocalTransition Nonce)
            (IsEPMsg codec msg) = .interrupt := by
          unfold relabel; rw [ite_eq_left ⟨trivial, hnep⟩]
        have hS2 :=
            (cCtx_shape2 wf crypto codec tr q (by rw [hb]; trivial)).2.2.2.1
        rw [hb] at hS2
        have hW : wake codec (EnumeratedNetwork.transitionEvent crypto
            (.local_ y ctx (.message a b msg e))) q =
            some st.nodes[y]!.get!.first.second.second.epoch := by
          unfold wake
          have hv : q.second.voted (q.first.second.second.epoch ()) = false := by
            rw [hMV.1]
            cases hc : q.second.voted st.nodes[y]!.get!.first.second.second.epoch
            · rfl
            · exact absurd ((hEV.1 _).1 hc) h6
          have hsus :
              q.first.second.second.suspected () > q.first.second.second.epoch () := by
            rw [hMV.1, hMV.2.2.1]; exact h5
          simp only [EnumeratedNetwork.transitionEvent, hv, hsus, Bool.not_eq_true]
              at hA ⊢
          simp only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
              at hA
          simp [hA, hMV.1]
        rw [hetr, hrl]
        unfold AbstractEpochs.nextNode AbstractEpochs.nextNodeLocal
          AbstractEpochs.nextVoted AbstractEpochs.InterruptWakeOk
        simp only [↓reduceIte, hS2, hW]
        rw [ite_eq_left ⟨rfl, h6⟩]
        simp

theorem honest_exists {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : HonestSuper st) :
    ∃ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true := by
  unfold HonestSuper Quorum.supermajority at h
  have hc : Partition.count (honestPart st.nodes) > 0 := by
    simp only [decide_eq_true_eq] at h
    omega
  obtain ⟨i, hi, hv⟩ := (Partition.count1 _).1 hc
  have hlen : i < st.nodes.length := by
    rw [honestPart_spec] at hi; exact hi
  refine ⟨i, hlen, ?_⟩
  rw [getElem!_pos st.nodes i hlen]
  simpa [honestPart] using hv

end ReplicatedLogServiceRestriction
