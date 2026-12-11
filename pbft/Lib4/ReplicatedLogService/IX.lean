import Lib4.Core.Guards
import Framework.Std.Lemmas
import Lib4.Pbft3.JoinToExample
import Lib4.Pbft3.LogMultiviewImplementation
import Lib4.ReplicatedLogService.Defs
import Lib4.ReplicatedLogService.CoreStep

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

theorem countEqCountTrue (p : Partition.T) :
    Partition.count p = p.count true := by
  induction p with
  | nil => simp [Partition.count_nil]
  | cons a l ih => rw [Partition.count_cons, ih]; cases a <;> simp; omega

theorem count_set (s : Finset NodeID) (n : Nat)
    (h : ∀ i, i ∈ s → i < n) : Partition.count (setPart s n) = s.card := by
  rw [countEqCountTrue]
  induction n generalizing s with
  | zero =>
    have : s = ∅ := by
      ext i; simp; intro hi; have := h i hi; unfold NodeID at *; omega
    subst this; simp [setPart, Dafny.Seq.gen]
  | succ n ih =>
    have hs : setPart s (n + 1) = setPart (s.erase n) n ++
        [decide (n ∈ s)] := by
      simp only [setPart, Dafny.Seq.gen, List.ofFn_succ_last]
      congr 1
      congr 1
      funext i
      simp [Finset.mem_erase]
      intro _; have := i.isLt; omega
    rw [hs, List.count_append, ih (s.erase n) (by
      intro i hi
      rw [Finset.mem_erase] at hi
      have := h i hi.2; unfold NodeID at *; omega)]
    by_cases hn : n ∈ s
    · simp [hn, Finset.card_erase_of_mem hn]
      have : 0 < s.card := Finset.card_pos.2 ⟨n, hn⟩
      omega
    · simp [hn]

theorem voters_meet_flagged (voters : Finset NodeID)
    (honest flagged : Partition.T) (h1 : ∀ i, i ∈ voters → i < honest.length)
    (h2 : Quorum.supermajority honest.length voters.card = true)
    (h3 : Quorum.supermajority honest.length (Partition.count honest) = true)
    (h4 : Partition.sub_ flagged honest = true)
    (h5 : Quorum.majority (Partition.count honest) (Partition.count flagged) =
        true) :
    ∃ h : NodeID, h ∈ voters ∧ h < flagged.length ∧ flagged[h]! = true := by
  set n := honest.length with hn
  set vp := setPart voters n with hvp
  have hvpl : vp.length = n := by simp [hvp, setPart, Dafny.Seq.gen]
  have hcv : Partition.count vp = voters.card := count_set voters n h1
  have hs1 : Partition.sub_ vp (Partition.allN n) = true := by
    have := Partition.sub_allN vp; rwa [hvpl] at this
  have hs2 : Partition.sub_ honest (Partition.allN n) = true :=
      Partition.sub_allN honest
  have hall : Partition.count (Partition.allN n) = n := by
    have :=
        (Partition.count_all (Partition.allN n)).1 (by rw [Partition.allN_spec])
    rw [this, Partition.allN_spec]
  obtain ⟨-, -, e1, e2, e⟩ :=
      Partition.multiply vp honest (Partition.allN n) hs1 hs2
  have hsub : Partition.sub_ (Partition.and_ vp honest) honest = true :=
    (Partition.and_sub vp honest (by rw [hvpl])).2
  simp only [Quorum.supermajority, Quorum.majority, decide_eq_true_eq]
      at h2 h3 h5
  have hmaj : Quorum.majority (Partition.count honest)
      (Partition.count (Partition.and_ vp honest)) = true := by
    simp only [Quorum.majority, decide_eq_true_eq]; omega
  obtain ⟨i, hi1, hi2, hv, hf⟩ :=
    Partition.majorities_intersect' _ _ _ hsub h4 hmaj
    (by simpa [Quorum.majority] using h5)
  have hl : vp.length = honest.length := hvpl
  rw [Partition.and_eq hl] at hi1 hv
  simp only [List.length_zipWith, hl, Nat.min_self] at hi1
  rw [getElem!_pos _ i (by simp [hl]; exact hi1)] at hv
  simp only [List.getElem_zipWith, Bool.and_eq_true] at hv
  refine ⟨i, ?_, hi2, hf⟩
  have := hv.1
  simpa [hvp, setPart, Dafny.Seq.gen] using this

theorem mergeEntries_nil (md : SummaryCodec.Merged) :
    SummaryCodec.mergeEntries md [] = md := by
  rw [SummaryCodec.mergeEntries]; simp

theorem mergeEntries_cons (md : SummaryCodec.Merged) (e : SummaryCodec.Entry)
    (s : List SummaryCodec.Entry) : SummaryCodec.mergeEntries md (e :: s) =
      SummaryCodec.mergeEntries
        { md with
          m := if e.slot ∈ md.m ∧ (md.m.get! e.slot).epoch ≥ e.epoch then md.m
            else md.m.insert e.slot e,
          hi := if e.slot + 1 > md.hi then e.slot + 1 else md.hi } s := by
  rw [SummaryCodec.mergeEntries]; simp

theorem mergeEntries_has (md : SummaryCodec.Merged)
    (s : List SummaryCodec.Entry) (h : SlotsKeyed md) :
    let md' := SummaryCodec.mergeEntries md s
    SlotsKeyed md' ∧
    (∀ n, n ∈ md.m → n ∈ md'.m ∧ (md'.m.get! n).epoch ≥ (md.m.get! n).epoch) ∧
    (∀ i : Nat, i < s.length →
      (s[i]!).slot ∈ md'.m ∧ (md'.m.get! (s[i]!).slot).epoch ≥ (s[i]!).epoch) ∧
    (∀ n, n ∈ md'.m → (n ∈ md.m ∧ md'.m.get! n = md.m.get! n) ∨
        (∃ i : Nat, i < s.length ∧ s[i]! = md'.m.get! n)) ∧
    md'.low = md.low ∧ md'.lowcert = md.lowcert ∧ md'.limit = md.limit := by
  induction s generalizing md with
  | nil =>
    simp only [mergeEntries_nil]
    exact ⟨h, fun n hn => ⟨hn, le_refl _⟩, fun i hi => by simp at hi,
      fun n hn => Or.inl ⟨hn, by simp⟩, trivial, trivial, trivial⟩
  | cons e s ih =>
    intro md'
    set md1 : SummaryCodec.Merged :=
      { md with
        m := if e.slot ∈ md.m ∧ (md.m.get! e.slot).epoch ≥ e.epoch then md.m
            else md.m.insert e.slot e,
        hi := if e.slot + 1 > md.hi then e.slot + 1 else md.hi } with hmd1
    have hmd' : md' = SummaryCodec.mergeEntries md1 s :=
        mergeEntries_cons md e s
    have k1 : SlotsKeyed md1 := by
      intro n hn
      simp only [hmd1] at hn ⊢
      split at hn
      · rename_i hc; simp only [hc, and_self, ↓reduceIte]; exact h n hn
      · rename_i hc; simp only [hc, ↓reduceIte]; rw [Dafny.Map.get!_insert]
        rw [Dafny.Map.mem_insert] at hn
        split
        · subst_vars; rfl
        · exact h n (hn.resolve_left (by assumption))
    have m1 : ∀ n, n ∈ md.m → n ∈ md1.m ∧
        (md1.m.get! n).epoch ≥ (md.m.get! n).epoch := by
      intro n hn
      simp only [hmd1]
      split
      · exact ⟨hn, le_refl _⟩
      next hc =>
        rw [Dafny.Map.get!_insert, Dafny.Map.mem_insert]
        refine ⟨Or.inr hn, ?_⟩
        split
        · subst_vars; simp only [not_and, ge_iff_le, not_le]
              at hc; exact le_of_lt (hc hn)
        · exact le_refl _
    have e1 : e.slot ∈ md1.m ∧ (md1.m.get! e.slot).epoch ≥ e.epoch := by
      simp only [hmd1]
      split
      · rename_i hc; exact hc
      · rw [Dafny.Map.get!_insert, Dafny.Map.mem_insert]; simp
    have b1 : ∀ n, n ∈ md1.m → (n ∈ md.m ∧ md1.m.get! n = md.m.get! n) ∨
        md1.m.get! n = e := by
      intro n hn
      simp only [hmd1] at hn ⊢
      split at hn
      · rename_i hc; simp only [hc, and_self, ↓reduceIte]; exact
            Or.inl ⟨hn, trivial⟩
      · rename_i hc; simp only [hc, ↓reduceIte]; rw [Dafny.Map.get!_insert]
        rw [Dafny.Map.mem_insert] at hn
        split
        · exact Or.inr rfl
        · exact Or.inl ⟨hn.resolve_left (by assumption), rfl⟩
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := ih md1 k1
    rw [hmd']
    refine ⟨r1, ?_, ?_, ?_, r5, r6, r7⟩
    · intro n hn
      obtain ⟨a, b⟩ := m1 n hn
      obtain ⟨c, d⟩ := r2 n a
      exact ⟨c, le_trans b d⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem!_cons_zero]
        obtain ⟨c, d⟩ := r2 _ e1.1
        exact ⟨c, le_trans e1.2 d⟩
      | succ i =>
        simp only [List.getElem!_cons_succ]
        exact r3 i (by simp at hi; omega)
    · intro n hn
      rcases r4 n hn with ⟨a, b⟩ | ⟨i, hi, b⟩
      · rcases b1 n a with ⟨c, d⟩ | c
        · exact Or.inl ⟨c, b.trans d⟩
        · exact Or.inr ⟨0, by simp, by simp [b, c]⟩
      · exact Or.inr ⟨i + 1, by simp; omega, by simpa using b⟩

theorem mergeAll_nil : SummaryCodec.mergeAll [] =
      { m := Dafny.Map.empty, hi := 0, low := 0, lowcert := ByteArray.empty,
          limit := 0 } := by
  rw [SummaryCodec.mergeAll]; simp

theorem mergeAll_cons (s : SummaryCodec.Summary)
    (ss : List SummaryCodec.Summary) :
    SummaryCodec.mergeAll (s :: ss) = SummaryCodec.mergeEntries
        (if s.ckpt > (SummaryCodec.mergeAll ss).low then
          { SummaryCodec.mergeAll ss with low := s.ckpt, lowcert := s.ckcert }
         else SummaryCodec.mergeAll ss) s.entries := by
  rw [SummaryCodec.mergeAll]; simp [SummaryCodec.mergeInto]

theorem mergeAll_facts (ss : List SummaryCodec.Summary) :
    let md := SummaryCodec.mergeAll ss
    SlotsKeyed md ∧
    (∀ j i : Nat, j < ss.length ∧ i < (ss[j]!).entries.length →
      ((ss[j]!).entries[i]!).slot ∈ md.m ∧
        (md.m.get! ((ss[j]!).entries[i]!).slot).epoch ≥
          ((ss[j]!).entries[i]!).epoch) ∧
    (∀ n, n ∈ md.m →
      ∃ j i : Nat, j < ss.length ∧ i < (ss[j]!).entries.length ∧
        (ss[j]!).entries[i]! = md.m.get! n) ∧
    (∀ j : Nat, j < ss.length → (ss[j]!).ckpt ≤ md.low) := by
  induction ss with
  | nil =>
    simp only [mergeAll_nil]
    refine ⟨fun n hn => by simp [Dafny.Map.empty] at hn, fun j i h => by simp at h,
      fun n hn => by simp [Dafny.Map.empty] at hn, fun j h => by simp at h⟩
  | cons s ss ih =>
    intro md
    obtain ⟨k0, a0, b0, c0⟩ := ih
    generalize hmd0 : SummaryCodec.mergeAll ss = md0 at k0 a0 b0 c0
    generalize hmd1 : (if s.ckpt > md0.low then { md0 with low := s.ckpt,
                                                            lowcert :=
                                                            s.ckcert }
      else md0) = md1
    have hm1 : md1.m = md0.m := by rw [← hmd1]; split <;> rfl
    have hl1 : md1.low ≥ md0.low ∧ md1.low ≥ s.ckpt := by
      rw [← hmd1]; split
      · rename_i hc; exact ⟨Nat.le_of_lt hc, le_refl _⟩
      · rename_i hc; exact ⟨le_refl _, Nat.le_of_not_lt hc⟩
    have k1 : SlotsKeyed md1 := by unfold SlotsKeyed; rw [hm1]; exact k0
    obtain ⟨r1, r2, r3, r4, r5, -, -⟩ := mergeEntries_has md1 s.entries k1
    have hmd : md = SummaryCodec.mergeEntries md1 s.entries := by
      show SummaryCodec.mergeAll (s :: ss) = _
      rw [mergeAll_cons, hmd0, hmd1]
    rw [hmd]
    refine ⟨r1, ?_, ?_, ?_⟩
    · rintro j i ⟨hj, hi⟩
      cases j with
      | zero =>
        simp only [List.getElem!_cons_zero] at hi ⊢
        exact r3 i hi
      | succ j =>
        simp only [List.getElem!_cons_succ] at hi ⊢
        obtain ⟨c, d⟩ := a0 j i ⟨by simp at hj; omega, hi⟩
        rw [← hm1] at c d
        obtain ⟨c', d'⟩ := r2 _ c
        exact ⟨c', le_trans d d'⟩
    · intro n hn
      rcases r4 n hn with ⟨a, b⟩ | ⟨i, hi, b⟩
      · rw [hm1] at a b
        obtain ⟨j, i, hj, hi, c⟩ := b0 n a
        refine ⟨j + 1, i, by simp; omega, by simpa using hi, ?_⟩
        simp only [List.getElem!_cons_succ]; rw [c, b]
      · exact ⟨0, i, by simp, by simpa using hi, by simpa using b⟩
    · intro j hj
      rw [r5]
      cases j with
      | zero => simpa using hl1.2
      | succ j =>
        simp only [List.getElem!_cons_succ]
        exact le_trans (c0 j (by simp at hj; omega)) hl1.1

theorem merge_facts (ss : List SummaryCodec.Summary) :
    let md := SummaryCodec.merge ss
    SlotsKeyed md ∧
    (∀ j i : Nat, j < ss.length ∧ i < (ss[j]!).entries.length ∧
        ((ss[j]!).entries[i]!).slot ≥ md.low →
      ((ss[j]!).entries[i]!).slot ∈ md.m ∧
        (md.m.get! ((ss[j]!).entries[i]!).slot).epoch ≥
          ((ss[j]!).entries[i]!).epoch) ∧
    (∀ n, n ∈ md.m →
      ∃ j i : Nat, j < ss.length ∧ i < (ss[j]!).entries.length ∧
        (ss[j]!).entries[i]! = md.m.get! n) ∧
    (∀ j : Nat, j < ss.length → (ss[j]!).ckpt ≤ md.low) ∧
    (∀ n, n ∈ md.m → n ≥ md.low) := by
  obtain ⟨k0, a0, b0, c0⟩ := mergeAll_facts ss
  show SlotsKeyed (SummaryCodec.merge ss) ∧ _
  unfold SummaryCodec.merge
  generalize SummaryCodec.mergeAll ss = md0 at k0 a0 b0 c0 ⊢
  have hget : ∀ n, n ≥ md0.low →
      (md0.m.filter (Nat.ble md0.low)).get! n = md0.m.get! n := by
    intro n hn
    simp only [Dafny.Map.get!, Dafny.Map.get?_filter, Nat.ble_eq,
        hn, ↓reduceIte]
  refine ⟨?_, ?_, ?_, c0, ?_⟩
  · intro n hn
    simp only [Dafny.Map.mem_filter, decide_eq_true_eq] at hn
    show ((md0.m.filter _).get! n).slot = n
    rw [hget n hn.2]; exact k0 n hn.1
  · rintro j i ⟨hj, hi, hlo⟩
    obtain ⟨c, d⟩ := a0 j i ⟨hj, hi⟩
    refine ⟨?_, ?_⟩
    · simp only [Dafny.Map.mem_filter, decide_eq_true_eq]; exact ⟨c, hlo⟩
    · show ((md0.m.filter _).get! _).epoch ≥ _
      rw [hget _ hlo]; exact d
  · intro n hn
    simp only [Dafny.Map.mem_filter, decide_eq_true_eq] at hn
    show ∃ j i, _ ∧ _ ∧ _ = (md0.m.filter _).get! n
    rw [hget n hn.2]; exact b0 n hn.1
  · intro n hn
    simp only [Dafny.Map.mem_filter, decide_eq_true_eq] at hn
    exact hn.2

theorem decodeSummariesNil : AbstractEpochs.decodeSummaries [] = some [] := by
  rw [AbstractEpochs.decodeSummaries]; simp

theorem decodeSummariesCons (r : NodeID × Runtime.Message)
    (recs : AbstractEpochs.Records) :
    AbstractEpochs.decodeSummaries (r :: recs) =
      if (SummaryCodec.decode r.2).isNone || (AbstractEpochs.decodeSummaries recs).isNone then none
      else some
                                                                                                ([(SummaryCodec.decode r.2).get!] ++ (AbstractEpochs.decodeSummaries
          recs).get!) := by
  rw [AbstractEpochs.decodeSummaries]; simp

theorem decodeSummaries_facts (recs : AbstractEpochs.Records)
    (h : (AbstractEpochs.decodeSummaries recs).isSome = true) :
    (AbstractEpochs.decodeSummaries recs).get!.length = recs.length ∧
    (∀ i : Nat, i < recs.length → SummaryCodec.decode (recs[i]!).2 =
        some ((AbstractEpochs.decodeSummaries recs).get![i]!)) := by
  induction recs with
  | nil => simp [decodeSummariesNil]
  | cons r recs ih =>
    rw [decodeSummariesCons] at h ⊢
    cases h1 : SummaryCodec.decode r.2 with
    | none => simp [h1] at h
    | some x =>
      cases h2 : AbstractEpochs.decodeSummaries recs with
      | none => simp [h1, h2] at h
      | some y =>
        rw [h2] at ih
        obtain ⟨ih1, ih2⟩ := ih rfl
        simp only [Option.get!_some] at ih1 ih2
        simp only [Option.isNone_some, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, Option.get!_some, List.singleton_append,
            List.length_cons, ih1, true_and]
        intro i hi
        cases i with
        | zero => simpa using h1
        | succ i => simpa using ih2 i (by simp at hi; omega)

theorem mergeEntries_hi_le (md : SummaryCodec.Merged)
    (s : List SummaryCodec.Entry) (c w : Nat) (h0 : md.hi ≤ md.low + w)
    (hc : c ≤ md.low) (h : ∀ i, i < s.length → (s[i]!).slot < c + w) :
    (SummaryCodec.mergeEntries md s).low = md.low ∧
      (SummaryCodec.mergeEntries md s).hi ≤ md.low + w := by
  induction s generalizing md with
  | nil => rw [SummaryCodec.mergeEntries]; simpa using h0
  | cons e l ih =>
    rw [SummaryCodec.mergeEntries]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    have he : e.slot < c + w := by simpa using h 0 (by simp)
    have hl : ∀ i, i < l.length → (l[i]!).slot < c + w := fun i hi => by
      simpa using h (i + 1) (by simp; omega)
    exact ih _ (by dsimp only; unfold SeqNum at *; split <;> omega) hc hl

theorem mergeEntries_hi_le' (md : SummaryCodec.Merged)
    (s : List SummaryCodec.Entry) (c w : Nat) (h0 : md.hi ≤ md.low + w)
    (hc : c ≤ md.low) (h : ∀ i, i < s.length → (s[i]!).slot < c + w) :
    (SummaryCodec.mergeEntries md s).hi ≤
      (SummaryCodec.mergeEntries md s).low + w := by
  have := mergeEntries_hi_le md s c w h0 hc h
  rw [this.1]; exact this.2

theorem mergeAll_hi_le (ss : List SummaryCodec.Summary) (w : Nat)
    (h : ∀ j i : Nat, j < ss.length ∧ i < (ss[j]!).entries.length →
      ((ss[j]!).entries[i]!).slot < (ss[j]!).ckpt + w) :
    (SummaryCodec.mergeAll ss).hi ≤ (SummaryCodec.mergeAll ss).low + w := by
  induction ss with
  | nil => rw [SummaryCodec.mergeAll]; simp
  | cons s l ih =>
    have ih' := ih (fun j i ⟨hj, hi⟩ => by
      simpa using h (j + 1) i ⟨by simp; omega, by simpa using hi⟩)
    have hs : ∀ i, i < s.entries.length → (s.entries[i]!).slot < s.ckpt + w :=
      fun i hi => by simpa using h 0 i ⟨by simp, by simpa using hi⟩
    rw [SummaryCodec.mergeAll]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    unfold SummaryCodec.mergeInto
    dsimp only
    split
    · exact mergeEntries_hi_le' _ _ s.ckpt w
        (by dsimp only; unfold SeqNum at *; omega) (le_refl _) hs
    · rename_i hc
      exact mergeEntries_hi_le' _ _ s.ckpt w ih' (by unfold SeqNum at *; omega)
        hs

theorem merge_hi_le (ss : List SummaryCodec.Summary) (w : Nat)
    (h : ∀ j i : Nat, j < ss.length ∧ i < (ss[j]!).entries.length →
      ((ss[j]!).entries[i]!).slot < (ss[j]!).ckpt + w) :
    (SummaryCodec.merge ss).hi ≤ (SummaryCodec.merge ss).low + w :=
  mergeAll_hi_le ss w h

theorem decodeSummaries_some (recs : AbstractEpochs.Records)
    (h : ∀ i : Nat, i < recs.length →
        (SummaryCodec.decode (recs[i]!).2).isSome = true) :
    (AbstractEpochs.decodeSummaries recs).isSome = true := by
  induction recs with
  | nil => simp [decodeSummariesNil]
  | cons r recs ih =>
    rw [decodeSummariesCons]
    have h0 := h 0 (by simp)
    have ih' := ih (fun i hi => by simpa using h (i + 1) (by simp; omega))
    simp only [List.getElem!_cons_zero] at h0
    cases h1 : SummaryCodec.decode r.2 with
    | none => simp [h1] at h0
    | some x =>
      cases h2 : AbstractEpochs.decodeSummaries recs with
      | none => simp [h2] at ih'
      | some y => simp

theorem honestPartLength {N : Type} (nodes : List (Option N)) :
    (honestPart nodes).length = nodes.length := by
  simp [honestPart]

theorem honestPartGet {N : Type} (nodes : List (Option N)) (i : Nat)
    (h : i < nodes.length) : (honestPart nodes)[i]! = nodes[i]!.isSome := by
  rw [getElem!_pos _ i (by rw [honestPartLength]; exact h),
      getElem!_pos nodes i h]
  simp [honestPart, List.getElem_map]

theorem honest_voter {P1 P4 : Type} (lst : AbstractLog.State P1)
    (est : AbstractEpochs.State P4) (fa : Partition.T)
    (recs : AbstractEpochs.Records)
    (h1 : est.nodes.length = lst.nodes.length ∧ fa.length = lst.nodes.length)
    (h2 : ∀ i : Nat, i < fa.length ∧ fa[i]! = true →
        lst.nodes[i]!.isSome = true)
    (h3 : Quorum.supermajority lst.nodes.length
        (Partition.count (honestPart lst.nodes)) = true)
    (h4 : Quorum.majority (Partition.count (honestPart lst.nodes))
        (Partition.count fa) = true)
    (h5 : Quorum.supermajority est.nodes.length
        (AbstractEpochs.voters recs).card = true)
    (h6 : ∀ i : Nat, i < recs.length → (recs[i]!).1 < est.nodes.length) :
    ∃ i : Nat, i < recs.length ∧ (recs[i]!).1 < fa.length ∧
      fa[(recs[i]!).1]! = true := by
  have hl := honestPartLength lst.nodes
  have hsub : Partition.sub_ fa (honestPart lst.nodes) = true := by
    rw [Partition.sub_iff]
    refine ⟨by rw [hl, h1.2], fun i hi hi' hfi => ?_⟩
    have := h2 i ⟨hi, by rw [getElem!_pos fa i hi]; exact hfi⟩
    have e := honestPartGet lst.nodes i (by omega)
    rw [getElem!_pos _ i hi'] at e
    rw [e]; exact this
  obtain ⟨h, hv, hfl, hf⟩ := voters_meet_flagged (AbstractEpochs.voters recs)
    (honestPart lst.nodes) fa
    (by
      intro i hi
      simp only [AbstractEpochs.voters, Dafny.Set.mem_ofFn] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      have := h6 j hj
      rw [hl, ← h1.1]; exact this)
    (by rw [hl, ← h1.1]; exact h5) (by rw [hl]; exact h3) hsub h4
  simp only [AbstractEpochs.voters, Dafny.Set.mem_ofFn] at hv
  obtain ⟨j, hj, rfl⟩ := hv
  exact ⟨j, hj, hfl, hf⟩

theorem epochUnsealWithinShape (checkCert : SeqNum → Nat → Nat →
      ValueCertificate → RuntimeLibrary.FutureOption ViewValue)
    (u : LogAPI.UnsealQ) (c0 : EpochMultiviewAPI.CheckEpochQ)
    (ck : CoreAPI.CheckCheckpointQ) (m0 : EpochMultiviewAPI.MergeQ)
    (win : SeqNum) (num : SeqNum)
    (e : Nat) (pf : ViewProof) (h : (epochUnseal checkCert u
      (ReplicatedLogServiceImplementation.checkWithin c0 ck)
      (ReplicatedLogServiceImplementation.mergeWithin m0 win) num e pf).isSome =
        true) :
    ∃ op pv md, EpochProofCodec.decode pf = some op ∧ op.epoch = e ∧
      RuntimeLibrary.unpackPair op.cert = some pv ∧ c0 e pv.1 () = true ∧
      m0 e pv.1 = some md ∧ md.low ≤ num ∧ (num ∈ md.m →
        (checkCert num (md.m.get! num).epoch (md.m.get! num).kind
          (md.m.get! num).cert ()).isSome = true ∧ (epochUnseal checkCert u
          (ReplicatedLogServiceImplementation.checkWithin c0 ck)
          (ReplicatedLogServiceImplementation.mergeWithin m0 win)
            num e pf).get!.1 =
          (checkCert num (md.m.get! num).epoch (md.m.get! num).kind
              (md.m.get! num).cert ()).get!) := by
  unfold epochUnseal at h ⊢
  cases hop : EpochProofCodec.decode pf with
  | none => simp [hop] at h
  | some op =>
    simp only [hop, Option.isNone_some, Bool.false_or, Option.get!_some] at h ⊢
    by_cases he : op.epoch = e
    swap
    · simp [he] at h
    subst he
    cases hp : RuntimeLibrary.unpackPair op.cert with
    | none =>
      simp [ReplicatedLogServiceImplementation.mergeWithin, hp] at h
    | some pv =>
      cases hm : m0 op.epoch pv.1 with
      | none =>
        simp [ReplicatedLogServiceImplementation.mergeWithin, hp, hm] at h
      | some md =>
        have hc : c0 op.epoch pv.1 () = true := by
          by_contra hc
          simp only [Bool.not_eq_true] at hc
          simp [ReplicatedLogServiceImplementation.mergeWithin,
            ReplicatedLogServiceImplementation.checkWithin, hp, hm, hc] at h
        simp only [ReplicatedLogServiceImplementation.mergeWithin,
          ReplicatedLogServiceImplementation.checkWithin, hp, hm, hc] at h ⊢
        refine ⟨op, pv, md, rfl, rfl, hp, hc, hm, ?_, ?_⟩
        · by_contra hlo
          have hlt : num < md.low := Nat.lt_of_not_le hlo
          simp [hlt] at h
        · intro hn
          simp only [hn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            Option.isNone_some,
            Bool.true_and, Bool.false_or, Option.get!_some] at h ⊢
          split_ifs at h ⊢ <;> simp_all

theorem merge_at_aux {P1 P4 : Type} (lst : AbstractLog.State P1)
    (epcall : AbstractEpochs.PrivateCall P4) (est : AbstractEpochs.State P4)
    (log : LogAPI.Query) (mc : CoreAPI.Query)
    (ep : EpochMultiviewAPI.Query) (u u' : LogAPI.UnsealQ) (dest : NodeID)
    (stop : Nat → Bool) (fa : Partition.T) (num : SeqNum)
    (w : Nat) (x : ViewValue) (e : Nat) (pf : ViewProof)
    (h1 : IXFacts lst epcall est log mc ep u)
    (h2 : FlagsCounted lst est dest stop fa num w x) (h3 : w < e)
    (h4 : (epochUnseal log.checkCert u'
      (ReplicatedLogServiceImplementation.checkWithin
        (ep.checkEpoch (ReplicatedLogServiceImplementation.checkSummary log mc))
          mc.checkCheckpoint)
      (ReplicatedLogServiceImplementation.mergeWithin ep.merge (mc.window ()))
        num e pf).isSome = true) :
    (epochUnseal log.checkCert u' (ReplicatedLogServiceImplementation.checkWithin
        (ep.checkEpoch (ReplicatedLogServiceImplementation.checkSummary log mc))
          mc.checkCheckpoint)
      (ReplicatedLogServiceImplementation.mergeWithin ep.merge (mc.window ()))
        num e pf).get!.1 = x := by
  induction e using Nat.strong_induction_on generalizing pf u' with
  | _ e ih =>
  obtain ⟨hlen, hsome, hsup, hagree, hadm, -, hprops, hcheck, hmerge, hsec,
      hcov, hvoted⟩ := h1
  obtain ⟨fl, fmaj, fflag, fstop⟩ := h2
  set cp := ReplicatedLogServiceImplementation.checkSummary log mc with hcp
  obtain ⟨op, pv, md, hop, hope, hp, hc, hom, hlow, hres⟩ :=
    epochUnsealWithinShape _ _ _ _ _ _ _ _ _ h4
  have hck := (hcheck cp e pv.1).1 hc
  have hs := hsec cp e pv.1 hck
  have he0 : e ≠ 0 := by omega
  simp only [he0, ↓reduceIte] at hs
  obtain ⟨hrs, hvsup, hrecs, hauth⟩ := hs
  set recs := (epcall.records est.extra.priv e pv.1).get! with hrecsdef
  have hdec : ∀ i : Nat, i < recs.length →
      ∃ s, SummaryCodec.decode (recs[i]!).2 = some s ∧
        ReplicatedLogServiceImplementation.entriesCheck log (e - 1) s.ckpt
          (mc.window ()) s.entries () = true := by
    intro i hi
    have := (hrecs i hi).2
    simp only [hcp, ReplicatedLogServiceImplementation.checkSummary] at this
    revert this
    cases SummaryCodec.decode (recs[i]!).2 with
    | none => intro this; simp [RuntimeLibrary.futureFalse] at this
    | some s =>
       intro this; simp only [Bool.and_eq_true] at this; exact ⟨s, rfl, this.2⟩
  have hds := decodeSummaries_some recs (fun i hi => by
    obtain ⟨s, hs, -⟩ := hdec i hi; rw [hs]; rfl)
  obtain ⟨hdl, hdi⟩ := decodeSummaries_facts recs hds
  set ss := (AbstractEpochs.decodeSummaries recs).get! with hss
  have hmd : md = SummaryCodec.merge ss := by
    rw [hmerge, AbstractEpochs.mergeOf] at hom
    simp only [he0, ↓reduceIte] at hom
    rw [Option.isSome_iff_ne_none] at hrs hds
    simp [hrs] at hom
    exact hom.2.symm
  obtain ⟨mk, mcov, mfrom, mlow, -⟩ := merge_facts ss
  rw [← hmd] at mk mcov mfrom mlow
  obtain ⟨i, hi, hfl, hfa⟩ := honest_voter lst est fa recs ⟨hlen, fl⟩
    (fun i hi => (fflag i hi).1) hsup fmaj (by simpa [hrecsdef] using hvsup)
    (fun i hi => (hrecs i hi).1)
  set h := (recs[i]!).1 with hh
  have hlsome := (fflag h ⟨hfl, hfa⟩).1
  have hhl : h < lst.nodes.length := by rw [← fl]; exact hfl
  have hesome : est.nodes[h]!.isSome = true := by rw [hsome h hhl]; exact hlsome
  have hhe : h < est.nodes.length := by rw [hlen]; exact hhl
  have hcb := hauth i ⟨hi, honestNode_iff_guard.2 ⟨hhe, hesome⟩⟩
  have hvot : e - 1 ∈ est.nodes[h]!.get!.voted :=
      hvoted (e - 1) h ⟨hhe, hesome, hcb.1⟩
  have hflag : (num, w, x) ∈ flags lst.nodes[h]!.get! := by
    rcases (fflag h ⟨hfl, hfa⟩).2 with hf | ⟨hd, hst⟩
    · exact hf
    · exfalso
      rw [hd] at hhe hesome hvot
      exact hst (fstop ⟨hhe, hesome⟩ (e - 1) w ⟨hvot, by omega⟩)
  obtain ⟨-, hcv⟩ := hcov (e - 1) h ⟨hhl, hlsome, hcb.1⟩
  rw [hcb.2] at hcv
  have hil : i < ss.length := by rw [hdl]; exact hi
  have hck0 : (ss[i]!).ckpt ≤ num := le_trans (mlow i hil) hlow
  rw [hdi i hi, Option.get!_some] at hcv
  obtain ⟨k, hk, hks, hke⟩ := hcv (num, w, x) ⟨hflag, by simp; omega, hck0⟩
  obtain ⟨hn, hne⟩ := mcov i k ⟨hil, hk, by rw [hks]; exact hlow⟩
  rw [hks] at hn hne
  obtain ⟨j, k', hj, hk', hjk⟩ := mfrom num hn
  have hslot : (md.m.get! num).slot = num := mk num hn
  set entry := md.m.get! num with hentry
  have hj' : j < recs.length := by rw [← hdl]; exact hj
  obtain ⟨s, hs, hec⟩ := hdec j hj'
  rw [hdi j hj', Option.some.injEq] at hs
  rw [← hs] at hec
  simp only [ReplicatedLogServiceImplementation.entriesCheck, decide_eq_true_eq]
      at hec
  rw [getElem!_pos _ k' hk'] at hjk
  obtain ⟨hep, -, hvs⟩ := hec k' hk'
  rw [hjk, hslot] at hvs
  rw [hjk] at hep
  obtain ⟨-, hr⟩ := hres hn
  rw [hr]
  by_cases hw : entry.epoch = w
  · exact hagree num entry.epoch entry.kind entry.cert h x
        ⟨hvs, hhl, hlsome, hw ▸ hflag⟩
  · have hpr := hadm num entry.epoch entry.kind entry.cert hvs
    obtain ⟨pf2, hs2, hv2⟩ := hprops _ hpr
    simp only at hs2 hv2
    rw [← hv2]
    have hwe : w ≤ entry.epoch := le_trans hke hne
    exact ih entry.epoch (by omega) _ pf2 (by omega) hs2

theorem merge_at {P1 P4 : Type} (lst : AbstractLog.State P1)
    (epcall : AbstractEpochs.PrivateCall P4) (est : AbstractEpochs.State P4)
    (log : LogAPI.Query) (mc : CoreAPI.Query)
    (ep : EpochMultiviewAPI.Query) (u : LogAPI.UnsealQ) (dest : NodeID)
    (stop : Nat → Bool) (fa : Partition.T) (num : SeqNum)
    (w : Nat) (x : ViewValue) (e : Nat) (pf : ViewProof)
    (h1 : IXFacts lst epcall est log mc ep u)
    (h2 : FlagsCounted lst est dest stop fa num w x) (h3 : w < e)
    (h4 : (epochUnseal log.checkCert u
      (ReplicatedLogServiceImplementation.checkWithin
        (ep.checkEpoch (ReplicatedLogServiceImplementation.checkSummary log mc))
          mc.checkCheckpoint)
      (ReplicatedLogServiceImplementation.mergeWithin ep.merge (mc.window ()))
        num e pf).isSome = true) :
    (epochUnseal log.checkCert u (ReplicatedLogServiceImplementation.checkWithin
        (ep.checkEpoch (ReplicatedLogServiceImplementation.checkSummary log mc))
          mc.checkCheckpoint)
      (ReplicatedLogServiceImplementation.mergeWithin ep.merge (mc.window ()))
        num e pf).get!.1 = x :=
  merge_at_aux lst epcall est log mc ep u u dest stop fa num w x e pf h1 h2 h3 h4

theorem voters_lossless (voters : List (NodeID × Signature))
    (suffix : Codec.BytesT) : ProtocolDefinitions.decodeVoters
      (ProtocolDefinitions.encodeVoters voters ++ suffix) =
      (voters, suffix) := by
  induction voters with
  | nil =>
    rw [ProtocolDefinitions.encodeVoters, ProtocolDefinitions.decodeVoters];
        simp
  | cons v vs ih =>
    rw [ProtocolDefinitions.encodeVoters, ProtocolDefinitions.decodeVoters]
    simp +arith [ih]

theorem valueCertificate_invertible (cert : ValueCertificate) :
    ProtocolDefinitions.decodeValueCertificate
      (ProtocolDefinitions.encodeValueCertificate cert) = some cert := by
  unfold ProtocolDefinitions.decodeValueCertificate
      ProtocolDefinitions.encodeValueCertificate
  simp only [ByteArray.append_assoc,
    LogMultiviewImplementation.decodeNat_encodeNat_append, voters_lossless]

theorem decode_cons (e : SummaryCodec.Entry) (rest : List SummaryCodec.Entry)
    (h : SummaryCodec.decodeEntries (SummaryCodec.encodeEntries rest) =
        some rest) :
    SummaryCodec.decodeEntries (SummaryCodec.encodeEntries ([e] ++ rest)) =
      some ([e] ++ rest) := by
  have henc : SummaryCodec.encodeEntries ([e] ++ rest) = [1].toByteArray ++
        (StreamCodec.encodeNat e.slot ++ (StreamCodec.encodeNat e.epoch ++
        (StreamCodec.encodeNat e.kind ++
          (StreamCodec.encodeNat
            (ProtocolDefinitions.encodeValueCertificate e.cert).size ++
            (ProtocolDefinitions.encodeValueCertificate e.cert ++
                SummaryCodec.encodeEntries rest))))) := by
    rw [SummaryCodec.encodeEntries]
    simp [SummaryCodec.encodeEntry]
  rw [henc, SummaryCodec.decodeEntries]
  simp +arith [valueCertificate_invertible, h]

theorem entries_invertible (s : List SummaryCodec.Entry) :
    SummaryCodec.decodeEntries (SummaryCodec.encodeEntries s) = some s := by
  induction s with
  | nil => rw [SummaryCodec.encodeEntries, SummaryCodec.decodeEntries]; simp
  | cons e rest ih => exact decode_cons e rest ih

theorem summary_invertible (s : SummaryCodec.Summary) :
    SummaryCodec.decode (SummaryCodec.encode s) = some s := by
  unfold SummaryCodec.encode SummaryCodec.decode
  simp [entries_invertible]

theorem nodes_honest_le {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    ((lSt st).nodes.length = st.nodes.length ∧
      (eSt st).nodes.length = st.nodes.length) ∧
    (∀ i : Nat, i < st.nodes.length →
      (lSt st).nodes[i]!.isSome = st.nodes[i]!.isSome ∧
      (eSt st).nodes[i]!.isSome = st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      (lSt st).nodes[i]!.get! = st.nodes[i]!.get!.first.first ∧
      (eSt st).nodes[i]!.get! = st.nodes[i]!.get!.second) := by
  simp only [lSt, eSt, AbstractProtocol2OptionalBroadcast.state1,
    AbstractProtocol2OptionalBroadcast.state2,
      AbstractProtocol2OptionalBroadcast.nodes1_length,
    AbstractProtocol2OptionalBroadcast.nodes2_length,
    AbstractProtocol2OptionalBroadcast.nodes1_getElem!,
    AbstractProtocol2OptionalBroadcast.nodes2_getElem!, Option.map_map,
      Option.isSome_map]
  refine ⟨by simp, fun _ _ => by simp, fun i h => ?_⟩
  obtain ⟨_, hs⟩ := h
  cases hn : st.nodes[i]! with
  | none => rw [hn] at hs; simp at hs
  | some n => simp

theorem nodes_honest {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    ((lSt st).nodes.length = st.nodes.length ∧
      ((lmSt st).nodes.length = st.nodes.length ∧
        (crSt st).nodes.length = st.nodes.length) ∧
      (eSt st).nodes.length = st.nodes.length) ∧
    (∀ i : Nat, i < st.nodes.length →
      (lSt st).nodes[i]!.isSome = st.nodes[i]!.isSome ∧
      ((lmSt st).nodes[i]!.isSome = st.nodes[i]!.isSome ∧
        (crSt st).nodes[i]!.isSome = st.nodes[i]!.isSome) ∧
      (eSt st).nodes[i]!.isSome = st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      (lSt st).nodes[i]!.get! = st.nodes[i]!.get!.first.first ∧
      ((lmSt st).nodes[i]!.get! = st.nodes[i]!.get!.first.second.first ∧
        (crSt st).nodes[i]!.get! = st.nodes[i]!.get!.first.second.second) ∧
      (eSt st).nodes[i]!.get! = st.nodes[i]!.get!.second) := by
  obtain ⟨⟨a1, a2⟩, b, c⟩ := nodes_honest_le st
  refine ⟨⟨a1, ⟨lmSt_length st, crSt_length st⟩, a2⟩,
    fun i hi => ⟨(b i hi).1, ⟨?_, ?_⟩, (b i hi).2⟩,
    fun i hi => ⟨(c i hi).1, ⟨?_, ?_⟩, (c i hi).2⟩⟩
  · rw [lmSt_getElem!, Option.isSome_map]
  · rw [crSt_getElem!, Option.isSome_map]
  · rw [lmSt_getElem!]; obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hi.2; rw [hn]; rfl
  · rw [crSt_getElem!]; obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hi.2; rw [hn]; rfl

theorem nodes_honest_m {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    ((lSt st).nodes.length = st.nodes.length ∧ (mSt st).nodes.length =
      st.nodes.length ∧ (eSt st).nodes.length = st.nodes.length) ∧
    (∀ i : Nat, i < st.nodes.length →
      (lSt st).nodes[i]!.isSome = st.nodes[i]!.isSome ∧
      (mSt st).nodes[i]!.isSome = st.nodes[i]!.isSome ∧
      (eSt st).nodes[i]!.isSome = st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      (lSt st).nodes[i]!.get! = st.nodes[i]!.get!.first.first ∧
      (mSt st).nodes[i]!.get! = CoreView.mergeNode st.nodes[i]!.get!.first.second ∧
      (eSt st).nodes[i]!.get! = st.nodes[i]!.get!.second) := by
  simp only [lSt, mSt_length, mSt_getElem!, eSt, AbstractProtocol2OptionalBroadcast.state1,
    AbstractProtocol2OptionalBroadcast.state2,
      AbstractProtocol2OptionalBroadcast.nodes1_length,
    AbstractProtocol2OptionalBroadcast.nodes2_length,
    AbstractProtocol2OptionalBroadcast.nodes1_getElem!,
    AbstractProtocol2OptionalBroadcast.nodes2_getElem!, Option.map_map,
      Option.isSome_map]
  refine ⟨by simp, fun _ _ => by simp, fun i h => ?_⟩
  obtain ⟨_, hs⟩ := h
  cases hn : st.nodes[i]! with
  | none => rw [hn] at hs; simp at hs
  | some n => simp

theorem queryLogValid {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy) :
    AbstractLog.QueryValid (pcall0.first.first (logCodec codec))
      (logCodec codec) (lSt st) id evt qy.first.first ∧
    (CoreInvar codec st → AbstractCore.QueryValid (mpc pcall0 codec)
      (coreCodec codec) (mSt st) id evt (mqy qy)) ∧
    AbstractEpochs.QueryValid (pcall0.second (epochCodec codec))
      (epochCodec codec) (eSt st) id evt qy.second :=
  ⟨h1.1.1, core_query_valid wf pcall0 crypto codec st id evt qy h1, h1.2⟩

theorem queryMCEPAt {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    AbstractCore.QueryValidHelper
      (mpc pcall0 codec) (coreCodec codec)
      (mSt st) id evt (mqy qy) (CoreView.mergeNode st.nodes[id]!.get!.first.second) ∧
    (∀ e : Nat,
        (qy.second.voted e = true ↔ e ∈ st.nodes[id]!.get!.second.voted)) ∧
    (∀ bound : Nat, qy.second.maxVoted bound = AbstractEpochs.maxVotedOf
        st.nodes[id]!.get!.second bound) ∧
    (∀ (cp : EpochMultiviewAPI.CheckPayloadAtQ) (e : Nat) (pf : ViewProof),
      (qy.second.checkEpoch cp e pf () = true ↔
        (pcall0.second (epochCodec codec)).Check st.extra.second.priv
        cp e pf)) ∧
    (∀ (e : Nat) (pf : ViewProof), qy.second.merge e pf =
        AbstractEpochs.mergeOf (pcall0.second (epochCodec codec))
        st.extra.second.priv e pf) ∧
    AbstractEpochs.CheckMonotonicInPayload (pcall0.second (epochCodec codec))
      st.extra.second.priv ∧
    AbstractEpochs.CheckEpochZero (pcall0.second (epochCodec codec))
      st.extra.second.priv ∧
    AbstractEpochs.CheckSecure (pcall0.second (epochCodec codec)) (eSt st)
    := by
  obtain ⟨-, hm, he⟩ :=
      queryLogValid wf pcall0 cparams crypto codec st id evt qy h1
  have hm := hm hci
  obtain ⟨⟨-, hlm, hle⟩, hs, hg⟩ := nodes_honest_m st
  have hcm : id < (mSt st).nodes.length ∧ (mSt st).nodes[id]!.isSome = true :=
    ⟨by rw [hlm]; exact h2.1, by rw [(hs id h2.1).2.1]; exact h2.2⟩
  have hce : id < (eSt st).nodes.length ∧ (eSt st).nodes[id]!.isSome = true :=
    ⟨by rw [hle]; exact h2.1, by rw [(hs id h2.1).2.2]; exact h2.2⟩
  rw [AbstractCore.queryValid_eq, dite_eq_left hcm] at hm
  simp only [AbstractEpochs.QueryValid, ifHonest_eq_ite_get!] at he
  rw [ite_eq_left hce] at he
  rw [(hg id h2).2.2] at he
  obtain ⟨e1, e2, e3, e4, e5, e6, -, -, e9⟩ := he
  refine ⟨?_, e1, e2, e3, e4, e5, e6, e9.1⟩
  have := hm.1
  have e : (mSt st).nodes[id]!.get hcm.2 = CoreView.mergeNode st.nodes[id]!.get!.first.second := by
    rw [← (hg id h2).2.1, Option.get_eq_get!']
  rw [e] at this
  exact this

theorem nextNodesGet! {ES ET N C Nonce : Type} [Inhabited N]
    (nextNode : ProofBuilder.AbstractState ES N →
      AbstractNetwork.Transition C Nonce ET → NodeID → N → N)
    (st : ProofBuilder.AbstractState ES N)
    (tr : AbstractNetwork.Transition C Nonce ET)
    (i : Nat) : (ProofBuilder.nextNodes nextNode st tr)[i]! =
      (st.nodes[i]!).map (nextNode st tr i) := by
  by_cases h : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.nextNodes] using h),
        getElem!_pos st.nodes i h]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.nextNodes] using h),
      getElem!_neg st.nodes i h]
    rfl

theorem childStepLocalAuxF {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.extra.first.first =
      AbstractLog.nextBase (pcall0.first.first (logCodec codec)) crypto
      (logCodec codec) (lSt st) (lTr wf pcall0 cparams crypto codec st tr qy) ∧
    True ∧
    st'.extra.second =
      AbstractEpochs.nextBase (pcall0.second (epochCodec codec)) crypto
      (epochCodec codec) (eSt st)
      (eTr wf pcall0 cparams crypto codec st tr qy) ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.first.first =
        AbstractLog.nextNode (pcall0.first.first (logCodec codec)) crypto
        (logCodec codec) (lSt st)
        (lTr wf pcall0 cparams crypto codec st tr qy) i
          st.nodes[i]!.get!.first.first ∧
      True ∧
      st'.nodes[i]!.get!.second =
        AbstractEpochs.nextNode (pcall0.second (epochCodec codec)) crypto
        (epochCodec codec) (eSt st)
        (eTr wf pcall0 cparams crypto codec st tr qy) i
          st.nodes[i]!.get!.second) := by
  intro st'
  have hst' : st' = { st with
      extra := ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M)
                       (Nonce := Nonce) wf).extra' crypto codec pcall0) st
        (rTr wf pcall0 cparams crypto codec tr qy),
      nodes := ProofBuilder.nextNodes
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
            wf).node' crypto codec pcall0) st
        (rTr wf pcall0 cparams crypto codec tr qy) } := by
    obtain ⟨c, hr⟩ : ∃ c, (rTr wf pcall0 cparams crypto codec tr qy).base =
        .local_ dest c l := by
      simp only [rTr, ProofBuilder.restrictTransition, hb]; exact ⟨_, rfl⟩
    simp only [st', nextState, ProofBuilder.next, hr]
    rfl
  rw [hst']
  refine
      ⟨rfl, trivial, rfl, by simp [ProofBuilder.nextNodes], fun i hi => ?_,
                          fun i hi => ?_⟩
  · simp only [nextNodesGet!, Option.isSome_map]
  · simp only [nextNodesGet!]
    cases h : st.nodes[i]! with
    | none => rw [h] at hi; simp at hi
    | some n => exact ⟨rfl, trivial, rfl⟩

theorem childStepLocalAux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.extra.first.first =
      AbstractLog.nextBase (pcall0.first.first (logCodec codec)) crypto
      (logCodec codec) (lSt st) (lTr wf pcall0 cparams crypto codec st tr qy) ∧
    mergeX st'.extra.first.second =
      AbstractCore.nextBase (mpc pcall0 codec)
      crypto (coreCodec codec) (mSt st)
      (mTr wf pcall0 cparams crypto codec st tr qy) ∧
    st'.extra.second =
      AbstractEpochs.nextBase (pcall0.second (epochCodec codec)) crypto
      (epochCodec codec) (eSt st)
      (eTr wf pcall0 cparams crypto codec st tr qy) ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.first.first =
        AbstractLog.nextNode (pcall0.first.first (logCodec codec)) crypto
        (logCodec codec) (lSt st)
        (lTr wf pcall0 cparams crypto codec st tr qy) i
          st.nodes[i]!.get!.first.first ∧
      CoreView.mergeNode st'.nodes[i]!.get!.first.second = AbstractCore.nextNode
        (mpc pcall0 codec) crypto (coreCodec codec)
        (mSt st) (mTr wf pcall0 cparams crypto codec st tr qy) i
          (CoreView.mergeNode st.nodes[i]!.get!.first.second) ∧
      st'.nodes[i]!.get!.second =
        AbstractEpochs.nextNode (pcall0.second (epochCodec codec)) crypto
        (epochCodec codec) (eSt st)
        (eTr wf pcall0 cparams crypto codec st tr qy) i
          st.nodes[i]!.get!.second) := by
  intro st'
  have hloc : match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    rw [hb]; trivial
  obtain ⟨h1, -, h3, h4, h5, h6⟩ :=
    childStepLocalAuxF wf pcall0 cparams crypto codec st tr qy dest ctx l hb
  refine ⟨h1, core_step_extra wf pcall0 cparams crypto codec st tr qy hcore hloc, h3, h4, h5,
    fun i hi => ⟨(h6 i hi).1, ?_, (h6 i hi).2.2⟩⟩
  obtain ⟨n, hn⟩ : ∃ n, st.nodes[i]! = some n := Option.isSome_iff_exists.1 hi.2
  have hn' : st.nodes[i]? = some (some n) := by
    rw [List.getElem?_eq_getElem hi.1]; rw [getElem!_pos _ i hi.1] at hn; rw [hn]
  have e : st'.nodes[i]! = some ((cVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4)
      (Nonce := Nonce) wf).node' crypto codec pcall0 st
      (rTr wf pcall0 cparams crypto codec tr qy) i n) := by
    have hr : ∃ c, (rTr wf pcall0 cparams crypto codec tr qy).base = .local_ dest c l := by
      simp only [rTr, ProofBuilder.restrictTransition, hb]; exact ⟨_, rfl⟩
    obtain ⟨c, hr⟩ := hr
    simp only [st', nextState, next_local_eq _ _ _ _ _ dest c l hr, nextNodesGet!, hn,
      Option.map_some]
  rw [e, hn]
  exact core_step_node wf pcall0 cparams crypto codec st tr qy hcore hloc i n hn'

theorem childStepOtherCore {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l)
    (i : NodeID) (hi : i < st.nodes.length ∧ st.nodes[i]!.isSome = true) (hne : i ≠ dest) :
    (nextState wf pcall0 cparams crypto codec st tr qy).nodes[i]!.get!.first.second =
      st.nodes[i]!.get!.first.second := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hi.2
  obtain ⟨c, hr⟩ : ∃ c, (rTr wf pcall0 cparams crypto codec tr qy).base = .local_ dest c l := by
    simp only [rTr, ProofBuilder.restrictTransition, hb]; exact ⟨_, rfl⟩
  simp only [nextState, next_local_eq _ _ _ _ _ dest c l hr, nextNodesGet!, hn, Option.map_some,
    Option.get!_some]
  exact core_other_node wf pcall0 cparams crypto codec st tr qy dest ctx l hb i hne n

theorem childStepDestCore {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (q : Query)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l)
    (hl : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    let C := (ReplicatedLogServiceImplementation.contextJ wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx).first.second
    let L := coreLabel codec l
    let n := st.nodes[dest]!.get!.first.second
    (nextState wf pcall0 cparams crypto codec st tr (some q)).nodes[dest]!.get!.first.second =
    JoinProgram2Sum.X2.mk
      (AbstractLogManager.nextNodeLocal (lpc pcall0 codec) crypto
        (AbstractProtocol2Sum.codec1 (coreCodec codec)) (lmSt st)
        (CoreView.tr1Of (coreCodec codec) dest C L tr.abs.first.second.first) n.first)
      (AbstractCoreReq.nextNodeLocal (cpc pcall0 codec) crypto
        (AbstractProtocol2Sum.codec2 (coreCodec codec)) (crSt st)
        (CoreView.tr2Of (coreCodec codec) dest C L tr.abs.first.second.second) n.second) := by
  intro C L n
  obtain ⟨v, hn⟩ := Option.isSome_iff_exists.1 hl.2
  obtain ⟨c, hr⟩ : ∃ c, (rTr wf pcall0 cparams crypto codec tr (some q)).base =
      .local_ dest c l := by
    simp only [rTr, ProofBuilder.restrictTransition, hb]; exact ⟨_, rfl⟩
  simp only [n, nextState, next_local_eq _ _ _ _ _ dest c l hr, nextNodesGet!, hn,
    Option.map_some, Option.get!_some]
  exact core_dest_node wf pcall0 cparams crypto codec st tr q dest ctx l hb hl v

theorem mtrBase {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (q : Query)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l)
    (h2 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    (mTr wf pcall0 cparams crypto codec st tr (some q)).base =
      .local_ dest (cCtx wf crypto codec tr q).first.second
        (match (generalizing := false) l with
         | .message c s m p =>
           (match codec.dec m with
            | some (.view (.client _)) => .message c s m p
            | _ => .interrupt)
         | l => l) := by
  have hcc : cCtx wf crypto codec tr q =
      ReplicatedLogServiceImplementation.context wf codec
      (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l))
        (qv q) ctx := by
    simp only [cCtx, hb]; rfl
  rw [hcc]
  simp only [mTr, hb, ite_eq_left h2, coreLabel_eq]; rfl

theorem higherStableGood (P : Option
        (SeqNum × Runtime.Message × Runtime.Message) → Prop) (a b : Option
        (SeqNum × Runtime.Message × Runtime.Message)) (ha : P a) (hb : P b) :
      P (ReplicatedLogServiceImplementation.higherStable a b) := by
  unfold ReplicatedLogServiceImplementation.higherStable; split <;> assumption

theorem higherStableGe (a b : Option
        (SeqNum × Runtime.Message × Runtime.Message)) (h : a.isSome = true) :
    (ReplicatedLogServiceImplementation.higherStable a b).isSome = true ∧
      (ReplicatedLogServiceImplementation.higherStable a b).get!.1 ≥
        a.get!.1 := by
  unfold ReplicatedLogServiceImplementation.higherStable
  split
  · exact ⟨h, le_refl _⟩
  next hc =>
    simp only [h, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or]
        at hc
    cases b with
    | none => simp at hc
    | some b => exact ⟨rfl, Nat.le_of_lt (Nat.lt_of_not_le hc.2)⟩

theorem stepStable_from {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    ((stepStable codec evt qy chk).isSome = true →
      StepStabilizes wf pcall0 codec st id evt qy chk) ∧
    (¬ (match evt with | .timeout _ => True | _ => False) ∧
        (qy.first.second.first.nowStable () ()).isSome = true →
      (stepStable codec evt qy chk).isSome = true ∧
        (stepStable codec evt qy chk).get!.1 ≥
          (qy.first.second.first.nowStable () ()).get!.1) := by
  obtain ⟨hqv, -⟩ :=
      queryMCEPAt wf pcall0 cparams crypto codec st id evt qy h1 h2 hci
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hcq, -⟩ := hqv
  obtain ⟨qlow, -, -, qck0, -, -, -, qnow, -⟩ := hcq
  leaf_norm at qlow qnow
  have qck : ∀ (num : SeqNum) (cert : Runtime.Message),
      qy.first.second.first.checkCheckpoint num cert () =
        ((mpc pcall0 codec).ckcheck
          st.extra.first.second.first.priv num cert).map
          (AbstractCore.heldOrEmpty
            (CoreView.mergeNode st.nodes[id]!.get!.first.second) num) := qck0
  have hcand : ∀ (P : Bool) (num : SeqNum) (cert : Runtime.Message),
      let s : Option (SeqNum × Runtime.Message × Runtime.Message) :=
        if P && decide (num > qy.first.second.first.low ()) then
          (if (qy.first.second.first.checkCheckpoint num cert ()).isSome &&
              decide ((qy.first.second.first.checkCheckpoint num cert ()).get!.size > 0) then
            some (num, cert,
                (qy.first.second.first.checkCheckpoint num cert ()).get!) else none)
        else none
      s.isSome = true → s.get!.1 > st.nodes[id]!.get!.first.second.first.ledger.low ∧
        (mpc pcall0 codec).ckcheck
          st.extra.first.second.first.priv s.get!.1 s.get!.2.1 = some s.get!.2.2 := by
    intro P num cert s hs
    simp only [s] at hs ⊢
    split at hs
    next hc =>
      split at hs
      next hc2 =>
        simp only [hc, hc2, ↓reduceIte, Option.get!_some]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨by rw [← qlow]; exact hc.2, ?_⟩
        have hq := qck num cert
        cases hcc : qy.first.second.first.checkCheckpoint num cert () with
        | none => simp [hcc] at hc2
        | some v =>
          rw [hcc] at hq hc2
          simp only [Option.get!_some]
          cases hc3 : (mpc pcall0 codec).ckcheck
              st.extra.first.second.first.priv num cert with
          | none => rw [hc3] at hq; simp at hq
          | some c =>
            rw [hc3] at hq
            simp only [Option.map_some, Option.some.injEq,
              AbstractCore.heldOrEmpty] at hq
            split at hq
            · rw [hq]
            · subst hq
              simp at hc2
      · simp at hs
    · simp at hs
  have hstab1 : (match
      evt with | .timeout _ =>
                  none | _ => qy.first.second.first.nowStable () ()).isSome = true →
      (match evt with | .timeout _ =>
                         none | _ => qy.first.second.first.nowStable () ()).get!.1 >
        st.nodes[id]!.get!.first.second.first.ledger.low ∧
      (mpc pcall0 codec).ckcheck
        st.extra.first.second.first.priv
        (match evt with | .timeout _ =>
                           none | _ => qy.first.second.first.nowStable () ()).get!.1
        (match
          evt with | .timeout _ =>
                      none | _ => qy.first.second.first.nowStable () ()).get!.2.1 =
          some
            (match
              evt with | .timeout _ =>
                          none | _ => qy.first.second.first.nowStable ()
                                       ()).get!.2.2 := by
    intro hs
    have hn := qnow.1
    cases evt with
    | timeout _ => simp at hs
    | message _ _ => exact (hn hs).2
    | _ => exact (hn hs).2
  refine ⟨fun hs => ?_, fun ⟨hnt, hns⟩ => ?_⟩
  · have key : (stepStable codec evt qy chk).isSome = true →
        (stepStable codec evt qy chk).get!.1 >
          st.nodes[id]!.get!.first.second.first.ledger.low ∧
        (mpc pcall0 codec).ckcheck
          st.extra.first.second.first.priv
          (stepStable codec evt qy chk).get!.1 (stepStable codec evt qy chk).get!.2.1 =
            some (stepStable codec evt qy chk).get!.2.2 := by
      unfold stepStable ReplicatedLogServiceImplementation.stableOf
      refine @higherStableGood (fun s => s.isSome = true →
        s.get!.1 > st.nodes[id]!.get!.first.second.first.ledger.low ∧
        (mpc pcall0 codec).ckcheck
          st.extra.first.second.first.priv s.get!.1 s.get!.2.1 =
          some s.get!.2.2) _ _ ?_ ?_
      · refine @higherStableGood (fun s => s.isSome = true →
          s.get!.1 > st.nodes[id]!.get!.first.second.first.ledger.low ∧
          (mpc pcall0 codec).ckcheck
            st.extra.first.second.first.priv s.get!.1 s.get!.2.1 =
            some s.get!.2.2) _ _ hstab1 ?_
        exact hcand _ _ _
      · exact hcand _ _ _
    exact ⟨hs, key hs⟩
  · have gen : ∀ a b c : Option (SeqNum × Runtime.Message × Runtime.Message),
        a.isSome = true →
        (ReplicatedLogServiceImplementation.higherStable
          (ReplicatedLogServiceImplementation.higherStable a b) c).isSome =
            true ∧
        (ReplicatedLogServiceImplementation.higherStable
          (ReplicatedLogServiceImplementation.higherStable a b)
            c).get!.1 ≥ a.get!.1 := by
      intro a b c ha
      obtain ⟨a1, a2⟩ := higherStableGe a b ha
      obtain ⟨b1, b2⟩ := higherStableGe _ c a1
      exact ⟨b1, le_trans a2 b2⟩
    unfold stepStable ReplicatedLogServiceImplementation.stableOf
    refine (fun hh => ⟨hh.1, le_trans ?_ hh.2⟩) (gen _ _ _ ?_)
    all_goals
      cases evt with
      | timeout _ => exact absurd trivial hnt
      | _ => first | exact hns | exact le_refl _

theorem stable_is_cast {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : StepStabilizes wf pcall0 codec st id evt qy chk)
    (hci : CoreInvar codec st := by core_invar) :
    let s := (stepStable codec evt qy chk).get!
    (s.1, (CheckpointCodec.decodeState s.2.2).cnts,
      (CheckpointCodec.decodeState s.2.2).snapshot) ∈ checkpointsOf st := by
  obtain ⟨hqv, -⟩ :=
      queryMCEPAt wf pcall0 cparams crypto codec st id evt qy h1 h2 hci
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hcq, -⟩ := hqv
  obtain ⟨-, -, -, -, -, -, -, -, hsec, -⟩ := hcq
  obtain ⟨-, hgt, hck⟩ := h3
  intro s
  rw [AbstractCore.ckcheckSecure_iff] at hsec
  have hs := hsec _ _ _ hck
  have hne : ¬ (stepStable codec evt qy chk).get!.1 = 0 := by
    intro h0; rw [h0] at hgt; exact Nat.not_lt_zero _ hgt
  simp only [hne, ↓reduceIte] at hs
  obtain ⟨hm, h, -, -, hh, heq⟩ := hs
  refine ⟨s.1, h, hm, ?_, ?_⟩
  · have e : (st.extra.first.second.first.ckcast s.1).get! =
        Dafny.IMap.get (mSt st).extra.ckcast s.1 hm :=
      (Option.get_eq_get!' ((mSt st).extra.ckcast s.1) hm).symm
    rw [e]; exact hh
  · have e : (st.extra.first.second.first.ckcast s.1).get!.get! h = s.2.2 := by
      rw [← heq]
      have e1 : (st.extra.first.second.first.ckcast s.1).get! =
          Dafny.IMap.get (mSt st).extra.ckcast s.1 hm :=
        (Option.get_eq_get!' ((mSt st).extra.ckcast s.1) hm).symm
      rw [e1]
      unfold Dafny.Map.get!
      rw [Dafny.Map.get_eq_get? _ _ hh]; rfl
    simp only [e]

theorem countersLosslessAux (cnts : List ExecutionLedger.Counter)
    (rest : Codec.BytesT) :
    CheckpointCodec.decodeCounters (CheckpointCodec.encodeCounters cnts ++ rest)
      cnts.length = (cnts, rest) := by
  induction cnts with
  | nil =>
    rw [CheckpointCodec.encodeCounters]; simp [CheckpointCodec.decodeCounters]
  | cons c cs ih =>
    rw [CheckpointCodec.encodeCounters]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero,
      List.drop_succ_cons, List.drop_zero, ByteArray.append_assoc,
        CheckpointCodec.decodeCounters,
      LogMultiviewImplementation.decodeNat_encodeNat_append, ih]
    rfl

theorem ckStateInvertibleAux (s : CheckpointCodec.State) :
    CheckpointCodec.decodeState (CheckpointCodec.encodeState s) = s := by
  unfold CheckpointCodec.encodeState CheckpointCodec.decodeState
  simp only [ByteArray.append_assoc,
    LogMultiviewImplementation.decodeNat_encodeNat_append, countersLosslessAux]

theorem checkpoints_next {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : CastsBelow st)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    match tr.base, qy with
    | .local_ dest ctx _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let c := stepCast wf codec st dest evt q ctx.checkRequest (ctx.snapshot ())
      (∀ n : SeqNum, Dafny.IMap.Mem st'.extra.first.second.first.ckcast n) ∧
      checkpointsOf st' =
          checkpointsOf st ∪ (if c.isSome = true then {c.get!} else ∅) ∧
      (∀ (n : SeqNum) (h : NodeID), h ∈ (st'.extra.first.second.first.ckcast n).get! →
        h ∈ (st.extra.first.second.first.ckcast n).get! ∨
          (c.isSome = true ∧ h = dest ∧ n = c.get!.1))
    | _, _ => True := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
    simp only at h1 ⊢
    set tr : Transition P1 P2 P4 Nonce := ⟨.local_ dest ctx l, abs⟩ with htr
    have hb : tr.base = .local_ dest ctx l := rfl
    obtain ⟨-, hEx2, -⟩ :=
      childStepLocalAux wf pcall0 cparams crypto codec st tr
        (some q) dest ctx l hb hcore
    have hmb := mtrBase wf pcall0 cparams crypto codec st tr q dest ctx l hb h1
    obtain ⟨⟨-, hlm, -⟩, hs, hg⟩ := nodes_honest_m st
    have hcm : dest < (mSt st).nodes.length ∧
        (mSt st).nodes[dest]!.isSome = true :=
      ⟨by rw [hlm]; exact h1.1, by rw [(hs dest h1.1).2.1]; exact h1.2⟩
    have hck' : (nextState wf pcall0 cparams crypto codec st tr
        (some q)).extra.first.second.first.ckcast =
        AbstractCore.nextCkcast (mpc pcall0 codec)
          crypto (coreCodec codec)
          (mSt st) (mTr wf pcall0 cparams crypto codec st tr (some q)) := by
      rw [show (nextState wf pcall0 cparams crypto codec st tr
        (some q)).extra.first.second.first.ckcast = (mergeX (nextState wf pcall0 cparams crypto
          codec st tr (some q)).extra.first.second).ckcast from rfl, hEx2]
      unfold AbstractCore.nextBase; simp
          only [hmb, honestNode_iff_guard, hcm, and_self,
                                                                 not_true_eq_false, ↓reduceIte]
    have hck2 : ∀ n, (nextState wf pcall0 cparams crypto codec st tr
        (some q)).extra.first.second.first.ckcast n = some (if
              (AbstractCore.castAt (mSt st).extra.params
              (mSt st).extra.params.issuers (mSt st).nodes[dest]!.get!
                (mTr wf pcall0 cparams crypto codec st tr (some q))).isSome
              = true ∧
            (AbstractCore.castAt (mSt st).extra.params
              (mSt st).extra.params.issuers (mSt st).nodes[dest]!.get!
                (mTr wf pcall0 cparams crypto codec st tr (some q))).get!.1
              = n then
          (st.extra.first.second.first.ckcast n).get!.insert dest
            (AbstractCore.castAt (mSt st).extra.params
              (mSt st).extra.params.issuers (mSt st).nodes[dest]!.get!
                (mTr wf pcall0 cparams crypto codec st tr (some q))).get!.2
          else (st.extra.first.second.first.ckcast n).get!) := by
      intro n
      rw [hck']
      unfold AbstractCore.nextCkcast
      simp only [hmb, Dafny.IMap.ofPred, ↓reduceIte]
      have hm : Dafny.IMap.Mem (mSt st).extra.ckcast n := h3.1 n
      have e : Dafny.IMap.get (mSt st).extra.ckcast n hm =
          (st.extra.first.second.first.ckcast n).get! :=
        Option.get_eq_get!' ((mSt st).extra.ckcast n) hm
      simp only [hm, ↓reduceDIte, e]
      rcases AbstractCore.castAt (mSt st).extra.params
          (mSt st).extra.params.issuers (mSt st).nodes[dest]!.get!
            (mTr wf pcall0 cparams crypto codec st tr (some q)) with _ | cv
      · simp
      · simp
    have hnode :
        (mSt st).nodes[dest]!.get! = CoreView.mergeNode st.nodes[dest]!.get!.first.second :=
        (hg dest h1).2.1
    have hcast : (∀ t, l ≠ .timeout t) →
        AbstractCore.castAt (mSt st).extra.params (mSt st).extra.params.issuers
          (mSt st).nodes[dest]!.get!
            (mTr wf pcall0 cparams crypto codec st tr (some q)) =
        (if ExecutionLedger.reaches st.nodes[dest]!.get!.first.second.first.ledger
              (stepLedger0 wf codec st dest
                  (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx.checkRequest)
              (period st) = true ∧
            (stepLedger0 wf codec st dest
                (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx.checkRequest).exec >
            (stepLedger0 wf codec st dest
                (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx.checkRequest).low then
          some ((stepLedger0 wf codec st dest
            (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx.checkRequest).exec,
            CheckpointCodec.encodeState
              { cnts := ExecutionLedger.counters
                  (stepLedger0 wf codec st dest
                      (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx.checkRequest)
                  (issuers st),
                snapshot := ctx.snapshot () })
        else none) := by
      intro hl
      have hcx : cCtx wf crypto codec tr q =
          ReplicatedLogServiceImplementation.contextHelper wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) (qv q) ctx := by
            simp only [cCtx, hb]
      unfold AbstractCore.castAt
      rw [hmb, hnode, hcx]
      cases l with
      | timeout t => exact absurd rfl (hl t)
      | interrupt => rfl
      | message c0 s0 m0 p0 =>
        simp only
        split
        next ht => exfalso; revert ht; split <;> simp
        · rfl
    have hR : (AbstractCore.castAt (mSt st).extra.params
          (mSt st).extra.params.issuers (mSt st).nodes[dest]!.get!
            (mTr wf pcall0 cparams crypto codec st tr (some q)) = none ∧
        stepCast wf codec st dest (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx.checkRequest
          (ctx.snapshot ()) = none) ∨
        ∃ x, stepCast wf codec st dest (EnumeratedNetwork.transitionEvent crypto tr.base)
          q ctx.checkRequest (ctx.snapshot ()) = some x ∧
          AbstractCore.castAt (mSt st).extra.params (mSt st).extra.params.issuers
            (mSt st).nodes[dest]!.get!
              (mTr wf pcall0 cparams crypto codec st tr (some q)) =
            some
              (x.1, CheckpointCodec.encodeState
                { cnts := x.2.1, snapshot := x.2.2 }) ∧
          x.1 > st.nodes[dest]!.get!.first.second.first.ledger.exec := by
      by_cases hl : ∃ t, l = .timeout t
      · obtain ⟨t, rfl⟩ := hl
        left
        refine ⟨?_, ?_⟩
        · unfold AbstractCore.castAt; rw [hmb]
        · unfold stepCast; simp [hb, EnumeratedNetwork.transitionEvent]
      · have hl' : ∀ t, l ≠ .timeout t := fun t h => hl ⟨t, h⟩
        rw [hcast hl']
        have hnt :
            stepCast wf codec st dest (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx.checkRequest
            (ctx.snapshot ()) =
            (if ExecutionLedger.reaches st.nodes[dest]!.get!.first.second.first.ledger
                (stepLedger0 wf codec st dest
                    (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx.checkRequest)
                (period st) = true ∧
              (stepLedger0 wf codec st dest
                  (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx.checkRequest).exec >
              (stepLedger0 wf codec st dest
                  (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx.checkRequest).low then
            some ((stepLedger0 wf codec st dest
              (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx.checkRequest).exec,
              ExecutionLedger.counters
                (stepLedger0 wf codec st dest
                    (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx.checkRequest)
                (issuers st), ctx.snapshot ())
            else none) := by
          unfold stepCast
          cases l with
          | timeout t => exact absurd rfl (hl' t)
          | _ => simp [hb, EnumeratedNetwork.transitionEvent]
        rw [hnt]
        split
        next hc =>
          right
          refine ⟨_, rfl, rfl, ?_⟩
          have := hc.1
          simp only [ExecutionLedger.reaches, Bool.and_eq_true,
              decide_eq_true_eq] at this
          exact this.1.2
        · left; exact ⟨rfl, rfl⟩
    rw [hb] at hR
    have hmem := h3.1
    have hbelow := h3.2
    generalize AbstractCore.castAt (mSt st).extra.params
      (mSt st).extra.params.issuers (mSt st).nodes[dest]!.get!
        (mTr wf pcall0 cparams crypto codec st tr (some q)) = cc
      at hR hck2
    generalize stepCast wf codec st dest (EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx l)) q ctx.checkRequest (ctx.snapshot ()) = c at hR ⊢
    have hck3 : ∀ n, ((nextState wf pcall0 cparams crypto codec st tr
        (some q)).extra.first.second.first.ckcast
        n).get! = (if cc.isSome = true ∧ cc.get!.1 = n then
          (st.extra.first.second.first.ckcast n).get!.insert dest cc.get!.2 else
            (st.extra.first.second.first.ckcast n).get!) := by
      intro n; rw [hck2 n]; rfl
    have hM :
        ∀ n, Dafny.IMap.Mem (nextState wf pcall0 cparams crypto codec st tr
        (some q)).extra.first.second.first.ckcast n := by
      intro n; unfold Dafny.IMap.Mem; rw [hck2 n]; rfl
    generalize (nextState wf pcall0 cparams crypto codec st tr (some q)) =
        st' at hM hck3 ⊢
    rcases hR with ⟨hcc, hc⟩ | ⟨x, hc, hcc, hx⟩
    · subst hcc hc
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]
          at hck3 ⊢
      refine ⟨hM, ?_, fun n h hh => Or.inl (by rw [← hck3 n]; exact hh)⟩
      ext y
      simp only [checkpointsOf, Set.mem_ofPred_eq, Set.union_empty, hck3]
      constructor
      · rintro ⟨num, h, -, hh, rfl⟩; exact ⟨num, h, hmem num, hh, rfl⟩
      · rintro ⟨num, h, -, hh, rfl⟩; exact ⟨num, h, hM num, hh, rfl⟩
    · subst hcc hc
      have hnd : dest ∉ (st.extra.first.second.first.ckcast x.1).get! := by
        intro hin
        have := hbelow x.1 dest ⟨h1.1, h1.2, hin⟩
        exact absurd hx (Nat.not_lt.mpr this)
      simp only [Option.isSome_some, true_and, Option.get!_some, ↓reduceIte]
          at hck3 ⊢
      refine ⟨hM, ?_, fun n h hh => ?_⟩
      · ext y
        simp only [checkpointsOf, Set.mem_union, Set.mem_ofPred_eq,
            Set.mem_singleton_iff]
        constructor
        · rintro ⟨num, h, -, hh, rfl⟩
          rw [hck3 num] at hh ⊢
          by_cases hn : x.1 = num
          · subst hn
            simp only [↓reduceIte, Dafny.Map.mem_insert] at hh ⊢
            by_cases hd : h = dest
            · subst hd
              right
              simp only [Dafny.Map.get!_insert, ↓reduceIte,
                  ckStateInvertibleAux]
            · left
              simp only [Dafny.Map.get!_insert, hd, ↓reduceIte]
              exact ⟨x.1, h, hmem x.1, hh.resolve_left hd, rfl⟩
          · simp only [hn, ↓reduceIte] at hh ⊢
            exact Or.inl ⟨num, h, hmem num, hh, rfl⟩
        · rintro (⟨num, h, -, hh, rfl⟩ | hy)
          · refine ⟨num, h, hM num, ?_, ?_⟩
            · rw [hck3 num]
              split
              · rw [Dafny.Map.mem_insert]; exact Or.inr hh
              · exact hh
            · rw [hck3 num]
              split
              next hn =>
                have hd : h ≠ dest := by
                  intro hd; subst hd; rw [hn] at hnd; exact hnd hh
                simp only [Dafny.Map.get!_insert, hd, ↓reduceIte]
              · rfl
          · rw [hy]
            refine ⟨x.1, dest, hM x.1, ?_, ?_⟩
            · rw [hck3 x.1]; simp
            · rw [hck3 x.1]
              simp only [↓reduceIte]
              simp only [Dafny.Map.get!_insert, ↓reduceIte,
                  ckStateInvertibleAux]
      · rw [hck3 n] at hh
        split at hh
        next hn =>
          rw [Dafny.Map.mem_insert] at hh
          rcases hh with hh | hh
          · exact Or.inr ⟨hh, hn.symm⟩
          · exact Or.inl hh
        · exact Or.inl hh

theorem ck_state_invertible (s : CheckpointCodec.State) :
    CheckpointCodec.decodeState (CheckpointCodec.encodeState s) = s :=
  ckStateInvertibleAux s

theorem payCertUnpacksAux (ecert : ViewProof)
    (num : SeqNum) (cert : Runtime.Message) : RuntimeLibrary.unpackPair
      (ReplicatedLogServiceImplementation.payCert ecert num cert) =
      some (ecert, ReplicatedLogServiceImplementation.ckBytes num cert) ∧
    ReplicatedLogServiceImplementation.unpackCK
      (ReplicatedLogServiceImplementation.ckBytes num cert) = (num, cert) := by
  refine ⟨?_, ?_⟩
  · unfold ReplicatedLogServiceImplementation.payCert RuntimeLibrary.packPair
      RuntimeLibrary.unpackPair
    simp only [ByteArray.append_assoc,
        LogMultiviewImplementation.decodeNat_encodeNat_append]
    simp
  · unfold ReplicatedLogServiceImplementation.unpackCK
        ReplicatedLogServiceImplementation.ckBytes
    exact LogMultiviewImplementation.decodeNat_encodeNat_append num cert

theorem mergeWithin_packed (merge : EpochMultiviewAPI.MergeQ) (w : SeqNum)
    (epoch : Nat) (ecert : ViewProof) (num : SeqNum)
    (cert : Runtime.Message) (h : (merge epoch ecert).isSome = true) :
    ReplicatedLogServiceImplementation.mergeWithin merge w epoch
        (ReplicatedLogServiceImplementation.payCert ecert num cert) =
      some { (merge epoch ecert).get! with limit := num + w } := by
  obtain ⟨hp, hk⟩ := payCertUnpacksAux ecert num cert
  unfold ReplicatedLogServiceImplementation.mergeWithin
  simp only [hp, hk]
  cases hm : merge epoch ecert with
  | none => simp [hm] at h
  | some md => rfl

theorem payCert_unpacks (ecert : ViewProof)
    (num : SeqNum) (cert : Runtime.Message) : RuntimeLibrary.unpackPair
      (ReplicatedLogServiceImplementation.payCert ecert num cert) =
      some (ecert, ReplicatedLogServiceImplementation.ckBytes num cert) ∧
    ReplicatedLogServiceImplementation.unpackCK
      (ReplicatedLogServiceImplementation.ckBytes num cert) = (num, cert) :=
  payCertUnpacksAux ecert num cert

theorem castCovers_of {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : CastCoversJ st) : CastCovers (lSt st) (eSt st) := by
  obtain ⟨⟨hl, -, -⟩, hs, hg⟩ := nodes_honest st
  rintro e i ⟨hi, his, hin⟩
  rw [hl] at hi
  rw [(hs i hi).1] at his
  rw [(hg i ⟨hi, his⟩).1]
  exact h e i ⟨hi, his, hin⟩

theorem honestPartMap {N : Type} (nodes : List (Option N)) :
    honestPart nodes = nodes.map (·.isSome) := by
  apply List.ext_getElem
  · simp [honestPart]
  · intro i h1 h2
    simp [honestPart, List.getElem_map]

theorem honestPart_of {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    honestPart (lSt st).nodes = honestPart st.nodes ∧
    honestPart (eSt st).nodes = honestPart st.nodes := by
  obtain ⟨⟨hl, -, he⟩, hs, -⟩ := nodes_honest st
  simp only [honestPartMap]
  constructor <;> apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    have hi : i < st.nodes.length := by simpa using h2
    have := (hs i hi).1
    simp only [List.getElem_map]
    rwa [getElem!_pos _ i (by rw [hl]; exact hi), getElem!_pos _ i hi] at this
  · simp [he]
  · intro i h1 h2
    have hi : i < st.nodes.length := by simpa using h2
    have := (hs i hi).2.2
    simp only [List.getElem_map]
    rwa [getElem!_pos _ i (by rw [he]; exact hi), getElem!_pos _ i hi] at this

theorem log_ix_clauses {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    CertAgreesFlags (lSt st) qy.first.first.checkCert ∧
    CertAdmitted (lSt st) qy.first.first.checkCert := by
  have hq := (queryLogValid wf pcall0 cparams crypto codec st id evt qy h1).1
  obtain ⟨⟨hl, -, -⟩, hs, -⟩ := nodes_honest st
  have hc : id < (lSt st).nodes.length ∧ (lSt st).nodes[id]!.isSome = true :=
    ⟨by rw [hl]; exact h2.1, by rw [(hs id h2.1).1]; exact h2.2⟩
  simp only [AbstractLog.QueryValid, ifHonest_eq_ite_get!] at hq
  rw [ite_eq_left hc] at hq
  have hcs := (hq.2.2.2.2.2.2.2).2.2.2.2.2.2.2.2.1
  refine ⟨fun num e kind cert h y ⟨hv, hh, hhs, hf⟩ => ?_,
      fun num e kind cert hv => ?_⟩
  · exact ((hcs num e kind cert hv).2.2.1 h _ y
        (honestNode_iff_get!.2 ⟨hh, hhs, rfl⟩) hf).symm
  · exact (hcs num e kind cert hv).2.2.2.2

theorem maxVotedGeAux (node : AbstractEpochs.Node) (bound e : Nat)
    (h : e ∈ node.voted ∧ e ≤ bound) :
    (AbstractEpochs.maxVotedOf node bound).isSome = true ∧
    (AbstractEpochs.maxVotedOf node bound).get! ≥ e := by
  induction bound with
  | zero =>
    have : e = 0 := by omega
    subst this
    rw [AbstractEpochs.maxVotedOf]; simp [h.1]
  | succ b ih =>
    rw [AbstractEpochs.maxVotedOf]
    by_cases hb : b + 1 ∈ node.voted
    · simp [hb]; omega
    · simp only [hb, ↓reduceIte, Nat.add_one_ne_zero, ↓reduceDIte,
          Nat.add_sub_cancel]
      have he : e ≤ b := by
        rcases Nat.lt_or_ge e (b + 1) with h' | h'
        · omega
        · have : e = b + 1 := by omega
          subst this; exact absurd h.1 hb
      exact ih ⟨h.1, he⟩

theorem ltrBase {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (q : Query)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l)
    (h2 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    (lTr wf pcall0 cparams crypto codec st tr (some q)).base =
      .local_ dest (cCtx wf crypto codec tr q).first.first
        (match (generalizing := false) l with
         | .message c s m p =>
           (match codec.dec m with
            | some (.view (.view _)) => .message c s m p
            | _ => .interrupt)
         | l => l) := by
  obtain ⟨⟨hl, -, -⟩, hs, -⟩ := nodes_honest st
  have hc1 :
      dest < (AbstractProtocol2OptionalBroadcast.state1 st).nodes.length ∧
      (AbstractProtocol2OptionalBroadcast.state1 st).nodes[dest]!.isSome =
        true := by
    simp only [AbstractProtocol2OptionalBroadcast.state1,
      AbstractProtocol2OptionalBroadcast.nodes1_length,
      AbstractProtocol2OptionalBroadcast.nodes1_getElem!]
    refine ⟨h2.1, ?_⟩
    cases h : st.nodes[dest]! with
    | none => rw [h] at h2; simp at h2
    | some n => simp
  simp only [lTr, oTr, rTr, AbstractProtocol2OptionalBroadcast.transition1,
    ProofBuilder.restrictTransition, hb, ReplicatedLogServiceImplementation.contextJ,
    viewQuery_eq]
  have hcc : cCtx wf crypto codec tr q =
      ReplicatedLogServiceImplementation.context wf codec
      (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l)) (qv q)
        ctx := by
    simp only [cCtx, hb]; rfl
  rw [hcc]
  generalize ReplicatedLogServiceImplementation.context wf codec
      (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l)) (qv q)
        ctx = C
  simp only [AbstractProtocol2OptionalBroadcast.wrapTransition, h2,
    and_self, ↓reduceIte, AbstractProtocol2OptionalBroadcast.lockstep1]
  cases l with
  | interrupt => simp only [hc1, and_self, ↓reduceIte]
  | timeout t => simp only [hc1, and_self, ↓reduceIte]
  | message c s m p =>
    simp only [AbstractProtocol2OptionalBroadcast.codec1,
      AbstractProtocol2OptionalBroadcast.decode1, SumCodec2Example.decode1]
    cases hd : codec.dec m with
    | none => simp only [hc1, and_self, ↓reduceIte]
    | some u =>
      cases u with
      | first v =>
        cases v with
        | first w => simp only [hc1, and_self, ↓reduceIte, hd]
        | second w => simp only [hc1, and_self, ↓reduceIte, hd]
      | second w => simp only [hc1, and_self, ↓reduceIte]

theorem cctxShape2Aux {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (qy : Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let c := cCtx wf crypto codec tr qy
    c.first.first.stop = ReplicatedLogServiceImplementation.stop qy.second
      (stepTop codec evt qy) (voting codec evt qy) ∧
    c.first.second.voting = voting codec evt qy ∧
    c.first.second.entered =
      (let ent := stepEnt qy (stepCheck tr)
       if ent.isSome = true then some (ent.get!.1, ent.get!.2.1) else none) ∧
    c.second.wake () = wake codec evt qy ∧
    c.second.summary = ReplicatedLogServiceImplementation.summary qy.first.first
      (mqy qy) ∧
    c.second.checkPayload = ReplicatedLogServiceImplementation.checkSummary
      qy.first.first (mqy qy) := by
  intro evt c
  cases hb : tr.base with
  | global g => rw [hb] at h1; exact h1.elim
  | local_ d ctx l =>
    have hc : c = ReplicatedLogServiceImplementation.contextHelper wf codec
        evt (qv qy) ctx := by simp only [c, cCtx, hb, evt]
    have hk : stepCheck tr = ctx.checkRequest := by simp only [stepCheck, hb]
    rw [hc, hk]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem stop_covers_voted {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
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
    (h4 : TopCovers st)
    (hci : CoreInvar codec st := by core_invar) :
    match tr.base with
    | .local_ dest _ _ =>
      let ltr := lTr wf pcall0 cparams crypto codec st tr qy
      ∀ e e' : Nat, e ∈ st.nodes[dest]!.get!.second.voted ∧ e' ≤ e →
        match ltr.base with
        | .local_ _ lctx _ => lctx.stop e' = true
        | .global _ => True
    | .global _ => True := by
  cases hb : tr.base with
  | global g => trivial
  | local_ dest ctx l =>
    rw [hb] at h1 h3
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.1 h2
    simp only at h3 ⊢
    intro e e' ⟨he, hle⟩
    rw [ltrBase wf pcall0 cparams crypto codec st tr q dest ctx l hb h1]
    simp only
    obtain ⟨s1, -, -, -, -, -⟩ :=
        cctxShape2Aux wf crypto codec tr q (by rw [hb]; trivial)
    rw [s1]
    obtain ⟨hmc, -, hmv, -⟩ :=
        queryMCEPAt wf pcall0 cparams crypto codec st dest _ q h3 h1 hci
    have htop := hmc.2.2.2.1
    leaf_norm at htop
    obtain ⟨-, ht⟩ := h4 dest h1
    have het := ht e he
    have hst : st.nodes[dest]!.get!.first.second.second.top ≤
        stepTop codec (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
      simp only [stepTop]; rw [htop]; split <;> omega
    obtain ⟨g1, g2⟩ := maxVotedGeAux st.nodes[dest]!.get!.second
      (stepTop codec (EnumeratedNetwork.transitionEvent crypto tr.base) q)
        e ⟨he, by omega⟩
    simp only [ReplicatedLogServiceImplementation.stop, hmv, g1, Bool.true_and,
      Bool.or_eq_true, decide_eq_true_eq]
    left; omega

theorem nextFlagsSub {P1 Nonce : Type} (tr : AbstractLog.Transition P1 Nonce)
    (dest : NodeID) (ctx : LogAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (i : NodeID) (node : AbstractLog.Node) (f : SeqNum × Nat × ViewValue)
    (hb : tr.base = .local_ dest ctx l)
    (h : f ∈ AbstractLog.nextFlags tr i node) :
    f ∈ node.flags ∨ (i = dest ∧ ¬ ctx.stop f.2.1 = true) := by
  unfold AbstractLog.nextFlags at h
  rw [hb] at h
  revert h
  split
  next heq =>
    simp only [EnumeratedNetwork.Transition.local_.injEq] at heq
    obtain ⟨rfl, rfl, -⟩ := heq
    split
    next hid =>
      intro hnf
      rcases hnf with hnf | ⟨-, hns⟩
      · exact Or.inl hnf
      · exact Or.inr ⟨hid, hns⟩
    · exact Or.inl
  · exact Or.inl

theorem cCtx_shape2 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (qy : Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let c := cCtx wf crypto codec tr qy
    c.first.first.stop = ReplicatedLogServiceImplementation.stop qy.second
      (stepTop codec evt qy) (voting codec evt qy) ∧
    c.first.second.voting = voting codec evt qy ∧
    c.first.second.entered =
      (let ent := stepEnt qy (stepCheck tr)
       if ent.isSome = true then some (ent.get!.1, ent.get!.2.1) else none) ∧
    c.second.wake () = wake codec evt qy ∧
    c.second.summary = ReplicatedLogServiceImplementation.summary qy.first.first
      (mqy qy) ∧
    c.second.checkPayload = ReplicatedLogServiceImplementation.checkSummary
      qy.first.first (mqy qy) :=
  cctxShape2Aux wf crypto codec tr qy h1

theorem epochCodec_is {M : Type} (codec : Codec.Bytes (Message M))
    (m : Runtime.Message) :
    ((epochCodec codec).dec m).isSome = true ↔ IsEPMsg codec m := by
  simp only [epochCodec, AbstractProtocol2OptionalBroadcast.codec2,
    AbstractProtocol2OptionalBroadcast.decode2,
    SumCodec2Example.decode2, IsEPMsg]
  cases codec.dec m with
  | none => simp
  | some u =>
    cases u with
    | first v => cases v <;> simp
    | second v => simp

theorem logCodec_dec {M : Type} (codec : Codec.Bytes (Message M))
    (m : Runtime.Message) :
    (logCodec codec).dec m = (match codec.dec m with
      | some (.view (.view y)) => some y | _ => none) := by
  simp only [logCodec, AbstractProtocol2OptionalBroadcast.codec1,
    AbstractProtocol2OptionalBroadcast.decode1, SumCodec2Example.decode1]
  cases codec.dec m with
  | none => rfl
  | some u => rcases u with (y | y) | y <;> rfl

theorem coreCodec_dec {M : Type} (codec : Codec.Bytes (Message M))
    (m : Runtime.Message) :
    (coreCodec codec).dec m = (match codec.dec m with
      | some (.view (.client y)) => some y
      | _ => none) := by
  simp only [coreCodec,
    AbstractProtocol2OptionalBroadcast.codec1,
    AbstractProtocol2OptionalBroadcast.codec2,
    AbstractProtocol2OptionalBroadcast.decode1,
    AbstractProtocol2OptionalBroadcast.decode2, SumCodec2Example.decode1,
    SumCodec2Example.decode2]
  cases codec.dec m with
  | none => rfl
  | some u => rcases u with (y | y) | y <;> rfl

theorem epochCodec_dec {M : Type} (codec : Codec.Bytes (Message M))
    (m : Runtime.Message) :
    (epochCodec codec).dec m = (match codec.dec m with
      | some (.client y) => some y | _ => none) := by
  simp only [epochCodec, AbstractProtocol2OptionalBroadcast.codec2,
    AbstractProtocol2OptionalBroadcast.decode2, SumCodec2Example.decode2]
  cases codec.dec m with
  | none => rfl
  | some u => rcases u with (y | y) | y <;> rfl

theorem etrBase {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (q : Query)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l)
    (h2 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    (eTr wf pcall0 cparams crypto codec st tr (some q)).base =
      .local_ dest (cCtx wf crypto codec tr q).second
        (match (generalizing := false) l with
         | .message c s m p =>
           (match codec.dec m with
            | some (.client _) => .message c s m p
            | _ => .interrupt)
         | l => l) := by
  have hcc : cCtx wf crypto codec tr q =
      ReplicatedLogServiceImplementation.context wf codec
      (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l)) (qv q)
        ctx := by
    simp only [cCtx, hb]; rfl
  simp only [eTr, rTr, AbstractProtocol2OptionalBroadcast.transition2,
    ProofBuilder.restrictTransition, hb, ReplicatedLogServiceImplementation.contextJ,
    viewQuery_eq]
  rw [hcc]
  generalize ReplicatedLogServiceImplementation.context wf codec
      (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l)) (qv q)
        ctx = C
  simp only [AbstractProtocol2OptionalBroadcast.wrapTransition, h2,
    and_self, ↓reduceIte, AbstractProtocol2OptionalBroadcast.lockstep2]
  cases l with
  | interrupt => rfl
  | timeout t => rfl
  | message c s m p =>
    simp only
    cases hd : codec.dec m with
    | none => rfl
    | some u => cases u <;> rfl

theorem queryNowVote {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (cp : EpochMultiviewAPI.CheckPayloadAtQ) :
    (∀ msg sigs, evt = .message msg sigs →
      qy.second.nowVote cp = if ((epochCodec codec).dec msg).isSome = true then
        (pcall0.second (epochCodec codec)).amplifies st.extra.second.priv cp id
            msg sigs else none) ∧
    ((∀ msg sigs, evt ≠ .message msg sigs) → qy.second.nowVote cp = none) := by
  obtain ⟨-, -, he⟩ :=
      queryLogValid wf pcall0 cparams crypto codec st id evt qy h1
  obtain ⟨⟨-, -, hle⟩, hs, -⟩ := nodes_honest st
  have hce : id < (eSt st).nodes.length ∧ (eSt st).nodes[id]!.isSome = true :=
    ⟨by rw [hle]; exact h2.1, by rw [(hs id h2.1).2.2]; exact h2.2⟩
  simp only [AbstractEpochs.QueryValid, ifHonest_eq_ite_get!] at he
  rw [ite_eq_left hce] at he
  have hv := he.2.2.2.2.2.2.2.1 cp
  refine ⟨fun msg sigs hevt => ?_, fun hne => ?_⟩
  · subst hevt; exact hv
  · rw [hv]
    cases evt with
    | message msg sigs => exact absurd rfl (hne msg sigs)
    | _ => rfl

theorem nextVotedIs {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (q : Query)
    (id : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ id ctx l)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
          wf).Qyp crypto codec pcall0) st
          id (EnumeratedNetwork.transitionEvent crypto tr.base) q) :
    AbstractEpochs.nextVoted (pcall0.second (epochCodec codec)) crypto
      (epochCodec codec) (eSt st).extra.priv st.nodes[id]!.get!.second
        (eTr wf pcall0 cparams crypto codec st tr (some q))
      = st.nodes[id]!.get!.second.voted ∪
        (if (voting codec (EnumeratedNetwork.transitionEvent crypto tr.base) q).isSome =
            true then
          {(voting codec (EnumeratedNetwork.transitionEvent crypto tr.base) q).get!} else
            ∅) := by
  have het := etrBase wf pcall0 cparams crypto codec st tr q id ctx l hb h1
  obtain ⟨-, -, -, hw, -, hcp⟩ :=
      cctxShape2Aux wf crypto codec tr q (by rw [hb]; trivial)
  have hnv := queryNowVote wf pcall0 cparams crypto codec st id _ q h3 h1
    (ReplicatedLogServiceImplementation.checkSummary q.first.first
        (mqy q))
  unfold AbstractEpochs.nextVoted AbstractEpochs.InterruptWakeOk
  rw [het]
  simp only [hw, hcp]
  rw [hb] at hnv hw ⊢
  generalize (cCtx wf crypto codec tr q).second = C at hw
  have hEP : (eSt st).extra.priv = st.extra.second.priv := rfl
  rw [hEP]
  generalize st.nodes[id]!.get!.second.voted = V
  cases l with
  | interrupt =>
    have h0 := hnv.2 (by intro m s h; simp [EnumeratedNetwork.transitionEvent] at h)
    simp only [EnumeratedNetwork.transitionEvent] at h0 hw ⊢
    unfold voting
    simp only [ReplicatedLogServiceImplementation.epochMessage, h0, hw]
    cases hw' : wake codec Runtime.Event.interrupt q with
    | none => simp
    | some w =>
      by_cases hm : w ∈ V
      · simp [hm]
      · simp [hm]
  | timeout t =>
    have h0 := hnv.2 (by intro m s h; simp [EnumeratedNetwork.transitionEvent] at h)
    simp only [EnumeratedNetwork.transitionEvent] at h0 hw ⊢
    unfold voting wake
    simp [ReplicatedLogServiceImplementation.epochMessage, h0]
  | message c s m p =>
    have h0 := hnv.1 m (EnumeratedNetwork.signMessages crypto p s)
        (by simp [EnumeratedNetwork.transitionEvent])
    simp only [EnumeratedNetwork.transitionEvent] at h0 hw ⊢
    have hed : ∀ x, codec.dec m = some x → ((epochCodec codec).dec m) =
        (match x with | .client y => some y | _ => none) := by
      intro x hx
      simp only [epochCodec, AbstractProtocol2OptionalBroadcast.codec2,
        AbstractProtocol2OptionalBroadcast.decode2,
          SumCodec2Example.decode2, hx]
      cases x <;> rfl
    unfold voting
    have hcases : codec.dec m = none ∨ (∃ v, codec.dec m = some (.view v)) ∨
        (∃ x, codec.dec m = some (.client x)) := by
      cases codec.dec m with
      | none => exact Or.inl rfl
      | some u => cases u with
        | first v => exact Or.inr (Or.inl ⟨v, rfl⟩)
        | second x => exact Or.inr (Or.inr ⟨x, rfl⟩)
    rcases hcases with hd | ⟨v, hd⟩ | ⟨x, hd⟩
    · have he0 : (epochCodec codec).dec m = none := by
        simp only [epochCodec, AbstractProtocol2OptionalBroadcast.codec2,
          AbstractProtocol2OptionalBroadcast.decode2,
            SumCodec2Example.decode2, hd]
      simp only [he0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h0
      simp only [ReplicatedLogServiceImplementation.epochMessage, hd, h0, hw]
      cases hw' :
          wake codec (Runtime.Event.message m (EnumeratedNetwork.signMessages crypto p s))
          q with
      | none => simp
      | some w =>
        by_cases hm : w ∈ V
        · simp [hm]
        · simp [hm]
    · have he0 := hed _ hd
      simp only at he0
      simp only [he0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h0
      simp only [ReplicatedLogServiceImplementation.epochMessage, hd, h0, hw]
      cases hw' :
          wake codec (Runtime.Event.message m (EnumeratedNetwork.signMessages crypto p s))
          q with
      | none => simp
      | some w =>
        by_cases hm : w ∈ V
        · simp [hm]
        · simp [hm]
    · have he0 := hed _ hd
      simp only at he0
      simp only [he0, Option.isSome_some, ↓reduceIte] at h0
      simp only [ReplicatedLogServiceImplementation.epochMessage, hd, h0, he0]
      cases ha :
          (pcall0.second (epochCodec codec)).amplifies st.extra.second.priv
          (ReplicatedLogServiceImplementation.checkSummary q.first.first
              (mqy q)) id m
          (EnumeratedNetwork.signMessages crypto p s) with
      | none => simp
      | some a => simp

theorem ep_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
      | _, _ => False) :
    match tr.base, qy with
    | .local_ id _ _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let voting := ReplicatedLogServiceRestriction.voting codec evt q
      let voted := st.nodes[id]!.get!.second.voted
      let voted' := voted ∪ (if voting.isSome = true then {voting.get!} else ∅)
      st'.nodes.length = st.nodes.length ∧
      (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
          st.nodes[i]!.isSome) ∧
      (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true ∧ i ≠ id →
        st'.nodes[i]!.get!.second = st.nodes[i]!.get!.second) ∧
      st'.nodes[id]!.get!.second.voted = voted' ∧
      (∀ c, c ∈ st'.nodes[id]!.get!.second.counted →
        c ∈ st.nodes[id]!.get!.second.counted ∨
          ReplicatedLogServiceImplementation.checkSummary q.first.first
            (mqy q) c.1 c.2 () = true) ∧
      ((match evt with | .timeout _ => True | _ => False) →
          voting.isNone = true) ∧
      (∀ e : Nat, st'.extra.second.cast e =
        if e ∈ voted' ∧ e ∉ voted then
          (st.extra.second.cast e).insert id
            (ReplicatedLogServiceImplementation.summary q.first.first
                (mqy q) e)
        else st.extra.second.cast e)
    | _, _ => True := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ id ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
    simp only at h1 h3 ⊢
    set tr : Transition P1 P2 P4 Nonce := ⟨.local_ id ctx l, abs⟩ with htr
    have hb : tr.base = .local_ id ctx l := rfl
    obtain ⟨-, -, hEx, hlen, hsome, hnodes⟩ :=
      childStepLocalAuxF wf pcall0 cparams crypto codec st tr
        (some q) id ctx l hb
    have het := etrBase wf pcall0 cparams crypto codec st tr q id ctx l hb h1
    obtain ⟨⟨-, -, hle⟩, hs, hg⟩ := nodes_honest st
    have hce : id < (eSt st).nodes.length ∧ (eSt st).nodes[id]!.isSome = true :=
      ⟨by rw [hle]; exact h1.1, by rw [(hs id h1.1).2.2]; exact h1.2⟩
    have hEx' :
        (nextState wf pcall0 cparams crypto codec st tr (some q)).extra.second =
        AbstractEpochs.nextExtra (pcall0.second (epochCodec codec)) crypto
          (epochCodec codec) (eSt st)
          (eTr wf pcall0 cparams crypto codec st tr (some q)) := by
      rw [hEx]; rw [AbstractEpochs.nextBase_old]; rw [het]; simp
        only [hce, not_true_eq_false, and_self, ↓reduceIte]
    have hnode : (nextState wf pcall0 cparams crypto codec st tr
        (some q)).nodes[id]!.get!.second =
        AbstractEpochs.nextNodeLocal (pcall0.second (epochCodec codec)) crypto
          (epochCodec codec)
          (eSt st) (eTr wf pcall0 cparams crypto codec st tr (some q))
            st.nodes[id]!.get!.second := by
      rw [(hnodes id h1).2.2]; unfold AbstractEpochs.nextNode; rw [het]; simp
    have hvt :=
        nextVotedIs wf pcall0 cparams crypto codec st tr q id ctx l hb h1 h3
    obtain ⟨-, -, -, -, hsum, hcp⟩ :=
        cCtx_shape2 wf crypto codec tr q (by rw [hb]; trivial)
    have hen : (eSt st).nodes[id]!.get! = st.nodes[id]!.get!.second :=
        (hg id h1).2.2
    refine ⟨hlen, hsome, fun i ⟨hi, his, hne⟩ => ?_, ?_,
      fun c hc => ?_, fun ht => ?_, fun e => ?_⟩
    · rw [(hnodes i ⟨hi, his⟩).2.2]; unfold AbstractEpochs.nextNode; rw
          [het]; simp [hne]
    · rw [hnode]; exact hvt
    · rw [hnode] at hc
      simp only [AbstractEpochs.nextNodeLocal] at hc
      unfold AbstractEpochs.nextCounted at hc
      rw [het] at hc
      simp only at hc
      revert hc
      split
      next msg sigs _ =>
        split
        next hcnt =>
          intro hc
          rcases hc with hc | hc
          · exact Or.inl hc
          · right
            rw [Set.mem_singleton_iff] at hc
            subst hc
            rw [← hcp]; exact hcnt.2
        · exact Or.inl
      · exact Or.inl
    · cases l with
      | timeout t =>
        have h0 := (queryNowVote wf pcall0 cparams crypto codec st id _ q h3 h1
          (ReplicatedLogServiceImplementation.checkSummary q.first.first
              (mqy q))).2
          (by intro m s h; simp [EnumeratedNetwork.transitionEvent] at h)
        simp only [EnumeratedNetwork.transitionEvent] at h0 ⊢
        unfold ReplicatedLogServiceRestriction.voting wake
        simp [ReplicatedLogServiceImplementation.epochMessage, h0]
      | _ => simp [EnumeratedNetwork.transitionEvent] at ht
    · rw [hEx']
      simp only [AbstractEpochs.nextExtra, AbstractEpochs.nextCast_old]
      rw [het]
      simp only [hce, and_self, not_true_eq_false, ↓reduceIte]
      rw [hen, hvt]
      split_ifs <;> rfl

theorem logKey_is_slotOf {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (h : match evt with | .message _ _ => True | _ => False) :
    match evt with
    | .message msg _ => logKey codec msg =
        ReplicatedLogServiceImplementation.slotOf codec evt
    | _ => True := by
  cases evt with
  | message msg sigs =>
    simp only [logKey, ReplicatedLogServiceImplementation.slotOf, logCodec_dec]
    cases codec.dec msg with
    | none => rfl
    | some u => rcases u with ((y | y) | y) | y <;> rfl
  | _ => trivial

theorem logNode_clauses {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    FlagsActive st.nodes[id]!.get!.first.first ∧
    SummaryCovers st.nodes[id]!.get!.first.first qy.first.first.summary ∧
    (∀ msg, (pcall0.first.first (logCodec codec)).slotx msg =
        logKey codec msg) := by
  have hq := (queryLogValid wf pcall0 cparams crypto codec st id evt qy h1).1
  obtain ⟨⟨hl, -, -⟩, hs, hg⟩ := nodes_honest st
  have hc : id < (lSt st).nodes.length ∧ (lSt st).nodes[id]!.isSome = true :=
    ⟨by rw [hl]; exact h2.1, by rw [(hs id h2.1).1]; exact h2.2⟩
  have hn : (lSt st).nodes[id]!.get! = st.nodes[id]!.get!.first.first :=
      (hg id h2).1
  simp only [AbstractLog.QueryValid, ifHonest_eq_ite_get!] at hq
  rw [ite_eq_left hc] at hq
  rw [hn] at hq
  obtain ⟨q1, q2, q3, -⟩ := hq
  refine ⟨q2, q3, fun msg => ?_⟩
  rw [q1.2.2.2.2.2.2 msg]
  rfl

theorem stepBehind_hi {M : Type} (codec : Codec.Bytes (Message M)) (evt : Event)
    (qy : Query) (h : qy.first.second.first.hi () > qy.first.second.first.progress ()) :
    stepBehind codec evt qy = true := by
  unfold stepBehind
  simp [h]

theorem stepBehind_lag {M : Type} (codec : Codec.Bytes (Message M)) (t : Time)
    (qy : Query) (h : qy.first.second.second.wm () > qy.first.second.first.low ()) :
    stepBehind codec (.timeout t) qy = true := by
  unfold stepBehind
  simp [h]

theorem cCtx_marks {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (qy : Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let c := cCtx wf crypto codec tr qy
    c.first.second.proposed =
      ReplicatedLogServiceImplementation.marks (c.first.first.proposals ())
        (ReplicatedLogServiceImplementation.slotOf codec evt)
          (stepReqat wf codec evt qy (stepCtx (M := M) tr)) ++
      ReplicatedLogServiceImplementation.extraMarks
        (ReplicatedLogServiceImplementation.slotOf codec evt)
          (stepReqat wf codec evt qy (stepCtx (M := M) tr))
          (stepExtra wf codec evt qy (stepCtx (M := M) tr)) := by
  intro evt c
  cases hb : tr.base with
  | global g => rw [hb] at h1; exact h1.elim
  | local_ d ctx l =>
    have hc : c = ReplicatedLogServiceImplementation.contextHelper wf codec
        evt (qv qy) ctx := by simp only [c, cCtx, hb, evt]
    have hk : stepCtx (M := M) tr = ctx := by simp only [stepCtx, hb]
    rw [hc, hk]
    rfl

theorem marksCons (p : LogAPI.Proposal) (props : List LogAPI.Proposal)
    (addressed : Option SeqNum) (reqat : Option (SeqNum × CoreAPI.Key)) :
    ReplicatedLogServiceImplementation.marks (p :: props) addressed reqat =
      (if some p.1 == addressed then []
       else
                                      [(p.1, if reqat.isSome && reqat.get!.1 ==
                                       p.1 then some reqat.get!.2 else none)])
                                      ++
      ReplicatedLogServiceImplementation.marks props addressed reqat := by
  rw [ReplicatedLogServiceImplementation.marks]; simp

theorem marks_cover (props : List LogAPI.Proposal) (addressed : Option SeqNum)
    (reqat : Option (SeqNum × CoreAPI.Key)) (n : SeqNum)
    (h : n ∈ AbstractLog.slotsOf props ∧ addressed ≠ some n) :
    ∃ k : Nat, k <
      (ReplicatedLogServiceImplementation.marks props addressed reqat).length ∧
      ((ReplicatedLogServiceImplementation.marks props addressed reqat)[k]!).1 =
        n := by
  obtain ⟨⟨i, hi, hin⟩, ha⟩ := h
  induction props generalizing i with
  | nil => simp at hi
  | cons p props ih =>
    rw [marksCons]
    cases i with
    | zero =>
      simp only [List.getElem!_cons_zero] at hin
      subst hin
      have hne : (some p.1 == addressed) = false := by
        simp only [beq_eq_false_iff_ne]; exact fun e => ha e.symm
      rw [hne]
      exact ⟨0, by simp, by simp⟩
    | succ i =>
      simp only [List.getElem!_cons_succ] at hin
      obtain ⟨k, hk, hkn⟩ := ih i (by simp at hi; omega) hin
      generalize (if some p.1 == addressed then []
       else
                                                 [(p.1, if reqat.isSome &&
                                                  reqat.get!.1 ==
                                                  p.1 then some
                                                            reqat.get!.2 else
                                                            none)]) = here
      refine ⟨here.length + k, by simp; omega, ?_⟩
      rw [getElem!_pos
        (here ++ ReplicatedLogServiceImplementation.marks props addressed reqat)
        (here.length + k) (by simp; omega)]
      rw [getElem!_pos
          (ReplicatedLogServiceImplementation.marks props addressed reqat) k hk]
          at hkn
      rw [List.getElem_append_right (by omega)]
      simpa using hkn

theorem marks_cover_append (a b : List (SeqNum × Option CoreAPI.Key))
    (n : SeqNum) (h : ∃ k : Nat, k < a.length ∧ (a[k]!).1 = n) :
    ∃ k : Nat, k < (a ++ b).length ∧ ((a ++ b)[k]!).1 = n := by
  obtain ⟨k, hk, he⟩ := h
  refine ⟨k, by simp; omega, ?_⟩
  rw [getElem!_pos _ k (by simp; omega), List.getElem_append_left hk,
    ← getElem!_pos a k hk]
  exact he

theorem castCovers_kept (castv : Runtime.Message) (flags flags' : Set
        (SeqNum × Nat × ViewValue))
    (e : Nat) (stop : Nat → Bool) (h1 : CastCoversAt castv flags e)
    (h2 : flags' ⊆ flags ∪ {f | ¬ stop f.2.1 = true})
    (h3 : ∀ w : Nat, w ≤ e → stop w = true) :
    CastCoversAt castv flags' e := by
  refine ⟨h1.1, fun f ⟨hf, hfe, hck⟩ => h1.2 f ⟨?_, hfe, hck⟩⟩
  rcases h2 hf with h | h
  · exact h
  · exact absurd (h3 _ hfe) h

theorem castCovers_new (castv : Runtime.Message) (flags flags' : Set
        (SeqNum × Nat × ViewValue))
    (e : Nat) (stop : Nat → Bool) (sm : SummaryCodec.Summary) (slots : Nat)
    (active retired : Set SeqNum) (h1 : castv = SummaryCodec.encode sm)
    (h2 : flags' ⊆ flags ∪ {f | ¬ stop f.2.1 = true})
    (h3 : ∀ w : Nat, w ≤ e → stop w = true)
    (h4 : ∀ f, f ∈ flags ∧ f.1 ∉ retired → f.1 ∈ active)
    (h5 : ∀ n, n ∈ retired → n < sm.ckpt)
    (h6 : ∀ n, n ∈ active → n < slots)
    (h7 : ∀ f, f ∈ flags ∧ sm.ckpt ≤ f.1 ∧ f.1 ≤ slots ∧ f.2.1 ≤ e →
      ∃ i : Nat, i < sm.entries.length ∧ (sm.entries[i]!).slot = f.1 ∧
        f.2.1 ≤ (sm.entries[i]!).epoch) :
    CastCoversAt castv flags' e := by
  have hd : SummaryCodec.decode castv =
      some sm := by rw [h1]; exact summary_invertible sm
  refine ⟨by rw [hd]; rfl, fun f ⟨hf, hfe, hck⟩ => ?_⟩
  rw [hd] at hck ⊢
  simp only [Option.get!_some] at hck ⊢
  have hff : f ∈ flags := by
    rcases h2 hf with h | h
    · exact h
    · exact absurd (h3 _ hfe) h
  have hnr : f.1 ∉ retired := fun hr => absurd (h5 _ hr) (Nat.not_lt.mpr hck)
  have := h6 _ (h4 f ⟨hff, hnr⟩)
  exact h7 f ⟨hff, hck, Nat.le_of_lt this, hfe⟩

theorem castCoversAtMono (castv : Runtime.Message) (flags flags' : Set
        (SeqNum × Nat × ViewValue))
    (e : Nat) (h1 : CastCoversAt castv flags e) (h2 : flags' ⊆ flags) :
    CastCoversAt castv flags' e :=
  ⟨h1.1, fun f hf => h1.2 f ⟨h2 hf.1, hf.2⟩⟩

theorem cctxTimeoutMarks {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (q : Query)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (t : Time) (hb : tr.base = .local_ dest ctx (.timeout t)) :
    (cCtx wf crypto codec tr q).first.second.proposed = [] := by
  simp only [cCtx, hb, EnumeratedNetwork.transitionEvent]
  delta ReplicatedLogServiceImplementation.contextHelper
  simp [ReplicatedLogServiceImplementation.marks,
    ReplicatedLogServiceImplementation.extraMarks]

theorem honestPartEq {N : Type} (a b : List (Option N))
    (hl : a.length = b.length)
    (hs : ∀ i, i < b.length → a[i]!.isSome = b[i]!.isSome) : honestPart a =
      honestPart b := by
  rw [honestPartMap, honestPartMap]
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.getElem_map]
    have hb : i < b.length := by simpa using h2
    have := hs i hb
    rw [getElem!_pos a i (by omega), getElem!_pos b i hb] at this
    exact this

theorem childDests {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l) :
    (∃ C L, (lTr wf pcall0 cparams crypto codec st tr qy).base =
        .local_ dest C L) ∧
    (∃ C L, (mTr wf pcall0 cparams crypto codec st tr qy).base =
        .local_ dest C L) ∧
    (∃ C L, (eTr wf pcall0 cparams crypto codec st tr qy).base =
        .local_ dest C L) := by
  obtain ⟨c, hr⟩ : ∃ c, (rTr wf pcall0 cparams crypto codec tr qy).base =
      .local_ dest c l := by
    simp only [rTr, ProofBuilder.restrictTransition, hb]; exact ⟨_, rfl⟩
  have hw :
      ∀ {C S N : Type} (ctx0 : C) (s : ProofBuilder.AbstractState S N) (c' : C)
      (l' : EnumeratedNetwork.LocalTransition Nonce),
      ∃ c'', AbstractProtocol2OptionalBroadcast.wrapTransition ctx0 s
        (.local_ dest c' l') = .local_ dest c'' l' := by
    intro C S N ctx0 s c' l'
    simp only [AbstractProtocol2OptionalBroadcast.wrapTransition]
    split <;> exact ⟨_, rfl⟩
  have hl1 : ∀ {M1 M2 C1 C2 : Type} (cd : Codec.Bytes (JoinToExample.U2 M1 M2))
      (c' : JoinToExample.X2 C1 C2) (l' : EnumeratedNetwork.LocalTransition Nonce),
      ∃ C L, AbstractProtocol2OptionalBroadcast.lockstep1 cd
        (.local_ dest c' l') = .local_ dest C L := by
    intro M1 M2 C1 C2 cd c' l'
    simp only [AbstractProtocol2OptionalBroadcast.lockstep1]
    cases l' with
    | interrupt => exact ⟨_, _, rfl⟩
    | timeout t => exact ⟨_, _, rfl⟩
    | message a b m p => simp only; split <;> exact ⟨_, _, rfl⟩
  have hl2 : ∀ {M1 M2 C1 C2 : Type} (cd : Codec.Bytes (JoinToExample.U2 M1 M2))
      (c' : JoinToExample.X2 C1 C2) (l' : EnumeratedNetwork.LocalTransition Nonce),
      ∃ C L, AbstractProtocol2OptionalBroadcast.lockstep2 cd
        (.local_ dest c' l') = .local_ dest C L := by
    intro M1 M2 C1 C2 cd c' l'
    simp only [AbstractProtocol2OptionalBroadcast.lockstep2]
    cases l' with
    | interrupt => exact ⟨_, _, rfl⟩
    | timeout t => exact ⟨_, _, rfl⟩
    | message a b m p => simp only; split <;> exact ⟨_, _, rfl⟩
  obtain ⟨c1, hc1⟩ := hw
        (cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).ctx0
        st
      c l
  obtain ⟨C1, L1, hC1⟩ := hl1 codec c1 l
  obtain ⟨c2, hc2⟩ := hw (cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M)
        (Nonce := Nonce) wf).ctx0.first
    (AbstractProtocol2OptionalBroadcast.state1 st) C1 L1
  have ho : (oTr wf pcall0 cparams crypto codec st tr qy).base =
      .local_ dest C1 L1 := by
    simp only [oTr, AbstractProtocol2OptionalBroadcast.transition1, hr, hc1,
        hC1]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, L, h⟩ :=
        hl1 (AbstractProtocol2OptionalBroadcast.codec1 codec) c2 L1
    exact ⟨C, L, by
        simp only [lTr, AbstractProtocol2OptionalBroadcast.transition1, ho, hc2,
         h]⟩
  · simp only [mTr, hb]; exact ⟨_, _, rfl⟩
  · obtain ⟨C, L, h⟩ := hl2 codec c1 l
    exact ⟨C, L, by
        simp only [eTr, AbstractProtocol2OptionalBroadcast.transition2, hr, hc1,
         h]⟩

theorem nextStateGlobal {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (g : EnumeratedNetwork.GlobalTransition) (hb : tr.base = .global g) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes = st.nodes ∧ st'.extra.second.cast = st.extra.second.cast := by
  intro st'
  have hr : (rTr wf pcall0 cparams crypto codec tr qy).base = .global g := by
    simp only [rTr, ProofBuilder.restrictTransition, hb]
  have he : (eTr wf pcall0 cparams crypto codec st tr qy).base = .global g := by
    simp only [eTr, AbstractProtocol2OptionalBroadcast.transition2, hr,
      AbstractProtocol2OptionalBroadcast.wrapTransition,
      AbstractProtocol2OptionalBroadcast.lockstep2]
  have hx :
      (((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
          wf).extra' crypto codec pcall0) st
      (rTr wf pcall0 cparams crypto codec tr qy)).second =
      AbstractEpochs.nextBase (pcall0.second (epochCodec codec)) crypto
        (epochCodec codec) (eSt st)
        (eTr wf pcall0 cparams crypto codec st tr qy) := rfl
  have hxc : (AbstractEpochs.nextBase (pcall0.second (epochCodec codec)) crypto
        (epochCodec codec) (eSt st)
        (eTr wf pcall0 cparams crypto codec st tr qy)).cast =
          st.extra.second.cast := by
    rw [AbstractEpochs.nextBase_old]
    rw [he]
    rfl
  simp only [st', nextState, ProofBuilder.next, hr]
  rw [← hx] at hxc
  cases g with
  | noop => simp
  | tick =>
    simp only
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, hxc⟩
  | stabilize =>
    simp only
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, hxc⟩

theorem ixInvar_nonlocal {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : ¬ (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False))
    (h3 : IXInvar st) :
    IXInvar (nextState wf pcall0 cparams crypto codec st tr qy) := by
  cases hb : tr.base with
  | global g =>
    obtain ⟨hn, hc⟩ :=
        nextStateGlobal wf pcall0 cparams crypto codec st tr qy g hb
    unfold IXInvar HonestSuper TopCovers CastIsVoted SlotsCover
        CastCoversJ at h3 ⊢
    rw [hn, hc]
    exact h3
  | local_ dest ctx l =>
    rw [hb] at h1
    simp only at h1
    obtain ⟨-, -, hEx, hlen, hsome, hnodes⟩ :=
      childStepLocalAuxF wf pcall0 cparams crypto codec st tr qy dest ctx l hb
    obtain ⟨⟨C1, L1, hl1⟩, ⟨C2, L2, hl2⟩, ⟨C3, L3, hl3⟩⟩ :=
      childDests wf pcall0 cparams crypto codec st tr qy dest ctx l hb
    obtain ⟨⟨-, -, hle⟩, hs, -⟩ := nodes_honest st
    set st' := nextState wf pcall0 cparams crypto codec st tr qy with hst'
    have hext : st'.extra.second = st.extra.second := by
      rw [hEx]; rw [AbstractEpochs.nextBase_old]; rw [hl3]
      have : ¬ (dest < (eSt st).nodes.length ∧
          (eSt st).nodes[dest]!.isSome = true) := by
        rw [hle]
        intro ⟨hd1, hd2⟩
        rw [(hs dest hd1).2.2] at hd2
        exact h1 ⟨hd1, hd2⟩
      simp only [this, not_false_eq_true, ↓reduceIte]
      rfl
    have hfr : ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
        st'.nodes[i]!.get!.first.second = st.nodes[i]!.get!.first.second ∧
        st'.nodes[i]!.get!.second = st.nodes[i]!.get!.second ∧
        st'.nodes[i]!.get!.first.first.flags =
          st.nodes[i]!.get!.first.first.flags ∧
        st'.nodes[i]!.get!.first.first.active =
          st.nodes[i]!.get!.first.first.active := by
      intro i hi
      have hne : i ≠ dest := by rintro rfl; exact h1 hi
      obtain ⟨n1, n2, n3⟩ := hnodes i hi
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact childStepOtherCore wf pcall0 cparams crypto codec st tr qy dest ctx l hb i hi hne
      · rw [n3]; unfold AbstractEpochs.nextNode; rw [hl3]; simp [hne]
      · rw [n1]; unfold AbstractLog.nextNode; rw [hl1]; simp
            only [hne, ↓reduceIte]
      · rw [n1]; unfold AbstractLog.nextNode; rw [hl1]; simp
            only [hne, ↓reduceIte]
    obtain ⟨hsup, htop, hcv, hslots, hcj⟩ := h3
    have hh : ∀ h, h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true →
        h < st.nodes.length ∧ st.nodes[h]!.isSome = true := by
      intro h ⟨a, b⟩
      have a' : h < st.nodes.length := hlen ▸ a
      exact ⟨a', (hsome h a') ▸ b⟩
    refine ⟨?_, fun h hh' => ?_, fun h e hh' => ?_, fun h hh' n hn => ?_,
      fun e h ⟨a, b, d⟩ => ?_⟩
    · unfold HonestSuper
      rw [honestPartEq st'.nodes st.nodes hlen hsome, hlen]
      exact hsup
    · obtain ⟨f1, f2, -, -⟩ := hfr h (hh h hh')
      rw [f1, f2]; exact htop h (hh h hh')
    · obtain ⟨-, f2, -, -⟩ := hfr h (hh h hh')
      rw [f2, hext]; exact hcv h e (hh h hh')
    · obtain ⟨f1, -, -, f4⟩ := hfr h (hh h hh')
      rw [f4] at hn; rw [f1]; exact hslots h (hh h hh') n hn
    · obtain ⟨-, -, f3, -⟩ := hfr h (hh h ⟨a, b⟩)
      rw [hext] at d ⊢
      simp only [flags]
      rw [f3]
      exact hcj e h ⟨(hh h ⟨a, b⟩).1, (hh h ⟨a, b⟩).2, d⟩

theorem epochProof_invertible (ep : EpochProofCodec.EpochProof) :
    EpochProofCodec.decode (EpochProofCodec.encode ep) = some ep := by
  obtain ⟨epoch, cert, req⟩ := ep
  unfold EpochProofCodec.encode EpochProofCodec.decode
  cases req with
  | none => simp
  | some v => simp

end ReplicatedLogServiceRestriction
