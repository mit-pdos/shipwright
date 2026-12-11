import ABC.AC.Implementation
import Mathlib.Data.Finset.Card

open Runtime (NodeID Signature)

namespace Async.ACRemoveNetwork

open ACImplementation

theorem mem_submitsOf (l : List Submit) (v : ByteArray) (s : Submit) :
    s ∈ submitsOf l v ↔ s ∈ l ∧ s.value = v := by
  simp [submitsOf]

theorem hasSubmit_iff (l : List Submit) (j : NodeID) (v : ByteArray) :
    hasSubmit l j v = true ↔ ∃ s ∈ l, s.signer = j ∧ s.value = v := by
  simp [hasSubmit]

theorem hasSubmit_false_iff (l : List Submit) (j : NodeID) (v : ByteArray) :
    hasSubmit l j v = false ↔ ∀ s ∈ l, ¬ (s.signer = j ∧ s.value = v) := by
  have := hasSubmit_iff l j v
  constructor
  · intro h s hs hsv
    have := this.2 ⟨s, hs, hsv⟩
    rw [h] at this; cases this
  · intro h
    cases hh : hasSubmit l j v
    · rfl
    · obtain ⟨s, hs, hsv⟩ := this.1 hh
      exact absurd hsv (h s hs)

theorem signers_nodup (l : List Submit) (v : ByteArray)
    (h : (l.map fun s => (s.signer, s.value)).Nodup) :
    ((submitsOf l v).map (·.signer)).Nodup := by
  have h1 : ((submitsOf l v).map fun s => (s.signer, s.value)).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) h
  have h2 : (submitsOf l v).map (·.signer) =
      ((submitsOf l v).map fun s => (s.signer, s.value)).map Prod.fst := by
    simp [List.map_map, Function.comp_def]
  rw [h2]
  refine List.Nodup.map_on ?_ h1
  intro a ha b hb hab
  simp only [List.mem_map, mem_submitsOf] at ha hb
  obtain ⟨s, ⟨-, hs⟩, rfl⟩ := ha
  obtain ⟨t, ⟨-, ht⟩, rfl⟩ := hb
  simp only at hab
  simp [hab, hs, ht]

theorem count_eq_card (l : List Submit) (v : ByteArray)
    (h : (l.map fun s => (s.signer, s.value)).Nodup) :
    count l v = ((submitsOf l v).map (·.signer)).toFinset.card := by
  rw [List.toFinset_card_of_nodup (signers_nodup l v h), List.length_map]
  rfl

theorem card_le_count (l : List Submit) (v : ByteArray)
    (h : (l.map fun s => (s.signer, s.value)).Nodup) (A : Finset NodeID)
    (hA : ∀ j ∈ A, hasSubmit l j v = true) : A.card ≤ count l v := by
  rw [count_eq_card l v h]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨s, hs, rfl, hv⟩ := (hasSubmit_iff l j v).1 (hA j hj)
  simp only [List.mem_toFinset, List.mem_map, mem_submitsOf]
  exact ⟨s, ⟨hs, hv⟩, rfl⟩

theorem count_le_card (l : List Submit) (v : ByteArray)
    (h : (l.map fun s => (s.signer, s.value)).Nodup) (A : Finset NodeID)
    (hA : ∀ s ∈ l, s.value = v → s.signer ∈ A) : count l v ≤ A.card := by
  rw [count_eq_card l v h]
  apply Finset.card_le_card
  intro j hj
  simp only [List.mem_toFinset, List.mem_map, mem_submitsOf] at hj
  obtain ⟨s, ⟨hs, hv⟩, rfl⟩ := hj
  exact hA s hs hv

theorem foldl_insert_get? (l : List Submit) (m : Dafny.Map NodeID Signature)
    (k : NodeID) (sh : Signature)
    (h : (l.foldl (fun m s => m.insert s.signer s.share) m).get? k = some sh) :
    m.get? k = some sh ∨ ∃ s ∈ l, s.signer = k ∧ s.share = sh := by
  induction l generalizing m with
  | nil => exact Or.inl h
  | cons a l ih =>
    rcases ih _ h with h' | ⟨s, hs, h1, h2⟩
    · rw [Dafny.Map.get?_insert_eq] at h'
      split_ifs at h' with hk
      · right; exact ⟨a, List.mem_cons_self, hk.symm, Option.some.inj h'⟩
      · left; exact h'
    · right; exact ⟨s, List.mem_cons_of_mem a hs, h1, h2⟩

theorem foldl_insert_mem (l : List Submit) (m : Dafny.Map NodeID Signature)
    (k : NodeID) (hk : k ∈ m ∨ ∃ s ∈ l, s.signer = k) :
    k ∈ l.foldl (fun m s => m.insert s.signer s.share) m := by
  induction l generalizing m with
  | nil =>
    rcases hk with h | ⟨s, hs, -⟩
    · exact h
    · cases hs
  | cons a l ih =>
    apply ih
    rcases hk with h | ⟨s, hs, hsk⟩
    · left; simp [h]
    · rcases List.mem_cons.1 hs with rfl | hs'
      · left; simp [hsk]
      · right; exact ⟨s, hs', hsk⟩

theorem sharesOf_get? (l : List Submit) (v : ByteArray) (k : NodeID)
    (sh : Signature) (h : (sharesOf l v).get? k = some sh) :
    ∃ s ∈ l, s.value = v ∧ s.signer = k ∧ s.share = sh := by
  unfold sharesOf at h
  rcases foldl_insert_get? _ _ k sh h with h' | ⟨s, hs, h1, h2⟩
  · simp at h'
  · rw [mem_submitsOf] at hs
    exact ⟨s, hs.1, hs.2, h1, h2⟩

theorem sharesOf_mem (l : List Submit) (v : ByteArray) (s : Submit)
    (hs : s ∈ l) (hv : s.value = v) : s.signer ∈ sharesOf l v := by
  unfold sharesOf
  exact foldl_insert_mem _ _ _ (Or.inr ⟨s, (mem_submitsOf l v s).2 ⟨hs, hv⟩,
    rfl⟩)

theorem find?_isSome_iff (c : List (NodeID × Signature)) (j : NodeID) :
    (c.find? fun q => q.1 == j).isSome = true ↔ j ∈ c.map Prod.fst := by
  rw [List.find?_isSome]
  simp

theorem culprits_fst (v1 : ByteArray) (c1 : List (NodeID × Signature))
    (v2 : ByteArray) (c2 : List (NodeID × Signature)) :
    (culprits v1 c1 v2 c2).map Prod.fst =
      (c1.map Prod.fst).filter (fun j => decide (j ∈ c2.map Prod.fst)) := by
  unfold culprits
  induction c1 with
  | nil => rfl
  | cons p c1 ih =>
    simp only [List.filterMap_cons, List.map_cons, List.filter_cons]
    have hi := find?_isSome_iff c2 p.1
    cases hf : c2.find? (fun q => q.1 == p.1) with
    | none =>
      simp only [Option.map_none, ih]
      have : p.1 ∉ c2.map Prod.fst := by
        intro hm; rw [← hi, hf] at hm; cases hm
      simp [this]
    | some q =>
      simp only [Option.map_some, List.map_cons, ih]
      have : p.1 ∈ c2.map Prod.fst := by rw [← hi, hf]; rfl
      simp [this]

theorem mem_culprits (v1 : ByteArray) (c1 : List (NodeID × Signature))
    (v2 : ByteArray) (c2 : List (NodeID × Signature)) (jp : NodeID × ByteArray)
    (h : jp ∈ culprits v1 c1 v2 c2) :
    ∃ p ∈ c1, ∃ q ∈ c2, p.1 = jp.1 ∧ q.1 = jp.1 ∧
      jp.2 = ACAPI.encodeProof (ACAPI.Culpability.mk v1 p.2 v2 q.2) := by
  unfold culprits at h
  rw [List.mem_filterMap] at h
  obtain ⟨p, hp, hq⟩ := h
  cases hf : c2.find? (fun q => q.1 == p.1) with
  | none => rw [hf] at hq; cases hq
  | some q =>
    rw [hf] at hq
    simp only [Option.map_some, Option.some.injEq] at hq
    subst hq
    have hq2 := List.mem_of_find?_eq_some hf
    have hq1 := List.find?_some hf
    simp only [beq_iff_eq] at hq1
    exact ⟨p, hp, q, hq2, rfl, hq1, rfl⟩

theorem inter_length (A B : List NodeID) (n : Nat) (hA : A.Nodup)
    (hB : B.Nodup) (hAn : ∀ j ∈ A, j < n) (hBn : ∀ j ∈ B, j < n) :
    A.length + B.length ≤ (A.filter (fun j => decide (j ∈ B))).length + n := by
  have hfil : (A.filter (fun j => decide (j ∈ B))).length =
      (A.toFinset ∩ B.toFinset).card := by
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ hA)]
    congr 1
    ext j
    simp
  have hu : (A.toFinset ∪ B.toFinset).card ≤ n := by
    calc (A.toFinset ∪ B.toFinset).card ≤ (Finset.range n).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_union, List.mem_toFinset] at hj
          simp only [Finset.mem_range]
          rcases hj with h | h
          · exact hAn j h
          · exact hBn j h
      _ = n := Finset.card_range n
  have := Finset.card_union_add_card_inter A.toFinset B.toFinset
  rw [List.toFinset_card_of_nodup hA, List.toFinset_card_of_nodup hB] at this
  omega

theorem culprits_length (v1 : ByteArray) (c1 : List (NodeID × Signature))
    (v2 : ByteArray) (c2 : List (NodeID × Signature)) (n : Nat)
    (h1 : (c1.map Prod.fst).Nodup) (h2 : (c2.map Prod.fst).Nodup)
    (hn1 : ∀ p ∈ c1, p.1 < n) (hn2 : ∀ p ∈ c2, p.1 < n) :
    c1.length + c2.length ≤ (culprits v1 c1 v2 c2).length + n := by
  have := inter_length (c1.map Prod.fst) (c2.map Prod.fst) n h1 h2
    (by simpa using hn1) (by simpa using hn2)
  rw [← culprits_fst v1 c1 v2 c2, List.length_map, List.length_map,
    List.length_map] at this
  exact this

theorem culprits_nodup (v1 : ByteArray) (c1 : List (NodeID × Signature))
    (v2 : ByteArray) (c2 : List (NodeID × Signature))
    (h1 : (c1.map Prod.fst).Nodup) :
    ((culprits v1 c1 v2 c2).map Prod.fst).Nodup := by
  rw [culprits_fst]
  exact List.Nodup.filter _ h1

end Async.ACRemoveNetwork
