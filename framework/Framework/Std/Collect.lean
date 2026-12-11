import Mathlib.Data.Finset.Max
import Framework.Dafny.Map

namespace Set_

noncomputable def pick {T : Type} (xs : Finset T) : Option T :=
  if h : xs.card > 0 then
    some (Classical.choose (Finset.card_pos.mp h))
  else
    none

theorem less_eq {T : Type} (xs ys : Finset T) (h : xs ⊆ ys) :
    xs.card ≤ ys.card :=
  Finset.card_le_card h

theorem less {T : Type} (xs ys : Finset T) (h : xs ⊂ ys) : xs.card < ys.card :=
  Finset.card_lt_card h

theorem min_unique (xs : Finset Nat) (h : xs.card > 0) :
    ∃ x, x ∈ xs ∧ ∀ y, y ∈ xs → x ≤ y := by
  have hne : xs.Nonempty := Finset.card_pos.mp h
  exact
      ⟨xs.min' hne, Finset.min'_mem xs hne, fun y hy => Finset.min'_le xs y hy⟩

def boundedLess (xs : Finset Nat) (x : Nat) : Bool :=
  decide (∀ x0 ∈ xs, x ≤ x0)

def min_ (xs : Finset Nat) : Nat :=
  if h : xs.card = 0 then
    0
  else
    xs.min' (Finset.card_pos.mp (Nat.pos_of_ne_zero h))

theorem min_spec (xs : Finset Nat) :
    if xs.card =
      0 then min_ xs = 0 else min_ xs ∈ xs ∧
                               boundedLess xs (min_ xs) = true := by
  split
  next h0 => simp [min_, h0]
  next h0 =>
    have hne := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    have hm : min_ xs = xs.min' hne := by simp [min_, h0]
    rw [hm]
    exact ⟨Finset.min'_mem xs hne, by
        simpa [boundedLess] using fun y hy => Finset.min'_le xs y hy⟩

def boundedMore (xs : Finset Nat) (x : Nat) : Bool :=
  decide (∀ x0 ∈ xs, x ≥ x0)

def max_ (xs : Finset Nat) : Nat :=
  if h : xs.card = 0 then
    0
  else
    xs.max' (Finset.card_pos.mp (Nat.pos_of_ne_zero h))

theorem max_spec (xs : Finset Nat) :
    if xs.card =
      0 then max_ xs = 0 else max_ xs ∈ xs ∧
                               boundedMore xs (max_ xs) = true := by
  split
  next h0 => simp [max_, h0]
  next h0 =>
    have hne := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    have hm : max_ xs = xs.max' hne := by simp [max_, h0]
    rw [hm]
    exact ⟨Finset.max'_mem xs hne, by
        simpa [boundedMore] using fun y hy => Finset.le_max' xs y hy⟩

theorem min_with_upper_bound_helper (xs : Finset Nat) (x : Nat)
    (h1 : xs.card > 0)
    (h2 : ∀ x', x' ∈ xs → x' ≤ x) : min_ (xs ∪ {x}) = min_ xs := by
  have hA := min_spec xs
  simp only [show ¬ xs.card = 0 by omega, ↓reduceIte] at hA
  have hu : (xs ∪ {x}).card ≠ 0 := by
    have :=
        Finset.card_le_card (Finset.subset_union_left (s₁ := xs) (s₂ := {x}))
    omega
  have hB := min_spec (xs ∪ {x})
  simp only [hu, ↓reduceIte] at hB
  obtain ⟨hAm, hAb⟩ := hA
  obtain ⟨hBm, hBb⟩ := hB
  simp only [boundedLess, decide_eq_true_eq] at hAb hBb
  have h1' : min_ (xs ∪ {x}) ≤ min_ xs := hBb _ (Finset.mem_union_left _ hAm)
  have h2' : min_ xs ≤ min_ (xs ∪ {x}) := by
    rcases Finset.mem_union.mp hBm with hm | hm
    · exact hAb _ hm
    · rw [Finset.mem_singleton.mp hm]
      exact h2 _ hAm
  omega

theorem min_with_upper_bound (xs : Finset Nat) (x : Nat) (h1 : xs.card > 0)
    (h2 : max_ xs ≤ x) : min_ (xs ∪ {x}) = min_ xs := by
  apply min_with_upper_bound_helper xs x h1
  intro x' hx'
  have hM := max_spec xs
  simp only [show ¬ xs.card = 0 by omega, ↓reduceIte] at hM
  have := hM.2
  simp only [boundedMore, decide_eq_true_eq] at this
  exact le_trans (this x' hx') h2

end Set_

namespace Map_

noncomputable def pick {K V : Type} [DecidableEq K] (xs : Dafny.Map K V) :
    Option K :=
  if h : xs.size > 0 then
    some (Classical.choose (Finset.card_pos.mp h))
  else
    none

end Map_

namespace SeqUtil

def find (elems : List Bool) : Nat :=
  elems.findIdx id

theorem find_nil : find [] = 0 := rfl

theorem find_cons (a : Bool) (l : List Bool) :
    find (a :: l) = if a then 0 else 1 + find l := by
  cases a <;> simp [find, List.findIdx_cons, Nat.add_comm]

theorem find_spec (elems : List Bool) : find elems ≤ elems.length ∧
    (∀ h : find elems < elems.length, elems[find elems]'h = true) := by
  induction elems with
  | nil => simp [find_nil]
  | cons a l ih =>
    rw [find_cons]
    cases a
    · simp only [Bool.false_eq_true, ite_false, List.length_cons]
      refine ⟨by omega, fun h => ?_⟩
      have h' : find l < l.length := by omega
      have := ih.2 h'
      simpa [Nat.add_comm 1] using this
    · simp

theorem find_at (elems : List Bool) (idx' : Nat) :
    ∀ h : idx' < find elems,
      elems[idx']'(Nat.lt_of_lt_of_le h (find_spec elems).1) = false := by
  induction elems generalizing idx' with
  | nil => intro h; simp [find_nil] at h
  | cons a l ih =>
    intro h
    have h0 := h
    rw [find_cons] at h0
    cases a
    · simp only [Bool.false_eq_true, ite_false] at h0
      cases idx' with
      | zero => rfl
      | succ j =>
        have hj : j < find l := by omega
        simpa using ih j hj
    · simp at h0

def empty (elems : List Bool) : Bool :=
  !decide (∃ idx : Nat, idx < elems.length ∧ elems[idx]! = true)

end SeqUtil
