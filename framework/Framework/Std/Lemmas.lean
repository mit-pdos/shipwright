import Mathlib.Tactic.Push
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs
import Framework.Dafny.Core
import Framework.Quorum
import Framework.Runtime
import Framework.Std.Collect

namespace List

variable {α β : Type}

theorem getElem!_eq_getElem [Inhabited α] (l : List α) (i : Nat)
    (h : i < l.length) : l[i]! = l[i] :=
  getElem!_pos l i h

theorem getElem!_set_option (l : List (Option α)) (i j : Nat) (x : Option α) :
    (l.set i x)[j]! = if i = j ∧ j < l.length then x else l[j]! := by
  by_cases hj : j < l.length
  · rw [getElem!_pos (l.set i x) j (by simpa using hj), getElem!_pos l j hj,
      List.getElem_set]
    by_cases h : i = j <;> simp [h, hj]
  · rw [getElem!_neg (l.set i x) j (by simpa using hj), getElem!_neg l j hj]
    simp [hj]

theorem getElem!_set_self [Inhabited α] (l : List α) (i : Nat) (x : α)
    (h : i < l.length) : (l.set i x)[i]! = x := by
  rw [getElem!_pos _ i (by simpa using h)]; simp

theorem ext_getElem!_option (a b : List (Option α)) (hl : a.length = b.length)
    (h : ∀ i, i < a.length → a[i]! = b[i]!) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this

theorem getElem!_map_optionMap (l : List (Option α)) (f : α → β) (i : Nat) :
    (l.map (Option.map f))[i]! = (l[i]!).map f := by
  by_cases h : i < l.length
  · rw [getElem!_pos _ i (by simpa using h), getElem!_pos l i h]
    simp
  · rw [getElem!_neg _ i (by simpa using h), getElem!_neg l i h]
    rfl

end List

namespace Option

theorem eq_some_get! {α : Type} [Inhabited α] (o : Option α)
    (h : o.isSome = true) : o = some o.get! := by
  cases o <;> simp_all

theorem get_eq_get!' {α : Type} [Inhabited α] (o : Option α)
    (h : o.isSome = true) : o.get h = o.get! := by
  cases o with
  | none => simp at h
  | some a => rfl

theorem get!_ite_le_of {c : Prop} {inst : Decidable c}
    {a b : Option Nat} {B : Nat} (ha : c → a.get! ≤ B) (hb : ¬ c → b.get! ≤ B) :
      (@ite _ c inst a b).get! ≤ B := by
  split
  next h => exact ha h
  next h => exact hb h

end Option

namespace Nat

theorem ite_le_of {c : Prop} {inst : Decidable c} {a b B : Nat} (ha : c → a ≤ B)
    (hb : ¬ c → b ≤ B) : (@ite _ c inst a b) ≤ B := by
  split
  next h => exact ha h
  next h => exact hb h

end Nat

namespace Dafny.Seq

theorem getElem!_gen {α : Type} [Inhabited α] (n : Nat) (f : Fin n → α)
    (i : Nat) (h : i < n) : (gen n f)[i]! = f ⟨i, h⟩ := by
  rw [getElem!_pos _ _ (by simpa using h)]
  simp

theorem gen_eq_slice {α : Type} (l : List α) (n d : Nat)
    (h : n + d ≤ l.length) :
    gen d (fun i : Fin d => l[n + i.val]'(by omega)) = slice l n (n + d) := by
  apply List.ext_getElem
  · rw [length_gen, length_slice l n (n + d) h (by omega)]
    omega
  · intro i h1 h2
    rw [getElem_gen, getElem_slice]

theorem map_isSome_eq_gen {T : Type} (nodes : List (Option T)) :
    nodes.map Option.isSome =
      gen nodes.length (fun i : Fin nodes.length => nodes[i].isSome) := by
  apply List.ext_getElem <;> simp [gen]

end Dafny.Seq

namespace Dafny.Map

variable {K V : Type} [DecidableEq K]

theorem get_eq_get! [Inhabited V] (m : Map K V) (k : K) (h : k ∈ m) :
    m.get k h = m.get! k := by
  simp [get!, get_eq_get? m k h]

theorem get!_eq_get [Inhabited V] (m : Map K V) (k : K) (h : k ∈ m) :
    m.get! k = m.get k h :=
  (get_eq_get! m k h).symm

theorem get_insert_self (m : Map K V) (k : K) (v : V) (h : k ∈ m.insert k v) :
    (m.insert k v).get k h = v := by
  have e1 := get_eq_get? (m.insert k v) k h
  rw [get?_insert] at e1
  exact (Option.some.inj e1).symm

theorem get!_insert_self [Inhabited V] (m : Map K V) (k : K) (v : V) :
    (m.insert k v).get! k = v := by
  simp only [get!, get?_insert, Option.get!_some]

theorem get!_insert_of_ne [Inhabited V] (m : Map K V) (k k' : K)
    (v : V) (h : k' ≠ k) : (m.insert k v).get! k' = m.get! k' := by
  simp only [get!, get?_insert_of_ne _ _ _ _ h]

theorem get!_insert [Inhabited V] (m : Map K V) (k k' : K) (v : V) :
    (m.insert k v).get! k' = if k' = k then v else m.get! k' := by
  split
  · subst k'; simp [get!]
  · rename_i h; simp [get!, get?_insert_of_ne _ _ _ _ h]

theorem get!_erase_of_ne [Inhabited V] (m : Map K V) (k k' : K) (h : k' ≠ k) :
    (m.erase k).get! k' = m.get! k' := by
  simp only [get!, get?_erase_of_ne _ _ _ h]

theorem get!_filter_of [Inhabited V] (m : Map K V) (P : K → Bool) (k : K)
    (h : P k = true) : (m.filter P).get! k = m.get! k := by
  simp [get!, get?_filter, h]

end Dafny.Map

namespace Dafny.IMap

variable {K V : Type}

theorem get_eq_get! [Inhabited V] (m : K → Option V) (k : K) (h : Mem m k) :
    get m k h = (m k).get! := by
  unfold get; exact Option.get_eq_get! _

theorem get_congr (m m' : K → Option V) (h : m = m') (k : K) (hk : Mem m k)
    (hk' : Mem m' k) : get m k hk = get m' k hk' := by
  subst h; rfl

theorem get_of_eq_some (m : K → Option V) (k : K) (v : V) (hk : m k = some v)
    (h : Mem m k) : get m k h = v := by
  unfold get; simp [hk]

theorem mem_of_eq_some (m : K → Option V) (k : K) (v : V) (hk : m k = some v) :
    Mem m k := by
  unfold Mem; rw [hk]; rfl

theorem not_mem_of_eq_none (m : K → Option V) (k : K) (hk : m k = none) :
    ¬ Mem m k := by
  unfold Mem; rw [hk]; simp

theorem dite_mem_get (m : K → Option V) (k : K) :
    (if h : Mem m k then some (get m k h) else none) = m k := by
  by_cases h : Mem m k
  · simp only [h, ↓reduceDIte]; exact (get_eq m k h).symm
  · simp only [h, ↓reduceDIte]
    unfold Mem at h
    cases hc : m k with
    | none => rfl
    | some v => simp [hc] at h

end Dafny.IMap

namespace Set_

theorem min_mem (xs : Finset Nat) (h : xs.card > 0) : min_ xs ∈ xs := by
  have hM := min_spec xs
  split at hM
  · omega
  · exact hM.1

theorem min_mem_and_le (xs : Finset Nat) (h : xs.Nonempty) :
    min_ xs ∈ xs ∧ ∀ y ∈ xs, min_ xs ≤ y := by
  have hs := min_spec xs
  simp only [Finset.card_eq_zero, h.ne_empty, ↓reduceIte, boundedLess,
    decide_eq_true_eq] at hs
  exact hs

theorem min_le_and_mem (xs : Finset Nat) (y : Nat) (h : y ∈ xs) :
    min_ xs ≤ y ∧ min_ xs ∈ xs := by
  have hs := min_spec xs
  have hc : xs.card ≠ 0 := Finset.card_ne_zero_of_mem h
  simp only [hc, ↓reduceIte, boundedLess, decide_eq_true_eq] at hs
  exact ⟨hs.2 y h, hs.1⟩

theorem min_eq_of_forall_le (xs : Finset Nat) (m : Nat) (h1 : m ∈ xs)
    (h2 : ∀ y ∈ xs, m ≤ y) : min_ xs = m := by
  have hs := min_spec xs
  have hc : xs.card ≠ 0 := Finset.card_ne_zero_of_mem h1
  simp only [hc, ↓reduceIte, boundedLess, decide_eq_true_eq] at hs
  exact Nat.le_antisymm (hs.2 m h1) (h2 _ hs.1)

end Set_

namespace SeqUtil

theorem find_le_of_getElem! (elems : List Bool) (j : Nat)
    (h1 : j < elems.length) (h2 : elems[j]! = true) : find elems ≤ j := by
  by_contra hc
  have := find_at elems j (by omega)
  rw [getElem!_pos elems j h1] at h2
  simp [h2] at this

end SeqUtil

namespace Partition

theorem majorities_intersect (p1 p2 p : T) (h1 : sub_ p1 p = true)
    (h2 : sub_ p2 p = true) (m1 : Quorum.majority (count p) (count p1) = true)
    (m2 : Quorum.majority (count p) (count p2) = true) :
    ∃ i, i < p1.length ∧ p1[i]! = true ∧ p2[i]! = true := by
  obtain ⟨_, _, e1, e2, e3⟩ := multiply p1 p2 p h1 h2
  simp only [Quorum.majority, decide_eq_true_eq] at m1 m2
  have hpos : count (and_ p1 p2) > 0 := by omega
  obtain ⟨i, hi, hv⟩ := (count1 _).1 hpos
  have hl : p1.length = p2.length := (sub_length h1).trans (sub_length h2).symm
  simp only [and_eq hl, List.getElem_zipWith, Bool.and_eq_true] at hv
  have hi' : i < p1.length := by rw [and_eq hl] at hi; simp at hi; omega
  refine ⟨i, hi', ?_, ?_⟩
  · rw [getElem!_pos p1 i (by omega)]; exact hv.1
  · rw [getElem!_pos p2 i (by omega)]; exact hv.2

theorem majorities_intersect' (part1 part2 part : T)
    (h1 : sub_ part1 part = true) (h2 : sub_ part2 part = true)
    (h3 : Quorum.majority (count part) (count part1) = true)
    (h4 : Quorum.majority (count part) (count part2) = true) :
    ∃ id : Nat, id < part1.length ∧ id < part2.length ∧
      part1[id]! = true ∧ part2[id]! = true := by
  obtain ⟨i, hi, hv1, hv2⟩ := majorities_intersect part1 part2 part h1 h2 h3 h4
  exact ⟨i, hi, (sub_length h1).trans (sub_length h2).symm ▸ hi, hv1, hv2⟩

theorem sub_and_of_pointwise (a b c : T) (n : Nat) (ha : a.length = n)
    (hb : b.length = n) (hc : c.length = n)
    (h : ∀ i, i < n → a[i]! = true → b[i]! = true → c[i]! = true) :
    sub_ (and_ a b) c := by
  rw [and_eq (by omega), sub_iff]
  refine ⟨by simp; omega, fun i h1 h2 hi => ?_⟩
  simp only [List.getElem_zipWith, Bool.and_eq_true] at hi
  simp at h1
  have := h i (by omega) (by rw [getElem!_pos a i (by omega)]; exact hi.1)
    (by rw [getElem!_pos b i (by omega)]; exact hi.2)
  rwa [getElem!_pos c i h2] at this

theorem find_compl_mono (s s' h : T) (hss : sub_ s s' = true)
    (hs : sub_ s h = true) (hs' : sub_ s' h = true) :
    SeqUtil.find (compl_ s h) ≤ SeqUtil.find (compl_ s' h) := by
  by_contra hlt
  push Not at hlt
  set id' := SeqUtil.find (compl_ s' h) with hid'
  have hl := (compl_spec s h).1 hs
  have hl' := (compl_spec s' h).1 hs'
  have hlen := (SeqUtil.find_spec (compl_ s h)).1
  have hi' : id' < (compl_ s' h).length := by omega
  have hv' := (SeqUtil.find_spec (compl_ s' h)).2 hi'
  have hv := SeqUtil.find_at (compl_ s h) id' hlt
  simp only [compl_eq hs', List.getElem_zipWith, Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true] at hv'
  simp only [compl_eq hs, List.getElem_zipWith, Bool.and_eq_false_iff,
    Bool.not_eq_eq_eq_not, Bool.not_false] at hv
  have hsl := sub_length hss
  have hsh := sub_length hs
  obtain ⟨hns', hh⟩ := hv'
  rcases hv with hsi | hhi
  · have := ((sub_iff s s').mp hss).2 id'
      (by rw [compl_eq hs] at hl; simp at hl; omega)
      (by rw [compl_eq hs'] at hl'; simp at hl'; omega) hsi
    simp only [hid', compl_eq hs'] at this
    rw [hns'] at this; cases this
  · simp only [hid', compl_eq hs'] at hhi
    rw [hh] at hhi; cases hhi

end Partition
