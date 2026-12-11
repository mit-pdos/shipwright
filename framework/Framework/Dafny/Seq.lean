import Framework.NoPanic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Basic

namespace Dafny.Seq

variable {α β : Type}

def slice (s : List α) (a b : Nat) : List α := (s.drop a).take (b - a)

def gen (n : Nat) (f : Fin n → α) : List α := List.ofFn f

def set_ [DecidableEq α] (xs : List α) : Finset α := xs.toFinset

@[simp] theorem length_gen (n : Nat) (f : Fin n → α) :
    (gen n f).length = n := by
  simp [gen]

@[simp] theorem getElem_gen (n : Nat) (f : Fin n → α) (i : Nat)
    (h : i < (gen n f).length) : (gen n f)[i] = f ⟨i, by simpa using h⟩ := by
  simp [gen]

theorem length_slice (s : List α) (a b : Nat) (hb : b ≤ s.length)
    (hab : a ≤ b) : (slice s a b).length = b - a := by
  simp [slice]; omega

theorem getElem_slice (s : List α) (a b i : Nat)
    (h : i < (slice s a b).length) :
    (slice s a b)[i] = s[a + i]'(by simp [slice] at h; omega) := by
  simp [slice]

@[simp] theorem slice_zero (s : List α) (b : Nat) :
    slice s 0 b = s.take b := by simp [slice]

theorem slice_length (s : List α) (a : Nat) :
    slice s a s.length = s.drop a := by
  simp [slice]

@[simp] theorem mem_set [DecidableEq α] (xs : List α) (x : α) :
    x ∈ set_ xs ↔ x ∈ xs := by
  simp [set_]

end Dafny.Seq
