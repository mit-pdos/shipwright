import Framework.NoPanic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Basic

namespace Dafny

inductive Copair (T0 T1 : Type) where
  | i0 (v : T0)
  | i1 (v : T1)
  deriving DecidableEq, Repr, Inhabited

namespace Copair
variable {T0 T1 : Type}

end Copair

namespace Set

variable {α β : Type}

def image_filter [DecidableEq β] (s : Finset α) (P : α → Prop)
    [DecidablePred P] (f : α → β) : Finset β :=
  (s.filter P).image f

def ofFn [DecidableEq β] (n : Nat) (f : Nat → β) : Finset β :=
  (Finset.range n).image f

@[simp] theorem mem_ofFn [DecidableEq β] (n : Nat) (f : Nat → β) (y : β) :
    y ∈ ofFn n f ↔ ∃ i, i < n ∧ f i = y := by
  simp [ofFn]

end Set

namespace IMap

variable {K V : Type}

def Mem (m : K → Option V) (k : K) : Prop := (m k).isSome

def update [DecidableEq K] (m : K → Option V) (k : K) (v : V) : K → Option V :=
  Function.update m k (some v)

def ofPred (P : K → Prop) [DecidablePred P] (f : K → V) (k : K) : Option V :=
  if P k then some (f k) else none

def get (m : K → Option V) (k : K) (h : Mem m k) : V := (m k).get h

theorem get_eq (m : K → Option V) (k : K) (h : Mem m k) :
    m k = some (get m k h) :=
  (Option.some_get h).symm

@[simp] theorem mem_update [DecidableEq K] (m : K → Option V)
    (k k' : K) (v : V) : Mem (update m k v) k' ↔ k' = k ∨ Mem m k' := by
  unfold Mem update
  by_cases h : k' = k
  · subst h; simp
  · simp [h]

@[simp] theorem update_same [DecidableEq K] (m : K → Option V) (k : K) (v : V) :
    update m k v k = some v := by simp [update]

theorem update_ne [DecidableEq K] (m : K → Option V) (k k' : K)
    (v : V) (h : k' ≠ k) : update m k v k' = m k' := Function.update_of_ne h _ _

end IMap

end Dafny

namespace Dafny.IMap

instance instDecidableMem {K V : Type} (m : K → Option V) (k : K) :
    Decidable (Mem m k) :=
  inferInstanceAs (Decidable ((m k).isSome = true))

end Dafny.IMap

namespace Dafny.Set

instance (priority := high) instReprFinset {α : Type} : Repr (Finset α) :=
  ⟨fun s _ => Std.Format.text s!"<set of size {s.card}>"⟩

end Dafny.Set
