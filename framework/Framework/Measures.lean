import Mathlib.Data.Nat.Find
import Framework.Dafny.Core
import Framework.Measure

open Classical

namespace Function2

end Function2

namespace Orders

theorem nat_not_forever_decreasing (g : Nat → Nat) : ¬ ∀ n, g (n+1) < g n := by
  intro h
  have hb : ∀ n, g n + n ≤ g 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := h n; omega
  have := hb (g 0 + 1)
  omega

theorem not_acc_chain {α : Type} {r : α → α → Prop} {x : α} (hx : ¬ Acc r x) :
    ∃ f : Nat → α, ∀ n, r (f (n+1)) (f n) := by
  have step : ∀ y, ¬ Acc r y → ∃ z, r z y ∧ ¬ Acc r z := by
    intro y hy
    apply Classical.byContradiction
    intro hc
    apply hy
    constructor
    intro z hz
    apply Classical.byContradiction
    intro hz'
    exact hc ⟨z, hz, hz'⟩
  let g : Nat → {y // ¬ Acc r y} := fun n =>
    Nat.rec ⟨x, hx⟩ (fun _ p => ⟨Classical.choose (step p.1 p.2),
      (Classical.choose_spec (step p.1 p.2)).2⟩) n
  exact ⟨fun n => (g n).1, fun n =>
      (Classical.choose_spec (step (g n).1 (g n).2)).1⟩

theorem wellFounded_no_chain {α : Type} {r : α → α → Prop}
    (hwf : _root_.WellFounded r) (f : Nat → α) : ¬ ∀ n, r (f (n+1)) (f n) := by
  have key : ∀ x, Acc r x → ∀ f : Nat → α, f 0 = x →
      ¬ ∀ n, r (f (n+1)) (f n) := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      intro f hf0 hf
      exact ih (f 1) (hf0 ▸ hf 0) (fun n => f (n+1)) rfl (fun n => hf (n+1))
  exact key (f 0) (hwf.apply _) f rfl

theorem wellFounded_iff {Carrier : Type} (less : Order.T Carrier) :
    Order.WellFounded less ↔ _root_.WellFounded less := by
  constructor
  · intro h
    constructor
    intro x
    apply Classical.byContradiction
    intro hx
    obtain ⟨f, hf⟩ := not_acc_chain hx
    let tr : Trace.T Carrier := { states := f, offset := 0 }
    obtain ⟨fn, hfn⟩ := h tr
    apply nat_not_forever_decreasing (fun n => Trace.at_ (fn tr) n)
    intro n
    have := hfn n (by simpa [Order.TraceLess, Trace.at_, tr] using hf n)
    simpa [Order.TraceLess, Order.NatLess, Trace.at_] using this
  · intro hwf tr
    have hP : ∀ k, ∃ j, ¬ Order.TraceLess less tr (k+j) := by
      intro k
      apply Classical.byContradiction
      intro hc
      apply wellFounded_no_chain hwf (fun n => Trace.at_ tr (k+n))
      intro n
      have hn : Order.TraceLess less tr (k+n) :=
        Classical.byContradiction (fun hn => hc ⟨n, hn⟩)
      simpa [Order.TraceLess, Trace.at_, Nat.add_assoc] using hn
    refine ⟨fun _ => { states := fun k => Nat.find (hP k), offset := 0 },
        fun k hk => ?_⟩
    have e1 : ∀ n, Nat.find (hP (0 + n)) = Nat.find (hP n) := by
      intro n; rw [Nat.zero_add]
    show Nat.find (hP (0 + (k + 1))) < Nat.find (hP (0 + k))
    rw [e1, e1]
    have hm := Nat.find_spec (hP k)
    have hm0 : Nat.find (hP k) ≠ 0 := by
      intro h0
      rw [h0] at hm
      exact hm hk
    have hle := Nat.find_min' (hP (k+1)) (m := Nat.find (hP k) - 1)
      (by rw
           [show k + 1 + (Nat.find (hP k) - 1) = k + Nat.find (hP k) by omega];
           exact hm)
    omega

def Nat_ : Order.T Nat :=
  Order.NatLess

theorem nat_spec : Order.WellFounded Nat_ :=
  Order.nat_wellFounded

def NatNatLess : Order.T (Nat × Nat) :=
  fun (x : Nat × Nat) (y : Nat × Nat) => (x.1 < y.1) ∨ (x.1 = y.1 ∧ x.2 < y.2)

noncomputable def natNatLessSearch (tr : Trace.T (Nat × Nat)) (k : Nat) : Nat :=
  if h : ¬ NatNatLess (Trace.at_ tr (k+1)) (Trace.at_ tr k) then
    0
  else
    1 + natNatLessSearch tr (k+1)
termination_by ((Trace.at_ tr k).1, (Trace.at_ tr k).2)
decreasing_by
  simp only [NatNatLess, not_not] at h
  rcases h with h | ⟨h1, h2⟩
  · exact Prod.Lex.left _ _ h
  · rw [h1]; exact Prod.Lex.right _ h2

theorem natNatLess_fact : Order.WellFounded NatNatLess := by
  rw [wellFounded_iff]
  exact Subrelation.wf (fun h => Prod.lex_def.2 h)
    (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)

def NatNat : Order.T (Nat × Nat) :=
  NatNatLess

theorem natNat_spec : Order.WellFounded NatNat :=
  natNatLess_fact

def NatThenLess {Carrier : Type} (less : Order.T Carrier) :
    Order.T (Nat × Carrier) :=
  fun (x : Nat × Carrier) (y : Nat × Carrier) => (x.1 < y.1) ∨
    (x.1 = y.1 ∧ less x.2 y.2)

theorem natThenLess_fact {Carrier : Type} (less : Order.T Carrier)
    (h : Order.WellFounded less) : Order.WellFounded (NatThenLess less) := by
  rw [wellFounded_iff] at h ⊢
  exact Subrelation.wf (fun h => Prod.lex_def.2 h)
      (WellFounded.prod_lex Nat.lt_wfRel.wf h)

def NatThen {Carrier : Type} (less : Order.T Carrier) :
    Order.T (Nat × Carrier) :=
  NatThenLess less

theorem natThen_spec {Carrier : Type} (less : Order.T Carrier) :
    Order.WellFounded less → Order.WellFounded (NatThen less) :=
  natThenLess_fact less

abbrev NatPow : Nat → Type → Type
  | 0, Carrier => Carrier
  | n+1, Carrier => Nat × NatPow n Carrier

def NatThenN : (n : Nat) → {Carrier : Type} → Order.T Carrier →
  Order.T (NatPow n Carrier)
  | 0, _, less => less
  | n+1, _, less => NatThen (NatThenN n less)

theorem natThenN_spec : ∀ (n : Nat) {Carrier : Type} (less : Order.T Carrier),
    Order.WellFounded less → Order.WellFounded (NatThenN n less)
  | 0, _, _, h => h
  | n+1, _, less, h => natThen_spec _ (natThenN_spec n less h)

def NatNatThen {Carrier : Type} (less : Order.T Carrier) :
    Order.T (Nat × Nat × Carrier) :=
  NatThenN 2 less

theorem natNatThen_spec {Carrier : Type} (less : Order.T Carrier) :
    Order.WellFounded less → Order.WellFounded (NatNatThen less) :=
  natThenN_spec 2 less

def CopairLess {Carrier0 Carrier1 : Type} (less0 : Order.T Carrier0)
    (less1 : Order.T Carrier1) : Order.T (Dafny.Copair Carrier0 Carrier1) :=
  fun (x : Dafny.Copair Carrier0 Carrier1)
    (y : Dafny.Copair Carrier0 Carrier1) =>
    (match x, y with
      | .i0 x0, .i0 y0 => less0 x0 y0
      | _, _ => False) ∨
    (match x, y with
      | .i1 x1, .i1 y1 => less1 x1 y1
      | _, _ => False)

def Copair {Carrier0 Carrier1 : Type} (less0 : Order.T Carrier0)
    (less1 : Order.T Carrier1) : Order.T (Dafny.Copair Carrier0 Carrier1) :=
  let less' := CopairLess less0 less1
  less'

def proj1 {K C : Type} (x : K × C) : C :=
  x.2

end Orders
