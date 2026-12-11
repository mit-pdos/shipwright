import Framework.Measures
import Framework.Principle.PairOrder

open Classical

namespace PairOrderProof

def Descending (m : Trace.T Nat) : Prop :=
  ∀ j : Nat, Order.TraceLess Order.NatLess m j

theorem nat_descent_bound (m : Trace.T Nat) (k : Nat) (h : Descending m) :
    Trace.at_ m k + k ≤ Trace.at_ m 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := h k
    simp only [Order.TraceLess, Order.NatLess] at this
    omega

theorem no_infinite_nat_descent (m : Trace.T Nat) (h : Descending m) :
    False := by
  have := nat_descent_bound m (Trace.at_ m 0 + 1) h
  omega

theorem irreflexive {Carrier : Type} (less : Order.T Carrier) (x : Carrier)
    (h : Order.WellFounded less) : ¬ less x x := by
  intro hx
  let tr : Trace.T Carrier := { states := fun _ => x, offset := 0 }
  obtain ⟨fn, hfn⟩ := h tr
  exact no_infinite_nat_descent (fn tr) fun j => hfn j hx

abbrev Nest (Prefix : Type) := Prefix × Nat

def SameRun {Prefix : Type} (nest : Trace.T (Nest Prefix)) (k : Nat) : Prop :=
  (Trace.at_ nest k).1 = (Trace.at_ nest (k+1)).1 ∧
  (Trace.at_ nest (k+1)).2 < (Trace.at_ nest k).2

noncomputable def nextRunRaw {Prefix : Type} (nest : Trace.T (Nest Prefix))
    (k : Nat) : Nat :=
  if h : SameRun nest k then nextRunRaw nest (k+1) else k
termination_by (Trace.at_ nest k).2
decreasing_by exact h.2

theorem nextRunRaw_spec {Prefix : Type} (nest : Trace.T (Nest Prefix))
    (k : Nat) : k ≤ nextRunRaw nest k ∧ ¬ SameRun nest (nextRunRaw nest k) ∧
    (SameRun nest k → nextRunRaw nest k = nextRunRaw nest (k+1)) ∧
    (¬ SameRun nest k → nextRunRaw nest k = k) := by
  induction hn :
      (Trace.at_ nest k).2 using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    by_cases hs : SameRun nest k
    · have e : nextRunRaw nest k = nextRunRaw nest (k+1) := by
        rw [PairOrderProof.nextRunRaw.eq_def]; simp [hs]
      have := ih _ (hn ▸ hs.2) (k+1) rfl
      refine
          ⟨by omega, by rw [e]; exact this.2.1, fun _ => e,
                         fun h => absurd hs h⟩
    · have e : nextRunRaw nest k = k := by
        rw [PairOrderProof.nextRunRaw.eq_def]; simp [hs]
      refine ⟨by omega, by rw [e]; exact hs, fun h => absurd h hs, fun _ => e⟩

noncomputable def nextRun {Prefix : Type} (nest : Trace.T (Nest Prefix))
    (k : Nat) : Nat :=
  nextRunRaw nest k

theorem nextRun_facts {Prefix : Type} (nest : Trace.T (Nest Prefix)) (k : Nat) :
    k ≤ nextRun nest k ∧ ¬ SameRun nest (nextRun nest k) ∧
    (SameRun nest k → nextRun nest k = nextRun nest (k+1)) ∧
    (¬ SameRun nest k → nextRun nest k = k) :=
  nextRunRaw_spec nest k

theorem run_interval {Prefix : Type} (nest : Trace.T (Nest Prefix))
    (bot : Nat) (k : Nat) (h : bot ≤ k ∧ k ≤ nextRun nest bot) :
    (Trace.at_ nest k).1 = (Trace.at_ nest bot).1 ∧
    nextRun nest k = nextRun nest bot := by
  obtain ⟨h1, h2⟩ := h
  induction k with
  | zero =>
    have : bot = 0 := by omega
    subst this; exact ⟨rfl, rfl⟩
  | succ k ih =>
    by_cases hb : bot = k + 1
    · subst hb; exact ⟨rfl, rfl⟩
    · obtain ⟨ih1, ih2⟩ := ih (by omega) (by omega)
      obtain ⟨-, -, f3, f4⟩ := nextRun_facts nest k
      have hs : SameRun nest k := by
        by_contra hs
        have := f4 hs
        omega
      exact ⟨hs.1 ▸ ih1, (f3 hs) ▸ ih2⟩

noncomputable def runIndex {Prefix : Type} (nest : Trace.T (Nest Prefix))
    (k : Nat) : Nat :=
  if h : k = 0 then
    0
  else if SameRun nest (k-1) then
    runIndex nest (k-1)
  else
    runIndex nest (k-1) + 1
termination_by k
decreasing_by all_goals omega

theorem runIndex_facts {Prefix : Type} (nest : Trace.T (Nest Prefix))
    (k : Nat) : runIndex nest 0 = 0 ∧
    (k > 0 ∧ SameRun nest (k-1) → runIndex nest k = runIndex nest (k-1)) ∧
    (k > 0 ∧ ¬ SameRun nest (k-1) → runIndex nest k = runIndex nest
        (k-1) + 1) := by
  refine ⟨by rw [PairOrderProof.runIndex.eq_def]; simp, fun ⟨hk, hs⟩ => ?_,
              fun ⟨hk, hs⟩ => ?_⟩
  · rw [PairOrderProof.runIndex.eq_def]; simp [show k ≠ 0 by omega, hs]
  · rw [PairOrderProof.runIndex.eq_def]; simp [show k ≠ 0 by omega, hs]

noncomputable def runStart {Prefix : Type} (nest : Trace.T (Nest Prefix))
    (j : Nat) : Nat :=
  if h : j = 0 then
    0
  else
    nextRun nest (runStart nest (j-1)) + 1
termination_by j
decreasing_by omega

theorem runStart_facts {Prefix : Type} (nest : Trace.T (Nest Prefix))
    (j : Nat) : runStart nest 0 = 0 ∧
    (j > 0 → runStart nest j = nextRun nest (runStart nest (j-1)) + 1) := by
  refine ⟨by rw [PairOrderProof.runStart.eq_def]; simp, fun hj => ?_⟩
  rw [PairOrderProof.runStart.eq_def]; simp [show j ≠ 0 by omega]

theorem runIndex_bound {Prefix : Type} (nest : Trace.T (Nest Prefix))
    (k : Nat) : runStart nest (runIndex nest k) ≤ k ∧
    k ≤ nextRun nest (runStart nest (runIndex nest k)) := by
  induction k with
  | zero =>
    rw [(runIndex_facts nest 0).1, (runStart_facts nest 0).1]
    exact ⟨le_refl 0, (nextRun_facts nest 0).1⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have ri := runIndex_facts nest (k+1)
    simp only [Nat.add_sub_cancel] at ri
    by_cases hs : SameRun nest k
    · rw [ri.2.1 ⟨by omega, hs⟩]
      have hne : k ≠ nextRun nest (runStart nest (runIndex nest k)) := by
        intro e
        exact (nextRun_facts nest _).2.1 (e ▸ hs)
      omega
    · rw [ri.2.2 ⟨by omega, hs⟩, (runStart_facts nest _).2 (by omega),
          Nat.add_sub_cancel]
      have e1 := (run_interval nest _ k ⟨ih1, ih2⟩).2
      have e2 := (nextRun_facts nest k).2.2.2 hs
      rw [← e1, e2]
      exact ⟨le_refl _, (nextRun_facts nest (k+1)).1⟩

noncomputable def compressed {Prefix : Type} (nest : Trace.T (Nest Prefix)) :
    Trace.T Prefix :=
  { states := fun (j : Nat) => (Trace.at_ nest (runStart nest j)).1, offset :=
      0 }

theorem compressed_facts {Prefix : Type} (nest : Trace.T (Nest Prefix))
    (j : Nat) :
    Trace.at_ (compressed nest) j = (Trace.at_ nest (runStart nest j)).1 := by
  simp [Trace.at_, compressed]

theorem compressed_at {Prefix : Type} (nest : Trace.T (Nest Prefix)) (k : Nat) :
    Trace.at_ (compressed nest) (runIndex nest k) = (Trace.at_ nest k).1 := by
  have hb := runIndex_bound nest k
  rw [compressed_facts]
  exact ((run_interval nest _ k hb).1).symm

def NestLess {Prefix : Type} (less : Order.T Prefix) : Order.T (Nest Prefix) :=
  fun (x : Nest Prefix) (y : Nest Prefix) =>
    less x.1 y.1 ∨
    (x.1 = y.1 ∧ x.2 < y.2)

noncomputable def nestPair {Prefix : Type} (nest : Trace.T (Nest Prefix))
    (mc : Trace.T Nat) : Trace.T (Nat × Nat) :=
  { states := fun (k : Nat) =>
      (Trace.at_ mc (runIndex nest k), (Trace.at_ nest k).2),
    offset := 0 }

theorem nestPair_facts {Prefix : Type} (nest : Trace.T (Nest Prefix))
    (mc : Trace.T Nat) (k : Nat) : Trace.at_ (nestPair nest mc) k =
      (Trace.at_ mc (runIndex nest k), (Trace.at_ nest k).2) := by
  simp [Trace.at_, nestPair]

theorem nestPair_descends {Prefix : Type} (less : Order.T Prefix)
    (nest : Trace.T (Nest Prefix)) (fnc : Trace.T Prefix → Trace.T Nat)
    (k : Nat) (h1 : Order.WellFounded less)
    (h2 : Order.WellFoundedTraceMeasure less (compressed nest) fnc)
    (h3 : Order.TraceLess (NestLess less) nest k) :
    Order.TraceLess Orders.NatNatLess (nestPair nest (fnc (compressed nest)))
      k := by
  have ca0 := compressed_at nest k
  have ca1 := compressed_at nest (k+1)
  have ri := (runIndex_facts nest (k+1)).2
  simp only [Nat.add_sub_cancel] at ri
  unfold Order.TraceLess
  rw [nestPair_facts, nestPair_facts]
  simp only [Order.TraceLess, NestLess] at h3
  simp only [Orders.NatNatLess]
  rcases h3 with hl | ⟨he, hlt⟩
  · have hs : ¬ SameRun nest k := by
      intro hs
      rw [hs.1] at hl
      exact irreflexive less _ h1 hl
    have e := ri.2 ⟨by omega, hs⟩
    left
    rw [e]
    apply h2 (runIndex nest k)
    unfold Order.TraceLess
    rw [← e, ca1, ca0]
    exact hl
  · have hs : SameRun nest k := ⟨he.symm, hlt⟩
    right
    rw [ri.1 ⟨by omega, hs⟩]
    exact ⟨rfl, hlt⟩

theorem nestLess_fact {Prefix : Type} (less : Order.T Prefix)
    (h : Order.WellFounded less) : Order.WellFounded (NestLess less) := by
  intro nest
  obtain ⟨fnc, hfnc⟩ := h (compressed nest)
  obtain ⟨fn2, hfn2⟩ :=
      Orders.natNatLess_fact (nestPair nest (fnc (compressed nest)))
  exact ⟨fun _ => fn2 (nestPair nest (fnc (compressed nest))),
    fun k hk => hfn2 k (nestPair_descends less nest fnc k h hfnc hk)⟩

def asNest {Prefix Carrier : Type} (tr : Trace.T (Prefix × Carrier))
    (m1 : Trace.T Nat) : Trace.T (Nest Prefix) :=
  { states := fun (k : Nat) => ((Trace.at_ tr k).1, Trace.at_ m1 k), offset :=
      0 }

theorem asNest_facts {Prefix Carrier : Type} (tr : Trace.T (Prefix × Carrier))
    (m1 : Trace.T Nat) (k : Nat) :
    Trace.at_ (asNest tr m1) k = ((Trace.at_ tr k).1, Trace.at_ m1 k) := by
  simp [Trace.at_, asNest]

def IsPairLess {Prefix Carrier : Type} (less : Order.T Prefix)
    (lessm : Order.T Carrier) (pless : Order.T (Prefix × Carrier)) : Prop :=
  ∀ (mu : Prefix × Carrier) (mu' : Prefix × Carrier),
    pless mu mu' ↔ (less mu.1 mu'.1 ∨ (mu.1 = mu'.1 ∧ lessm mu.2 mu'.2))

theorem pair_less_fact {Prefix Carrier : Type} (less : Order.T Prefix)
    (lessm : Order.T Carrier)
    (pless : Order.T (Prefix × Carrier)) (h1 : Order.WellFounded less)
    (h2 : Order.WellFounded lessm) (h3 : IsPairLess less lessm pless) :
    Order.WellFounded pless := by
  intro tr
  let tr1 := Trace.map Orders.proj1 tr
  obtain ⟨fn1, hfn1⟩ := h2 tr1
  let nest := asNest tr (fn1 tr1)
  obtain ⟨fnn, hfnn⟩ := nestLess_fact less h1 nest
  refine ⟨fun _ => fnn nest, fun k hk => hfnn k ?_⟩
  have hk' := (h3 _ _).1 hk
  unfold Order.TraceLess
  rw [asNest_facts, asNest_facts]
  simp only [NestLess]
  rcases hk' with hl | ⟨he, hlt⟩
  · exact Or.inl hl
  · exact Or.inr ⟨he, hfn1 k hlt⟩

end PairOrderProof

namespace PairOrder

theorem f_spec {Prefix Carrier : Type} (less : Order.T Prefix)
    (lessm : Order.T Carrier) :
    Order.WellFounded less ∧ Order.WellFounded lessm →
      Order.WellFounded (F less lessm) := by
  rintro ⟨h1, h2⟩
  exact PairOrderProof.pair_less_fact less lessm _ h1 h2 (fun _ _ => Iff.rfl)

end PairOrder
