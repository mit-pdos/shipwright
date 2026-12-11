import Framework.Temporal

open Classical

namespace Order

abbrev T (Carrier : Type) := Function_.Property2 Carrier

def NatLess (n : Nat) (m : Nat) : Prop :=
  n < m

def TraceLess {Carrier : Type} (less : T Carrier) (tr : Trace.T Carrier)
    (k : Nat) : Prop :=
  less (Trace.at_ tr (k+1)) (Trace.at_ tr k)

def WellFoundedTraceMeasure {Carrier : Type} (less : T Carrier)
    (tr : Trace.T Carrier) (fn : Trace.T Carrier → Trace.T Nat) : Prop :=
  ∀ k : Nat, TraceLess less tr k → TraceLess NatLess (fn tr) k

def WellFoundedTrace {Carrier : Type} (less : T Carrier)
    (tr : Trace.T Carrier) : Prop :=
  ∃ fn, WellFoundedTraceMeasure less tr fn

def WellFounded {Carrier : Type} (less : T Carrier) : Prop :=
  ∀ tr, WellFoundedTrace less tr

theorem nat_wellFounded : WellFounded NatLess := by
  intro tr
  exact ⟨fun t => t, fun _k hk => hk⟩

end Order

namespace Measure

def aeProp {State : Type} (prop : Function_.Property State) :
    BaseTemporal.T State :=
  BaseTemporal.T.always (BaseTemporal.T.eventually (BaseTemporal.T.t prop))

def TracksAE {State Carrier : Type} (prop : Function_.Property State)
    (less : Order.T Carrier) (stmu : State × Carrier)
    (stmu' : State × Carrier) : Prop :=
  prop stmu.1 ∨
  less stmu'.2 stmu.2

def temporalTracksAE {State Carrier : Type} (prop : Function_.Property State)
    (less : Order.T Carrier) : BaseTemporal.T (State × Carrier) :=
  BaseTemporal.T.always
    (BaseTemporal.T.t2 (Function_.arity1 (TracksAE prop less)))

noncomputable def buildTraceExpansionAtHelper {State : Type}
    (tr : Trace.T State)
    (prop : Function_.Property State) (k : Nat) (limit : Nat) : Nat :=
  if limit = 0 then
    0
  else if BaseTemporal.Property (BaseTemporal.T.t prop)
        (Trace.shift (Trace.shift tr k) 0) then
    0
  else
    1 + buildTraceExpansionAtHelper tr prop (k+1) (limit-1)
termination_by limit

theorem buildTraceExpansionAtHelper_zero {State : Type} (tr : Trace.T State)
    (prop : Function_.Property State) (k : Nat) :
    buildTraceExpansionAtHelper tr prop k 0 = 0 := by
  rw [buildTraceExpansionAtHelper]; simp

theorem buildTraceExpansionAtHelper_succ {State : Type} (tr : Trace.T State)
    (prop : Function_.Property State) (k : Nat) (n : Nat) :
    buildTraceExpansionAtHelper tr prop k (n+1) =
      if prop (tr.states (tr.offset + k)) then 0
      else 1 + buildTraceExpansionAtHelper tr prop (k+1) n := by
  rw [buildTraceExpansionAtHelper]
  by_cases hp : prop (tr.states (tr.offset + k)) <;>
    simp [hp, BaseTemporal.Property, Trace.at_, Trace.shift]

theorem prop_shift_shift {State : Type} (tr : Trace.T State)
    (prop : Function_.Property State) (k l : Nat) :
    BaseTemporal.Property (BaseTemporal.T.t prop)
      (Trace.shift (Trace.shift tr k) l) ↔
      prop (tr.states (tr.offset + (k + l))) := by
  simp [BaseTemporal.Property, Trace.at_, Trace.shift, Nat.add_assoc]

theorem buildTraceExpansionAtHelper_limit {State : Type} (tr : Trace.T State)
    (prop : Function_.Property State) (k : Nat) (limit : Nat) (limit' : Nat)
    (h1 : BaseTemporal.Property (BaseTemporal.T.t prop)
        (Trace.shift (Trace.shift tr k) limit))
    (h2 : BaseTemporal.Property (BaseTemporal.T.t prop)
        (Trace.shift (Trace.shift tr k) limit')) :
    buildTraceExpansionAtHelper tr prop k limit =
      buildTraceExpansionAtHelper tr prop k limit' := by
  rw [prop_shift_shift] at h1 h2
  induction limit generalizing k limit' with
  | zero =>
    cases limit' with
    | zero => rfl
    | succ m =>
      rw [buildTraceExpansionAtHelper_zero, buildTraceExpansionAtHelper_succ]
      simp at h1; simp [h1]
  | succ n ih =>
    cases limit' with
    | zero =>
      rw [buildTraceExpansionAtHelper_zero, buildTraceExpansionAtHelper_succ]
      simp at h2; simp [h2]
    | succ m =>
      rw [buildTraceExpansionAtHelper_succ, buildTraceExpansionAtHelper_succ]
      split
      · rfl
      · congr 1
        apply ih
        · rw [show k + 1 + n = k + (n + 1) by omega]; exact h1
        · rw [show k + 1 + m = k + (m + 1) by omega]; exact h2

noncomputable def buildTraceExpansionAt {State : Type} (tr : Trace.T State)
    (prop : Function_.Property State) (k : Nat)
    (h : BaseTemporal.Property (aeProp prop) tr) : Nat :=
  have h' : BaseTemporal.Property
      (BaseTemporal.T.eventually (BaseTemporal.T.t prop))
      (Trace.shift tr k) := h k
  let l := BaseTemporal.index (BaseTemporal.T.t prop) (Trace.shift tr k) h'
  buildTraceExpansionAtHelper tr prop k l

noncomputable def buildTraceExpansion {State : Type} (tr : Trace.T State)
    (prop : Function_.Property State)
    (h : BaseTemporal.Property (aeProp prop) tr) (k : Nat) : Nat :=
  buildTraceExpansionAt tr prop k h

def TraceExpansionBase {State : Type} (tr : Trace.T State)
    (prop : Function_.Property State) (mu : Trace.T Nat) : Prop :=
  BaseTemporal.Property (temporalTracksAE prop Order.NatLess) (Trace.zip tr mu)

theorem trace_expansion {State : Type} (tr : Trace.T State)
    (prop : Function_.Property State)
    (h : BaseTemporal.Property (aeProp prop) tr) : (∃ mu : Trace.T Nat,
      BaseTemporal.Property (temporalTracksAE prop Order.NatLess)
      (Trace.zip tr mu)) ∧ (∃ mu, TraceExpansionBase tr prop mu) := by
  let mu : Trace.T Nat :=
      { states := buildTraceExpansion tr prop h, offset := 0 }
  have hmu : BaseTemporal.Property (temporalTracksAE prop Order.NatLess)
      (Trace.zip tr mu) := by
    intro k
    simp only [BaseTemporal.Property, Function_.arity1, TracksAE,
      Order.NatLess, Trace.at_,
      Trace.shift, Trace.zip, mu, buildTraceExpansion, Nat.zero_add,
        Nat.add_zero, Function.uncurry_apply_pair]
    by_cases hp : prop (tr.states (tr.offset + k))
    · exact Or.inl hp
    · right
      have hl := BaseTemporal.index_spec (BaseTemporal.T.t prop)
          (Trace.shift tr k) (h k)
      have hl' := BaseTemporal.index_spec (BaseTemporal.T.t prop)
          (Trace.shift tr (k+1)) (h (k+1))
      unfold buildTraceExpansionAt
      dsimp only
      generalize BaseTemporal.index (BaseTemporal.T.t prop) (Trace.shift tr k)
          (h k) = l at hl ⊢
      generalize BaseTemporal.index (BaseTemporal.T.t prop)
        (Trace.shift tr (k+1)) (h (k+1)) = l' at hl' ⊢
      rw [prop_shift_shift] at hl hl'
      cases l with
      | zero => exact absurd (by simpa using hl) hp
      | succ n =>
        rw [buildTraceExpansionAtHelper_succ]
        simp only [hp, ↓reduceIte]
        rw [buildTraceExpansionAtHelper_limit tr prop (k+1) l' n
            ((prop_shift_shift _ _ _ _).2 hl')
            ((prop_shift_shift _ _ _ _).2
                (by rw [show k + 1 + n = k + (n + 1) by omega]; exact hl))]
        omega
  exact ⟨⟨mu, hmu⟩, ⟨mu, hmu⟩⟩

noncomputable def traceExpansionMeasure {State : Type} (tr : Trace.T State)
    (prop : Function_.Property State)
    (h : BaseTemporal.Property (aeProp prop) tr) : Trace.T Nat :=
  Classical.choose (trace_expansion tr prop h).2

theorem traceExpansionMeasure_spec {State : Type} (tr : Trace.T State)
    (prop : Function_.Property State)
    (h : BaseTemporal.Property (aeProp prop) tr) :
    TraceExpansionBase tr prop (traceExpansionMeasure tr prop h) := by
  unfold traceExpansionMeasure
  exact Classical.choose_spec (trace_expansion tr prop h).2

theorem trace_contraction_helper {State Carrier : Type} (tr : Trace.T State)
    (prop : Function_.Property State) (mu : Trace.T Carrier)
    (less : Order.T Carrier) (h1 : Order.WellFounded less)
    (h2 : BaseTemporal.Property (temporalTracksAE prop less)
        (Trace.zip tr mu)) :
    ∃ fn : Trace.T Carrier → Trace.T Nat,
      BaseTemporal.Property (temporalTracksAE prop Order.NatLess)
      (Trace.zip tr (fn mu)) := by
  obtain ⟨fn, hfn⟩ := h1 mu
  refine ⟨fn, fun k => ?_⟩
  have hk := h2 k
  have hm := hfn k
  simp only [BaseTemporal.Property, Function_.arity1, TracksAE,
    Order.TraceLess, Order.NatLess,
    Trace.at_, Trace.shift, Trace.zip, Nat.zero_add, Nat.add_zero,
      Function.uncurry_apply_pair] at hk hm ⊢
  rcases hk with hk | hk
  · exact Or.inl hk
  · exact Or.inr (hm hk)

noncomputable def traceContractionSearch {State Carrier : Type}
    (tr : Trace.T State) (prop : Function_.Property State) (mu : Trace.T Nat)
    (less : Order.T Carrier) (k : Nat)
    (h : BaseTemporal.Property (temporalTracksAE prop Order.NatLess)
        (Trace.zip tr mu)) : Nat :=
  if hp : prop (Trace.at_ (Trace.shift (Trace.zip tr mu) k) 0).1 then
    0
  else
    let l' := traceContractionSearch tr prop mu Order.NatLess (k+1) h
    l'+1
termination_by Trace.at_ mu k
decreasing_by
  have hk := h k
  simp only [BaseTemporal.Property, Function_.arity1, TracksAE,
    Trace.at_, Trace.shift, Trace.zip, Function.uncurry_apply_pair] at hk hp
  simp only [Trace.at_, Order.NatLess] at hk ⊢
  rcases hk with hk | hk
  · exact absurd (by simpa [Nat.add_assoc] using hk) hp
  · simpa [Nat.add_assoc, Nat.add_comm] using hk

theorem traceContractionSearch_spec {State Carrier : Type} (tr : Trace.T State)
    (prop : Function_.Property State) (mu : Trace.T Nat)
    (less : Order.T Carrier) (k : Nat)
    (h : BaseTemporal.Property (temporalTracksAE prop Order.NatLess)
        (Trace.zip tr mu)) : BaseTemporal.Property (BaseTemporal.T.t prop)
      (Trace.shift (Trace.shift tr k)
          (traceContractionSearch tr prop mu less k h)) := by
  suffices hs : ∀ n k, Trace.at_ mu k = n → ∀ {C : Type} (less : Order.T C),
      BaseTemporal.Property (BaseTemporal.T.t prop)
        (Trace.shift (Trace.shift tr k)
            (traceContractionSearch tr prop mu less k h)) from
    hs _ k rfl less
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hn C less
    rw [traceContractionSearch]
    split
    · next hp =>
      simpa [BaseTemporal.Property, Trace.at_, Trace.shift, Trace.zip] using hp
    · next hp =>
      have hk := h k
      simp only [BaseTemporal.Property, Function_.arity1,
        TracksAE, Order.NatLess,
        Trace.at_, Trace.shift, Trace.zip, Nat.zero_add, Nat.add_zero,
          Function.uncurry_apply_pair] at hk hp
      have hlt : Trace.at_ mu (k+1) < n := by
        rcases hk with hk | hk
        · exact absurd hk hp
        · rw [← hn]; simpa [Trace.at_, Nat.add_assoc] using hk
      have := ih _ hlt (k+1) rfl Order.NatLess
      simp only [BaseTemporal.Property, Trace.at_, Trace.shift] at this ⊢
      generalize traceContractionSearch tr prop mu Order.NatLess (k + 1) h =
          l at this ⊢
      rw [show tr.offset + k + (l + 1) + 0 = tr.offset + (k + 1) +
           l + 0 by omega]
      exact this

theorem trace_contraction {State Carrier : Type} (tr : Trace.T State)
    (prop : Function_.Property State) (mu : Trace.T Carrier)
    (less : Order.T Carrier) (h1 : Order.WellFounded less)
    (h2 : BaseTemporal.Property (temporalTracksAE prop less)
        (Trace.zip tr mu)) : BaseTemporal.Property (aeProp prop) tr := by
  obtain ⟨fn, hfn⟩ := trace_contraction_helper tr prop mu less h1 h2
  intro k
  exact ⟨_, traceContractionSearch_spec tr prop (fn mu) less k hfn⟩

end Measure
