import Framework.Measures
import Framework.Principle.TemporalCompatibility
import Framework.Spec

open Classical

namespace SpecContextual

structure Refinement
    (ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask : Type) where
  interp : ConcreteState → ConcreteTransition →
      AbstractState × AbstractTransition
  measure : AbstractTask → Trace.T (ConcreteState × ConcreteTransition) →
    Trace.T (ConcreteTask → Nat) → Nat → Nat
  Invar : ConcreteState → ConcreteTransition → Prop

def ComposeInvar {State1 Transition1 State2 Transition2 : Type}
    (invar1 : State1 → Transition1 → Prop)
    (invar2 : State2 → Transition2 → Prop)
    (interp12 : SpecAbstraction.T State1 Transition1 State2 Transition2)
    (st1 : State1) (trans1 : Transition1) : Prop :=
  let st2 := (interp12 st1 trans1).1
  let trans2 := (interp12 st1 trans1).2
  invar1 st1 trans1 ∧
  invar2 st2 trans2

def composeMeasureHelper {State1 Transition1 Task1 Task2 : Type}
    (measure12 : Task2 → Trace.T (State1 × Transition1) →
        Trace.T (Task1 → Nat) → Nat → Nat)
    (tr1 : Trace.T (State1 × Transition1)) (mu1 : Trace.T (Task1 → Nat)) :
    Trace.T (Task2 → Nat) :=
  let mst2 := fun (k' : Nat) => fun (task2 : Task2) =>
    measure12 task2 tr1 mu1 k'
  { states := mst2, offset := 0 }

def composeMeasure
    {State1 Transition1 Task1 State2 Transition2 Task2 Task3 : Type}
    (interp12 : SpecAbstraction.T State1 Transition1 State2 Transition2)
    (measure12 : Task2 → Trace.T (State1 × Transition1) →
        Trace.T (Task1 → Nat) → Nat → Nat)
    (measure23 : Task3 → Trace.T (State2 × Transition2) →
        Trace.T (Task2 → Nat) → Nat → Nat) (task3 : Task3)
    (tr1 : Trace.T (State1 × Transition1)) (mu1 : Trace.T (Task1 → Nat))
    (k : Nat) : Nat :=
  let tr2 := Trace.map (Function_.arity1 interp12) tr1
  let mu2 := composeMeasureHelper measure12 tr1 mu1
  measure23 task3 tr2 mu2 k

def compose
    {State1 Transition1 Task1 State2 Transition2 Task2 State3
      Transition3 Task3 : Type}
    (ref12 : Refinement State1 Transition1 Task1 State2 Transition2 Task2)
    (ref23 : Refinement State2 Transition2 Task2 State3 Transition3 Task3) :
    Refinement State1 Transition1 Task1 State3 Transition3 Task3 :=
  { interp := SpecAbstraction.compose ref12.interp ref23.interp,
    measure := composeMeasure ref12.interp ref12.measure ref23.measure,
    Invar := ComposeInvar ref12.Invar ref23.Invar ref12.interp }

def MeasuresFor {State Transition Task : Type}
    (fair : Task → State → Transition → Prop)
    (task : Task) (st : State) (trans : Transition) (mu : Nat) (mu' : Nat) :
      Prop :=
  fair task st trans ∨ mu' < mu

def LivenessAssumptions
    {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (trace : Trace.T (ConcreteState × ConcreteTransition))
    (cmu : Trace.T (ConcreteTask → Nat)) (k : Nat)
    (st : ConcreteState) (st' : ConcreteState)
    (trans : ConcreteTransition) (trans' : ConcreteTransition)
    (mu : ConcreteTask → Nat) (mu' : ConcreteTask → Nat) : Prop :=
  (Trace.at_ trace k = (st, trans)) ∧
  (Trace.at_ trace (k+1) = (st', trans')) ∧
  (Trace.at_ cmu k = mu) ∧
  (Trace.at_ cmu (k+1) = mu') ∧
  (st' = cspec.next st trans) ∧
  ref.Invar st trans ∧
  ref.Invar st' trans' ∧
  (∀ ctask, MeasuresFor cspec.Fair ctask st trans (mu ctask) (mu' ctask))

def RefinesTask {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask)
    (trace : Trace.T (ConcreteState × ConcreteTransition))
    (cmu : Trace.T (ConcreteTask → Nat)) (k : Nat) (atask : AbstractTask)
    (st : ConcreteState) (st' : ConcreteState)
    (trans : ConcreteTransition) (trans' : ConcreteTransition)
    (mu : ConcreteTask → Nat) (mu' : ConcreteTask → Nat) : Prop :=
  let ast := (ref.interp st trans).1
  let atrans := (ref.interp st trans).2
  let amu := ref.measure atask trace cmu k
  let amu' := ref.measure atask trace cmu (k+1)
  LivenessAssumptions ref cspec trace cmu k st st' trans trans' mu mu' →
  MeasuresFor aspec.Fair atask ast atrans amu amu'

def RefinesLocal {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask)
    (trace : Trace.T (ConcreteState × ConcreteTransition)) (k : Nat)
    (st : ConcreteState) (trans : ConcreteTransition) : Prop :=
  let ast := (ref.interp st trans).1
  let atrans := (ref.interp st trans).2
  ((Trace.at_ trace 0 = (st, trans)) ∧ cspec.Init st trans →
    ref.Invar st trans ∧ aspec.Init ast atrans)

def RefinesInvar {ConcreteState ConcreteTransition ConcreteTask : Type}
    (invar : ConcreteState → ConcreteTransition → Prop)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (trace : Trace.T (ConcreteState × ConcreteTransition)) (k : Nat)
    (st : ConcreteState) (st' : ConcreteState)
    (trans : ConcreteTransition) (trans' : ConcreteTransition) : Prop :=
  (Trace.at_ trace k = (st, trans)) ∧
  (Trace.at_ trace (k+1) = (st', trans')) ∧
  (st' = cspec.next st trans) ∧
  invar st trans →
  invar st' trans'

def RefinesNext {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask)
    (trace : Trace.T (ConcreteState × ConcreteTransition)) (k : Nat)
    (st : ConcreteState) (st' : ConcreteState)
    (trans : ConcreteTransition) (trans' : ConcreteTransition) : Prop :=
  let ast := (ref.interp st trans).1
  let atrans := (ref.interp st trans).2
  let ast' := (ref.interp st' trans').1
  (Trace.at_ trace k = (st, trans)) ∧
  (Trace.at_ trace (k+1) = (st', trans')) ∧
  (st' = cspec.next st trans) ∧
  ref.Invar st trans ∧
  ref.Invar st' trans' →
  (ast' = aspec.next ast atrans)

def RefinesLocal2 {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask)
    (trace : Trace.T (ConcreteState × ConcreteTransition)) (k : Nat)
    (st : ConcreteState) (st' : ConcreteState)
    (trans : ConcreteTransition) (trans' : ConcreteTransition) : Prop :=
  RefinesNext ref cspec aspec trace k st st' trans trans' ∧
  RefinesInvar ref.Invar cspec trace k st st' trans trans'

def Refines {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask) : Prop :=
  (∀ trace k st trans, RefinesLocal ref cspec aspec trace k st trans) ∧
  (∀ trace k st st' trans trans', RefinesLocal2 ref cspec aspec trace k st st'
      trans trans') ∧
  (∀ trace cmu k atask st st' trans trans' mu mu',
    RefinesTask ref cspec aspec trace cmu k atask st st' trans trans' mu mu')

theorem trace_map_at {Domain Codomain : Type} (fn : Domain → Codomain)
    (trace : Trace.T Domain)
    (k : Nat) : Trace.at_ (Trace.map fn trace) k = fn (Trace.at_ trace k) :=
  rfl

theorem transitivity
    {State1 Transition1 Task1 State2 Transition2 Task2 State3 Transition3
    Task3 : Type}
    (ref12 : Refinement State1 Transition1 Task1 State2 Transition2 Task2)
    (ref23 : Refinement State2 Transition2 Task2 State3 Transition3 Task3)
    (spec1 : Spec.T State1 Transition1 Task1)
    (spec2 : Spec.T State2 Transition2 Task2)
    (spec3 : Spec.T State3 Transition3 Task3) (h1 : Refines ref12 spec1 spec2)
    (h2 : Refines ref23 spec2 spec3) :
    Refines (compose ref12 ref23) spec1 spec3 := by
  obtain ⟨hlocal12, hlocal2_12, htask12⟩ := h1
  obtain ⟨hlocal23, hlocal2_23, htask23⟩ := h2
  have hat2 : ∀ (trace1 : Trace.T (State1 × Transition1)) (k : Nat) st1 trans1,
      Trace.at_ trace1 k = (st1, trans1) →
      Trace.at_ (Trace.map (Function_.arity1 ref12.interp) trace1) k =
        ((ref12.interp st1 trans1).1, (ref12.interp st1 trans1).2) := by
    intro trace1 k st1 trans1 htr
    rw [trace_map_at, htr]
    rfl
  refine ⟨?_, ?_, ?_⟩
  ·
    rintro trace1 k st1 trans1 ⟨htr, hinit1⟩
    obtain ⟨hinv1, hinit2⟩ := hlocal12 trace1 k st1 trans1 ⟨htr, hinit1⟩
    obtain ⟨hinv2, hinit3⟩ :=
      hlocal23 (Trace.map (Function_.arity1 ref12.interp) trace1) k
      _ _ ⟨hat2 trace1 0 st1 trans1 htr, hinit2⟩
    exact ⟨⟨hinv1, hinv2⟩, hinit3⟩
  ·
    intro trace1 k st1 st1' trans1 trans1'
    obtain ⟨hnext12, hinvar12⟩ := hlocal2_12 trace1 k st1 st1' trans1 trans1'
    obtain ⟨hnext23, hinvar23⟩ :=
      hlocal2_23 (Trace.map (Function_.arity1 ref12.interp) trace1) k
      (ref12.interp st1 trans1).1 (ref12.interp st1' trans1').1
      (ref12.interp st1 trans1).2 (ref12.interp st1' trans1').2
    refine ⟨?_, ?_⟩
    · rintro ⟨htr, htr', hst1', ⟨hinv1, hinv2⟩, ⟨hinv1', hinv2'⟩⟩
      exact hnext23
        ⟨hat2 trace1 k st1 trans1 htr, hat2 trace1 (k+1) st1' trans1' htr',
        hnext12 ⟨htr, htr', hst1', hinv1, hinv1'⟩, hinv2, hinv2'⟩
    · rintro ⟨htr, htr', hst1', ⟨hinv1, hinv2⟩⟩
      have hinv1' := hinvar12 ⟨htr, htr', hst1', hinv1⟩
      exact ⟨hinv1', hinvar23
        ⟨hat2 trace1 k st1 trans1 htr, hat2 trace1 (k+1) st1' trans1' htr',
        hnext12 ⟨htr, htr', hst1', hinv1, hinv1'⟩, hinv2⟩⟩
  ·
    intro trace1 cmu1 k task3 st1 st1' trans1 trans1' mu1 mu1' hla
    obtain ⟨htr, htr', hcmu, hcmu', hst1', ⟨hinv1, hinv2⟩,
        ⟨hinv1', hinv2'⟩, hmf1⟩ := hla
    have hla12 : LivenessAssumptions ref12 spec1 trace1 cmu1 k st1 st1' trans1
        trans1' mu1 mu1' := ⟨htr, htr', hcmu, hcmu', hst1', hinv1, hinv1', hmf1⟩
    have hst2' := (hlocal2_12 trace1 k st1 st1' trans1 trans1').1
      ⟨htr, htr', hst1', hinv1, hinv1'⟩
    let cmu2 := composeMeasureHelper ref12.measure trace1 cmu1
    have hmf2 : ∀ task2, MeasuresFor spec2.Fair task2
        (ref12.interp st1 trans1).1 (ref12.interp st1 trans1).2
        (Trace.at_ cmu2 k task2) (Trace.at_ cmu2 (k+1) task2) := by
      intro task2
      have hm :=
          htask12 trace1 cmu1 k task2 st1 st1' trans1 trans1' mu1 mu1' hla12
      simp only [cmu2, Trace.at_, composeMeasureHelper, Nat.zero_add]
      exact hm
    exact htask23 (Trace.map (Function_.arity1 ref12.interp) trace1) cmu2 k
      task3 (ref12.interp st1 trans1).1 (ref12.interp st1' trans1').1
      (ref12.interp st1 trans1).2 (ref12.interp st1' trans1').2
      (Trace.at_ cmu2 k) (Trace.at_ cmu2 (k+1))
      ⟨hat2 trace1 k st1 trans1 htr, hat2 trace1 (k+1) st1' trans1' htr', rfl,
        rfl, hst2', hinv2, hinv2', hmf2⟩

def asTrace {ConcreteTask : Type} (cmu : ConcreteTask → Trace.T Nat) :
    Trace.T (ConcreteTask → Nat) :=
  let states := fun (k : Nat) => fun (ctask : ConcreteTask) =>
    Trace.at_ (cmu ctask) k
  { states := states, offset := 0 }

def computeMeasureAt
    {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask)
    (task : AbstractTask) (tr : Trace.T (ConcreteState × ConcreteTransition))
    (cmu : ConcreteTask → Trace.T Nat) (k : Nat) : Nat :=
  ref.measure task tr (asTrace cmu) k

def computeMeasure {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask)
    (task : AbstractTask) (tr : Trace.T (ConcreteState × ConcreteTransition))
    (cmu : ConcreteTask → Trace.T Nat) (k : Nat) : Nat :=
  computeMeasureAt ref cspec aspec task tr cmu k

theorem invariant_induction_helper {State Transition Task : Type}
    (invar : State → Transition → Prop) (cspec : Spec.T State Transition Task)
    (tr : Trace.T (State × Transition)) (k : Nat)
    (h1 : QuantifiedTemporal.Property (Spec.temporal cspec) tr)
    (h2 : ∀ st trans, (Trace.at_ tr 0 = (st, trans)) ∧ cspec.Init st trans →
        invar st trans)
    (h3 : ∀ k' : Nat, RefinesInvar invar cspec tr k' (Trace.at_ tr k').1
      (Trace.at_ tr (k'+1)).1 (Trace.at_ tr k').2 (Trace.at_ tr (k'+1)).2) :
    BaseTemporal.Property (BaseTemporal.T.t (Function_.arity1 invar))
    (Trace.shift tr k) := by
  have hshift : ∀ (t : Trace.T (State × Transition)) (a b : Nat),
      Trace.at_ (Trace.shift t a) b = Trace.at_ t (a + b) := by
    intro t a b
    simp only [Trace.at_, Trace.shift, Nat.add_assoc]
  have hinit : cspec.Init (Trace.at_ tr 0).1 (Trace.at_ tr 0).2 := h1 .init
  have hnext : ∀ k' : Nat,
      (Trace.at_ tr (k'+1)).1 = cspec.next (Trace.at_ tr k').1
        (Trace.at_ tr k').2 := by
    intro k'
    have hn := h1 .next k'
    simp only [BaseTemporal.Property, Function_.arity1, Spec.TemporalNext,
        hshift, Function.uncurry_apply_pair] at hn
    simpa using hn
  have hall : ∀ n : Nat, invar (Trace.at_ tr n).1 (Trace.at_ tr n).2 := by
    intro n
    induction n with
    | zero => exact h2 _ _ ⟨rfl, hinit⟩
    | succ n ih => exact h3 n ⟨rfl, rfl, hnext n, ih⟩
  show Function_.arity1 invar (Trace.at_ (Trace.shift tr k) 0)
  rw [hshift]
  exact hall (k + 0)

theorem invariant_induction {State Transition Task : Type}
    (invar : State → Transition → Prop) (cspec : Spec.T State Transition Task)
    (tr : Trace.T (State × Transition))
    (h1 : QuantifiedTemporal.Property (Spec.temporal cspec) tr)
    (h2 : ∀ st trans, (Trace.at_ tr 0 = (st, trans)) ∧ cspec.Init st trans →
        invar st trans)
    (h3 : ∀ k' : Nat, RefinesInvar invar cspec tr k' (Trace.at_ tr k').1
      (Trace.at_ tr (k'+1)).1 (Trace.at_ tr k').2 (Trace.at_ tr (k'+1)).2) :
    BaseTemporal.Property
      (BaseTemporal.T.always (BaseTemporal.T.t (Function_.arity1 invar)))
      tr := by
  intro k
  exact invariant_induction_helper invar cspec tr k h1 h2 h3

theorem trace_shift_at {State : Type} (trace : Trace.T State) (a b : Nat) :
    Trace.at_ (Trace.shift trace a) b = Trace.at_ trace (a + b) := by
  simp only [Trace.at_, Trace.shift, Nat.add_assoc]

theorem trace_zip_at {LState RState : Type} (ltrace : Trace.T LState)
    (rtrace : Trace.T RState)
    (k : Nat) : Trace.at_ (Trace.zip ltrace rtrace) k =
      (Trace.at_ ltrace k, Trace.at_ rtrace k) := by
  simp only [Trace.at_, Trace.zip, Nat.zero_add]

theorem soundness {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask)
    (h : Refines ref cspec aspec) :
    SpecAbstraction.Refines ref.interp cspec aspec := by
  obtain ⟨hlocal, hlocal2, htask⟩ := h
  intro tr hc
  have hae : ∀ task : ConcreteTask, BaseTemporal.Property
        (Measure.aeProp (Function_.arity1 (Spec.TemporalFair cspec.Fair task)))
        tr := fun task => hc (.fair task)
  let cmu := fun task : ConcreteTask =>
    Measure.traceExpansionMeasure tr
      (Function_.arity1 (Spec.TemporalFair cspec.Fair task)) (hae task)
  have hnext : ∀ k : Nat, (Trace.at_ tr (k+1)).1 =
        cspec.next (Trace.at_ tr k).1 (Trace.at_ tr k).2 := by
    intro k
    have hn := hc .next k
    simp only [BaseTemporal.Property, Function_.arity1, Spec.TemporalNext,
        trace_shift_at, Function.uncurry_apply_pair] at hn
    simpa using hn
  have hrinv : ∀ k : Nat, RefinesInvar ref.Invar cspec tr k (Trace.at_ tr k).1
      (Trace.at_ tr (k+1)).1 (Trace.at_ tr k).2 (Trace.at_ tr (k+1)).2 :=
        fun k =>
    (hlocal2 tr k _ _ _ _).2
  have hinv : ∀ k : Nat, ref.Invar (Trace.at_ tr k).1 (Trace.at_ tr k).2 := by
    intro k
    have hi := invariant_induction ref.Invar cspec tr hc
      (fun st trans hst => (hlocal tr 0 st trans hst).1) hrinv k
    simp only [BaseTemporal.Property, Function_.arity1, trace_shift_at,
        Nat.add_zero] at hi
    exact hi
  intro elem
  show BaseTemporal.Property
    (BaseTemporal.cofunctor (Function_.arity1 ref.interp)
    (Spec.temporalInterpretation aspec elem)) tr
  rw [TemporalCompatibility.establish]
  have hatr :
      ∀ k, Trace.at_ (Trace.functor (Function_.arity1 ref.interp) tr) k =
      ref.interp (Trace.at_ tr k).1 (Trace.at_ tr k).2 := fun _ => rfl
  cases elem with
  | init =>
    have hi :=
        (hlocal tr 0 (Trace.at_ tr 0).1 (Trace.at_ tr 0).2 ⟨rfl, hc .init⟩).2
    show aspec.Init
      (Trace.at_ (Trace.functor (Function_.arity1 ref.interp) tr) 0).1
      (Trace.at_ (Trace.functor (Function_.arity1 ref.interp) tr) 0).2
    rw [hatr]
    exact hi
  | next =>
    intro k
    show (Trace.at_
      (Trace.shift (Trace.functor (Function_.arity1 ref.interp) tr) k) 1).1 =
      aspec.next (Trace.at_
        (Trace.shift (Trace.functor (Function_.arity1 ref.interp) tr) k) 0).1
        (Trace.at_
            (Trace.shift (Trace.functor (Function_.arity1 ref.interp) tr) k)
            0).2
    rw [trace_shift_at, trace_shift_at, hatr, hatr, Nat.add_zero]
    exact (hlocal2 tr k _ _ _ _).1 ⟨rfl, rfl, hnext k, hinv k, hinv (k+1)⟩
  | fair task =>
    let atr := Trace.functor (Function_.arity1 ref.interp) tr
    let amu : Trace.T Nat :=
        { states := computeMeasure ref cspec aspec task tr cmu, offset := 0 }
    let aprop := Function_.arity1 (Spec.TemporalFair aspec.Fair task)
    let mtr := asTrace cmu
    have hmtr : ∀ k ctask, Trace.at_ mtr k ctask = Trace.at_ (cmu ctask) k := by
      intro k ctask
      simp only [mtr, asTrace, Trace.at_, Nat.zero_add]
    have htracks :
        BaseTemporal.Property (Measure.temporalTracksAE aprop Orders.Nat_)
        (Trace.zip atr amu) := by
      intro k
      show aprop (Trace.at_ (Trace.shift (Trace.zip atr amu) k) 0).1 ∨
        Orders.Nat_ (Trace.at_ (Trace.shift (Trace.zip atr amu) k) 1).2
          (Trace.at_ (Trace.shift (Trace.zip atr amu) k) 0).2
      rw [trace_shift_at, trace_shift_at, trace_zip_at,
          trace_zip_at, Nat.add_zero]
      have hmf : ∀ ctask, MeasuresFor cspec.Fair ctask (Trace.at_ tr k).1
          (Trace.at_ tr k).2
          (Trace.at_ mtr k ctask) (Trace.at_ mtr (k+1) ctask) := by
        intro ctask
        have hb := Measure.traceExpansionMeasure_spec tr
          (Function_.arity1 (Spec.TemporalFair cspec.Fair ctask)) (hae ctask) k
        simp only [BaseTemporal.Property, Function_.arity1, Measure.TracksAE,
          trace_shift_at,
          trace_zip_at, Nat.add_zero, Function.uncurry_apply_pair] at hb
        rw [hmtr, hmtr]
        exact hb
      have ht := htask tr mtr k task (Trace.at_ tr k).1 (Trace.at_ tr (k+1)).1
        (Trace.at_ tr k).2
        (Trace.at_ tr (k+1)).2 (Trace.at_ mtr k) (Trace.at_ mtr (k+1))
        ⟨rfl, rfl, rfl, rfl, hnext k, hinv k, hinv (k+1), hmf⟩
      have hamu : ∀ j, Trace.at_ amu j = ref.measure task tr mtr j := by
        intro j
        simp only [amu, Trace.at_, computeMeasure, computeMeasureAt,
            Nat.zero_add, mtr]
      rw [hamu, hamu]
      exact ht
    exact Measure.trace_contraction atr aprop amu Orders.Nat_
        Orders.nat_spec htracks

end SpecContextual
