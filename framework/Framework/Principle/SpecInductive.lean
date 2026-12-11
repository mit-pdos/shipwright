import Framework.Principle.SpecContextual

open Classical

namespace SpecInductive

structure Refinement
    (ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier AbstractState
    AbstractTransition AbstractTask AbstractCarrier : Type) where
  Lessf : Order.T ConcreteCarrier → Order.T AbstractCarrier
  interp : ConcreteState → ConcreteTransition →
      AbstractState × AbstractTransition
  measure : Order.T ConcreteCarrier → AbstractTask → ConcreteState →
    ConcreteTransition → (ConcreteTask → ConcreteCarrier) → AbstractCarrier
  Invar : ConcreteState → ConcreteTransition → Prop

def composeMeasure
    {State1 Transition1 Task1 Carrier1 State2 Transition2 Task2 Carrier2 Task3
    Carrier3 : Type} (lessf : Order.T Carrier1 → Order.T Carrier2)
    (interp12 : SpecAbstraction.T State1 Transition1 State2 Transition2)
    (measure12 : Order.T Carrier1 → Task2 → State1 → Transition1 →
        (Task1 → Carrier1) → Carrier2)
    (measure23 : Order.T Carrier2 → Task3 → State2 → Transition2 →
        (Task2 → Carrier2) → Carrier3) (less1 : Order.T Carrier1)
    (task3 : Task3) (st1 : State1) (trans1 : Transition1)
    (mu1 : (Task1 → Carrier1)) : Carrier3 :=
  let st2 := (interp12 st1 trans1).1
  let trans2 := (interp12 st1 trans1).2
  let less2 := lessf less1
  let mu2 := fun (task2 : Task2) => measure12 less1 task2 st1 trans1 mu1
  measure23 less2 task3 st2 trans2 mu2

def ComposeInvar {State1 Transition1 State2 Transition2 : Type}
    (invar1 : State1 → Transition1 → Prop)
    (invar2 : State2 → Transition2 → Prop)
    (interp12 : SpecAbstraction.T State1 Transition1 State2 Transition2)
    (st1 : State1) (trans1 : Transition1) : Prop :=
  let st2 := (interp12 st1 trans1).1
  let trans2 := (interp12 st1 trans1).2
  invar1 st1 trans1 ∧
  invar2 st2 trans2

def compose
    {State1 Transition1 Task1 Carrier1 State2 Transition2 Task2 Carrier2 State3
    Transition3 Task3 Carrier3 : Type}
    (ref12 : Refinement State1 Transition1 Task1 Carrier1 State2 Transition2
        Task2 Carrier2)
    (ref23 : Refinement State2 Transition2 Task2 Carrier2 State3 Transition3
        Task3 Carrier3) :
    Refinement State1 Transition1 Task1 Carrier1 State3 Transition3
      Task3 Carrier3 :=
  { Lessf := Function_.compose ref12.Lessf ref23.Lessf,
    interp := SpecAbstraction.compose ref12.interp ref23.interp,
    measure :=
      composeMeasure ref12.Lessf ref12.interp ref12.measure ref23.measure,
    Invar := ComposeInvar ref12.Invar ref23.Invar ref12.interp }

def MeasuresFor {State Transition Task Carrier : Type}
    (fair : Task → State → Transition → Prop)
    (less : Order.T Carrier) (task : Task) (st : State)
    (trans : Transition) (mu : Carrier) (mu' : Carrier) : Prop :=
  fair task st trans ∨ less mu' mu

def LivenessAssumptions
    {ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier
    AbstractState AbstractTransition AbstractTask AbstractCarrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition ConcreteTask
      ConcreteCarrier AbstractState
      AbstractTransition AbstractTask AbstractCarrier)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (less : Order.T ConcreteCarrier) (st : ConcreteState) (st' : ConcreteState)
    (trans : ConcreteTransition) (trans' : ConcreteTransition)
    (mu : ConcreteTask → ConcreteCarrier)
    (mu' : ConcreteTask → ConcreteCarrier) : Prop :=
  (st' = cspec.next st trans) ∧
  ref.Invar st trans ∧
  ref.Invar st' trans' ∧
  (∀ ctask, MeasuresFor cspec.Fair less ctask st trans (mu ctask) (mu' ctask))

def RefinesTask {ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier
    AbstractState AbstractTransition AbstractTask AbstractCarrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition ConcreteTask
      ConcreteCarrier AbstractState
      AbstractTransition AbstractTask AbstractCarrier)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask)
    (less : Order.T ConcreteCarrier) (atask : AbstractTask)
    (st : ConcreteState) (st' : ConcreteState)
    (trans : ConcreteTransition) (trans' : ConcreteTransition)
    (mu : ConcreteTask → ConcreteCarrier)
    (mu' : ConcreteTask → ConcreteCarrier) : Prop :=
  let ast := (ref.interp st trans).1
  let atrans := (ref.interp st trans).2
  let amu := ref.measure less atask st trans mu
  let amu' := ref.measure less atask st' trans' mu'
  LivenessAssumptions ref cspec less st st' trans trans' mu mu' →
  MeasuresFor aspec.Fair (ref.Lessf less) atask ast atrans amu amu'

def RefinesLocal {ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier
    AbstractState AbstractTransition AbstractTask AbstractCarrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition ConcreteTask
      ConcreteCarrier AbstractState
      AbstractTransition AbstractTask AbstractCarrier)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask)
    (st : ConcreteState) (trans : ConcreteTransition) : Prop :=
  let ast := (ref.interp st trans).1
  let atrans := (ref.interp st trans).2
  (cspec.Init st trans → ref.Invar st trans ∧ aspec.Init ast atrans)

def RefinesInvar {ConcreteState ConcreteTransition ConcreteTask : Type}
    (invar : ConcreteState → ConcreteTransition → Prop)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (st : ConcreteState) (st' : ConcreteState)
    (trans : ConcreteTransition) (trans' : ConcreteTransition) : Prop :=
  (st' = cspec.next st trans) ∧
  invar st trans →
  invar st' trans'

def RefinesNext {ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier
    AbstractState AbstractTransition AbstractTask AbstractCarrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition ConcreteTask
      ConcreteCarrier AbstractState
      AbstractTransition AbstractTask AbstractCarrier)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask)
    (st : ConcreteState) (st' : ConcreteState)
    (trans : ConcreteTransition) (trans' : ConcreteTransition) : Prop :=
  let ast := (ref.interp st trans).1
  let atrans := (ref.interp st trans).2
  let ast' := (ref.interp st' trans').1
  (st' = cspec.next st trans) ∧
  ref.Invar st trans ∧
  ref.Invar st' trans' →
  (ast' = aspec.next ast atrans)

def RefinesLocal2 {ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier
    AbstractState AbstractTransition AbstractTask AbstractCarrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition ConcreteTask
      ConcreteCarrier AbstractState
      AbstractTransition AbstractTask AbstractCarrier)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask)
    (st : ConcreteState) (st' : ConcreteState)
    (trans : ConcreteTransition) (trans' : ConcreteTransition) : Prop :=
  RefinesNext ref cspec aspec st st' trans trans' ∧
  RefinesInvar ref.Invar cspec st st' trans trans'

def Refines {ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier
    AbstractState AbstractTransition AbstractTask AbstractCarrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition ConcreteTask
      ConcreteCarrier AbstractState
      AbstractTransition AbstractTask AbstractCarrier)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask) : Prop :=
  (∀ less, Order.WellFounded less → Order.WellFounded (ref.Lessf less)) ∧
  (∀ st trans, RefinesLocal ref cspec aspec st trans) ∧
  (∀ st st' trans trans', RefinesLocal2 ref cspec aspec st st' trans trans') ∧
  (∀ less atask st st' trans trans' mu mu',
    RefinesTask ref cspec aspec less atask st st' trans trans' mu mu')

theorem transitivity
    {State1 Transition1 Task1 Carrier1 State2 Transition2 Task2 Carrier2 State3
    Transition3 Task3 Carrier3 : Type}
    (ref12 : Refinement State1 Transition1 Task1 Carrier1 State2 Transition2
        Task2 Carrier2)
    (ref23 : Refinement State2 Transition2 Task2 Carrier2 State3 Transition3
        Task3 Carrier3) (spec1 : Spec.T State1 Transition1 Task1)
    (spec2 : Spec.T State2 Transition2 Task2)
    (spec3 : Spec.T State3 Transition3 Task3) (h1 : Refines ref12 spec1 spec2)
    (h2 : Refines ref23 spec2 spec3) :
    Refines (compose ref12 ref23) spec1 spec3 := by
  obtain ⟨hwf12, hlocal12, hlocal2_12, htask12⟩ := h1
  obtain ⟨hwf23, hlocal23, hlocal2_23, htask23⟩ := h2
  refine ⟨fun less hless => hwf23 _ (hwf12 _ hless), ?_, ?_, ?_⟩
  ·
    intro st1 trans1 hinit1
    obtain ⟨hinv1, hinit2⟩ := hlocal12 st1 trans1 hinit1
    obtain ⟨hinv2, hinit3⟩ := hlocal23 _ _ hinit2
    exact ⟨⟨hinv1, hinv2⟩, hinit3⟩
  ·
    intro st1 st1' trans1 trans1'
    obtain ⟨hnext12, hinvar12⟩ := hlocal2_12 st1 st1' trans1 trans1'
    have hl23 :=
      hlocal2_23 (ref12.interp st1 trans1).1 (ref12.interp st1' trans1').1
      (ref12.interp st1 trans1).2 (ref12.interp st1' trans1').2
    obtain ⟨hnext23, hinvar23⟩ := hl23
    refine ⟨?_, ?_⟩
    · rintro ⟨hst1', ⟨hinv1, hinv2⟩, ⟨hinv1', hinv2'⟩⟩
      exact hnext23 ⟨hnext12 ⟨hst1', hinv1, hinv1'⟩, hinv2, hinv2'⟩
    · rintro ⟨hst1', ⟨hinv1, hinv2⟩⟩
      have hinv1' := hinvar12 ⟨hst1', hinv1⟩
      exact ⟨hinv1', hinvar23 ⟨hnext12 ⟨hst1', hinv1, hinv1'⟩, hinv2⟩⟩
  ·
    intro less1 task3 st1 st1' trans1 trans1' mu1 mu1' hla
    obtain ⟨hst1', ⟨hinv1, hinv2⟩, ⟨hinv1', hinv2'⟩, hmf1⟩ := hla
    have hst2' := (hlocal2_12 st1 st1' trans1 trans1').1 ⟨hst1', hinv1, hinv1'⟩
    have hmf2 : ∀ task2, MeasuresFor spec2.Fair (ref12.Lessf less1) task2
        (ref12.interp st1 trans1).1 (ref12.interp st1 trans1).2
        (ref12.measure less1 task2 st1 trans1 mu1)
        (ref12.measure less1 task2 st1' trans1' mu1') := fun task2 =>
      htask12 less1 task2 st1 st1' trans1 trans1' mu1 mu1'
          ⟨hst1', hinv1, hinv1', hmf1⟩
    exact htask23 (ref12.Lessf less1) task3 (ref12.interp st1 trans1).1
      (ref12.interp st1' trans1').1 (ref12.interp st1 trans1).2
        (ref12.interp st1' trans1').2
      (fun task2 => ref12.measure less1 task2 st1 trans1 mu1)
      (fun task2 => ref12.measure less1 task2 st1' trans1' mu1')
      ⟨hst2', hinv2, hinv2', hmf2⟩

theorem invariant_induction_helper {State Transition Task : Type}
    (invar : State → Transition → Prop) (cspec : Spec.T State Transition Task)
    (tr : Trace.T (State × Transition)) (k : Nat)
    (h1 : QuantifiedTemporal.Property (Spec.temporal cspec) tr)
    (h2 : ∀ st trans, cspec.Init st trans → invar st trans)
    (h3 : ∀ k' : Nat, RefinesInvar invar cspec (Trace.at_ tr k').1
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
    simp only [BaseTemporal.Property,
      Function_.arity1, Spec.TemporalNext, hshift,
        Function.uncurry_apply_pair] at hn
    simpa using hn
  have hall : ∀ n : Nat, invar (Trace.at_ tr n).1 (Trace.at_ tr n).2 := by
    intro n
    induction n with
    | zero => exact h2 _ _ hinit
    | succ n ih => exact h3 n ⟨hnext n, ih⟩
  show Function_.arity1 invar (Trace.at_ (Trace.shift tr k) 0)
  rw [hshift]
  exact hall (k + 0)

theorem invariant_induction {State Transition Task : Type}
    (invar : State → Transition → Prop) (cspec : Spec.T State Transition Task)
    (tr : Trace.T (State × Transition))
    (h1 : QuantifiedTemporal.Property (Spec.temporal cspec) tr)
    (h2 : ∀ st trans, cspec.Init st trans → invar st trans)
    (h3 : ∀ k' : Nat, RefinesInvar invar cspec (Trace.at_ tr k').1
      (Trace.at_ tr (k'+1)).1 (Trace.at_ tr k').2 (Trace.at_ tr (k'+1)).2) :
    BaseTemporal.Property
      (BaseTemporal.T.always (BaseTemporal.T.t (Function_.arity1 invar)))
      tr := by
  intro k
  exact invariant_induction_helper invar cspec tr k h1 h2 h3

noncomputable def embedMeasureToNat {Carrier : Type} (less : Order.T Carrier)
    (tr : Trace.T Carrier) (h : Order.WellFounded less) : Trace.T Carrier →
      Trace.T Nat :=
  have h' : Order.WellFoundedTrace less tr := h tr
  let fn := Classical.choose h'
  fn

def embedMeasureHelper
    {ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier
    AbstractTask AbstractCarrier : Type} (less : Order.T ConcreteCarrier)
    (measure : Order.T ConcreteCarrier → AbstractTask → ConcreteState →
      ConcreteTransition →
      (ConcreteTask → Nat) → AbstractCarrier) (task : AbstractTask)
    (tr : Trace.T (ConcreteState × ConcreteTransition))
    (mu : Trace.T (ConcreteTask → Nat)) : Trace.T AbstractCarrier :=
  let amu := fun (k : Nat) =>
    measure less task (Trace.at_ tr k).1 (Trace.at_ tr k).2 (Trace.at_ mu k)
  { states := amu, offset := 0 }

noncomputable def embedMeasure
    {ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier
    AbstractTask AbstractCarrier : Type} (less : Order.T ConcreteCarrier)
    (lessf : Order.T ConcreteCarrier → Order.T AbstractCarrier)
    (measure : Order.T ConcreteCarrier → AbstractTask → ConcreteState →
      ConcreteTransition → (ConcreteTask → Nat) → AbstractCarrier)
    (h : Order.WellFounded (lessf less)) (task : AbstractTask)
    (tr : Trace.T (ConcreteState × ConcreteTransition))
    (mu : Trace.T (ConcreteTask → Nat)) (k : Nat) : Nat :=
  let amu := embedMeasureHelper less measure task tr mu
  Trace.at_ (embedMeasureToNat (lessf less) amu h amu) k

noncomputable def embed
    {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask AbstractCarrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition ConcreteTask
      Nat AbstractState AbstractTransition AbstractTask AbstractCarrier)
    (h : Order.WellFounded (ref.Lessf Orders.Nat_)) :
    SpecContextual.Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask :=
  { interp := ref.interp,
    measure := embedMeasure Orders.Nat_ ref.Lessf ref.measure h,
    Invar := ref.Invar }

theorem refines_embedded
    {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask AbstractCarrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition ConcreteTask
      Nat AbstractState AbstractTransition AbstractTask AbstractCarrier)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask)
    (h : Refines ref cspec aspec) :
    ∃ hwf : Order.WellFounded (ref.Lessf Orders.Nat_),
      SpecContextual.Refines (embed ref hwf) cspec aspec := by
  obtain ⟨hwf, hlocal, hlocal2, htask⟩ := h
  have hwfn : Order.WellFounded (ref.Lessf Orders.Nat_) := hwf _ Orders.nat_spec
  refine ⟨hwfn, ?_, ?_, ?_⟩
  ·
    rintro trace k st trans ⟨_, hinit⟩
    exact hlocal st trans hinit
  ·
    intro trace k st st' trans trans'
    obtain ⟨hnext, hinvar⟩ := hlocal2 st st' trans trans'
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, hst', hinv, hinv'⟩
      exact hnext ⟨hst', hinv, hinv'⟩
    · rintro ⟨_, _, hst', hinv⟩
      exact hinvar ⟨hst', hinv⟩
  ·
    intro trace cmu k atask st st' trans trans' mu mu' hla
    obtain ⟨htr, htr', hcmu, hcmu', hst', hinv, hinv', hmf⟩ := hla
    have ht := htask Orders.Nat_ atask st st' trans trans' mu mu'
        ⟨hst', hinv, hinv', hmf⟩
    rcases ht with hf | hlt
    · exact Or.inl hf
    · refine Or.inr ?_
      let amu := embedMeasureHelper Orders.Nat_ ref.measure atask trace cmu
      have hfn : Order.WellFoundedTraceMeasure (ref.Lessf Orders.Nat_) amu
          (embedMeasureToNat (ref.Lessf Orders.Nat_) amu hwfn) :=
        Classical.choose_spec (hwfn amu)
      have hless : Order.TraceLess (ref.Lessf Orders.Nat_) amu k := by
        simp only [Order.TraceLess, amu, embedMeasureHelper,
            Trace.at_, Nat.zero_add]
        simp only [Trace.at_] at htr htr' hcmu hcmu'
        rw [htr, htr', hcmu, hcmu']
        exact hlt
      exact hfn k hless

end SpecInductive
