import Framework.Principle.SpecInductive

open Classical

namespace SimpleInductiveExtended

structure Refinement
    (ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier AbstractState
    AbstractTransition AbstractTask AbstractCarrier : Type) where
  Lessf : Order.T ConcreteCarrier → Order.T AbstractCarrier
  st : ConcreteState → AbstractState
  tr : ConcreteState → ConcreteTransition → AbstractTransition
  measure : Order.T ConcreteCarrier → AbstractTask → ConcreteState →
    ConcreteTransition → (ConcreteTask → ConcreteCarrier) → AbstractCarrier
  Invar : ConcreteState → Prop

def identityMeasure {State Transition Task Carrier : Type}
    (less : Order.T Carrier) (task : Task)
    (st : State) (trans : Transition) (mu : Task → Carrier) : Carrier :=
  mu task

def identityTransition {State Transition : Type} (st : State)
    (trans : Transition) : Transition :=
  trans

def identityRefinement {State Transition Task Carrier : Type} :
    Refinement State Transition Task Carrier State Transition Task Carrier :=
  { Lessf := Function_.identity, st := Function_.identity (T := State), tr :=
      identityTransition,
    measure := identityMeasure, Invar := Function_.constant True }

def identityRefinementT {State Transition Task Carrier : Type} :
    Refinement State Transition Task Carrier State Transition Task Carrier :=
  identityRefinement (State := State) (Transition := Transition) (Task := Task)
    (Carrier := Carrier)

structure RefinementSafeCore (ConcreteState ConcreteTransition AbstractState
    AbstractTransition : Type) where
  st : ConcreteState → AbstractState
  tr : ConcreteState → ConcreteTransition → AbstractTransition
  Invar : ConcreteState → Prop

def safeCore
    {ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier AbstractState
    AbstractTransition AbstractTask AbstractCarrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition ConcreteTask
      ConcreteCarrier AbstractState
      AbstractTransition AbstractTask AbstractCarrier) :
    RefinementSafeCore ConcreteState ConcreteTransition AbstractState
      AbstractTransition :=
  { st := ref.st, tr := ref.tr, Invar := ref.Invar }

def composeMeasureHelper
    {State1 Transition1 Task1 Carrier1 Task2 Carrier2 : Type}
    (measure12 : Order.T Carrier1 → Task2 → State1 → Transition1 →
        (Task1 → Carrier1) → Carrier2)
    (less1 : Order.T Carrier1) (st1 : State1) (trans1 : Transition1)
    (mu1 : Task1 → Carrier1) (task2 : Task2) : Carrier2 :=
  measure12 less1 task2 st1 trans1 mu1

def composeMeasure
    {State1 Transition1 Task1 Carrier1 State2 Transition2 Task2 Carrier2 Task3
    Carrier3 : Type} (lessf : Order.T Carrier1 → Order.T Carrier2)
    (st12 : State1 → State2) (tr12 : State1 → Transition1 → Transition2)
    (measure12 : Order.T Carrier1 → Task2 → State1 → Transition1 →
        (Task1 → Carrier1) → Carrier2)
    (measure23 : Order.T Carrier2 → Task3 → State2 → Transition2 →
        (Task2 → Carrier2) → Carrier3) (less1 : Order.T Carrier1)
    (task3 : Task3) (st1 : State1) (trans1 : Transition1)
    (mu1 : (Task1 → Carrier1)) : Carrier3 :=
  let st2 := st12 st1
  let trans2 := tr12 st1 trans1
  let less2 := lessf less1
  let mu2 := composeMeasureHelper measure12 less1 st1 trans1 mu1
  measure23 less2 task3 st2 trans2 mu2

def ComposeInvar {State1 State2 : Type} (invar1 : State1 → Prop)
    (invar2 : State2 → Prop) (st12 : State1 → State2) (st1 : State1) : Prop :=
  let st2 := st12 st1
  invar1 st1 ∧
  invar2 st2

def composeTransition
    {State1 Transition1 State2 Transition2 State3 Transition3 : Type}
    (st12 : State1 → State2) (st23 : State2 → State3)
    (tr12 : State1 → Transition1 → Transition2)
    (tr23 : State2 → Transition2 → Transition3) (st1 : State1)
    (tr1 : Transition1) : Transition3 :=
  tr23 (st12 st1) (tr12 st1 tr1)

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
    st := Function_.compose ref12.st ref23.st,
    tr := composeTransition ref12.st ref23.st ref12.tr ref23.tr,
    measure :=
      composeMeasure ref12.Lessf ref12.st ref12.tr ref12.measure ref23.measure,
    Invar := ComposeInvar ref12.Invar ref23.Invar ref12.st }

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
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (less : Order.T ConcreteCarrier) (st : ConcreteState) (st' : ConcreteState)
    (trans : ConcreteTransition) (trans' : ConcreteTransition)
    (mu : ConcreteTask → ConcreteCarrier)
    (mu' : ConcreteTask → ConcreteCarrier) : Prop :=
  (st' = cspec.next st trans) ∧
  ref.Invar st ∧
  ref.Invar st' ∧
  (∀ ctask, MeasuresFor cspec.Fair less ctask st trans (mu ctask) (mu' ctask))

def RefinesTask {ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier
    AbstractState AbstractTransition AbstractTask AbstractCarrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition ConcreteTask
      ConcreteCarrier AbstractState
      AbstractTransition AbstractTask AbstractCarrier)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask)
    (less : Order.T ConcreteCarrier) (atask : AbstractTask)
    (st : ConcreteState) (st' : ConcreteState)
    (trans : ConcreteTransition) (trans' : ConcreteTransition)
    (mu : ConcreteTask → ConcreteCarrier)
    (mu' : ConcreteTask → ConcreteCarrier) : Prop :=
  let ast := ref.st st
  let atrans := ref.tr st trans
  let amu := ref.measure less atask st trans mu
  let amu' := ref.measure less atask st' trans' mu'
  LivenessAssumptions ref cspec less st st' trans trans' mu mu' →
  MeasuresFor aspec.Fair (ref.Lessf less) atask ast atrans amu amu'

def RefinesLocal {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask : Type}
    (ref : RefinementSafeCore ConcreteState ConcreteTransition AbstractState
        AbstractTransition)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask)
    (st : ConcreteState) (trans : ConcreteTransition) : Prop :=
  let ast := ref.st st
  let atrans := ref.tr st trans
  let st' := cspec.next st trans
  let ast' := ref.st st'
  ref.Invar st →
  ref.Invar st' ∧
  (ast' = aspec.next ast atrans)

def RefinesInit {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask : Type}
    (ref : RefinementSafeCore ConcreteState ConcreteTransition AbstractState
        AbstractTransition)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask)
    (st : ConcreteState) : Prop :=
  cspec.Init st → ref.Invar st ∧ aspec.Init (ref.st st)

def Refines {ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier
    AbstractState AbstractTransition AbstractTask AbstractCarrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition ConcreteTask
      ConcreteCarrier AbstractState
      AbstractTransition AbstractTask AbstractCarrier)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask) :
      Prop :=
  (∀ less, Order.WellFounded less → Order.WellFounded (ref.Lessf less)) ∧
  (∀ st, RefinesInit (safeCore ref) cspec aspec st) ∧
  (∀ st trans, RefinesLocal (safeCore ref) cspec aspec st trans) ∧
  (∀ less atask st st' trans trans' mu mu',
    RefinesTask ref cspec aspec less atask st st' trans trans' mu mu')

theorem identity_refines {State Transition Task Carrier : Type}
    (spec : SimpleSpec.T State Transition Task) :
    Refines (identityRefinementT (State := State) (Transition := Transition)
      (Task := Task) (Carrier := Carrier)) spec spec := by
  refine ⟨fun less hless => hless, ?_, ?_, ?_⟩
  · intro st h
    exact ⟨trivial, h⟩
  · intro st trans _
    exact ⟨trivial, rfl⟩
  · intro less atask st st' trans trans' mu mu' hla
    exact hla.2.2.2 atask

theorem transitivity
    {State1 Transition1 Task1 Carrier1 State2 Transition2 Task2 Carrier2 State3
    Transition3 Task3 Carrier3 : Type}
    (ref12 : Refinement State1 Transition1 Task1 Carrier1 State2 Transition2
        Task2 Carrier2)
    (ref23 : Refinement State2 Transition2 Task2 Carrier2 State3 Transition3
        Task3 Carrier3) (spec1 : SimpleSpec.T State1 Transition1 Task1)
    (spec2 : SimpleSpec.T State2 Transition2 Task2)
    (spec3 : SimpleSpec.T State3 Transition3 Task3)
    (h1 : Refines ref12 spec1 spec2) (h2 : Refines ref23 spec2 spec3) :
    Refines (compose ref12 ref23) spec1 spec3 := by
  obtain ⟨hwf12, hinit12, hlocal12, htask12⟩ := h1
  obtain ⟨hwf23, hinit23, hlocal23, htask23⟩ := h2
  refine ⟨fun less hless => hwf23 _ (hwf12 _ hless), ?_, ?_, ?_⟩
  ·
    intro st1 hinit1
    obtain ⟨hinv1, hinit2⟩ := hinit12 st1 hinit1
    obtain ⟨hinv2, hinit3⟩ := hinit23 _ hinit2
    exact ⟨⟨hinv1, hinv2⟩, hinit3⟩
  ·
    intro st1 trans1 hinv
    obtain ⟨hinv1, hinv2⟩ := hinv
    obtain ⟨hinv1', hst2'⟩ := hlocal12 st1 trans1 hinv1
    obtain ⟨hinv2', hst3'⟩ :=
        hlocal23 (ref12.st st1) (ref12.tr st1 trans1) hinv2
    simp only [safeCore] at hst2' hinv2' hst3'
    refine ⟨⟨hinv1', ?_⟩, ?_⟩
    · show ref23.Invar (ref12.st (spec1.next st1 trans1))
      rw [hst2']; exact hinv2'
    · show ref23.st (ref12.st (spec1.next st1 trans1)) = _
      rw [hst2']; exact hst3'
  ·
    intro less1 task3 st1 st1' trans1 trans1' mu1 mu1' hla
    obtain ⟨hst1', ⟨hinv1, hinv2⟩, ⟨hinv1', hinv2'⟩, hmf1⟩ := hla
    have hst2' :
        ref12.st st1' = spec2.next (ref12.st st1) (ref12.tr st1 trans1) := by
      rw [hst1']; exact (hlocal12 st1 trans1 hinv1).2
    have hmf2 :
        ∀ task2, MeasuresFor spec2.Fair (ref12.Lessf less1) task2 (ref12.st st1)
        (ref12.tr st1 trans1) (ref12.measure less1 task2 st1 trans1 mu1)
        (ref12.measure less1 task2 st1' trans1' mu1') := fun task2 =>
      htask12 less1 task2 st1 st1' trans1 trans1' mu1 mu1'
          ⟨hst1', hinv1, hinv1', hmf1⟩
    exact htask23 (ref12.Lessf less1) task3 (ref12.st st1) (ref12.st st1')
      (ref12.tr st1 trans1) (ref12.tr st1' trans1')
      (composeMeasureHelper ref12.measure less1 st1 trans1 mu1)
      (composeMeasureHelper ref12.measure less1 st1' trans1' mu1')
      ⟨hst2', hinv2, hinv2', hmf2⟩

def embedInterp {ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier
    AbstractState AbstractTransition AbstractTask AbstractCarrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition ConcreteTask
      ConcreteCarrier AbstractState
      AbstractTransition AbstractTask AbstractCarrier) (st : ConcreteState)
    (tr : ConcreteTransition) : AbstractState × AbstractTransition :=
  (ref.st st, ref.tr st tr)

def embed {ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier
    AbstractState AbstractTransition AbstractTask AbstractCarrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition ConcreteTask
      ConcreteCarrier AbstractState
      AbstractTransition AbstractTask AbstractCarrier) :
    SpecInductive.Refinement ConcreteState ConcreteTransition ConcreteTask
      ConcreteCarrier
      AbstractState AbstractTransition AbstractTask AbstractCarrier :=
  { Lessf := ref.Lessf,
    interp := embedInterp ref,
    measure := ref.measure,
    Invar := Function_.eager (Function_.compose ref.Invar
          (Function_.constant (Domain := ConcreteTransition))) }

theorem refines_embedded
    {ConcreteState ConcreteTransition ConcreteTask ConcreteCarrier
    AbstractState AbstractTransition AbstractTask AbstractCarrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition ConcreteTask
      ConcreteCarrier AbstractState
      AbstractTransition AbstractTask AbstractCarrier)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask)
    (h : Refines ref cspec aspec) :
    SpecInductive.Refines (embed ref) (SimpleSpec.embed cspec)
    (SimpleSpec.embed aspec) := by
  obtain ⟨hwf, hinit, hlocal, htask⟩ := h
  refine ⟨hwf, ?_, ?_, ?_⟩
  ·
    intro st trans hi
    exact hinit st hi
  ·
    intro st st' trans trans'
    refine ⟨?_, ?_⟩
    · rintro ⟨hst', hinv, _⟩
      show ref.st st' = aspec.next (ref.st st) (ref.tr st trans)
      rw [hst']; exact (hlocal st trans hinv).2
    · rintro ⟨hst', hinv⟩
      show ref.Invar st'
      rw [hst']; exact (hlocal st trans hinv).1
  ·
    intro less atask st st' trans trans' mu mu' hla
    exact htask less atask st st' trans trans' mu mu' hla

end SimpleInductiveExtended
