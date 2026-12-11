import Framework.Temporal

open Classical

namespace Spec

structure T (State Transition Task : Type) where
  Init : State → Transition → Prop
  next : State → Transition → State
  Fair : Task → State → Transition → Prop

def TemporalNext {State Transition : Type} (next : State → Transition → State)
    (x0 : State × Transition) (x1 : State × Transition) : Prop :=
  x1.1 = next x0.1 x0.2

def TemporalFair {State Transition Task : Type}
    (fair : Task → State → Transition → Prop) (task : Task) (st : State)
    (tr : Transition) : Prop :=
  fair task st tr

inductive TemporalCarrier (Task : Type) where
  | init
  | next
  | fair (task : Task)

def temporalInterpretation {State Transition Task : Type}
    (spec : T State Transition Task) (carrier : TemporalCarrier Task) :
    BaseTemporal.T (State × Transition) :=
  match carrier with
  | .init => BaseTemporal.T.t (Function_.arity1 spec.Init)
  | .next => BaseTemporal.T.always
      (BaseTemporal.T.t2 (Function_.arity1 (TemporalNext spec.next)))
  | .fair task =>
    BaseTemporal.T.always (BaseTemporal.T.eventually
      (BaseTemporal.T.t (Function_.arity1 (TemporalFair spec.Fair task))))

def temporal {State Transition Task : Type} (spec : T State Transition Task) :
    QuantifiedTemporal.T (State × Transition) (TemporalCarrier Task) :=
  QuantifiedTemporal.T.forAll
    (temporalInterpretation (State := State) (Transition := Transition)
    (Task := Task) spec)

def Refines {State Transition Task : Type} (cspec : T State Transition Task)
    (aspec : T State Transition Task) : Prop :=
  Function_.Implies (QuantifiedTemporal.Property (temporal cspec))
    (QuantifiedTemporal.Property (temporal aspec))

end Spec

namespace SimpleSpec

structure T (State Transition Task : Type) where
  Init : State → Prop
  next : State → Transition → State
  Fair : Task → State → Transition → Prop

def embed {State Transition Task : Type} (spec : T State Transition Task) :
    Spec.T State Transition Task :=
  let tinit := Function_.eager
    (Function_.compose spec.Init (Function_.constant (Domain := Transition)))
  { Init := tinit, next := spec.next, Fair := spec.Fair }

end SimpleSpec

namespace TerminalSpec

structure T (State Transition Task : Type) where
  Init : State → Prop
  next : State → Transition → State
  Fair : Task → State → Transition → Prop

def Fair {State Transition Task : Type}
    (fair : Task → State → Transition → Prop) (task : Task) (st : State)
    (tr : Transition) : Prop :=
  fair task st tr ∨ ∀ tr0, ¬ fair task st tr0

def embed {State Transition Task : Type} (spec : T State Transition Task) :
    SimpleSpec.T State Transition Task :=
  { Init := spec.Init, next := spec.next, Fair := Fair spec.Fair }

end TerminalSpec

namespace TestSpec

def Fair {State Transition Task : Type}
    (fair : Task → State → Transition → Prop) (task : Task) (st : State)
    (tr : Transition) : Prop :=
  fair task st tr ∨ ∀ tr0, ¬ fair task st tr0

def MakeFair {State Transition Task : Type} (cond : Task → State → Prop)
    (act : Task → State → Transition → Prop) (task : Task) (st : State)
    (tr : Transition) : Prop :=
  cond task st → act task st tr

theorem temp {State Transition Task : Type} (cond : Task → State → Prop)
    (act : Task → State → Transition → Prop) :
    ∀ task st tr, MakeFair cond act task st tr →
      Fair (MakeFair cond act) task st tr := by
  intro task st tr h
  exact Or.inl h

end TestSpec

namespace SpecAbstraction

abbrev T (ConcreteState ConcreteTransition AbstractState
    AbstractTransition : Type) :=
  ConcreteState → ConcreteTransition → AbstractState × AbstractTransition

def temporalInterpretation
    {ConcreteState ConcreteTransition AbstractState AbstractTransition
    AbstractTask : Type}
    (interp : T ConcreteState ConcreteTransition AbstractState
        AbstractTransition)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask) :
    Spec.TemporalCarrier AbstractTask →
      BaseTemporal.T (ConcreteState × ConcreteTransition) :=
  Function_.compose (Spec.temporalInterpretation aspec)
    (BaseTemporal.cofunctor (Function_.arity1 interp))

def temporal {ConcreteState ConcreteTransition AbstractState AbstractTransition
    AbstractTask : Type}
    (interp : T ConcreteState ConcreteTransition AbstractState
        AbstractTransition)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask) :
    QuantifiedTemporal.T (ConcreteState × ConcreteTransition)
      (Spec.TemporalCarrier AbstractTask) :=
  QuantifiedTemporal.T.forAll (temporalInterpretation interp aspec)

def Refines
    {ConcreteState ConcreteTransition ConcreteTask AbstractState
      AbstractTransition AbstractTask : Type}
    (interp : T ConcreteState ConcreteTransition AbstractState
        AbstractTransition)
    (cspec : Spec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : Spec.T AbstractState AbstractTransition AbstractTask) : Prop :=
  Function_.Implies (QuantifiedTemporal.Property (Spec.temporal cspec))
    (QuantifiedTemporal.Property (temporal interp aspec))

def compose {State1 Transition1 State2 Transition2 State3 Transition3 : Type}
    (interp12 : T State1 Transition1 State2 Transition2)
    (interp23 : T State2 Transition2 State3 Transition3) :
    T State1 Transition1 State3 Transition3 :=
  Function_.arity12
    (Function_.compose (Function_.arity1 interp12) (Function_.arity1 interp23))

end SpecAbstraction

namespace SimpleSpecAbstraction

structure T
    (ConcreteState ConcreteTransition AbstractState AbstractTransition : Type)
    where
  st : ConcreteState → AbstractState
  trans : ConcreteTransition → AbstractTransition

def identity {State Transition : Type} : T State Transition State Transition :=
  ⟨Function_.identity, Function_.identity⟩

def compose {State1 Transition1 State2 Transition2 State3 Transition3 : Type}
    (interp12 : T State1 Transition1 State2 Transition2)
    (interp23 : T State2 Transition2 State3 Transition3) :
    T State1 Transition1 State3 Transition3 :=
  { st := Function_.compose interp12.st interp23.st,
    trans := Function_.compose interp12.trans interp23.trans }

def embed
    {ConcreteState ConcreteTransition AbstractState AbstractTransition : Type}
    (interp : T ConcreteState ConcreteTransition AbstractState
        AbstractTransition) :
    SpecAbstraction.T ConcreteState ConcreteTransition AbstractState
      AbstractTransition :=
  fun (st : ConcreteState) (trans : ConcreteTransition) =>
    (interp.st st, interp.trans trans)

def Equiv {CS CT AS AT : Type} (abs : T CS CT AS AT) (abs' : T CS CT AS AT) :
    Prop :=
  Function_.Equiv abs.st abs'.st ∧
  Function_.Equiv abs.trans abs'.trans

end SimpleSpecAbstraction
