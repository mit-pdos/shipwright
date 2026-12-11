import Framework.Principle.PairOrder
import Framework.Principle.SimpleInductiveExtended

open Classical

namespace SimpleInductive

structure Refinement
    (ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix : Type) where
  Less : Order.T Prefix
  st : ConcreteState → AbstractState
  tr : ConcreteState → ConcreteTransition → AbstractTransition
  measure : AbstractTask → ConcreteState → Prefix × ConcreteTask
  Invar : ConcreteState → Prop

def identityMeasure {State Task : Type} (task : Task) (st : State) :
    Nat × Task :=
  (0, task)

def identityRefinement {State Transition Task : Type} :
    Refinement State Transition Task State Transition Task Nat :=
  { Less := Orders.Nat_, st := Function_.identity (T := State),
    tr := SimpleInductiveExtended.identityTransition, measure :=
      identityMeasure,
    Invar := Function_.constant True }

def composeMeasure {State1 Task1 Prefix1 State2 Task2 Prefix2 Task3 : Type}
    (interp12 : State1 → State2) (measure12 : Task2 → State1 → Prefix1 × Task1)
    (measure23 : Task3 → State2 → Prefix2 × Task2) (task3 : Task3)
    (st1 : State1) : (Prefix2 × Prefix1) × Task1 :=
  let st2 := interp12 st1
  let pfx2 := (measure23 task3 st2).1
  let task2 := (measure23 task3 st2).2
  let pfx1 := (measure12 task2 st1).1
  let task1 := (measure12 task2 st1).2
  ((pfx2, pfx1), task1)

def ComposeInvar {State1 State2 : Type} (invar1 : State1 → Prop)
    (invar2 : State2 → Prop) (st12 : State1 → State2) (st1 : State1) : Prop :=
  let st2 := st12 st1
  invar1 st1 ∧
  invar2 st2

def compose
    {State1 Transition1 Task1 Prefix1 State2 Transition2 Task2 Prefix2 State3
    Transition3 Task3 : Type}
    (ref12 : Refinement State1 Transition1 Task1 State2
        Transition2 Task2 Prefix1)
    (ref23 : Refinement State2 Transition2 Task2 State3 Transition3
        Task3 Prefix2) :
    Refinement State1 Transition1 Task1 State3 Transition3 Task3
      (Prefix2 × Prefix1) :=
  { Less := PairOrder.F ref23.Less ref12.Less,
    st := Function_.compose ref12.st ref23.st,
    tr := SimpleInductiveExtended.composeTransition ref12.st ref23.st
      ref12.tr ref23.tr,
    measure := composeMeasure ref12.st ref12.measure ref23.measure,
    Invar := ComposeInvar ref12.Invar ref23.Invar ref12.st }

def RefinesInit {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask)
    (st : ConcreteState) : Prop :=
  cspec.Init st → ref.Invar st ∧ aspec.Init (ref.st st)

def RefinesLocal {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix)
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

def RefinesTask {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask)
    (atask : AbstractTask) (st : ConcreteState)
    (trans : ConcreteTransition) : Prop :=
  let st' := cspec.next st trans
  let ast := ref.st st
  let atrans := ref.tr st trans
  let amu := (ref.measure atask st).1
  let ctask := (ref.measure atask st).2
  let amu' := (ref.measure atask st').1
  let ctask' := (ref.measure atask st').2
  ref.Invar st →
  aspec.Fair atask ast atrans ∨
  ref.Less amu' amu ∨
  (¬ cspec.Fair ctask st trans ∧ amu = amu' ∧ ctask = ctask')

def Refines {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask) :
      Prop :=
  Order.WellFounded ref.Less ∧
  (∀ st, RefinesInit ref cspec aspec st) ∧
  (∀ st trans, RefinesLocal ref cspec aspec st trans) ∧
  (∀ atask st trans, RefinesTask ref cspec aspec atask st trans)

def TransitionEquiv {A B C : Type} (fn1 : A → B → C) (fn2 : A → B → C) : Prop :=
  ∀ a b, fn1 a b = fn2 a b

def EmbedLess {Prefix Carrier : Type} (less : Order.T Prefix)
    (lessm : Order.T Carrier) : Order.T (Prefix × Carrier) :=
  PairOrder.F less lessm

def embedMeasure
    {ConcreteState ConcreteTransition ConcreteTask AbstractTask Prefix
    Carrier : Type}
    (measure : AbstractTask → ConcreteState → Prefix × ConcreteTask)
    (less : Order.T Carrier) (atask : AbstractTask) (st : ConcreteState)
    (trans : ConcreteTransition) (mu : (ConcreteTask → Carrier)) :
    Prefix × Carrier :=
  let cmu := measure atask st
  (cmu.1, mu cmu.2)

def embed
    {ConcreteState ConcreteTransition ConcreteTask AbstractState
      AbstractTransition AbstractTask Prefix Carrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix) :
    SimpleInductiveExtended.Refinement ConcreteState ConcreteTransition
      ConcreteTask Carrier
      AbstractState AbstractTransition AbstractTask (Prefix × Carrier) :=
  { Lessf := EmbedLess ref.Less,
    st := ref.st,
    tr := ref.tr,
    measure := embedMeasure ref.measure,
    Invar := ref.Invar }

def embedC
    {ConcreteState ConcreteTransition ConcreteTask AbstractState
      AbstractTransition AbstractTask Prefix Carrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix) :
    SimpleInductiveExtended.Refinement ConcreteState ConcreteTransition
      ConcreteTask Carrier
      AbstractState AbstractTransition AbstractTask (Prefix × Carrier) :=
  embed ref

structure Semirefinement
    (ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix : Type) where
  Cond : ConcreteState → ConcreteTransition → Prop
  Less : Order.T Prefix
  st : ConcreteState → AbstractState
  tr : ConcreteState → ConcreteTransition → AbstractTransition
  measure : AbstractTask → ConcreteState → Prefix × ConcreteTask
  Invar : ConcreteState → Prop

def SemirefinesInit {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix : Type}
    (ref : Semirefinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask)
    (st : ConcreteState) : Prop :=
  cspec.Init st → ref.Invar st ∧ aspec.Init (ref.st st)

def SemirefinesLocal
    {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix : Type}
    (ref : Semirefinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask)
    (st : ConcreteState) (trans : ConcreteTransition) : Prop :=
  let ast := ref.st st
  let atrans := ref.tr st trans
  let st' := cspec.next st trans
  let ast' := ref.st st'
  ref.Cond st trans ∧
  ref.Invar st →
  ref.Invar st' ∧
  (ast' = aspec.next ast atrans)

def SemirefinesTask {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix : Type}
    (ref : Semirefinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask)
    (atask : AbstractTask) (st : ConcreteState)
    (trans : ConcreteTransition) : Prop :=
  let st' := cspec.next st trans
  let ast := ref.st st
  let atrans := ref.tr st trans
  let amu := (ref.measure atask st).1
  let ctask := (ref.measure atask st).2
  let amu' := (ref.measure atask st').1
  let ctask' := (ref.measure atask st').2
  ref.Cond st trans ∧
  ref.Invar st →
  aspec.Fair atask ast atrans ∨
  ref.Less amu' amu ∨
  (¬ cspec.Fair ctask st trans ∧ amu = amu' ∧ ctask = ctask')

def Semirefines {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix : Type}
    (ref : Semirefinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask) :
      Prop :=
  Order.WellFounded ref.Less ∧
  (∀ st, SemirefinesInit ref cspec aspec st) ∧
  (∀ st trans, SemirefinesLocal ref cspec aspec st trans) ∧
  (∀ atask st trans, SemirefinesTask ref cspec aspec atask st trans)

def extend
    {State1 Transition1 Task1 Prefix1 State2 Transition2 Task2 Prefix2 State3
    Transition3 Task3 : Type}
    (ref12 : Refinement State1 Transition1 Task1 State2
        Transition2 Task2 Prefix1)
    (ref23 : Semirefinement State2 Transition2 Task2 State3 Transition3
        Task3 Prefix2) :
    Refinement State1 Transition1 Task1 State3 Transition3 Task3
      (Prefix2 × Prefix1) :=
  { Less := PairOrder.F ref23.Less ref12.Less,
    st := Function_.compose ref12.st ref23.st,
    tr := SimpleInductiveExtended.composeTransition ref12.st ref23.st
      ref12.tr ref23.tr,
    measure := composeMeasure ref12.st ref12.measure ref23.measure,
    Invar := ComposeInvar ref12.Invar ref23.Invar ref12.st }

def withCond {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix)
    (cond : ConcreteState → ConcreteTransition → Prop) :
    Semirefinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix :=
  { Cond := cond, Less := ref.Less, st := ref.st, tr := ref.tr,
    measure := ref.measure, Invar := ref.Invar }

def Extensible
    {State1 Transition1 Task1 Prefix1 State2 Transition2 Task2 Prefix2 State3
    Transition3 Task3 : Type}
    (ref12 : Refinement State1 Transition1 Task1 State2
        Transition2 Task2 Prefix1)
    (ref23 : Semirefinement State2 Transition2 Task2 State3 Transition3 Task3
        Prefix2) : Prop :=
  ∀ st1 tr1, ref12.Invar st1 → ref23.Cond (ref12.st st1) (ref12.tr st1 tr1)

end SimpleInductive
