import Framework.Principle.SimpleInductive

namespace SpecNext

def next {State Transition0 Transition : Type}
    (pre : State → Transition0 → Transition)
    (next : State → Transition → State) (st : State) (tr : Transition0) :
    State :=
  next st (pre st tr)

def Fair {State Transition0 Transition Task : Type}
    (pre : State → Transition0 → Transition)
    (fair : Task → State → Transition → Prop) (task : Task) (st : State)
    (tr : Transition0) : Prop :=
  fair task st (pre st tr)

def spec {State Transition0 Transition Task : Type}
    (pre : State → Transition0 → Transition)
    (spec : SimpleSpec.T State Transition Task) :
      SimpleSpec.T State Transition0 Task :=
  { Init := spec.Init, next := SpecNext.next pre spec.next, Fair :=
      Fair pre spec.Fair }

def identityTransition {S T : Type} (st : S) (tr : T) : T :=
  tr

def refinement {Transition0 Transition CS CF AS AF P : Type}
    (ref : SimpleInductive.Refinement CS Transition CF AS Transition AF P) :
    SimpleInductive.Refinement CS Transition0 CF AS Transition0 AF P :=
  { Less := ref.Less, st := ref.st, tr := identityTransition,
      measure := ref.measure,
    Invar := ref.Invar }

end SpecNext

namespace SpecMap

def Init {Key State : Type} (init : State → Prop) (st : (Key → Option State)) :
    Prop :=
  ∀ key, ∀ h : Dafny.IMap.Mem st key, init (Dafny.IMap.get st key h)

open Classical in
noncomputable def next {Key State Transition : Type}
    (next : State → Transition → State) (st : (Key → Option State))
    (trans : Key × Transition) : (Key → Option State) :=
  if h : Dafny.IMap.Mem st trans.1 then
    Dafny.IMap.update st trans.1 (next (Dafny.IMap.get st trans.1 h) trans.2)
  else
    st

def Fair {Key State Transition Task : Type}
    (fair : Task → State → Transition → Prop) (task : Key × Task)
    (st : (Key → Option State)) (trans : Key × Transition) : Prop :=
  ∀ h : trans.1 = task.1 ∧ Dafny.IMap.Mem st task.1,
    fair task.2 (Dafny.IMap.get st task.1 h.2) trans.2

noncomputable def spec {Key State Transition Task : Type}
    (spec : SimpleSpec.T State Transition Task) :
    SimpleSpec.T (Key → Option State) (Key × Transition) (Key × Task) :=
  { Init := Init spec.Init, next := SpecMap.next spec.next, Fair :=
      Fair spec.Fair }

end SpecMap
