import Framework.NoPanic

namespace Function_

abbrev Property (Domain : Type) := Domain → Prop

abbrev Property2 (Domain : Type) := Domain → Domain → Prop

def Implies {Domain : Type} (prop1 : Property Domain)
    (prop2 : Property Domain) : Prop :=
  ∀ x, prop1 x → prop2 x

def constant {Domain Codomain : Type} (val : Codomain) : Domain → Codomain :=
  Function.const Domain val

def compose {Domain Inter Codomain : Type} (fn1 : Domain → Inter)
    (fn2 : Inter → Codomain) : Domain → Codomain :=
  fn2 ∘ fn1

def eager {Domain Inter Codomain : Type} (fn : Domain → Inter → Codomain) :
    Domain → Inter → Codomain :=
  fn

def arity1 {LDomain RDomain Codomain : Type}
    (fn : LDomain → RDomain → Codomain) : LDomain × RDomain → Codomain :=
  Function.uncurry fn

def pair {T U : Type} (fn : T → U) : T × T → U × U :=
  Prod.map fn fn

def identity {T : Type} (x : T) : T :=
  id x

def arity12 {LDomain RDomain Codomain : Type}
    (fn : LDomain × RDomain → Codomain) : LDomain → RDomain → Codomain :=
  Function.curry fn

def Equiv {Domain Codomain : Type} (fn1 : Domain → Codomain)
    (fn2 : Domain → Codomain) : Prop :=
  ∀ x, fn1 x = fn2 x

end Function_
