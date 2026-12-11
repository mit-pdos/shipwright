import Framework.Std.Fn

namespace Trace

structure T (State : Type) where
  states : Nat → State
  offset : Nat

def shift {State : Type} (trace : T State) (k : Nat) : T State :=
  { trace with offset := trace.offset + k }

def at_ {State : Type} (trace : T State) (k : Nat) : State :=
  trace.states (trace.offset + k)

def map {Domain Codomain : Type} (fn : Domain → Codomain) (trace : T Domain) :
    T Codomain :=
  { states := Function_.compose trace.states fn, offset := trace.offset }

def functor {Domain Codomain : Type} (fn : Domain → Codomain) (arg : T Domain) :
    T Codomain :=
  map fn arg

def zip {LState RState : Type} (ltrace : T LState) (rtrace : T RState) :
    T (LState × RState) :=
  let states := fun (k : Nat) => (at_ ltrace k, at_ rtrace k)
  { states := states, offset := 0 }

end Trace

namespace BaseTemporal

inductive T (State : Type) where
  | t (prop : Function_.Property State)
  | t2 (prop2 : Function_.Property (State × State))
  | always (temp : T State)
  | eventually (temp : T State)

def Property {State : Type} : T State → Function_.Property (Trace.T State)
  | .t prop => fun trace => prop (Trace.at_ trace 0)
  | .t2 prop2 => fun trace => prop2 (Trace.at_ trace 0, Trace.at_ trace 1)
  | .always temp => fun trace => ∀ k, Property temp (Trace.shift trace k)
  | .eventually temp => fun trace => ∃ k, Property temp (Trace.shift trace k)

noncomputable def index {State : Type} (temp : T State) (trace : Trace.T State)
    (h : Property (.eventually temp) trace) : Nat :=
  have h' : ∃ k', Property temp (Trace.shift trace k') := by simpa
                                                              [Property] using h
  Classical.choose h'

theorem index_spec {State : Type} (temp : T State) (trace : Trace.T State)
    (h : Property (.eventually temp) trace) :
    Property temp (Trace.shift trace (index temp trace h)) := by
  unfold index
  dsimp only
  exact Classical.choose_spec
      (p := fun k' => Property temp (Trace.shift trace k')) _

def map {Concrete Abstract : Type} (fn : Concrete → Abstract) :
  T Abstract → T Concrete
  | .t prop => .t (Function_.compose fn prop)
  | .t2 prop2 => .t2 (Function_.compose (Function_.pair fn) prop2)
  | .always temp => .always (map fn temp)
  | .eventually temp => .eventually (map fn temp)

def cofunctor {Domain Codomain : Type} (fn : Domain → Codomain)
    (arg : T Codomain) : T Domain :=
  map fn arg

end BaseTemporal

namespace QuantifiedTemporal

inductive T (State Carrier : Type) where
  | embed (temp : BaseTemporal.T State)
  | forAll (pretemp : Carrier → BaseTemporal.T State)

def Property {State Carrier : Type} : T State Carrier →
  Function_.Property (Trace.T State)
  | .embed temp => fun trace => BaseTemporal.Property temp trace
  | .forAll pretemp => fun trace => ∀ elem, BaseTemporal.Property
    (pretemp elem) trace

def map {Concrete Abstract Carrier : Type} (fn : Concrete → Abstract) :
    T Abstract Carrier → T Concrete Carrier
  | .embed temp => .embed (BaseTemporal.map fn temp)
  | .forAll pretemp =>
    .forAll (Function_.compose pretemp (BaseTemporal.cofunctor fn))

end QuantifiedTemporal
