import Framework.Progop.ProgramQuery

namespace JoinProgram2Sum

inductive U2 (M1 M2 : Type) where
  | first (m : M1)
  | second (m : M2)
  deriving DecidableEq, Repr, Inhabited

structure X2 (M1 M2 : Type) where
  first : M1
  second : M2
  deriving DecidableEq, Repr, Inhabited

instance instNonemptyX2 {A B : Type} [ha : Nonempty A] [hb : Nonempty B] :
    Nonempty (X2 A B) := by
  obtain ⟨a⟩ := ha; obtain ⟨b⟩ := hb; exact ⟨⟨a, b⟩⟩

def fromX2 {T1 T2 : Type} (x : X2 T1 T2) : T1 × T2 :=
  (x.first, x.second)

def toX2 {T1 T2 : Type} (x : T1 × T2) : X2 T1 T2 :=
  { first := x.1, second := x.2 }

def context {N M C1 C2 L : Type} (_codec : Codec.Bytes M) (_node : N)
    (arg : ProgramQuery.Argument (X2 C1 C2) L) : C1 × C2 :=
  fromX2 arg.ctx

end JoinProgram2Sum
