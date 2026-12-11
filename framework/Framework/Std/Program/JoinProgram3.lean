import Framework.Progop.ProgramQuery

namespace JoinProgram3

inductive U3 (M1 M2 M3 : Type) where
  | preprepare (pp : M1)
  | prepare (p : M2)
  | commit (c : M3)
  deriving DecidableEq, Repr, Inhabited

structure X3 (M1 M2 M3 : Type) where
  pp : M1
  p : M2
  c : M3
  deriving DecidableEq, Repr, Inhabited

instance instNonemptyX3 {A B C : Type} [ha : Nonempty A] [hb : Nonempty B]
    [hc : Nonempty C] : Nonempty (X3 A B C) := by
  obtain ⟨a⟩ := ha; obtain ⟨b⟩ := hb; obtain ⟨c⟩ := hc; exact ⟨⟨a, b, c⟩⟩

def fromX3 {T1 T2 T3 : Type} (x : X3 T1 T2 T3) : (T1 × T2) × T3 :=
  ((x.pp, x.p), x.c)

def context {N M C1 C2 C3 L : Type} (_codec : Codec.Bytes M) (_node : N)
    (arg : ProgramQuery.Argument (X3 C1 C2 C3) L) : (C1 × C2) × C3 :=
  fromX3 arg.ctx

end JoinProgram3
