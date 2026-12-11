import Async.Link.Spec
import Async.Std.Program.ProgramBuilderSum3

open Async.Network (LazySignature Buffer)

namespace Async.ProgramBuilderSum3

theorem emptyIsInit_from3
    {PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2 PP3 N3 M3 C3 Q3 : Type}
    (p1 : ProgramBuilder.Leaf PP1 N1 Buffer M1 C1 LazySignature Q1)
    (p2 : ProgramBuilder.Leaf PP2 N2 Buffer M2 C2 LazySignature Q2)
    (p3 : ProgramBuilder.Leaf PP3 N3 Buffer M3 C3 LazySignature Q3)
    (h1 : JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram p1))
    (h2 : JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram p2))
    (h3 : JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram p3)) :
    JoinNetwork.EmptyIsInit
      (ProofBuilder.networkProgram (fold3 ⟨p1, p2, p3⟩)) := by
  intro params node hE
  have e1 := h1 params.1.1 node.1.1
  have e2 := h2 params.1.2 node.1.2
  have e3 := h3 params.2 node.2
  simp only [JoinNetwork.EmptyIsInitFor, ProofBuilder.networkProgram]
      at e1 e2 e3 hE ⊢
  simp only [fold3, _root_.ProgramBuilderSum3.empty3, Bool.and_eq_true] at hE
  obtain ⟨⟨a, b⟩, c⟩ := hE
  simp only [fold3, _root_.ProgramBuilderSum3.init3]
  rw [← e1 a, ← e2 b, ← e3 c]

end Async.ProgramBuilderSum3
