import Async.Link.Spec
import Async.Std.Program.ProgramBuilderSum2
import Framework.Linkaux.Spec2Proof

open Async.Network (LazySignature Buffer)

namespace Async.ProgramBuilderSum2

theorem emptyIsInit_from2 {PP1 N1 M1 C1 Q1 PP2 N2 M2 C2 Q2 : Type}
    (p1 : ProgramBuilder.Leaf PP1 N1 Buffer M1 C1 LazySignature Q1)
    (p2 : ProgramBuilder.Leaf PP2 N2 Buffer M2 C2 LazySignature Q2)
    (h1 : JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram p1))
    (h2 : JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram p2)) :
    JoinNetwork.EmptyIsInit (ProofBuilder.networkProgram (fold2 ⟨p1, p2⟩)) := by
  intro params node hE
  have e1 := h1 params.1 node.1
  have e2 := h2 params.2 node.2
  simp only [JoinNetwork.EmptyIsInitFor, ProofBuilder.networkProgram]
      at e1 e2 hE ⊢
  simp only [fold2, _root_.ProgramBuilderSum2.empty2, Bool.and_eq_true] at hE
  obtain ⟨a, b⟩ := hE
  simp only [fold2, _root_.ProgramBuilderSum2.init2]
  rw [← e1 a, ← e2 b]

end Async.ProgramBuilderSum2
