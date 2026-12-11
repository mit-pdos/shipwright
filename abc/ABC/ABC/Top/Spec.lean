import Async.Link.TopLevel
import ABC.ABC.Spec
import ABC.ABC.Main

open Classical

namespace ABCTopLevel

def ABCTopLevelTheorem {Nonce : Type} : Prop :=
  ∃ (P M : Type) (t : Async.ProofBuilderImplementation.TopLevel _ Nonce
    ABCMain.Deployment (Async.AbstractABC.sig P M)),
    t.cond.toDeploymentConditions = ABCMain.conditions ∧
    t.spec = Async.AbstractABC.proofSpec ∧
    Async.ProofBuilderImplementation.TopLevelStatement t ∧
    ABCMain.build = Async.ProgramBuilder.build t.prog

end ABCTopLevel
