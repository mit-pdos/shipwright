import Async.Link.TopLevel
import ABC.AC.Spec
import ABC.AC.Main

open Classical

namespace ACTopLevel

def ACTopLevelTheorem {Nonce : Type} : Prop :=
  ∃ (P M : Type) (t : Async.ProofBuilderImplementation.TopLevel _ Nonce
    ACMain.Deployment (Async.AbstractAC.sig P M)),
    t.cond.toDeploymentConditions = ACMain.conditions ∧
    t.spec = Async.AbstractAC.proofSpec ∧
    Async.ProofBuilderImplementation.TopLevelStatement t ∧
    ACMain.build = Async.ProgramBuilder.build t.prog

end ACTopLevel
