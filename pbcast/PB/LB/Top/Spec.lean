import Async.Link.TopLevel
import PB.LB.Spec
import PB.LB.Main

open Classical

namespace LBTopLevel

def LBTopLevelTheorem {Nonce : Type} : Prop :=
  ∃ (P M : Type) (t : Async.ProofBuilderImplementation.TopLevel _ Nonce
    LBMain.Deployment (Async.AbstractLB.sig P M)),
    t.cond.toDeploymentConditions = LBMain.conditions ∧
    t.spec = Async.AbstractLB.proofSpec ∧
    Async.ProofBuilderImplementation.TopLevelStatement t ∧
    LBMain.build = Async.ProgramBuilder.build t.prog

end LBTopLevel
