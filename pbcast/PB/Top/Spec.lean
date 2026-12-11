import Async.Link.TopLevel
import PB.Spec
import PB.Main

open Classical

namespace PBTopLevel

def PBTopLevelTheorem {Nonce : Type} : Prop :=
  ∃ (P : Type) (t : Async.ProofBuilderImplementation.TopLevel _ Nonce
    PBMain.Deployment
      (Async.AbstractPB.sig PBAPI.Input P PBImplementation.Message)),
    t.cond.toDeploymentConditions = PBMain.conditions ∧
    t.spec = Async.AbstractPB.proofSpec Async.AbstractPB.inputReader
      PBImplementation.Message.propose ∧
    Async.ProofBuilderImplementation.TopLevelStatement t ∧
    PBMain.build = Async.ProgramBuilder.build t.prog

end PBTopLevel
