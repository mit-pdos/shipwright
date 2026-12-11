import Async.Link.Implementation
import ABC.AC.Top.Spec
import ABC.AC.RemoveNetwork

namespace ACTopLevel

theorem ac_topLevel_proof {Nonce : Type} [Nonempty Nonce] :
    ACTopLevelTheorem (Nonce := Nonce) :=
  ⟨Async.AbstractAC.PrivateCall, ACImplementation.Message,
    Async.ProofBuilderImplementation.treeToTopLevel
      (Async.ProofBuilderImplementation.treeFromLeaf
        (Async.ACRemoveNetwork.proof (Nonce := Nonce)))
      ACMain.Environment ACMain.checkParameters ACMain.makeParameters
      (·.directory.dir) (fun _ => ()),
    rfl, rfl,
    Async.ProofBuilderImplementation.establish_topLevelStatement _ _ _ _ _ _
      (Async.ProofBuilderImplementation.build_leaf _
        Async.ACRemoveNetwork.proof_ok)
      (fun _ pub _ hpub _ => ⟨pub, hpub⟩) ACMain.deployment_ok rfl,
    rfl⟩

end ACTopLevel
