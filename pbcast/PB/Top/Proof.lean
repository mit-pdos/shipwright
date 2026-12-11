import Async.Link.Implementation
import PB.Top.Spec
import PB.RemoveNetwork
import PB.Alone.Restriction

namespace PBTopLevel

theorem pb_topLevel_proof {Nonce : Type} [Nonempty Nonce] :
    PBTopLevelTheorem (Nonce := Nonce) :=
  ⟨Async.AbstractPB.PrivateCall, Async.ProofBuilderImplementation.treeToTopLevel
      (Async.ProofBuilderImplementation.treeAddEdge
        (Async.ProofBuilderImplementation.treeFromLeaf
          (Async.PBRemoveNetwork.proof (Nonce := Nonce)))
        Async.PBAloneRestriction.proof)
      PBMain.Environment PBMain.checkParameters PBMain.makeParameters
      (·.directory.dir) (·.sender),
    rfl, rfl,
    Async.ProofBuilderImplementation.establish_topLevelStatement _ _ _ _ _ _
      (Async.ProofBuilderImplementation.build_edge _ _
        (Async.ProofBuilderImplementation.build_leaf _
          Async.PBRemoveNetwork.proof_ok)
        Async.PBAloneRestriction.proof_ok rfl rfl rfl)
      (fun _ pub _ hpub _ => ⟨pub, hpub⟩) PBMain.deployment_ok rfl,
    rfl⟩

end PBTopLevel
