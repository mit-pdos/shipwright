import Async.Link.Implementation
import Async.Linkaux.ProofBuilderAux2
import PB.Top.Proof
import PB.LB.Top.Spec
import PB.LB.Restriction

namespace LBTopLevel

theorem lb_topLevel_proof {Nonce : Type} [Nonempty Nonce] :
    LBTopLevelTheorem (Nonce := Nonce) :=
  let pbt := Async.ProofBuilderImplementation.treeFromLeaf
    (Async.PBRemoveNetwork.proof (Nonce := Nonce))
  have hpb := Async.ProofBuilderImplementation.build_leaf _
    Async.PBRemoveNetwork.proof_ok
  ⟨Async.AbstractLB.PrivateCall, LBImplementation.Message,
    Async.ProofBuilderImplementation.treeToTopLevel
      (Async.ProofBuilderImplementation.treeAddEdge
        (Async.ProofBuilderAux2.treeFrom2 pbt pbt) Async.LBRestriction.proof)
      LBMain.Environment LBMain.checkParameters LBMain.makeParameters
      (·.directory.dir) (·.sender),
    rfl, rfl,
    Async.ProofBuilderImplementation.establish_topLevelStatement _ _ _ _ _ _
      (Async.ProofBuilderImplementation.build_edge _ _
        (Async.ProofBuilderAux2.build_treeFrom2 _ _ hpb hpb)
        Async.LBRestriction.proof_ok rfl rfl rfl)
      (fun _ pub _ hpub _ => ⟨pub, hpub⟩) LBMain.deployment_ok rfl,
    rfl⟩

end LBTopLevel
