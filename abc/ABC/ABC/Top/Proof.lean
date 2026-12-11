import Async.Link.Implementation
import Async.Linkaux.ProofBuilderAux2
import ABC.AC.RemoveNetwork
import ABC.Dissem.RemoveNetwork
import ABC.Consensus.Restriction
import ABC.ABC.Restriction
import ABC.ABC.Top.Spec

namespace ABCTopLevel

noncomputable def consensusTree {Nonce : Type} :=
  Async.ProofBuilderImplementation.treeAddEdge (Async.ProofBuilderAux2.treeFrom2
      (Async.ProofBuilderImplementation.treeFromLeaf
        (Async.DissemRemoveNetwork.proof (Nonce := Nonce)))
      (Async.ProofBuilderImplementation.treeFromLeaf
        (Async.ACRemoveNetwork.proof (Nonce := Nonce))))
    Async.ConsensusRestriction.proof

theorem consensusTree_ok {Nonce : Type} [Nonempty Nonce] :
    Async.ProofBuilderImplementation.Ok (consensusTree (Nonce := Nonce)) :=
  Async.ProofBuilderImplementation.build_edge _ _
    (Async.ProofBuilderAux2.build_treeFrom2 _ _
      (Async.ProofBuilderImplementation.build_leaf _
        Async.DissemRemoveNetwork.proof_ok)
      (Async.ProofBuilderImplementation.build_leaf _
        Async.ACRemoveNetwork.proof_ok))
    Async.ConsensusRestriction.proof_ok rfl rfl rfl

noncomputable def abcTree {Nonce : Type} :=
  Async.ProofBuilderImplementation.treeAddEdge
    (Async.ProofBuilderAux2.treeFrom2 (consensusTree (Nonce := Nonce))
      (Async.ProofBuilderImplementation.treeFromLeaf
        (Async.ACRemoveNetwork.proof (Nonce := Nonce))))
    Async.ABCRestriction.proof

theorem abcTree_ok {Nonce : Type} [Nonempty Nonce] :
    Async.ProofBuilderImplementation.Ok (abcTree (Nonce := Nonce)) :=
  Async.ProofBuilderImplementation.build_edge _ _
    (Async.ProofBuilderAux2.build_treeFrom2 _ _ consensusTree_ok
      (Async.ProofBuilderImplementation.build_leaf _
        Async.ACRemoveNetwork.proof_ok))
    Async.ABCRestriction.proof_ok rfl rfl rfl

theorem abc_topLevel_proof {Nonce : Type} [Nonempty Nonce] :
    ABCTopLevelTheorem (Nonce := Nonce) :=
  ⟨Async.AbstractABC.PrivateCall, ABCImplementation.Message,
    Async.ProofBuilderImplementation.treeToTopLevel (abcTree (Nonce := Nonce))
      ABCMain.Environment ABCMain.checkParameters ABCMain.makeParameters
      (·.directory.dir) (·.leader),
    rfl, rfl,
    Async.ProofBuilderImplementation.establish_topLevelStatement _ _ _ _ _ _
      abcTree_ok (fun _ pub _ hpub _ => ⟨pub, hpub⟩) ABCMain.deployment_ok rfl,
    rfl⟩

end ABCTopLevel
