import Framework.Linkaux.OkFrom
import Lib4.Broadcast.Restriction
import Lib4.Client.Task
import Lib4.EphemeralBroadcast.Proof
import Lib4.EphemeralLog.Task
import Lib4.EphemeralVote.Proof
import Lib4.Epochs.MultiviewRestriction
import Lib4.Executor.RemoveNetwork
import Lib4.Log.Edge
import Lib4.LogMultiview.Task
import Lib4.LogView.Traversal
import Lib4.LogManager.Leaf
import Lib4.CoreReq.Leaf
import Lib4.Frontend.Leaf
import Lib4.Multiview.Proof
import Lib4.OptionalBroadcast.Proof
import Lib4.Preprepare.RemoveNetwork
import Lib4.ReplicatedLogService.ChildEdge
import Lib4.LogServiceChild.LowerOk
import Lib4.Pbft3.RSMImplementation
import Lib4.SlotMultiview.ExtraNext
import Lib4.View.Traversal
import Lib4.ViewChangeVote.Reachable

open Classical

namespace TopLevel

open ProofBuilderImplementation ProofBuilder.Params

noncomputable def ebTree {Nonce : Type} :=
  treeAddEdge (ProofBuilderAux3.treeFrom3
      (treeFromLeaf (PreprepareRemoveNetwork.proof (Nonce := Nonce)))
      (treeFromLeaf (EphemeralRemoveNetwork.proof (Nonce := Nonce)))
      (treeFromLeaf (EphemeralRemoveNetwork.proof (Nonce := Nonce))))
    EphemeralBroadcastRestriction.proof

theorem ebTree_ok {Nonce : Type} [Nonempty Nonce] :
    OkFrom UI (ebTree (Nonce := Nonce)) :=
  build_edge_from
    (build_from3 (build_leaf_from PreprepareRemoveNetwork.proof_from)
      (build_leaf_from EphemeralRemoveNetwork.proof_from)
      (build_leaf_from EphemeralRemoveNetwork.proof_from))
    EphemeralBroadcastRestriction.proof_from rfl rfl rfl

noncomputable def vTree {Nonce : Type} :=
  treeAddEdge (ProofBuilderAux2.treeFrom2 (ebTree (Nonce := Nonce))
      (treeFromLeaf (ViewChangeRemoveNetwork.proof (Nonce := Nonce))))
    ViewRestriction.proof

theorem vTree_ok {Nonce : Type} [Nonempty Nonce] :
    OkFrom UI (vTree (Nonce := Nonce)) :=
  build_edge_from
    (build_from2 ebTree_ok (build_leaf_from ViewChangeRemoveNetwork.proof_from))
    ViewRestriction.proof_from rfl rfl rfl

noncomputable def mvTree {Nonce : Type} :=
  treeAddEdge
    (treeOverNat (MultiviewImplementation.pp0 (vTree (Nonce := Nonce)).prog.pp0)
      MultiviewImplementation.pp (vTree (Nonce := Nonce)))
    MultiviewRestriction.proof

theorem mvTree_ok {Nonce : Type} [Nonempty Nonce] :
    OkFrom UI (mvTree (Nonce := Nonce)) :=
  build_edge_from (build_overNat_from _ _ vTree_ok)
    MultiviewRestriction.proof_from rfl rfl rfl

noncomputable def obTree {Nonce : Type} :=
  treeAddEdge (ProofBuilderAux2.treeFrom2 (mvTree (Nonce := Nonce))
      (treeFromLeaf (ClientRemoveNetwork.proof (Nonce := Nonce))))
    OptionalBroadcastRestriction.proof

theorem obTree_ok {Nonce : Type} [Nonempty Nonce] :
    OkFrom (fun dir p => OptionalBroadcastImplementation.implParamsOk p ∧
        HonestQuorum p ∧ DirectoryAt OptionalBroadcastAPI.Parameters.dir dir p ∧
        OptionalBroadcastImplementation.NamedNodes p)
      (obTree (Nonce := Nonce)) :=
  build_edge_from
    (build_from2 mvTree_ok (build_leaf_from ClientRemoveNetwork.proof_from))
    OptionalBroadcastRestriction.proof_from rfl rfl rfl

noncomputable def elTree {Nonce : Type} :=
  treeAddEdge (treeOverNat
      (EphemeralLogImplementation.pp0 (ebTree (Nonce := Nonce)).prog.pp0)
      EphemeralLogImplementation.pp (ebTree (Nonce := Nonce)))
    EphemeralLogRestriction.proof

theorem elTree_ok {Nonce : Type} [Nonempty Nonce] :
    OkFrom UI (elTree (Nonce := Nonce)) :=
  build_edge_from (build_overNat_from _ _ ebTree_ok)
    EphemeralLogRestriction.proof_from rfl rfl rfl

noncomputable def lvTree {Nonce : Type} :=
  treeAddEdge (ProofBuilderAux2.treeFrom2 (elTree (Nonce := Nonce))
      (treeFromLeaf (ViewChangeRemoveNetwork.proof (Nonce := Nonce))))
    LogViewRestriction.proof

theorem lvTree_ok {Nonce : Type} [Nonempty Nonce] :
    OkFrom UI (lvTree (Nonce := Nonce)) :=
  build_edge_from
    (build_from2 elTree_ok (build_leaf_from ViewChangeRemoveNetwork.proof_from))
    LogViewRestriction.proof_from rfl rfl rfl

noncomputable def lmvTree {Nonce : Type} :=
  treeAddEdge (treeOverNat
      (LogMultiviewImplementation.pp0 (lvTree (Nonce := Nonce)).prog.pp0)
      LogMultiviewImplementation.pp (lvTree (Nonce := Nonce)))
    LogMultiviewRestriction.proof

theorem lmvTree_ok {Nonce : Type} [Nonempty Nonce] :
    OkFrom UI (lmvTree (Nonce := Nonce)) :=
  build_edge_from (build_overNat_from _ _ lvTree_ok)
    LogMultiviewRestriction.proof_from rfl rfl rfl

noncomputable def bTree {Nonce : Type} :=
  treeAddEdge (ProofBuilderAux2.treeFrom2 (lmvTree (Nonce := Nonce))
      (treeFromLeaf (ClientRemoveNetwork.proof (Nonce := Nonce))))
    BroadcastRestriction.proof

theorem bTree_ok {Nonce : Type} [Nonempty Nonce] :
    OkFrom (fun dir p => BroadcastImplementation.implParamsOk p ∧
        HonestQuorum p ∧ DirectoryAt BroadcastAPI.Parameters.dir dir p ∧
        BroadcastImplementation.NamedNodes p) (bTree (Nonce := Nonce)) :=
  build_edge_from
    (build_from2 lmvTree_ok (build_leaf_from ClientRemoveNetwork.proof_from))
    BroadcastRestriction.proof_from rfl rfl rfl

noncomputable def smTree {Nonce : Type} :=
  treeAddEdge (treeOverNat
      (SlotMultiviewImplementation.pp0 (ebTree (Nonce := Nonce)).prog.pp0)
      SlotMultiviewImplementation.pp (ebTree (Nonce := Nonce)))
    SlotMultiviewRestriction.proof

theorem smTree_ok {Nonce : Type} [Nonempty Nonce] :
    OkFrom UI (smTree (Nonce := Nonce)) :=
  build_edge_from (build_overNat_from _ _ ebTree_ok)
    SlotMultiviewRestriction.proof_from rfl rfl rfl

noncomputable def logTree {Nonce : Type} :=
  treeAddEdge
    (treeOverNat (LogImplementation.pp0 (smTree (Nonce := Nonce)).prog.pp0)
      LogImplementation.pp (smTree (Nonce := Nonce)))
    LogRestriction.proof

theorem logTree_ok {Nonce : Type} [Nonempty Nonce] :
    OkFrom UI (logTree (Nonce := Nonce)) :=
  build_edge_from (build_overNat_from _ _ smTree_ok)
    LogRestriction.proof_from rfl rfl rfl

noncomputable def epTree {Nonce : Type} :=
  treeAddEdge (treeOverNat (EpochMultiviewImplementation.pp0
        (treeFromLeaf (EpochVoteRemoveNetwork.proof (Nonce := Nonce))).prog.pp0)
      EpochMultiviewImplementation.pp
      (treeFromLeaf (EpochVoteRemoveNetwork.proof (Nonce := Nonce))))
    EpochMultiviewRestriction.proof

theorem epTree_ok {Nonce : Type} [Nonempty Nonce] :
    OkFrom UI (epTree (Nonce := Nonce)) :=
  build_edge_from
    (build_overNat_from _ _ (build_leaf_from EpochVoteRemoveNetwork.proof_from))
    EpochMultiviewRestriction.proof_from rfl rfl rfl

noncomputable def lsJoinTree {Nonce : Type} :=
  ProofBuilderAux2.treeFrom2
      (ProofBuilderAux2.treeFrom2 (logTree (Nonce := Nonce))
        (ProofBuilderAux2.treeFrom2
          (treeFromLeaf (LogManagerRemoveNetwork.proof (Nonce := Nonce)))
          (treeFromLeaf (CoreReqRemoveNetwork.proof (Nonce := Nonce)))))
      (epTree (Nonce := Nonce))

noncomputable def lsTree {Nonce : Type} (A : ReplicationServiceAPI.App) :=
  treeAddEdge
    (treeAddEdge (lsJoinTree (Nonce := Nonce))
      (AbstractLogServiceChild.lowerEdge (RSMImplementation.wellformed A.opcodec)
        (lsJoinTree (Nonce := Nonce)).prog.pp0))
    (ReplicatedLogServiceRestriction.proof
        (RSMImplementation.wellformed A.opcodec))

theorem lsTree_ok {Nonce : Type} [Nonempty Nonce]
    (A : ReplicationServiceAPI.App) : OkFrom (fun dir p => UI dir p ∧
        Agree ReplicatedLogServiceAPI.Parameters.priv p)
      (lsTree (Nonce := Nonce) A) :=
  build_edge_from
    (build_edge_from
      (build_from2 (build_from2 logTree_ok
        (build_from2
          (build_leaf_from LogManagerRemoveNetwork.proof_from)
          (build_leaf_from CoreReqRemoveNetwork.proof_from))) epTree_ok)
      (AbstractLogServiceChild.lower_from _ _) rfl rfl rfl)
    (ReplicatedLogServiceRestriction.proof_from _) rfl rfl rfl

end TopLevel
