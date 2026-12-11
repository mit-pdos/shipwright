import Lib4.ReplicationService.Proof
import Lib4.Top.StackAdmissible

open Classical

namespace TopLevel

open ProofBuilderImplementation ProofBuilder.Params

noncomputable def rsmTree0Of {Nonce CN O P1 LM : Type}
    (ls : ProofBuilder.Tree CN Nonce O (AbstractReplica.LSSig P1 LM))
    (A : ReplicationServiceAPI.App) (init0 : A.Machine) :=
  ProofBuilderAux2.treeFrom2
    (treeFromLeaf (FrontendRemoveNetwork.proof (Nonce := Nonce)))
    (zStackTreeOf ls A init0)

theorem rsmTree0Of_ok {Nonce CN O P1 LM : Type} [Nonempty Nonce] [DecidableEq LM]
    (ls : ProofBuilder.Tree CN Nonce O (AbstractReplica.LSSig P1 LM))
    (A : ReplicationServiceAPI.App) (init0 : A.Machine)
    (hspec : ls.spec = AbstractReplicatedLogService.proofSpec
      (RSMImplementation.wellformed A.opcodec))
    (hcs : ls.ContextStep = AbstractReplicatedLogService.contextStep)
    (hls : OkFrom (fun dir p => UI dir p ∧
      Agree ReplicatedLogServiceAPI.Parameters.priv p) ls)
    (hcod : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    OkFrom (fun dir => ProofBuilder.TreeFrom2ParamsOk
        (FrontendImplementation.implParamsOkAt dir)
        (ProofBuilderZeroExtension.ImplParamsOk (replicaTreeOf ls A init0) dir))
      (rsmTree0Of ls A init0) :=
  build_from2
    (build_leaf_from (V := FrontendImplementation.implParamsOkAt)
      ⟨FrontendRemoveNetwork.proof_ok, fun _ _ h => h⟩)
    (zStackTreeOf_ok ls A init0 hspec hcs hls hcod)

theorem rsmTree0Of_ok' {Nonce CN O P1 LM : Type} [Nonempty Nonce] [DecidableEq LM]
    (ls : ProofBuilder.Tree CN Nonce O (AbstractReplica.LSSig P1 LM))
    (A : ReplicationServiceAPI.App) (init0 : A.Machine)
    (hspec : ls.spec = AbstractReplicatedLogService.proofSpec
      (RSMImplementation.wellformed A.opcodec))
    (hcs : ls.ContextStep = AbstractReplicatedLogService.contextStep)
    (hls : OkFrom (fun dir p => UI dir p ∧
      Agree ReplicatedLogServiceAPI.Parameters.priv p) ls)
    (hcod : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    OkFrom (fun dir => ProofBuilder.TreeFrom2ParamsOk
        (FrontendImplementation.implParamsOkAt dir) (RSMZChild.ZStackOk dir))
      (rsmTree0Of ls A init0) :=
  ⟨(rsmTree0Of_ok ls A init0 hspec hcs hls hcod).1, fun dir p hv =>
    (rsmTree0Of_ok ls A init0 hspec hcs hls hcod).2 dir p
      ⟨hv.1, zStackOkOf_implParamsOk ls A init0 hls dir _ hv.2⟩⟩

noncomputable def rsmTreeOf {Nonce CN O P1 LM : Type}
    (ls : ProofBuilder.Tree CN Nonce O (AbstractReplica.LSSig P1 LM))
    (A : ReplicationServiceAPI.App) (init0 : A.Machine) :=
  treeAddEdge (rsmTree0Of ls A init0) (ReplicationServiceRestriction.proof A init0)

theorem rsmTreeOf_ok {Nonce CN O P1 LM : Type} [Nonempty Nonce] [DecidableEq LM]
    (ls : ProofBuilder.Tree CN Nonce O (AbstractReplica.LSSig P1 LM))
    (A : ReplicationServiceAPI.App) (init0 : A.Machine)
    (hspec : ls.spec = AbstractReplicatedLogService.proofSpec
      (RSMImplementation.wellformed A.opcodec))
    (hcs : ls.ContextStep = AbstractReplicatedLogService.contextStep)
    (hls : OkFrom (fun dir p => UI dir p ∧
      Agree ReplicatedLogServiceAPI.Parameters.priv p) ls)
    (h : Codec.Invertible A.opcodec)
    (h' : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    OkFrom RSMZChild.EdgeParamsOk (rsmTreeOf ls A init0) :=
  build_edge_from_at (rsmTree0Of_ok' ls A init0 hspec hcs hls h')
    (ReplicationServiceRestriction.proof_from A init0 h h'
      (rsmTree0Of ls A init0) (fun _ => rfl)) rfl rfl rfl

noncomputable def rsmTree0 {Nonce : Type} (A : ReplicationServiceAPI.App)
    (init0 : A.Machine) :=
  rsmTree0Of (lsTree (Nonce := Nonce) A) A init0

theorem rsmTree0_ok {Nonce : Type} [Nonempty Nonce]
    (A : ReplicationServiceAPI.App)
    (init0 : A.Machine)
    (hcod : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) : OkFrom (fun dir => ProofBuilder.TreeFrom2ParamsOk
        (FrontendImplementation.implParamsOkAt dir)
        (ProofBuilderZeroExtension.ImplParamsOk (replicaTree (Nonce := Nonce) A init0) dir))
      (rsmTree0 (Nonce := Nonce) A init0) :=
  rsmTree0Of_ok _ A init0 rfl rfl (lsTree_ok A) hcod

theorem rsmTree0_ok' {Nonce : Type} [Nonempty Nonce]
    (A : ReplicationServiceAPI.App)
    (init0 : A.Machine)
    (hcod : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) : OkFrom (fun dir => ProofBuilder.TreeFrom2ParamsOk
        (FrontendImplementation.implParamsOkAt dir) (RSMZChild.ZStackOk dir))
      (rsmTree0 (Nonce := Nonce) A init0) :=
  rsmTree0Of_ok' _ A init0 rfl rfl (lsTree_ok A) hcod

noncomputable def rsmTree {Nonce : Type} (A : ReplicationServiceAPI.App)
    (init0 : A.Machine) :=
  rsmTreeOf (lsTree (Nonce := Nonce) A) A init0

theorem rsmTree_ok {Nonce : Type} [Nonempty Nonce]
    (A : ReplicationServiceAPI.App) (init0 : A.Machine)
    (h : Codec.Invertible A.opcodec)
    (h' : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    OkFrom RSMZChild.EdgeParamsOk (rsmTree (Nonce := Nonce) A init0) :=
  rsmTreeOf_ok _ A init0 rfl rfl (lsTree_ok A) h h'

end TopLevel
