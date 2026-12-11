import Lib4.PaymentLatch.RemoveNetwork
import Framework.Linkaux.ProofBuilderAux2
import Lib4.SimplePayments.DirectRestriction

open Classical

namespace SimplePaymentsTopLevel

abbrev ServiceSig (M P : Type) :=
  AbstractReplicationService.sig
    (PrivParams := RSMImplementation.PrivateParameters)
    (Codec.Bytes M → AbstractReplicationService.PrivateCall P) P
    PaymentsAPI.serviceType M

noncomputable def simplePaymentsTree {N M P Nonce O : Type}
    (t : ProofBuilder.Tree N Nonce O (ServiceSig M P)) :
    ProofBuilder.Tree (N × PaymentLatchImplementation.Node) Nonce
      (Nat × (Nat × JoinNetwork2.Sum2 O Nat)) (AbstractSimplePayments.sig
        (PrivParams := RSMImplementation.PrivateParameters)
        (Codec.Bytes (SimplePaymentsDirectRestriction.Message M) →
          AbstractSimplePayments.PrivateCall
            (SimplePaymentsDirectRestriction.Private P))
        (SimplePaymentsDirectRestriction.Private P)
        (SimplePaymentsDirectRestriction.Message M)) :=
  let lt := ProofBuilderImplementation.treeFromLeaf
    (PaymentLatchRemoveNetwork.proof (Nonce := Nonce))
  let jt := ProofBuilderAux2.treeFrom2 t lt
  ProofBuilderImplementation.treeAddEdge jt
    (SimplePaymentsDirectRestriction.proof (M := M) (P := P) (Nonce := Nonce))

theorem simplePaymentsTree_impl_of {N M P Nonce O : Type}
    (t : ProofBuilder.Tree N Nonce O (ServiceSig M P)) {dir : Runtime.Directory}
    {params : List (Option SimplePaymentsDirectImplementation.ImplParameters)}
    (hI : SimplePaymentsDirectImplementation.implParamsOk params)
    (hD : ProofBuilder.Params.DirectoryAt
      (fun q : SimplePaymentsDirectImplementation.ImplParameters => q.pay.dir)
      dir params) (hU : SimplePaymentsDirectRestriction.UserKnown params)
    (ht : t.ImplParamsOk dir (JoinNetwork2.computeParams0
        (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp
            params))) : (simplePaymentsTree t).ImplParamsOk dir params := by
  refine ⟨⟨hI, hD, hU⟩, ht, ?_⟩
  rw [ProofBuilder.Params.computeParams1_map]
  show PaymentLatchImplementation.implParamsOk
    (List.map (Option.map fun x => x.2)
    (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp params))
  rw [SimplePaymentsDirectRestriction.mapParams_pp_eq]
  intro i p hp
  obtain ⟨m, hm, rfl⟩ := honestNode_map.1 hp
  obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hm
  exact (hI i a ha).2

theorem simple_payments_from_service {N M P Nonce O : Type} [DecidableEq M]
    [Nonempty Nonce] (t : ProofBuilder.Tree N Nonce O (ServiceSig M P))
    (h1 : ProofBuilderImplementation.Ok t)
    (h2 : t.spec.vx = (AbstractReplicationService.proofSpec PaymentsAPI.service
      (PrivParams := RSMImplementation.PrivateParameters) (Private := P)
      (Message := M) (Nonce := Nonce)).vx)
    (h3 : t.spec.ParamsOk = ProofBuilder.Params.Agree
        ReplicationServiceAPI.Parameters.toPublicParameters)
    (h4 : t.ContextStep = none) :
    ProofBuilderImplementation.Ok (simplePaymentsTree t) ∧
    (simplePaymentsTree t).spec.vx = AbstractSimplePayments.proofSpec.vx := by
  have hlt := ProofBuilderImplementation.build_leaf _
      (PaymentLatchRemoveNetwork.proof_ok (Nonce := Nonce))
  have hjt := ProofBuilderAux2.build_treeFrom2 _ _ h1 hlt
  refine ⟨ProofBuilderImplementation.build_edge _ _ hjt
    SimplePaymentsDirectRestriction.proof_ok ?_ ?_ ?_, rfl⟩
  · show AbstractProtocol2Sum.spec t.spec.vx _ = _
    rw [h2]
    rfl
  · show ProofBuilder.TreeFrom2ParamsOk t.spec.ParamsOk _ = _
    rw [h3]
    rfl
  · show AbstractProtocol2Sum.contextStep _ _ t.ContextStep _ = _
    rw [h4]
    rfl

end SimplePaymentsTopLevel
