import Lib4.PaymentLatch.RemoveNetwork
import Framework.Linkaux.ProofBuilderAux2
import Lib4.Payments.Restriction
import Lib4.SimplePayments.Restriction

open Classical

namespace PaymentsTopLevel

noncomputable def simplePaymentsTree {N M P Nonce O : Type}
    (t : ProofBuilder.Tree N Nonce O
        (PaymentsRestriction.sig (PaymentsRestriction.PrePrivateCall M P) P M))
      : ProofBuilder.Tree (N × PaymentLatchImplementation.Node) Nonce
        (Nat × (Nat × JoinNetwork2.Sum2 (Nat × O) Nat))
        (AbstractSimplePayments.sig
        (PrivParams := RSMImplementation.PrivateParameters)
        (Codec.Bytes (SimplePaymentsRestriction.Message M) →
        AbstractSimplePayments.PrivateCall
          (SimplePaymentsRestriction.Private P))
        (SimplePaymentsRestriction.Private P)
          (SimplePaymentsRestriction.Message M)) :=
  let pt := ProofBuilderImplementation.treeAddEdge t
    (PaymentsRestriction.proof (M := M) (P := P) (Nonce := Nonce))
  let lt := ProofBuilderImplementation.treeFromLeaf
    (PaymentLatchRemoveNetwork.proof (Nonce := Nonce))
  let jt := ProofBuilderAux2.treeFrom2 pt lt
  ProofBuilderImplementation.treeAddEdge jt
    (SimplePaymentsRestriction.proof (M := M) (P := P) (Nonce := Nonce))

theorem simplePaymentsTree_impl_of {N M P Nonce O : Type}
    (t : ProofBuilder.Tree N Nonce O
        (PaymentsRestriction.sig (PaymentsRestriction.PrePrivateCall M P) P M))
    {dir : Runtime.Directory}
    {params : List (Option SimplePaymentsImplementation.ImplParameters)}
    (hI : SimplePaymentsImplementation.implParamsOk params)
    (hD : ProofBuilder.Params.DirectoryAt
      (fun q : SimplePaymentsImplementation.ImplParameters => q.pay.dir)
      dir params)
    (hU : SimplePaymentsRestriction.UserKnown params)
    (ht : t.ImplParamsOk dir (ProofBuilder.mapParams PaymentsImplementation.pp
      (JoinNetwork2.computeParams0
        (ProofBuilder.mapParams SimplePaymentsImplementation.pp params)))) :
    (simplePaymentsTree t).ImplParamsOk dir params := by
  refine ⟨⟨hI, hD, hU⟩, ⟨trivial, ht⟩, ?_⟩
  rw [ProofBuilder.Params.computeParams1_map]
  show PaymentLatchImplementation.implParamsOk
    (List.map (Option.map fun x => x.2)
    (ProofBuilder.mapParams SimplePaymentsImplementation.pp params))
  rw [SimplePaymentsRestriction.mapParams_pp_eq]
  intro i p hp
  obtain ⟨m, hm, rfl⟩ := honestNode_map.1 hp
  obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hm
  exact (hI i a ha).2

theorem simple_payments_from_service {N M P Nonce O : Type} [DecidableEq M]
    [Nonempty Nonce] (t : ProofBuilder.Tree N Nonce O
        (PaymentsRestriction.sig (PaymentsRestriction.PrePrivateCall M P) P M))
    (h1 : ProofBuilderImplementation.Ok t)
    (h2 : t.spec.vx =
        (PaymentsRestriction.proof (M := M) (P := P) (Nonce := Nonce)).cspec.vx)
    (h3 : t.spec.ParamsOk = ProofBuilder.Params.Agree
        ReplicationServiceAPI.Parameters.toPublicParameters)
    (h4 : t.ContextStep = none) :
    ProofBuilderImplementation.Ok (simplePaymentsTree t) ∧
    (simplePaymentsTree t).spec.vx = AbstractSimplePayments.proofSpec.vx := by
  have hpt := ProofBuilderImplementation.build_edge t
    (PaymentsRestriction.proof (M := M) (P := P) (Nonce := Nonce)) h1
    (PaymentsRestriction.proof_ok) h2 h3 h4
  have hlt := ProofBuilderImplementation.build_leaf _
      (PaymentLatchRemoveNetwork.proof_ok (Nonce := Nonce))
  have hjt := ProofBuilderAux2.build_treeFrom2 _ _ hpt hlt
  exact ⟨ProofBuilderImplementation.build_edge _ _ hjt
    (SimplePaymentsRestriction.proof_ok) rfl rfl rfl, rfl⟩

end PaymentsTopLevel
