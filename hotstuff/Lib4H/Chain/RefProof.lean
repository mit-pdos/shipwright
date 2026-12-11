import Lib4H.Chain.RefInit
import Lib4H.Chain.RefEquiv
import Framework.Link.AbstractProof
import Framework.Linkaux.OkFrom

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)

namespace ChainRestriction

noncomputable abbrev cVx (M P Nonce : Type) :=
  (childSpec (M := M) (P := P) (Nonce := Nonce)).vx

noncomputable abbrev aVx (M P Nonce : Type) :=
  (AbstractChain.proofSpec (Private := Private P) (Message := View × M)
    (Nonce := Nonce)).vx

abbrev aCond {M P Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (pcall0 : PrePrivateCall M P) :=
  ProofBuilder.ContextStepAt
    (AbstractChain.contextStep (Private := Private P) (Message := View × M)
      (Nonce := Nonce)) crypto codec (interpretPrivateCall pcall0)

abbrev cCond {M P Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (pcall0 : PrePrivateCall M P) :=
  ProofBuilder.ContextStepAt
    (childContextStep (M := M) (P := P) (Nonce := Nonce)) crypto codec pcall0

structure Remaining {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop where
  query : ProofBuilder.TransparentSemiReducedConditionsQuery crypto codec
    (refinement pcall0 params crypto).Invar
    ((cVx M P Nonce).Qyp crypto codec pcall0)
    ((aVx M P Nonce).Qyp crypto codec (interpretPrivateCall pcall0))
    (refinement pcall0 params crypto).refst
    (refinement pcall0 params crypto).refn
    ChainImplementation.interface
  transition : ProofBuilder.TransparentSemiReducedConditionsTransition crypto
    codec (cVx M P Nonce).ctx0 ChainImplementation.context
    (refinement pcall0 params crypto).Invar
    (refinement pcall0 params crypto).refst
    (refinement pcall0 params crypto).refn
    (refinement pcall0 params crypto).reftr
    ((cVx M P Nonce).extra' crypto codec pcall0)
    ((aVx M P Nonce).extra' crypto codec (interpretPrivateCall pcall0))
    ((cVx M P Nonce).node' crypto codec pcall0)
    (cVx M P Nonce).Tickp
    ((cVx M P Nonce).Qyp crypto codec pcall0)
    (aCond crypto codec pcall0)
  transitionNode : ProofBuilder.TransparentSemiReducedConditionsTransitionNode
    crypto codec (cVx M P Nonce).ctx0 ChainImplementation.context
    (refinement pcall0 params crypto).Invar
    (refinement pcall0 params crypto).refst
    (refinement pcall0 params crypto).refn
    (refinement pcall0 params crypto).reftr
    ((cVx M P Nonce).extra' crypto codec pcall0)
    ((aVx M P Nonce).extra' crypto codec (interpretPrivateCall pcall0))
    ((cVx M P Nonce).node' crypto codec pcall0)
    ((aVx M P Nonce).node' crypto codec (interpretPrivateCall pcall0))
    (cVx M P Nonce).Tickp
    ((cVx M P Nonce).Qyp crypto codec pcall0)
    (aCond crypto codec pcall0)
  task : ProofBuilder.TransparentSemiReducedConditionsTransitionTask crypto
    codec (cVx M P Nonce).ctx0 ChainImplementation.context
    (refinement pcall0 params crypto).Invar
    (refinement pcall0 params crypto).Less
    (refinement pcall0 params crypto).refst
    (refinement pcall0 params crypto).refn
    (refinement pcall0 params crypto).reftr
    (refinement pcall0 params crypto).measure
    ((cVx M P Nonce).extra' crypto codec pcall0)
    ((cVx M P Nonce).node' crypto codec pcall0)
    (cVx M P Nonce).Tickp
    ((cVx M P Nonce).Qyp crypto codec pcall0)
    ((cVx M P Nonce).Fair crypto codec pcall0)
    ((aVx M P Nonce).Fair crypto codec (interpretPrivateCall pcall0))
    (aCond crypto codec pcall0)
  context : ProofBuilder.TransparentSemiReducedConditionsContext crypto codec
    (cVx M P Nonce).ctx0 ChainImplementation.context
    (refinement pcall0 params crypto).Invar
    (refinement pcall0 params crypto).refst
    (refinement pcall0 params crypto).refn
    (refinement pcall0 params crypto).reftr
    ((cVx M P Nonce).Qyp crypto codec pcall0)
    (cCond crypto codec pcall0)
    (aCond crypto codec pcall0)

theorem proof_ok_of {M P Nonce : Type} [DecidableEq M]
    (hrest : ∀ (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
      (addr : EnumeratedNetwork.Addresses crypto.members)
      (codec : Codec.Bytes (View × M))
      (params : List (Option ChainAPI.Parameters)),
      ChainFrom (crypto.directory addr) params →
      Remaining pcall0 params crypto codec) :
    ProofBuilder.EdgeOk (proof (M := M) (P := P) (Nonce := Nonce)) := by
  intro pcall0 crypto addr codec params hI
  have hr := hrest pcall0 crypto addr codec params hI
  exact ⟨fun h => childParamsOk params h, Orders.natNat_spec, aEqvqy_relation,
    ctxCompat codec, qyPreserved codec, ctxPreserved codec,
    aQueryValidCompatible crypto codec _,
    state_condition pcall0 crypto codec params hI.2.2,
    hr.query, hr.transition, hr.transitionNode, hr.task, hr.context⟩

theorem proof_from_of {M P Nonce : Type} [DecidableEq M]
    (hrest : ∀ (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
      (addr : EnumeratedNetwork.Addresses crypto.members)
      (codec : Codec.Bytes (View × M))
      (params : List (Option ChainAPI.Parameters)),
      ChainFrom (crypto.directory addr) params →
      Remaining pcall0 params crypto codec) :
    ProofBuilderImplementation.EdgeFrom ChainFrom ViewsJoinFrom
      (proof (M := M) (P := P) (Nonce := Nonce)) :=
  ⟨proof_ok_of hrest, chainFrom_own, chainFrom_views⟩

end ChainRestriction
