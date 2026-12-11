import Lib4H.Chain.RefAssemble
import Lib4H.Chain.StaticLaws
import Lib4H.Chain.KeptExtra
import Lib4H.Chain.KeptCert
import Lib4H.Chain.KeptSend
import Lib4H.Chain.KeptNode
import Lib4H.Chain.CtxGaps
import Lib4H.Chain.KeptSendHon
import Lib4H.Chain.KeptSendByz

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)

namespace ChainRestriction

namespace Final

variable {M P Nonce : Type}

structure StillOpen (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop where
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
  precommitVoters : KeptExtra.PrecommitVotersKept pcall0 params crypto codec

theorem leaderAgreeHon (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) :
    KeptSendHon.LeaderAgree pcall0 params crypto codec :=
  fun _ _ _ hP w e he => (hP.1.2.2.2.2.leaders w e he).symm

theorem leaderAgreeByz (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) :
    KeptSendByz.LeaderAgree pcall0 params crypto codec :=
  fun _ _ _ hP => hP.1.2.2.2.2.leaders

theorem open_of {pcall0 : PrePrivateCall M P}
    {params : List (Option ChainAPI.Parameters)} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (View × M)} (h : StillOpen pcall0 params crypto codec) :
    RefAssemble.Open pcall0 params crypto codec :=
  have hkept := StaticLawsThms.invarKept_of_view pcall0 params crypto codec
  { contextGaps := CtxGaps.contextGaps_of pcall0 params crypto codec
      (fun _ hI => hI.2.2.2.2.held) (fun _ hI => hI.2.2.2.2.sendOk),
    invarKept := hkept,
    extraKept := fun st tr q hP =>
      have hl := StaticLawsThms.staticLaws_of_view pcall0 codec hP.1.2.2.2.2.laws
      KeptExtra.extraKept_of pcall0 params crypto codec hkept
        ((StaticLawsThms.vcertxRefl_iff pcall0 codec).mp hl.refl)
        (KeptCert.newCertifiedChecked_of pcall0 params crypto codec)
        (fun _ hI => hI.2.2.2.2.payChecked)
        hl.agree
        (KeptSendHon.sendKept pcall0 params crypto codec
          (leaderAgreeHon pcall0 params crypto codec)
          (KeptSendByz.viewByzantineArm pcall0 params crypto codec
            (leaderAgreeByz pcall0 params crypto codec)))
        (PcommitCovers.precommitVotersKept_of pcall0 params crypto codec hkept) st tr q hP,
    transitionNode := KeptNode.transitionNode pcall0 params crypto codec,
    task := h.task }

theorem proof_ok_final [DecidableEq M]
    (hopen : ∀ (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
      (addr : EnumeratedNetwork.Addresses crypto.members)
      (codec : Codec.Bytes (View × M))
      (params : List (Option ChainAPI.Parameters)),
      ChainFrom (crypto.directory addr) params →
      StillOpen pcall0 params crypto codec) :
    ProofBuilder.EdgeOk (proof (M := M) (P := P) (Nonce := Nonce)) :=
  RefAssemble.proof_ok_assembled fun pcall0 crypto addr codec params h =>
    open_of (hopen pcall0 crypto addr codec params h)

theorem proof_from_final [DecidableEq M]
    (hopen : ∀ (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
      (addr : EnumeratedNetwork.Addresses crypto.members)
      (codec : Codec.Bytes (View × M))
      (params : List (Option ChainAPI.Parameters)),
      ChainFrom (crypto.directory addr) params →
      StillOpen pcall0 params crypto codec) :
    ProofBuilderImplementation.EdgeFrom ChainFrom ViewsJoinFrom
      (proof (M := M) (P := P) (Nonce := Nonce)) :=
  RefAssemble.proof_from_assembled fun pcall0 crypto addr codec params h =>
    open_of (hopen pcall0 crypto addr codec params h)

end Final

end ChainRestriction
