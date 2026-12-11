import Lib4H.HotStuffLogService.Checkpoints
import Lib4H.HotStuffLogService.CertifiedPre
import Lib4H.HotStuffLogService.NodesFold
import Lib4H.HotStuffLogService.InvarCover
import Lib4H.HotStuffLogService.InvarEntry

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

variable {M CS P1 P2 Nonce : Type}

def InvarL (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) : Prop :=
  InvarE wf pcall0 crypto codec st ∧ LedgerCover.LedgerCovers st ∧
    NodesFoldStep.NodesFold wf st

theorem invarL_init (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) {st : State P1 P2}
    (hi : ChildInit pcall0 st) : InvarL wf pcall0 crypto codec st :=
  ⟨invarE_init wf pcall0 crypto codec hi, LedgerCover.cover_init hi,
    NodesFoldStep.nodesFold_init wf hi⟩

theorem invar_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hE : InvarE wf pcall0 crypto codec st)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy)
    (hT : InvarAuthStep.TargetCtx st tr.base) :
    Invar wf pcall0 crypto codec
      (nextState wf pcall0 crypto codec st tr qy) := by
  have hc := InvarCover.invarChain_next wf pcall0 crypto codec st tr qy hE.1 hqv
  have ha := LedgerStep.invarAuthFull_next wf pcall0 crypto codec st tr qy hE
    hqv hT
  refine ⟨hc.1, ha.2.1, ha.2.2.1, fun id node' hn' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hc.2 id node' hn'
  obtain ⟨h4, h5, h6, h7⟩ := ha.2.2.2 id node' hn'
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem invarL_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hL : InvarL wf pcall0 crypto codec st)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy)
    (hT : InvarAuthStep.TargetCtx st tr.base) :
    InvarL wf pcall0 crypto codec
      (nextState wf pcall0 crypto codec st tr qy) :=
  ⟨invarE_next wf pcall0 crypto codec st tr qy hL.1
      (invar_next wf pcall0 crypto codec st tr qy hL.1 hqv hT),
    LedgerCover.cover_next wf pcall0 crypto codec st tr qy hL.1.1 hqv hL.2.1,
    NodesFoldStep.nodesFold_next wf pcall0 crypto codec st tr qy hL.1.1 hqv
      hL.2.2⟩

theorem transition_condition (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters)) :
    ProofBuilder.TransparentSemiReducedConditionsTransition crypto
    codec (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).ctx0
    (HotStuffLogServiceImplementation.context wf)
    (fun crypto codec st => InvarL wf pcall0 crypto codec st)
    (refinement wf pcall0 params crypto).refst
    (refinement wf pcall0 params crypto).refn
    (refinement wf pcall0 params crypto).reftr
    ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).extra' crypto codec pcall0)
    ((aVx (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf).extra' crypto codec (interpretPrivateCall wf pcall0))
    ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).node' crypto codec pcall0)
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).Tickp
    ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).Qyp crypto codec pcall0)
    (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr) := by
  intro st tr qy h
  obtain ⟨hL, hqv, hctx⟩ := h
  have hT := InvarAuthStep.targetCtx_of wf pcall0 params crypto codec st _ hctx
  let ast := ProofBuilder.semiInterpretStateExtra codec
    (interpretExtra pcall0 params) interpretNode st
  let atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce :=
    { base := tr.base,
      abs := interpretTransition wf pcall0 crypto codec st tr qy }
  have hsub := CertifiedPreStep.vouched_sub wf pcall0 crypto codec st tr qy hL.1
    hqv hT ast rfl atr rfl
  have hca := (LedgerStep.invarAuthFull_next wf pcall0 crypto codec st tr qy
    hL.1 hqv hT).2.2.1
  exact ⟨invarL_next wf pcall0 crypto codec st tr qy hL hqv hT,
    LogFacts.extra_step' wf pcall0 crypto codec params st tr qy hL.1.1 hqv ast
      rfl hsub
      (CertifiedPreStep.vouchedVals_sub wf pcall0 crypto codec st tr qy ast atr
        hsub hca hctx)
      (Checkpoints.checkpoints_eq wf pcall0 crypto codec params st tr qy
        hL.1.1 hqv)⟩

end HotStuffLogServiceRestriction
