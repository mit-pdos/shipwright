import Lib4H.HotStuffLogService.QcLedger2
import Lib4H.HotStuffLogService.DecidedAuth
import Lib4H.HotStuffLogService.ArrivalsInv
import Lib4H.HotStuffLogService.SendCovers

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace ExtraLFacts

open LiveRef

variable {M CS P1 P2 Nonce : Type}

def ExtraL (pcall0 : PrePrivateCall M CS CL P1 P2) (codec : Codec.Bytes (Message M CS CL))
    (value : ViewProof → ProtocolDefinitions.Value) (st : State P1 P2) : Prop :=
  QcLedgerStep.ExecLeInv st ∧ QcLedger.FrontierLeCommit pcall0 codec st ∧
  QcLedger.PrepGeCommit st ∧ QcLedger2.FrontierLeDecided pcall0 codec st ∧
  SrcPick.DecRecKey value st ∧ ArrivalsInv.Inv st ∧ LiveCommitted.CommittedPre st ∧
  SendCovers.LockPrecommitted st

theorem extraL_init {pcall0 : PrePrivateCall M CS CL P1 P2}
    {codec : Codec.Bytes (Message M CS CL)} (value : ViewProof → ProtocolDefinitions.Value)
    {st : State P1 P2} (hi : ChildInit pcall0 st) : ExtraL pcall0 codec value st :=
  ⟨QcLedgerStep.execLeInv_init hi, QcLedger.frontierLeCommit_init hi,
    QcLedger.prepGeCommit_init hi, QcLedger2.frontierLeDecided_init hi,
    SrcPick.decRecKey_init value hi, ArrivalsInv.arrivalsInv_init hi,
    LiveCommitted.committedPrecommitted_init hi, SendCovers.lockPrecommitted_init hi⟩

theorem extraL_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (h : ExtraL pcall0 codec reqValue st) :
    ExtraL pcall0 codec reqValue (nextState wf pcall0 crypto codec st tr qy) := by
  obtain ⟨hEL, hFC, hPG, hFD, hDR, hAr, hCP, hLP⟩ := h
  exact ⟨QcLedgerStep.execLeInv_next wf pcall0 crypto codec st tr qy hI.1.1 hq.1 hEL,
    QcLedger.frontierLeCommit_next wf pcall0 crypto codec st tr qy hI hFC,
    QcLedger.prepGeCommit_next wf pcall0 crypto codec st tr qy hPG,
    QcLedger2.frontierLeDecided_next wf pcall0 crypto codec st tr qy hI.1.1 hFD,
    SrcPick.decRecKey_next wf pcall0 crypto codec st tr qy hI.1.1 hq.1 hDR,
    ArrivalsInv.arrivalsInv_next wf pcall0 crypto codec st tr qy hq hAr,
    LiveCommitted.committedPrecommitted_next wf pcall0 crypto codec st tr qy hCP,
    SendCovers.lockPrecommitted_next wf pcall0 crypto codec st tr qy hCP hLP⟩

section Proj

variable {pcall0 : PrePrivateCall M CS CL P1 P2} {codec : Codec.Bytes (Message M CS CL)}
  {value : ViewProof → ProtocolDefinitions.Value} {st : State P1 P2}

theorem arrivalsAboveExpected_of (h : ExtraL pcall0 codec value st) :
    AheadFacts.ArrivalsAboveExpected st :=
  ArrivalsInv.arrivalsAboveExpected_of h.2.2.2.2.2.1.1 h.2.2.2.2.2.1.2

theorem execLeInv_of (h : ExtraL pcall0 codec value st) : QcLedgerStep.ExecLeInv st := h.1
theorem frontierLeCommit_of (h : ExtraL pcall0 codec value st) :
    QcLedger.FrontierLeCommit pcall0 codec st := h.2.1
theorem prepGeCommit_of (h : ExtraL pcall0 codec value st) : QcLedger.PrepGeCommit st := h.2.2.1
theorem frontierLeDecided_of (h : ExtraL pcall0 codec value st) :
    QcLedger2.FrontierLeDecided pcall0 codec st := h.2.2.2.1
theorem decRecKey_of (h : ExtraL pcall0 codec value st) : SrcPick.DecRecKey value st := h.2.2.2.2.1
theorem heldInv_of (h : ExtraL pcall0 codec value st) : HeldFacts.HeldInv st :=
  h.2.2.2.2.2.1.1
theorem lockPrecommitted_of (h : ExtraL pcall0 codec value st) : SendCovers.LockPrecommitted st :=
  h.2.2.2.2.2.2.2

end Proj

end ExtraLFacts

end HotStuffLogServiceRestriction
