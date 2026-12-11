import Lib4H.HotStuffLogService.ExtraL
import Lib4H.HotStuffLogService.VoteAuthored
import Lib4H.HotStuffLogService.NewCertLearned
import Lib4H.HotStuffLogService.EntryFresh3
import Lib4H.HotStuffLogService.DecisionAdvances
import Lib4H.HotStuffLogService.LiveCtxInv

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace ExtraL2Facts

open LiveRef

variable {M CS P1 P2 Nonce : Type}

def ExtraL2 (st : State P1 P2) : Prop :=
  SrcPickOf2.VotedSentHL st ∧
  (PrecommitCovers.PrecommitQ st ∧ PrepareCoversInv.PrepareCoversLS st) ∧
  EntryFresh.EntryFreshLS st ∧ SendCovers.SendFreshTop st ∧ SrcPick.DecRecCover st

theorem extraL2_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : ExtraL2 st :=
  ⟨SrcPickOf2.votedSentHL_init hi,
    ⟨PrecommitCovers.precommitQ_init hi, PrepareCoversInv.prepareCoversLS_init hi⟩,
    EntryFresh.entryFreshLS_init hi, EntryFresh.sendFreshTop_init hi,
    GhostOpenFacts.decRecCover_init pcall0 hi⟩

theorem extraL2_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy)
    {value : ViewProof → ProtocolDefinitions.Value}
    (hX : ExtraLFacts.ExtraL pcall0 codec value st)
    (hC : VotedStored.CertVotedLS st) (hAV : LiveCtxInv.AccVoted st)
    (h : ExtraL2 st) :
    ExtraL2 (nextState wf pcall0 crypto codec st tr qy) := by
  obtain ⟨hVS, hPP, hEF, hSF, hDC⟩ := h
  have hI' := LiveRef.invarLive_next wf pcall0 crypto codec st tr qy hI hq
  have hF' := QcLedger.frontierLeCommit_next wf pcall0 crypto codec st tr qy hI
    (ExtraLFacts.frontierLeCommit_of hX)
  exact ⟨VoteAuthored.votedSentHL_next' wf pcall0 crypto codec st tr qy hq hVS,
    NewCertLearnedInv.pair_next' wf pcall0 crypto codec st tr qy hq hPP,
    EntryFresh3.entryFreshLS_next3 wf pcall0 crypto codec st tr qy hq hEF,
    EntryFresh3.sendFreshTop_next3 wf pcall0 crypto codec st tr qy hq.1 hI.1.1 hC
      (LiveCtxInv.votedEntered_of hAV) hVS hEF hSF,
    DecisionAdvancesP.decRecCover_next' wf pcall0 crypto codec st tr qy hI hq hI'.1.1 hF' hDC⟩

section Proj

variable {st : State P1 P2}

theorem votedSentHL_of (h : ExtraL2 st) : SrcPickOf2.VotedSentHL st := h.1
theorem precommitQ_of (h : ExtraL2 st) : PrecommitCovers.PrecommitQ st := h.2.1.1
theorem sendFreshTop_of (h : ExtraL2 st) : SendCovers.SendFreshTop st := h.2.2.2.1
theorem decRecCover_of (h : ExtraL2 st) : SrcPick.DecRecCover st := h.2.2.2.2

end Proj

end ExtraL2Facts

end HotStuffLogServiceRestriction
