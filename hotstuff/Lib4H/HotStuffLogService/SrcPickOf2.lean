import Lib4H.HotStuffLogService.SrcPickOf
import Lib4H.HotStuffLogService.CertifiedSentInv
import Lib4H.HotStuffLogService.TimelyParams

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace SrcPickOf2

open LiveRef LiveGlue
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap PhaseViews ViewsHyps ViewsResidue JoinFacts StoreFacts MeasureV4 LiveViews
  PhaseRunsFetch PhaseViewsX
open LearnTargets LagTargets SrcPick SrcPickOf TimelyBase
open HotStuffLogServiceImplementation (higher below certOf blockOn)

variable {M CS P1 P2 Nonce : Type}

def VotedSentHL (st : State P1 P2) : Prop :=
  ∀ u, HonestLed st u → CertifiedSentInv.VotedSentAt st u

def NewVoteSentHL (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) : Prop :=
  ∀ u id n, HonestLed st u → HonestNode (chainSt st).nodes id n →
    (n.views u).voted = false →
    ((AbstractChain.nextNode (chainPC pcall0 codec) crypto (chainSt st)
      (JoinStep.chainTr wf crypto codec st tr qy) id n).views u).voted = true →
    (chainSt (nextState wf pcall0 crypto codec st tr qy)).extra.send u ≠ none

theorem votedSentHL_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : VotedSentHL st := by
  obtain ⟨⟨hnodes, _⟩, _, _⟩ := hi
  intro u _ id n hn hv
  rw [hnodes id n hn] at hv
  simp [AbstractChain.initNode, AbstractChain.initViewNode] at hv

theorem votedSentHL_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (h : VotedSentHL st) (hnew : NewVoteSentHL wf pcall0 crypto codec st tr qy) :
    VotedSentHL (nextState wf pcall0 crypto codec st tr qy) := by
  intro u hled id n' hn' hv'
  have hled0 := TimelyParams.honestLed_back wf pcall0 crypto codec st tr qy hled
  obtain ⟨x, hx, rfl⟩ := VotedStored.honest_chain_bwd wf pcall0 crypto codec st tr qy hn'
  cases hvx : (x.views u).voted with
  | false => exact hnew u id x hled0 hx hvx hv'
  | true =>
    have hs := h u hled0 id x hx hvx
    intro hnone
    cases hs0 : (chainSt st).extra.send u with
    | none => exact hs hs0
    | some s =>
      have := sendsKept_next wf pcall0 crypto codec st tr qy u s hs0
      exact absurd (this.symm.trans hnone) (by simp)

theorem srcPickExp_of' (p src : NodeID) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st) (hqv : StepQueryValid pcall0 crypto codec st tr qy)
    (hE : QcLedgerStep.ExecLeInv st) (hF : QcLedger2.FrontierLeDecided pcall0 codec st)
    (hPG : QcLedger.PrepGeCommit st)
    (hC : VotedStored.CertVotedLS st) (hV : LiveCtxLinks.VotedEntered st)
    (hVS : VotedSentHL st)
    (hkey : nextKey (nextState wf pcall0 crypto codec st tr qy) p src = nextKey st p src) :
    SrcPickExp (M := M) (CS := CS) p src wf crypto codec st tr qy :=
  srcPickExp_of p src wf pcall0 crypto codec st tr qy hinv hqv hE hF hPG hC hV
    (fun u node hnode hlead => CertifiedSentInv.certifiedSentAt_of st u hC
      (hVS u (by rw [TimelyParams.honestLed_iff]; refine ⟨node, ?_⟩; rw [hlead] at hnode
                 exact hnode))) hkey

end SrcPickOf2

end HotStuffLogServiceRestriction
