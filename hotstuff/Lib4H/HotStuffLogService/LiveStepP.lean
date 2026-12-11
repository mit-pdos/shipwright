import Lib4H.HotStuffLogService.LiveClosedX

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveClosedLS

open LiveRef LiveGlue LiveViews LiveTaskLS
open Measure MeasureV2 MeasureV3 MeasureV4 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
open PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts PhaseViewsX

variable {M CS P1 P2 Nonce : Type}

def ProposalGuardAt (p : NodeID) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) : Prop :=
  match (JoinStep.chainTr wf crypto codec st tr qy).base with
  | .local_ dest ctx _ =>
    dest = p →
    ∀ node, HonestNode (chainSt st).nodes dest node → ∀ u,
      dest = AbstractChain.leader (chainSt st).extra.params (chainSt st).nodes.length u →
      (chainSt st).extra.send u = none →
      (node.views u).entry = none →
      (∀ u', u < u' → ¬ AbstractChain.SomeEntered (chainSt st).nodes u') →
      AbstractChain.EntryRisesBy (chainPC pcall0 codec) (chainSt st) node dest
          (EnumeratedNetwork.transitionEvent crypto
            (JoinStep.chainTr wf crypto codec st tr qy).base) ctx u →
      ∃ q trctx, ctx = (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first ∧
        DriverGuard wf q.second (HotStuffLogServiceImplementation.readings wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest) u
  | .global _ => True

theorem chainCore_of (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hc : LiveStepCore (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy))
    (hw : WakeCoveredStep wf pcall0 crypto codec st tr qy) :
    AbstractChain.LiveStepCore (chainPC pcall0 codec) crypto (chainSt st)
      (JoinStep.chainTr wf crypto codec st tr qy) := by
  unfold AbstractChain.LiveStepCore
  unfold LiveStepCore at hc
  unfold WakeCoveredStep at hw
  revert hc hw
  cases (JoinStep.chainTr wf crypto codec st tr qy).base with
  | global _ => intros; trivial
  | local_ dest ctx lC =>
    intro hc hw node hn
    obtain ⟨h1, h2, h3, h5⟩ := hc node hn
    exact ⟨h1, h2, h3, h5, hw node hn⟩

theorem liveStepP_of (p : NodeID) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hc : LiveStepCore (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy))
    (hg : ProposalGuardAt p wf pcall0 crypto codec st tr qy)
    (hw : WakeCoveredStep wf pcall0 crypto codec st tr qy) :
    AbstractChain.LiveStepP p (chainPC pcall0 codec) crypto (chainSt st)
      (JoinStep.chainTr wf crypto codec st tr qy) := by
  unfold AbstractChain.LiveStepP
  unfold LiveStepCore at hc
  unfold ProposalGuardAt at hg
  unfold WakeCoveredStep at hw
  revert hc hg hw
  cases hbase : (JoinStep.chainTr wf crypto codec st tr qy).base with
  | global _ => intros; trivial
  | local_ dest ctx lC =>
    intro hc hg hw node hn
    obtain ⟨h1, h2, h3, h5⟩ := hc node hn
    refine ⟨⟨h1, h2, h3, h5, hw node hn⟩, ?_⟩
    intro hid u hl hs hen0 htop hent
    obtain ⟨q, trctx, rfl, hpv, e, val, proof, key, b, hpe, hcd, hh, hbk, hge⟩ :=
      hg hid node hn u hl hs hen0 htop hent
    let r := HotStuffLogServiceImplementation.readings wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest
    have hp : r.proposal = some (r.pview, b, r.highQC.map Prod.fst, e, key) :=
      proposal_of_guard r.pentry _ (q.second.heldRequest r.pview r.expected)
        r.highQC r.pview e val proof key b hpe hcd hh hbk hge
    refine ⟨b, r.highQC.map Prod.fst, e, ?_⟩
    show HotStuffLogServiceImplementation.chainInterrupt r = _
    unfold HotStuffLogServiceImplementation.chainInterrupt
    rw [hp]
    have hpv' : r.pview = u := hpv
    rw [hpv']

end LiveClosedLS

end HotStuffLogServiceRestriction
