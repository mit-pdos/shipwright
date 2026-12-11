import Lib4H.HotStuffLogService.LiveGlue
import Lib4H.HotStuffLogService.StoreFacts

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace IndepFacts2

open LiveRef LiveGlue
open Measure MeasureV2 MeasureV3
open JoinFacts StoreFacts

variable {M CS P1 P2 : Type}

section ViewsH

variable {Nonce : Type}

open AheadCount LiveCommitSend LiveCommitted LiveCommitHit LiveResolve LiveGap PhaseViews
  ViewsHyps ViewsResidue

theorem aheadOf_next_sublistH (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractRClients.State)
    (tr : AbstractRClients.Transition Nonce) (id : NodeID)
    (node : AbstractRClients.Node) (k0 : RClientsAPI.Key)
    (hk : ∀ c l, tr.base = .local_ id c l → ¬ AdmitsAt pcall crypto st tr node k0) :
    (aheadOf (AbstractRClients.nextNode pcall crypto st tr id node) k0).Sublist
      (aheadOf node k0) := by
  rcases clNext_cases pcall crypto st tr id node with e | ⟨c, l, hb⟩
  · rw [e]
  · exact aheadOf_next_sublist pcall crypto st tr id node k0 (hk c l hb)

theorem aheadOf_nextState_sublistH (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (k0 : RClientsAPI.Key)
    (hheld : HeldOfArrivals st) (hrel : NoReleaseK0H wf crypto codec st tr qy k0)
    {id : NodeID} {node' : Node}
    (h : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id node') :
    ∃ node, HonestNode st.nodes id node ∧ (k0 ∈ node.second.arrivals →
      (aheadOf node'.second k0).Sublist (aheadOf node.second k0)) := by
  obtain ⟨node, hn, _, _, e⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy h
  refine ⟨node, hn, fun hm => ?_⟩
  rw [e]
  exact aheadOf_next_sublistH _ _ _ _ _ _ _ (fun c l hb =>
    not_admits_of_held _ _ _ _ _ (hheld id node hn k0 hm)
      (by unfold ReleasesAt; rw [hb]; exact hrel id node hn hm c l hb))

end ViewsH

end IndepFacts2

end HotStuffLogServiceRestriction
