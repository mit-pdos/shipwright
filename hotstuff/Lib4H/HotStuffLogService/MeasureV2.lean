import Lib4H.HotStuffLogService.LiveInvarNoGap
import Lib4H.HotStuffLogService.LedgerStep

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace MeasureV2

open Measure

variable {P1 P2 : Type}

noncomputable def baseOf (bad : View → Prop) : View :=
  if h : ∃ B, ∀ u, B ≤ u → ¬ bad u then Nat.find h else 0

def EnteredJ (st : State P1 P2) (w : View) : Prop :=
  ∃ id n, HonestNode st.nodes id n ∧ ((n.first.first.views w).entry).isSome = true

def AllHold (st : State P1 P2) (k0 : RClientsAPI.Key) : Prop :=
  ∀ id n, HonestNode st.nodes id n → Holds n k0

theorem nextSend_keep {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : AbstractChain.State Private)
    (tr : AbstractChain.Transition Private Nonce) {w : View}
    {x : ViewValue × Option ViewProof} (h : st.extra.send w = some x) :
    AbstractChain.nextSend pcall crypto st tr w = some x := by
  unfold AbstractChain.nextSend
  simp [h]

theorem chain_nextNode_entry_keep {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : AbstractChain.State Private) (tr : AbstractChain.Transition Private Nonce)
    (id : NodeID) (node : AbstractChain.Node) {w : View}
    (h : ((node.views w).entry).isSome = true) :
    ((AbstractChain.nextNode pcall crypto st tr id node).views w).entry =
      (node.views w).entry := by
  unfold AbstractChain.nextNode
  split
  · split
    · unfold AbstractChain.nextNodeLocal
      split
      · rfl
      · exact LiveInvarNoGap.nvn_entry_keep _ _ _ _ _ _ _ h
    · rfl
  · rfl

def SendsKept (ex ex' : AbstractChain.ExtraState P1) : Prop :=
  ∀ u x, ex.send u = some x → ex'.send u = some x

theorem sendsKept_next {M CS Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    SendsKept st.extra.first.first
      (nextState wf pcall0 crypto codec st tr qy).extra.first.first := by
  intro u x h
  rcases JoinStep.chain_extra_cases wf pcall0 crypto codec st tr qy with e | e
  · rw [e]; exact h
  · rw [e]
    unfold AbstractChain.nextBase
    split
    · exact h
    · unfold ifHonest
      split
      · exact nextSend_keep _ _ (chainSt st) _ h
      · exact h

def EntriesKept (st st' : State P1 P2) : Prop :=
  ∀ w, EnteredJ st w → EnteredJ st' w

theorem entriesKept_next {M CS Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    EntriesKept st (nextState wf pcall0 crypto codec st tr qy) := by
  rintro w ⟨id, n, hn, he⟩
  obtain ⟨n', hn', hc⟩ :=
    LedgerStep.next_honest_fwd _ _ _ st (rTr wf crypto codec tr qy) hn
  refine ⟨id, n', hn', ?_⟩
  rcases hc with rfl | rfl
  · exact he
  · rw [JoinStep.childNode_eq]
    rw [chain_nextNode_entry_keep _ _ _ _ id n.first.first he]
    exact he

end MeasureV2

end HotStuffLogServiceRestriction
