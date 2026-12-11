import Lib4H.HotStuffLogService.MeasureV3

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveCommitted

open LiveCommitSend MeasureV3

def CommittedPre {P1 P2 : Type} (st : State P1 P2) : Prop :=
  CommittedPrecommitted st.extra.first.first

theorem committedPrecommitted_nextExtra {P1 Nonce : Type}
    (pcall : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State P1) (T : AbstractChain.Transition P1 Nonce)
    (h : CommittedPrecommitted S.extra) :
    CommittedPrecommitted (AbstractChain.nextExtra pcall crypto S T) := by
  intro u hu
  simp only [AbstractChain.nextExtra, Bool.or_eq_true, decide_eq_true_eq] at hu ⊢
  rcases hu with h1 | ⟨-, -, -, h2⟩
  · exact Or.inl (h u h1)
  · exact h2

theorem committedPrecommitted_nextBase {P1 Nonce : Type}
    (pcall : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State P1) (T : AbstractChain.Transition P1 Nonce)
    (h : CommittedPrecommitted S.extra) :
    CommittedPrecommitted (AbstractChain.nextBase pcall crypto S T) := by
  rw [AbstractChain.nextBase_honest]
  split
  · exact h
  · split
    · exact committedPrecommitted_nextExtra pcall crypto S T h
    · exact h

theorem committedPrecommitted_init {M CS P1 P2 : Type}
    {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : CommittedPre st := by
  obtain ⟨⟨_, _, _, _, _, hcom, _⟩, _, _⟩ := hi
  intro w hw
  have h1 := hcom w
  simp only [chainSt, AbstractProtocol2Sum.state1] at h1
  simp [h1] at hw

theorem committedPrecommitted_next {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (h : CommittedPre st) :
    CommittedPre (nextState wf pcall0 crypto codec st tr qy) := by
  unfold CommittedPre
  rcases InvarChain.chain_extra_cases wf pcall0 crypto codec st tr qy with
    e | ⟨S, T, hS, e⟩
  · rw [e]; exact h
  · rw [e]
    exact committedPrecommitted_nextBase _ crypto S T (hS ▸ h)

end LiveCommitted

end HotStuffLogServiceRestriction
