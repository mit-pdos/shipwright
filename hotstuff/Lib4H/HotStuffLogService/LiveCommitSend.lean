import Lib4H.HotStuffLogService.LiveInvarNoGap

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveCommitSend

def PrecommittedSendX {P1 : Type} (ex : AbstractChain.ExtraState P1) : Prop :=
  ∀ u, ex.precommitted u = true → ∀ c, ex.certified u = some c →
    ∃ val pf?, ex.send u = some (val, pf?) ∧ AbstractChain.blockOf val = some c

def PrecommittedSend {P1 P2 : Type} (st : State P1 P2) : Prop :=
  PrecommittedSendX st.extra.first.first

theorem precommittedSend_nextExtra {P1 Nonce : Type}
    (pcall : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State P1) (T : AbstractChain.Transition P1 Nonce)
    (hmc : AbstractChain.MajoritiesCertified S.extra.certified
      S.extra.precommitted S.extra.committed)
    (h : PrecommittedSendX S.extra) :
    PrecommittedSendX (AbstractChain.nextExtra pcall crypto S T) := by
  intro u hu c hc
  by_cases hold : S.extra.precommitted u = true
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hmc u (Or.inl hold))
    have hk := AbstractChain.nextExtra_certified_keep pcall crypto S T u b hb
    rw [hk] at hc
    have hbc : b = c := Option.some.inj hc
    obtain ⟨val, pf, hs, hbl⟩ := h u hold b hb
    refine ⟨val, pf, ?_, hbc ▸ hbl⟩
    show AbstractChain.nextSend pcall crypto S T u = _
    unfold AbstractChain.nextSend
    simp [hs]
  · have hu' := hu
    simp only [AbstractChain.nextExtra, hold, Bool.false_or,
      decide_eq_true_eq] at hu'
    exact hu'.2.2.2.1 c hc

theorem precommittedSend_nextBase {P1 Nonce : Type}
    (pcall : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State P1) (T : AbstractChain.Transition P1 Nonce)
    (hmc : AbstractChain.MajoritiesCertified S.extra.certified
      S.extra.precommitted S.extra.committed)
    (h : PrecommittedSendX S.extra) :
    PrecommittedSendX (AbstractChain.nextBase pcall crypto S T) := by
  rw [AbstractChain.nextBase_honest]
  split
  · exact h
  · split
    · exact precommittedSend_nextExtra pcall crypto S T hmc h
    · exact h

theorem precommittedSend_init {M CS P1 P2 : Type}
    {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : PrecommittedSend st := by
  obtain ⟨⟨_, _, _, _, hpre, _, _⟩, _, _⟩ := hi
  intro w hw
  have h1 := hpre w
  simp only [chainSt, AbstractProtocol2Sum.state1] at h1
  simp [h1] at hw

theorem precommittedSend_next {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hsafe : ChainSafe st.extra.first.first) (h : PrecommittedSend st) :
    PrecommittedSend (nextState wf pcall0 crypto codec st tr qy) := by
  unfold PrecommittedSend
  rcases InvarChain.chain_extra_cases wf pcall0 crypto codec st tr qy with
    e | ⟨S, T, hS, e⟩
  · rw [e]; exact h
  · rw [e]
    exact precommittedSend_nextBase _ crypto S T (hS ▸ hsafe.2.2) (hS ▸ h)

theorem precommittedSend_next_of_invar {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st) (h : PrecommittedSend st) :
    PrecommittedSend (nextState wf pcall0 crypto codec st tr qy) :=
  precommittedSend_next wf pcall0 crypto codec st tr qy hinv.1 h

end LiveCommitSend

end HotStuffLogServiceRestriction
