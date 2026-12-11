import Lib4H.Chain.LiveRelayRound

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveRelayLaws

open LiveRelayRound

variable {M P Nonce : Type}

def LeaderPrivInvar (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (st : State P) : Prop :=
  ∀ (W : View) (e : AbstractHotStuffView.ExtraState P),
    honestLeader st W → st.extra W = some e →
    (∀ (u : PreprepareAPI.UnsealQ) (msg : Runtime.Message)
        (sigs : List Runtime.Signature),
      (pcallAt pcall0 codec W).vproof u e.priv
        (AbstractHotStuffView.leader e.params (stAt st W e).nodes.length) msg sigs
        = none) ∧
    (e.send = none → ∀ (u : PreprepareAPI.UnsealQ) (msg : Runtime.Message)
        (sigs : List Runtime.Signature),
      (pcallAt pcall0 codec W).pproof u e.priv
        (AbstractHotStuffView.leader e.params (stAt st W e).nodes.length) msg sigs
        = none)

theorem roundLeaderNoVProof_of (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (h : ∀ st, ChainEdgeInvar pcall0 codec st → LeaderPrivInvar pcall0 codec st) :
    RoundLeaderNoVProof pcall0 codec := by
  intro st W e d _node u msg sigs hinv hl he _hn hd
  subst hd
  exact (h st hinv W e hl he).1 u msg sigs

theorem roundPProofNeedsSend_of' (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (h : ∀ st, ChainEdgeInvar pcall0 codec st → LeaderPrivInvar pcall0 codec st) :
    RoundPProofNeedsSend pcall0 codec := by
  intro st W e d _node u msg sigs p hinv hl he _hn hd hp
  subst hd
  cases hs : e.send with
  | some _ => rfl
  | none =>
    rw [(h st hinv W e hl he).2 hs u msg sigs] at hp
    cases hp

theorem roundProposalNeedsSend_of_priv (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (h : ∀ st, ChainEdgeInvar pcall0 codec st → LeaderPrivInvar pcall0 codec st) :
    RoundProposalNeedsSend pcall0 crypto codec :=
  roundProposalNeedsSend_of pcall0 crypto codec
    (roundLeaderNoVProof_of pcall0 codec h) (roundPProofNeedsSend_of' pcall0 codec h)

end LiveRelayLaws

end ChainRestriction
