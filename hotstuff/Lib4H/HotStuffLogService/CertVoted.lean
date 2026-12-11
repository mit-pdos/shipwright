import Lib4H.Chain.Invar

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace CertVoted

def CertVotedX {P1 : Type} (S : AbstractChain.State P1) : Prop :=
  ∀ u b, S.extra.certified u = some b →
    ∃ id n pay, HonestNode S.nodes id n ∧ (n.views u).voted = true ∧
      (n.views u).vote = some pay ∧ AbstractChain.proposalBlock pay = some b

theorem voted_keep {P1 Nonce : Type}
    (pcall : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State P1) (T : AbstractChain.Transition P1 Nonce)
    (id : NodeID) (n : AbstractChain.Node) (u : View)
    (h : (n.views u).voted = true) :
    ((AbstractChain.nextNode pcall crypto S T id n).views u).voted = true ∧
      ((AbstractChain.nextNode pcall crypto S T id n).views u).vote =
        (n.views u).vote := by
  unfold AbstractChain.nextNode
  cases hb : T.base with
  | global g => exact ⟨h, rfl⟩
  | local_ d ctx l =>
    simp only
    split
    · simp [AbstractChain.nextNodeLocal, AbstractChain.nextViewNode, hb, h]
    · exact ⟨h, rfl⟩

theorem certVoted_nextExtra {P1 Nonce : Type}
    (pcall : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State P1) (T : AbstractChain.Transition P1 Nonce)
    (h : CertVotedX S) (u : View) (b : AbstractChain.Block)
    (hb : (AbstractChain.nextExtra pcall crypto S T).certified u = some b) :
    ∃ id n pay, HonestNode S.nodes id n ∧
      ((AbstractChain.nextNode pcall crypto S T id n).views u).voted = true ∧
      ((AbstractChain.nextNode pcall crypto S T id n).views u).vote = some pay ∧
      AbstractChain.proposalBlock pay = some b := by
  cases hpre : S.extra.certified u with
  | none => exact AbstractChain.nextExtra_certified_voted pcall crypto S T u b hpre hb
  | some b0 =>
    have hk := AbstractChain.nextExtra_certified_keep pcall crypto S T u b0 hpre
    rw [hk] at hb
    have hbb : b0 = b := Option.some.inj hb
    subst hbb
    obtain ⟨id, n, pay, hn, hv, hvote, hblk⟩ := h u b0 hpre
    obtain ⟨h1, h2⟩ := voted_keep pcall crypto S T id n u hv
    exact ⟨id, n, pay, hn, h1, h2.trans hvote, hblk⟩

theorem certVoted_nextBase {P1 Nonce : Type}
    (pcall : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (S : AbstractChain.State P1) (T : AbstractChain.Transition P1 Nonce)
    (h : CertVotedX S) (u : View) (b : AbstractChain.Block)
    (hb : (AbstractChain.nextBase pcall crypto S T).certified u = some b) :
    ∃ id n pay, HonestNode S.nodes id n ∧
      ((AbstractChain.nextNode pcall crypto S T id n).views u).voted = true ∧
      ((AbstractChain.nextNode pcall crypto S T id n).views u).vote = some pay ∧
      AbstractChain.proposalBlock pay = some b := by
  have hor : S.extra.certified u = some b ∨
      (AbstractChain.nextExtra pcall crypto S T).certified u = some b := by
    unfold AbstractChain.nextBase at hb
    split at hb
    · exact Or.inl hb
    · unfold ifHonest at hb
      split at hb
      · exact Or.inr hb
      · exact Or.inl hb
  rcases hor with hold | hnew
  · exact certVoted_nextExtra pcall crypto S T h u b
      (AbstractChain.nextExtra_certified_keep pcall crypto S T u b hold)
  · exact certVoted_nextExtra pcall crypto S T h u b hnew

theorem certVotedX_init {P1 : Type} (S : AbstractChain.State P1)
    (h : ∀ u, S.extra.certified u = none) : CertVotedX S := by
  intro u b hb
  rw [h u] at hb
  cases hb

end CertVoted

end HotStuffLogServiceRestriction
