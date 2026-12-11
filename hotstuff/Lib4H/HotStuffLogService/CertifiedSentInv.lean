import Lib4H.HotStuffLogService.VotedStored

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace CertifiedSentInv

open CertVoted LiveRef LiveGlue VotedStored

variable {P1 P2 : Type}

def VotedSentAt (st : State P1 P2) (u : View) : Prop :=
  ∀ id n, HonestNode (chainSt st).nodes id n → (n.views u).voted = true →
    (chainSt st).extra.send u ≠ none

theorem certifiedSentAt_of (st : State P1 P2) (u : View)
    (hC : CertVotedLS st) (hV : VotedSentAt st u) :
    ((chainSt st).extra.certified u).isSome = true → (chainSt st).extra.send u ≠ none := by
  intro hc
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨id, n, _pay, hn, hvoted, _, _⟩ := hC u b hb
  exact hV id n hn hvoted

end CertifiedSentInv

end HotStuffLogServiceRestriction
