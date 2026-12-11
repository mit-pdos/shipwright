import Lib4H.HotStuffLogService.AheadFacts
import Lib4H.HotStuffLogService.HeldFacts
import Lib4H.HotStuffLogService.ViewsResidue

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace ArrivalsInv

variable {M CS P1 P2 Nonce : Type}

theorem arrivalsAboveExpected_of {st : State P1 P2} (ha : HeldFacts.HeldInv st)
    (hh : LiveResolve.HeldOfArrivals st) : AheadFacts.ArrivalsAboveExpected st :=
  fun id n hn x hx => HeldFacts.heldAbove_of ha hn (hh id n hn x hx)

def Inv (st : State P1 P2) : Prop :=
  HeldFacts.HeldInv st ∧ LiveResolve.HeldOfArrivals st

theorem arrivalsInv_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : Inv st :=
  ⟨HeldFacts.heldInv_init hi, ViewsResidue.heldOfArrivals_init hi⟩

theorem arrivalsInv_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy) (h : Inv st) :
    Inv (nextState wf pcall0 crypto codec st tr qy) :=
  ⟨HeldFacts.heldInv_next wf pcall0 crypto codec st tr qy h.1,
    ViewsResidue.heldOfArrivals_next wf pcall0 crypto codec st tr qy h.2⟩

end ArrivalsInv

end HotStuffLogServiceRestriction
