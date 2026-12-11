import Lib4H.HotStuffLogService.LiveViews

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace FirstEntry

open LiveRef Measure MeasureV2

variable {M CS P1 P2 Nonce : Type}

def SomeHeld (st : State P1 P2) : Prop :=
  ∃ id n k, HonestNode st.nodes id n ∧ k ∈ n.second.held

def SomeHeldEntered (st : State P1 P2) : Prop :=
  SomeHeld st → ∃ w, EnteredJ st w

def FirstAdmitEnters (wf : Runtime.Message → Bool) : Prop :=
  ∀ (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query),
    InvarLive wf pcall0 crypto codec st → StepQueryValid pcall0 crypto codec st tr qy →
    ¬ SomeHeld st → SomeHeld (nextState wf pcall0 crypto codec st tr qy) →
    ∃ w, EnteredJ (nextState wf pcall0 crypto codec st tr qy) w

theorem someHeldEntered_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : SomeHeldEntered st := by
  rintro ⟨id, n, k, hn, hk⟩
  exfalso
  have hk' := hk
  rw [(node_init hi hn).2.2] at hk'
  simp [AbstractRClients.initNode, Dafny.Map.empty] at hk'

theorem someHeldEntered_next (wf : Runtime.Message → Bool)
    (hF : FirstAdmitEnters (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy) (h : SomeHeldEntered st) :
    SomeHeldEntered (nextState wf pcall0 crypto codec st tr qy) := by
  intro hs
  by_cases h0 : SomeHeld st
  · obtain ⟨w, hw⟩ := h h0
    exact ⟨w, entriesKept_next wf pcall0 crypto codec st tr qy w hw⟩
  · exact hF pcall0 crypto codec st tr qy hI hq h0 hs

theorem enteredJ_of_allHold {st : State P1 P2} {k0 : RClientsAPI.Key}
    (h : SomeHeldEntered st) (h0 : AllHold st k0)
    (hex : ∃ id n, HonestNode st.nodes id n) : ∃ w, EnteredJ st w := by
  obtain ⟨id, n, hn⟩ := hex
  exact h ⟨id, n, k0, hn, h0 id n hn⟩

end FirstEntry

end HotStuffLogServiceRestriction
