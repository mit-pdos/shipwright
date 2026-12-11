import Lib4H.Chain.RefAssemble
import Lib4H.Chain.RefExtra
import Lib4H.Chain.EdgeStepFull
import Lib4H.Chain.InvarMore
import Lib4H.Chain.EdgeStepAll

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace Bridge

variable {M P Nonce : Type}

theorem childExtra_eq (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (ctr : RefStep.ChildTr M P Nonce) :
    (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.extra' crypto codec pcall0 st ctr =
      joinExtra pcall0 crypto codec st ctr := rfl

theorem childNode_eq (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (ctr : RefStep.ChildTr M P Nonce)
    (id : NodeID) (n : Node) :
    (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.node' crypto codec pcall0 st ctr id n =
      joinNode pcall0 crypto codec st ctr id n := rfl

theorem refStep_joinExtra (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (ctr : RefStep.ChildTr M P Nonce) :
    RefStep.joinExtra pcall0 crypto codec st ctr = joinExtra pcall0 crypto codec st ctr :=
  rfl

theorem refStep_joinNode (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (ctr : RefStep.ChildTr M P Nonce)
    (id : NodeID) (n : Node) :
    RefStep.joinNode pcall0 crypto codec st ctr id n = joinNode pcall0 crypto codec st ctr id n :=
  rfl

theorem rTr_abs (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : (rTr crypto codec tr qy).abs = tr.abs := rfl

theorem rTr_base_global (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    (qy : Option Query) {g : EnumeratedNetwork.GlobalTransition}
    (hb : tr.base = .global g) : (rTr crypto codec tr qy).base = .global g := by
  simp [rTr, hb, ProofBuilder.restrictTransition]

theorem rTr_base_local (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    (q : Query) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d ctx l) :
    (rTr crypto codec tr (some q)).base =
      .local_ d (ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx) l := by
  simp [rTr, hb, ProofBuilder.restrictTransition]

theorem rTr_base_local_none (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d ctx l) :
    (rTr crypto codec tr none).base =
      .local_ d (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.ctx0 l := by
  simp [rTr, hb, ProofBuilder.restrictTransition]

theorem nextState_local (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    (qy : Option Query) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d ctx l) :
    nextState pcall0 crypto codec st tr qy =
      EdgeStepAll.st1 pcall0 crypto codec st (rTr crypto codec tr qy) := by
  have hb' : ∃ c', (rTr crypto codec tr qy).base = .local_ d c' l := by
    cases qy <;> simp [rTr, hb, ProofBuilder.restrictTransition]
  obtain ⟨c', hc'⟩ := hb'
  unfold nextState
  simp only [ProofBuilder.next, hc']
  rfl

theorem nextState_extra_local (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    (qy : Option Query) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d ctx l) :
    (nextState pcall0 crypto codec st tr qy).extra =
      joinExtra pcall0 crypto codec st (rTr crypto codec tr qy) := by
  rw [nextState_local pcall0 crypto codec st qy hb]

theorem nextState_nodes_local (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    (qy : Option Query) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d ctx l) :
    (nextState pcall0 crypto codec st tr qy).nodes =
      joinNodes pcall0 crypto codec st (rTr crypto codec tr qy) := by
  rw [nextState_local pcall0 crypto codec st qy hb]

theorem nextState_nodes_global (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    (qy : Option Query) {g : EnumeratedNetwork.GlobalTransition}
    (hb : tr.base = .global g) :
    (nextState pcall0 crypto codec st tr qy).nodes = st.nodes := by
  have hc := rTr_base_global (M := M) (P := P) crypto codec qy hb
  unfold nextState
  simp only [ProofBuilder.next, hc]
  by_cases ht : (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st <;>
    cases g <;> simp [ht]

theorem nextState_extra_global (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    (qy : Option Query) {g : EnumeratedNetwork.GlobalTransition}
    (hb : tr.base = .global g) (hnoop : g ≠ .noop)
    (htick : g = .tick → (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st) :
    (nextState pcall0 crypto codec st tr qy).extra =
      joinExtra pcall0 crypto codec st (rTr crypto codec tr qy) := by
  have hc := rTr_base_global (M := M) (P := P) crypto codec qy hb
  unfold nextState
  simp only [ProofBuilder.next, hc]
  cases g with
  | noop => exact absurd rfl hnoop
  | stabilize => simp; rfl
  | tick => simp [htick rfl]; rfl

theorem nextState_noop (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    (qy : Option Query) (hb : tr.base = .global .noop) :
    nextState pcall0 crypto codec st tr qy = st := by
  have hc := rTr_base_global (M := M) (P := P) crypto codec qy hb
  unfold nextState
  simp only [ProofBuilder.next, hc]
  simp

end Bridge

end ChainRestriction
