import Lib4H.HotStuffLogService.PhaseDecide
import Lib4H.HotStuffLogService.PhaseLearnFetch
import Lib4H.HotStuffLogService.DecidedSome

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseLearnDecide

open LiveRef LiveGlue
open Measure PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts PhaseFetchT PhaseCover
open PhaseDecide PhaseLearnFetch

variable {M CS P1 P2 Nonce : Type}

def Lt3 (a b : Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1) ∨ (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)

theorem lt3_1 {a b c a' b' c' : Nat} (h : a' < a) : Lt3 (a', b', c') (a, b, c) := Or.inl h
theorem lt3_2 {a b c b' c' : Nat} (h : b' < b) : Lt3 (a, b', c') (a, b, c) :=
  Or.inr (Or.inl ⟨rfl, h⟩)
theorem lt3_3 {a b c c' : Nat} (h : c' < c) : Lt3 (a, b, c') (a, b, c) :=
  Or.inr (Or.inr ⟨rfl, rfl, h⟩)

noncomputable def decideKeyAt (st : State P1 P2) (x : NodeID) (t : Nat) (node : Node) :
    Nat × Nat × Nat :=
  (t + 1 - node.first.second.frontier, selfC3 st x, selfC4 st x)

noncomputable def decideKey (st : State P1 P2) (x : NodeID) (t : Nat) : Nat × Nat × Nat :=
  match st.nodes[x]? with
  | some (some node) => decideKeyAt st x t node
  | _ => (0, 0, 0)

noncomputable def dM1 (st : State P1 P2) (x : NodeID) (t : Nat) : Nat := (decideKey st x t).1
noncomputable def dM2 (st : State P1 P2) (x : NodeID) (t : Nat) : Nat := (decideKey st x t).2.1
noncomputable def dM3 (st : State P1 P2) (x : NodeID) (t : Nat) : Nat := (decideKey st x t).2.2

theorem decideKey_eq (st : State P1 P2) (x : NodeID) (t : Nat) :
    decideKey st x t = (dM1 st x t, dM2 st x t, dM3 st x t) := rfl

theorem decideKey_of {st : State P1 P2} {x : NodeID} {node : Node}
    (hn : HonestNode st.nodes x node) (t : Nat) :
    decideKey st x t = decideKeyAt st x t node := by
  have h : st.nodes[x]? = some (some node) := hn
  simp only [decideKey, h]

noncomputable def decideTaskL (st : State P1 P2) (x : NodeID) (_t : Nat) :
    ProofBuilder.AbstractTask Task :=
  ctaskDecide st x

def DecidedPast (st : State P1 P2) (x : NodeID) (t : Nat) : Prop :=
  ∃ node, HonestNode st.nodes x node ∧ t < node.first.second.frontier

def DoneAt (st : State P1 P2) (x : NodeID) (t : Nat) : Prop :=
  ∃ node, HonestNode st.nodes x node ∧ t < node.second.ledger.exec

theorem doneAt_of_decidedPast {st : State P1 P2} (hE : DecidedSome.ExecGeFrontier st)
    {x : NodeID} {t : Nat} (h : DecidedPast st x t) : DoneAt st x t := by
  obtain ⟨n, hn, hlt⟩ := h
  exact ⟨n, hn, Nat.lt_of_lt_of_le hlt (hE x n hn)⟩

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem frontier_mono (x : NodeID) {node node' : Node} (hn : HonestNode st.nodes x node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes x node') :
    node.first.second.frontier ≤ node'.first.second.frontier := by
  rw [(node_join wf pcall0 crypto codec st tr qy hn hn').1]
  exact (nextNode_frontier _ crypto _ _ _ _).1

theorem fetchedAt_kept (x : NodeID) (t : Nat)
    (hI : InvarLive wf pcall0 crypto codec st)
    (hI' : InvarLive wf pcall0 crypto codec (nextState wf pcall0 crypto codec st tr qy))
    (hf : FetchedAt st x t) : FetchedAt (nextState wf pcall0 crypto codec st tr qy) x t := by
  obtain ⟨node, hn, hdc⟩ := hf
  obtain ⟨node', hn'⟩ := IndepFacts.honest_next wf pcall0 crypto codec st tr qy hn
  exact ⟨node', hn', FetchDecideFacts2.decidedCovers_next wf pcall0 crypto codec st tr qy x
    hI hI' hn hn' hdc⟩

structure DecideOpenL (x : NodeID) (t : Nat) (node : Node) : Prop where
  msgRuns : NotRunNotMsg (JoinStep.csTr wf crypto codec st tr qy) tr.base x
  decidedSome : node.first.second.frontier ≤ t →
    ∀ ctx l, (JoinStep.csTr wf crypto codec st tr qy).base = .local_ x ctx l →
    (∀ t, l ≠ .timeout t) → ctx.runs () = true →
    (AbstractChainState.nowDecided node.first.second
      (EnumeratedNetwork.transitionEvent crypto (JoinStep.csTr wf crypto codec st tr qy).base)
      (ctx.committed ())).isSome = true

theorem decide_core (x : NodeID) (t : Nat) {node node' : Node}
    (hI : InvarLive wf pcall0 crypto codec st) (hs : st.stable = true)
    (hn : HonestNode st.nodes x node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes x node')
    (hf : FetchedAt st x t)
    (ho : DecideOpenL wf crypto codec st tr qy x t node) :
    DecidedPast (nextState wf pcall0 crypto codec st tr qy) x t ∨
    Lt3 (decideKey (nextState wf pcall0 crypto codec st tr qy) x t) (decideKey st x t) ∨
    (decideKey (nextState wf pcall0 crypto codec st tr qy) x t = decideKey st x t ∧
      decideTaskL (nextState wf pcall0 crypto codec st tr qy) x t = decideTaskL st x t ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (decideTaskL st x t)) := by
  obtain ⟨n0, hn0, hdc⟩ := hf
  have e := HonestNode.unique hn0 hn
  rw [e] at hdc
  have hfm := frontier_mono wf pcall0 crypto codec st tr qy x hn hn'
  by_cases hX : t < node'.first.second.frontier
  · exact Or.inl ⟨node', hn', hX⟩
  right
  unfold decideTaskL
  rw [decideKey_of hn, decideKey_of hn']
  by_cases hM : EdgeMsgAt tr.base x
  · left
    have hf1 := msg_frontier wf pcall0 crypto codec st tr qy x hn hn' hM ho.msgRuns
      (ho.decidedSome (by omega))
    unfold decideKeyAt; exact lt3_1 (by omega)
  by_cases h1 : t + 1 - node'.first.second.frontier < t + 1 - node.first.second.frontier
  · left; unfold decideKeyAt; exact lt3_1 h1
  have x1 : t + 1 - node'.first.second.frontier = t + 1 - node.first.second.frontier := by
    omega
  by_cases hp : ∃ t, PendingSelf st x t
  · obtain ⟨t', ht'le, hp'⟩ : ∃ t', t' ≤ Nat.find hp ∧
        PendingSelf (nextState wf pcall0 crypto codec st tr qy) x t' := by
      rcases selfKept wf pcall0 crypto codec st tr qy x hn _ (Nat.find_spec hp) with h | h
      · exact h
      · exact absurd h hM
    have hp2 : ∃ t, PendingSelf (nextState wf pcall0 crypto codec st tr qy) x t := ⟨t', hp'⟩
    have hle : Nat.find hp2 ≤ t' := Nat.find_min' hp2 hp'
    have e3 : selfC3 st x = 0 := by unfold selfC3; exact if_pos hp
    have e3' : selfC3 (nextState wf pcall0 crypto codec st tr qy) x = 0 := by
      unfold selfC3; exact if_pos hp2
    have e4 : selfC4 st x = Nat.find hp + 1 - timeN st := by unfold selfC4; rw [dif_pos hp]
    have e4' : selfC4 (nextState wf pcall0 crypto codec st tr qy) x =
        Nat.find hp2 + 1 - timeN (nextState wf pcall0 crypto codec st tr qy) := by
      unfold selfC4; rw [dif_pos hp2]
    have eT : ctaskDecide st x = .tickF := by unfold ctaskDecide; exact if_pos hp
    have eT' : ctaskDecide (nextState wf pcall0 crypto codec st tr qy) x = .tickF := by
      unfold ctaskDecide; exact if_pos hp2
    by_cases h4 : Nat.find hp2 + 1 - timeN (nextState wf pcall0 crypto codec st tr qy) <
        Nat.find hp + 1 - timeN st
    · left; unfold decideKeyAt; rw [e3, e3', e4, e4', x1]; exact lt3_3 h4
    · right
      have hTm : timeN st ≤ timeN (nextState wf pcall0 crypto codec st tr qy) :=
        (CoverFacts.delayKept_next wf pcall0 crypto codec st tr qy).2
      have x4 : Nat.find hp2 + 1 - timeN (nextState wf pcall0 crypto codec st tr qy) =
          Nat.find hp + 1 - timeN st := by omega
      refine ⟨?_, by rw [eT, eT'], ?_⟩
      · unfold decideKeyAt; rw [e3, e3', e4, e4', x1, x4]
      · rw [eT]; intro hf
        obtain ⟨hT1, hle1, hp3⟩ := selfTick wf pcall0 crypto codec st tr qy x _
          (Nat.find_spec hp) hf hs
        have := Nat.find_min' hp2 hp3
        omega
  · have e3 : selfC3 st x = 1 := by unfold selfC3; exact if_neg hp
    have e4 : selfC4 st x = 0 := by unfold selfC4; rw [dif_neg hp]
    have eT : ctaskDecide st x =
        .extraF (.first (.second (AbstractChainState.Task.learnF x x))) := by
      unfold ctaskDecide; exact if_neg hp
    by_cases hp2 : ∃ t, PendingSelf (nextState wf pcall0 crypto codec st tr qy) x t
    · left
      have e3' : selfC3 (nextState wf pcall0 crypto codec st tr qy) x = 0 := by
        unfold selfC3; exact if_pos hp2
      unfold decideKeyAt; rw [e3, e3', x1]; exact lt3_2 (by omega)
    have e3' : selfC3 (nextState wf pcall0 crypto codec st tr qy) x = 1 := by
      unfold selfC3; exact if_neg hp2
    have e4' : selfC4 (nextState wf pcall0 crypto codec st tr qy) x = 0 := by
      unfold selfC4; rw [dif_neg hp2]
    have eT' : ctaskDecide (nextState wf pcall0 crypto codec st tr qy) x =
        .extraF (.first (.second (AbstractChainState.Task.learnF x x))) := by
      unfold ctaskDecide; exact if_neg hp2
    right
    refine ⟨?_, by rw [eT, eT'], ?_⟩
    · unfold decideKeyAt; rw [e3, e3', e4, e4', x1]
    · rw [eT]; intro hf
      obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.1
        (commitSome_of wf pcall0 crypto codec st hI hn hdc)
      exact hp2 (selfArms wf pcall0 crypto codec st tr qy x hn hcv hs hf)

theorem decide_core_done (x : NodeID) (t : Nat) {node node' : Node}
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hcov : LedgerCover.LedgerCovers st) (hE : DecidedSome.ExecGeFrontier st)
    (hs : st.stable = true)
    (hn : HonestNode st.nodes x node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes x node')
    (hf : FetchedAt st x t)
    (ho : DecideOpenL wf crypto codec st tr qy x t node) :
    DoneAt (nextState wf pcall0 crypto codec st tr qy) x t ∨
    Lt3 (decideKey (nextState wf pcall0 crypto codec st tr qy) x t) (decideKey st x t) ∨
    (decideKey (nextState wf pcall0 crypto codec st tr qy) x t = decideKey st x t ∧
      decideTaskL (nextState wf pcall0 crypto codec st tr qy) x t = decideTaskL st x t ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (decideTaskL st x t)) := by
  rcases decide_core wf pcall0 crypto codec st tr qy x t hI hs hn hn' hf ho with h | h
  · exact Or.inl (doneAt_of_decidedPast
      (DecidedSome.execGeFrontier_next wf pcall0 crypto codec st tr qy hI hq hcov hE) h)
  · exact Or.inr h

end Steps

end PhaseLearnDecide

end HotStuffLogServiceRestriction
