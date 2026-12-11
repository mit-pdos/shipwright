import ABC.Dissem.Spec
import ABC.Behaviour
import Framework.HonestNodeProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.AbstractDissem

variable {Nonce : Type}

noncomputable abbrev next (st : State) (tr : Transition Nonce) : State :=
  ProofBuilder.next nextExtra nextNode st tr

theorem next_getElem? (st : State) (tr : Transition Nonce) (i : Nat) :
    (next st tr).nodes[i]? = st.nodes[i]?.map (Option.map (nextNode st tr i)) :=
  ABCBehaviour.next_getElem? nextExtra nextNode st tr
    (fun gl h id n => by simp [nextNode, h]) i

theorem next_extra (st : State) (tr : Transition Nonce) :
    (next st tr).extra = nextExtra st tr :=
  ABCBehaviour.next_extra nextExtra nextNode st tr
    (fun gl h => by simp [nextExtra, h])

theorem honestNode_next {st : State} {tr : Transition Nonce} {i : Nat}
    {node : Node} (h : HonestNode st.nodes i node) :
    HonestNode (next st tr).nodes i (nextNode st tr i node) := by
  unfold HonestNode at h ⊢
  rw [next_getElem?, h]
  rfl

theorem honestNode_of_next {st : State} {tr : Transition Nonce} {i : Nat}
    {node' : Node} (h : HonestNode (next st tr).nodes i node') :
    ∃ node, HonestNode st.nodes i node ∧ node' = nextNode st tr i node := by
  unfold HonestNode at h ⊢
  rw [next_getElem?] at h
  cases hn : st.nodes[i]? with
  | none => rw [hn] at h; simp at h
  | some o =>
    rw [hn] at h
    cases o with
    | none => simp at h
    | some node => exact ⟨node, rfl, by simpa using h.symm⟩

theorem next_leader (st : State) (tr : Transition Nonce) :
    (next st tr).extra.leader = st.extra.leader := by
  rw [next_extra]
  unfold nextExtra
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem honestLeader_next (st : State) (tr : Transition Nonce) :
    HonestLeader (next st tr) ↔ HonestLeader st := by
  unfold HonestLeader
  rw [next_leader]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm, -⟩ := honestNode_of_next hn
    exact ⟨m, hm⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, honestNode_next hn⟩

theorem next_proposal_mono (st : State) (tr : Transition Nonce) (p : ByteArray)
    (h : st.extra.proposal = some p) : (next st tr).extra.proposal =
      some p := by
  rw [next_extra]
  unfold nextExtra
  split
  · split
    · simp [h]
    · exact h
  · exact h

theorem notifyStep_recorded (lbl : ExtraTransition) (pre node : Node) :
    (notifyStep lbl pre node).recorded = node.recorded := by
  unfold notifyStep
  split <;> rfl

theorem recordStep_recorded (st : State) (lbl : ExtraTransition) (node : Node)
    (v : ByteArray) (h : (recordStep st lbl node).recorded = some v) :
    node.recorded = some v ∨
      (HonestLeader st → st.extra.proposal = some v) := by
  unfold recordStep at h
  split at h
  · split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      exact Or.inr hc.2
    · exact Or.inl h
  · exact Or.inl h

theorem nextNode_recorded (st : State) (tr : Transition Nonce) (i : NodeID)
    (node : Node) (v : ByteArray)
    (h : (nextNode st tr i node).recorded = some v) : node.recorded = some v ∨
      (HonestLeader st → st.extra.proposal = some v) := by
  unfold nextNode at h
  split at h
  · split at h
    · rw [notifyStep_recorded] at h
      exact recordStep_recorded st tr.abs node v h
    · exact Or.inl h
  · exact Or.inl h

def Inv (st : State) : Prop :=
  ∀ (i : Nat) (node : Node), HonestNode st.nodes i node →
    ∀ v, node.recorded = some v → HonestLeader st → st.extra.proposal = some v

theorem inv_init (st : State) (h : Init st) : Inv st := by
  intro i n hn v hv
  rw [h.1 i n hn] at hv
  simp [Node.init] at hv

theorem inv_next (st : State) (tr : Transition Nonce) (h : Inv st) :
    Inv (next st tr) := by
  intro i n' hn' v hv hl
  obtain ⟨n, hn, rfl⟩ := honestNode_of_next hn'
  rw [honestLeader_next] at hl
  apply next_proposal_mono
  rcases nextNode_recorded st tr i n v hv with hd | hd
  · exact h i n hn v hd hl
  · exact hd hl

theorem validity (st : State) (h : Inv st) (hl : HonestLeader st) (i : Nat)
    (node : Node) (hn : HonestNode st.nodes i node) (v : ByteArray)
    (hc : node.recorded = some v) : st.extra.proposal = some v :=
  h i node hn v hc hl

end Async.AbstractDissem
