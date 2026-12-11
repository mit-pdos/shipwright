import ABC.Consensus.Spec
import ABC.Behaviour
import Framework.HonestNodeProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.AbstractConsensus

variable {Nonce : Type}

noncomputable abbrev next (st : State) (tr : Transition Nonce) : State :=
  ProofBuilder.next nextExtra nextNode st tr

theorem next_getElem? (st : State) (tr : Transition Nonce) (i : Nat) :
    (next st tr).nodes[i]? = st.nodes[i]?.map (Option.map (nextNode st tr i)) :=
  ABCBehaviour.next_getElem? nextExtra nextNode st tr
    (fun gl h id n => by simp [nextNode, h]) i

theorem next_length (st : State) (tr : Transition Nonce) :
    (next st tr).nodes.length = st.nodes.length := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global gl => cases gl; rfl
  | local_ dest ctx l => simp [next, ProofBuilder.next, ProofBuilder.nextNodes]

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

theorem dishonest_next (st : State) (tr : Transition Nonce) :
    dishonest (next st tr).nodes = dishonest st.nodes := by
  unfold dishonest
  rw [next_length]
  apply Finset.filter_congr
  intro i _
  rw [next_getElem?]
  cases hn : st.nodes[i]? with
  | none => simp
  | some o => cases o <;> simp

theorem honest_next (st : State) (tr : Transition Nonce) :
    honest (next st tr).nodes = honest st.nodes := by
  unfold honest
  rw [next_length]
  apply Finset.filter_congr
  intro i _
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm, -⟩ := honestNode_of_next hn
    exact ⟨m, hm⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, honestNode_next hn⟩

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

theorem proposal_of_input (st : State) (tr : Transition Nonce) (dest : NodeID)
    (ctx : ConsensusAPI.Context) (l : Network.LocalTransition Nonce)
    (v : ByteArray) (hb : tr.base = .local_ dest ctx l)
    (hd : dest = st.extra.leader) (hl : HonestLeader st)
    (hn : st.extra.proposal = none) (hv : ctx.propose () = some v) :
    (next st tr).extra.proposal = some v := by
  rw [next_extra]
  unfold nextExtra
  simp [hb, hv, hd, hl, hn]

theorem nextNode_decided_mono (st : State) (tr : Transition Nonce) (i : NodeID)
    (node : Node) (v : ByteArray) (h : node.decided = some v) :
    (nextNode st tr i node).decided = some v := by
  unfold nextNode
  split
  · split
    · unfold notifyStep decideStep
      split <;> split <;> simp_all
    · exact h
  · exact h

theorem notifyStep_decided (lbl : ExtraTransition) (pre node : Node) :
    (notifyStep lbl pre node).decided = node.decided := by
  unfold notifyStep
  split <;> rfl

theorem decideStep_decided (st : State) (lbl : ExtraTransition) (node : Node)
    (v : ByteArray) (h : (decideStep st lbl node).decided = some v) :
    node.decided = some v ∨
      (node.decided = none ∧ Decidable_ st v ∧ lbl.decide = some v) := by
  unfold decideStep at h
  split at h
  · rename_i w hw
    split at h
    · rename_i hc
      obtain rfl : w = v := Option.some.inj h
      exact Or.inr ⟨hc.1, hc.2, hw⟩
    · exact Or.inl h
  · exact Or.inl h

theorem nextNode_decided (st : State) (tr : Transition Nonce) (i : NodeID)
    (node : Node) (v : ByteArray)
    (h : (nextNode st tr i node).decided = some v) : node.decided = some v ∨
      (node.decided = none ∧ Decidable_ st v ∧ tr.abs.decide = some v) := by
  unfold nextNode at h
  split at h
  · split at h
    · rw [notifyStep_decided] at h
      exact decideStep_decided st tr.abs node v h
    · exact Or.inl h
  · exact Or.inl h

structure Inv (st : State) : Prop where
  decided_proposal : ∀ (i : Nat) (node : Node), HonestNode st.nodes i node →
    ∀ v, node.decided = some v → HonestLeader st → st.extra.proposal = some v
  decided_agree : st.nodes.length + (dishonest st.nodes).card <
      2 * ABCCommon.quorum st.nodes.length →
    ∀ (i j : Nat) (ni nj : Node) (v v' : ByteArray), HonestNode st.nodes i ni →
      HonestNode st.nodes j nj → ni.decided = some v → nj.decided = some v' →
      v = v'

theorem inv_init (st : State) (h : Init st) : Inv st := by
  refine ⟨fun i n hn v hv => ?_, fun _ i j ni nj v v' hi hj hv => ?_⟩
  · rw [h.1 i n hn] at hv
    simp [Node.init] at hv
  · rw [h.1 i ni hi] at hv
    simp [Node.init] at hv

theorem inv_next (st : State) (tr : Transition Nonce) (h : Inv st) :
    Inv (next st tr) := by
  refine
      ⟨fun i n' hn' v hv hl => ?_, fun hq i j ni' nj' v v' hi' hj' hv hv' => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := honestNode_of_next hn'
    rw [honestLeader_next] at hl
    apply next_proposal_mono
    rcases nextNode_decided st tr i n v hv with hd | ⟨-, hd, -⟩
    · exact h.decided_proposal i n hn v hd hl
    · exact hd.1 hl
  · rw [next_length, dishonest_next] at hq
    obtain ⟨ni, hi, rfl⟩ := honestNode_of_next hi'
    obtain ⟨nj, hj, rfl⟩ := honestNode_of_next hj'
    rcases nextNode_decided st tr i ni v hv with hd | ⟨-, hd, hlv⟩ <;>
      rcases nextNode_decided st tr j nj v' hv' with hd' | ⟨-, hd', hlv'⟩
    · exact h.decided_agree hq i j ni nj v v' hi hj hd hd'
    · exact hd'.2 hq i ni v hi hd
    · exact (hd.2 hq j nj v' hj hd').symm
    ·
      rw [hlv] at hlv'
      exact Option.some.inj hlv'

theorem inv_of_behaviour (σ : Nat → State × Transition Nonce)
    (hinit : Init (σ 0).1)
    (hnext : ∀ k, (σ (k + 1)).1 = next (σ k).1 (σ k).2) (k : Nat) :
    Inv (σ k).1 :=
  ABCBehaviour.always next σ hnext Inv inv_next 0 k (Nat.zero_le k)
    (inv_init _ hinit)

theorem agreement (st : State) (h : Inv st)
    (hq : st.nodes.length + (dishonest st.nodes).card <
      2 * ABCCommon.quorum st.nodes.length)
    (i j : Nat) (ni nj : Node) (hi : HonestNode st.nodes i ni)
    (hj : HonestNode st.nodes j nj) (v v' : ByteArray)
    (hc : ni.decided = some v) (hc' : nj.decided = some v') : v = v' :=
  h.decided_agree hq i j ni nj v v' hi hj hc hc'

theorem leader_validity (st : State) (h : Inv st) (hl : HonestLeader st)
    (i : Nat) (node : Node) (hn : HonestNode st.nodes i node) (v : ByteArray)
    (hc : node.decided = some v) : st.extra.proposal = some v :=
  h.decided_proposal i node hn v hc hl

theorem weak_validity (st : State) (h : Inv st)
    (hall : dishonest st.nodes = ∅) (hlt : st.extra.leader < st.nodes.length)
    (i : Nat) (node : Node) (hn : HonestNode st.nodes i node) (v : ByteArray)
    (hc : node.decided = some v) : st.extra.proposal = some v := by
  refine leader_validity st h ?_ i node hn v hc
  unfold HonestLeader HonestNode
  have hmem : st.extra.leader ∉ dishonest st.nodes := by simp [hall]
  simp only [dishonest, Finset.mem_filter, Finset.mem_range, not_and] at hmem
  have hne := hmem hlt
  rw [List.getElem?_eq_getElem hlt] at hne ⊢
  cases hx : st.nodes[st.extra.leader] with
  | none => rw [hx] at hne; exact absurd rfl hne
  | some l => exact ⟨l, rfl⟩

theorem termination (σ : Nat → State × Transition Nonce)
    (hnext : ∀ k, (σ (k + 1)).1 = next (σ k).1 (σ k).2)
    (hfair : ∀ task k, ∃ j, Fair task (σ (k + j)).1 (σ (k + j)).2)
    (k : Nat) (hinv : Inv (σ k).1) (hl : HonestLeader (σ k).1) (p : ByteArray)
    (hp : (σ k).1.extra.proposal = some p)
    (hq : ABCCommon.quorum (σ k).1.nodes.length ≤ (honest (σ k).1.nodes).card)
    (i : Nat) (node : Node) (hn : HonestNode (σ k).1.nodes i node) :
    ∃ j, k ≤ j ∧ ∃ node', HonestNode (σ j).1.nodes i node' ∧
      node'.decided = some p := by
  refine ABCBehaviour.eventually next σ hnext (Fair (.decideF i)) (hfair _)
    (fun st => Inv st ∧ HonestLeader st ∧ st.extra.proposal = some p ∧
      ABCCommon.quorum st.nodes.length ≤ (honest st.nodes).card ∧
      ∃ node, HonestNode st.nodes i node)
    (fun st => ∃ node', HonestNode st.nodes i node' ∧ node'.decided = some p)
    ?_ ?_ k ⟨hinv, hl, hp, hq, node, hn⟩
  · rintro st tr ⟨hI, hL, hP, hQ, n, hN⟩ -
    refine ⟨inv_next st tr hI, (honestLeader_next st tr).2 hL,
      next_proposal_mono st tr p hP, ?_, _, honestNode_next hN⟩
    rw [next_length, honest_next]
    exact hQ
  · rintro st tr ⟨hI, hL, hP, hQ, n, hN⟩ hf
    have hI' := inv_next st tr hI
    have hN' := honestNode_next (tr := tr) hN
    refine ⟨_, hN', ?_⟩
    have hsome : (nextNode st tr i n).decided.isSome = true := by
      cases hcn : n.decided with
      | some w =>
        rw [nextNode_decided_mono st tr i n w hcn]
        rfl
      | none =>
        obtain ⟨n0, hn0, h0⟩ := hf ⟨hL, by simp [hP], hQ, n, hN, hcn⟩
        obtain rfl := HonestNode.unique hN hn0
        exact h0
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hsome
    have := hI'.decided_proposal i _ hN' w hw ((honestLeader_next st tr).2 hL)
    rw [next_proposal_mono st tr p hP] at this
    rw [hw, Option.some.inj this]

theorem termination_temporal {Message : Type} (codec : Codec.Bytes Message)
    (init : State → Prop) (trace : Trace.T (State × Transition Nonce))
    (hnext : BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (ProofBuilder.abstractSpec init nextExtra nextNode
        Fair codec)) .next) trace)
    (hfair : ∀ task, BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (ProofBuilder.abstractSpec init nextExtra nextNode
        Fair codec)) (.fair (.extraF task))) trace)
    (k : Nat) (hinv : Inv (Trace.at_ trace k).1)
    (hl : HonestLeader (Trace.at_ trace k).1) (p : ByteArray)
    (hp : (Trace.at_ trace k).1.extra.proposal = some p)
    (hq : ABCCommon.quorum (Trace.at_ trace k).1.nodes.length ≤
      (honest (Trace.at_ trace k).1.nodes).card) (i : Nat) (node : Node)
    (hn : HonestNode (Trace.at_ trace k).1.nodes i node) :
    ∃ j, k ≤ j ∧ ∃ node', HonestNode (Trace.at_ trace j).1.nodes i node' ∧
      node'.decided = some p := by
  obtain ⟨h1, h2⟩ := ABCBehaviour.behaviour_of_trace init nextExtra nextNode
    Fair codec trace hnext hfair
  exact termination (fun k => Trace.at_ trace k) h1 h2 k hinv hl p hp hq i node
    hn

end Async.AbstractConsensus
