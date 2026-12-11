import ABC.ABC.Spec
import ABC.AC.Properties
import ABC.Behaviour
import Framework.HonestNodeProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.AbstractABC

variable {Nonce : Type}

noncomputable abbrev next (t : Nat) (st : State) (tr : Transition Nonce) :
    State :=
  ProofBuilder.next nextExtra (nextNode t) st tr

theorem next_getElem? (t : Nat) (st : State) (tr : Transition Nonce) (i : Nat) :
    (next t st tr).nodes[i]? =
      st.nodes[i]?.map (Option.map (nextNode t st tr i)) :=
  ABCBehaviour.next_getElem? nextExtra (nextNode t) st tr
    (fun gl h id n => by
      simp [nextNode, nextDecided, stepOf, h, AbstractAC.stepNode]) i

theorem next_length (t : Nat) (st : State) (tr : Transition Nonce) :
    (next t st tr).nodes.length = st.nodes.length := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global gl => cases gl; rfl
  | local_ dest ctx l => simp [next, ProofBuilder.next, ProofBuilder.nextNodes]

theorem next_extra (t : Nat) (st : State) (tr : Transition Nonce) :
    (next t st tr).extra = nextExtra st tr :=
  ABCBehaviour.next_extra nextExtra (nextNode t) st tr
    (fun gl h => by simp [nextExtra, h])

theorem honestNode_next {t : Nat} {st : State} {tr : Transition Nonce}
    {i : Nat} {node : Node} (h : HonestNode st.nodes i node) :
    HonestNode (next t st tr).nodes i (nextNode t st tr i node) := by
  unfold HonestNode at h ⊢
  rw [next_getElem?, h]
  rfl

theorem honestNode_of_next {t : Nat} {st : State} {tr : Transition Nonce}
    {i : Nat} {node' : Node} (h : HonestNode (next t st tr).nodes i node') :
    ∃ node, HonestNode st.nodes i node ∧ node' = nextNode t st tr i node := by
  unfold HonestNode at h ⊢
  rw [next_getElem?] at h
  cases hn : st.nodes[i]? with
  | none => rw [hn] at h; simp at h
  | some o =>
    rw [hn] at h
    cases o with
    | none => simp at h
    | some node => exact ⟨node, rfl, by simpa using h.symm⟩

theorem next_leader (t : Nat) (st : State) (tr : Transition Nonce) :
    (next t st tr).extra.leader = st.extra.leader := by
  rw [next_extra]
  unfold nextExtra
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem honestLeader_next (t : Nat) (st : State) (tr : Transition Nonce) :
    HonestLeader (next t st tr) ↔ HonestLeader st := by
  unfold HonestLeader
  rw [next_leader]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm, -⟩ := honestNode_of_next hn
    exact ⟨m, hm⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, honestNode_next hn⟩

theorem next_proposal_mono (t : Nat) (st : State) (tr : Transition Nonce)
    (p : ByteArray) (h : st.extra.proposal = some p) :
    (next t st tr).extra.proposal = some p := by
  rw [next_extra]
  unfold nextExtra
  split
  · split
    · simp [h]
    · exact h
  · exact h

theorem proposal_of_input (t : Nat) (st : State) (tr : Transition Nonce)
    (dest : NodeID) (ctx : ABCAPI.Context) (l : Network.LocalTransition Nonce)
    (v : ByteArray) (hb : tr.base = .local_ dest ctx l)
    (hd : dest = st.extra.leader) (hl : HonestLeader st)
    (hn : st.extra.proposal = none) (hv : ctx.propose () = some v) :
    (next t st tr).extra.proposal = some v := by
  rw [next_extra]
  unfold nextExtra
  simp [hb, hv, hd, hl, hn]

theorem acNodes_getElem? (nodes : List (Option Node)) (i : Nat) :
    (acNodes nodes)[i]? = nodes[i]?.map (Option.map (·.ac)) := by
  simp [acNodes]

theorem acNodes_length (nodes : List (Option Node)) :
    (acNodes nodes).length = nodes.length := by
  simp [acNodes]

theorem honestNode_acNodes {nodes : List (Option Node)} {i : Nat}
    {a : AbstractAC.Node} :
    HonestNode (acNodes nodes) i a ↔ ∃ n, HonestNode nodes i n ∧ n.ac = a :=
  honestNode_map

theorem mem_dishonest_acNodes (nodes : List (Option Node)) (j : Nat) :
    j ∈ AbstractAC.dishonest (acNodes nodes) ↔
      j < nodes.length ∧ nodes[j]? = some none := by
  simp only [AbstractAC.dishonest, Finset.mem_filter, Finset.mem_range,
    acNodes_length, acNodes_getElem?]
  cases hn : nodes[j]? with
  | none => simp
  | some o => cases o <;> simp

theorem acNodes_next (t : Nat) (st : State) (tr : Transition Nonce) :
    acNodes (next t st tr).nodes =
      AbstractAC.stepNodes t (acNodes st.nodes) (stepOf st tr) := by
  apply List.ext_getElem?
  intro i
  rw [acNodes_getElem?, next_getElem?, AbstractAC.stepNodes_getElem?,
    acNodes_getElem?]
  cases hn : st.nodes[i]? with
  | none => rfl
  | some o => cases o <;> rfl

theorem honest_stepNodes (t : Nat) (nodes : AbstractAC.Nodes)
    (s : Option AbstractAC.Step) :
    AbstractAC.honest (AbstractAC.stepNodes t nodes s) =
      AbstractAC.honest nodes := by
  unfold AbstractAC.honest
  rw [AbstractAC.stepNodes_length]
  apply Finset.filter_congr
  intro i _
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm, -⟩ := AbstractAC.honestNode_of_stepNodes hn
    exact ⟨m, hm⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, AbstractAC.honestNode_stepNodes hn⟩

theorem stepNode_submitted (t : Nat) (nodes : AbstractAC.Nodes)
    (s : Option AbstractAC.Step) (i : NodeID) (node : AbstractAC.Node)
    (v : ByteArray)
    (h : (AbstractAC.stepNode t nodes s i node).submitted = some v) :
    node.submitted = some v ∨
      ∃ s', s = some s' ∧ s'.dest = i ∧ s'.offer = some v := by
  unfold AbstractAC.stepNode at h
  split at h
  · rename_i s'
    split_ifs at h with hd
    · unfold AbstractAC.localStep at h
      rw [AbstractAC.notifyStep_submitted, AbstractAC.detectStep_submitted,
        AbstractAC.alarmStep_submitted, AbstractAC.confirmStep_submitted] at h
      cases hs : node.submitted with
      | some w =>
        rw [AbstractAC.submitStep_submitted _ _ _ hs] at h
        exact Or.inl h
      | none =>
        cases ho : s'.offer with
        | none =>
          simp [AbstractAC.submitStep, hs, ho] at h
        | some w =>
          simp only [AbstractAC.submitStep, hs, ho] at h
          exact Or.inr ⟨s', rfl, hd, by rw [ho, h]⟩
    · exact Or.inl h
  · exact Or.inl h

theorem stepOf_offer (st : State) (tr : Transition Nonce)
    (s : AbstractAC.Step) (h : stepOf st tr = some s) :
    s.offer = offerAt st.nodes s.dest := by
  unfold stepOf at h
  split at h
  · obtain rfl := Option.some.inj h
    rfl
  · obtain rfl := Option.some.inj h
    rfl
  · cases h

theorem nextDecided_mono (st : State) (tr : Transition Nonce) (i : NodeID)
    (d : Option ByteArray) (v : ByteArray) (h : d = some v) :
    nextDecided st tr i d = some v := by
  unfold nextDecided
  split
  · simp [h]
  · exact h

theorem nextDecided_cases (st : State) (tr : Transition Nonce) (i : NodeID)
    (d : Option ByteArray) (v : ByteArray)
    (h : nextDecided st tr i d = some v) :
    d = some v ∨ (HonestLeader st → st.extra.proposal = some v) := by
  unfold nextDecided at h
  split at h
  · split_ifs at h with hc
    · obtain rfl := Option.some.inj h
      exact Or.inr hc.2.2
    · exact Or.inl h
  · exact Or.inl h

structure Inv (t : Nat) (st : State) : Prop where
  ac : AbstractAC.Inv t (acNodes st.nodes)
  submitted_decided : ∀ (i : Nat) (node : Node), HonestNode st.nodes i node →
    ∀ v, node.ac.submitted = some v → node.bcDecided = some v
  decided_proposal : ∀ (i : Nat) (node : Node), HonestNode st.nodes i node →
    ∀ v, node.bcDecided = some v → HonestLeader st → st.extra.proposal = some v

theorem inv_init (t : Nat) (st : State) (h : Init st) : Inv t st := by
  refine ⟨AbstractAC.inv_init t _ fun i a ha => ?_, fun i n hn v hv => ?_,
    fun i n hn v hv => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := honestNode_acNodes.1 ha
    rw [h.1 i n hn]
    rfl
  · rw [h.1 i n hn] at hv
    simp [Node.init, AbstractAC.Node.init] at hv
  · rw [h.1 i n hn] at hv
    simp [Node.init] at hv

theorem inv_next (t : Nat) (st : State) (tr : Transition Nonce)
    (h : Inv t st) : Inv t (next t st tr) := by
  refine ⟨?_, fun i n' hn' v hv => ?_, fun i n' hn' v hv hl => ?_⟩
  · rw [acNodes_next]
    exact AbstractAC.inv_step t _ _ h.ac
  · obtain ⟨n, hn, rfl⟩ := honestNode_of_next hn'
    apply nextDecided_mono
    rcases stepNode_submitted t _ _ i n.ac v hv with hs | ⟨s, hs, hd, ho⟩
    · exact h.submitted_decided i n hn v hs
    · rw [stepOf_offer st tr s hs, hd] at ho
      rw [← ho]
      exact (ifHonest_of_honestNode hn _ _).symm
  · obtain ⟨n, hn, rfl⟩ := honestNode_of_next hn'
    rw [honestLeader_next] at hl
    apply next_proposal_mono
    rcases nextDecided_cases st tr i n.bcDecided v hv with hd | hd
    · exact h.decided_proposal i n hn v hd hl
    · exact hd hl

theorem inv_of_behaviour (t : Nat) (σ : Nat → State × Transition Nonce)
    (hinit : Init (σ 0).1)
    (hnext : ∀ k, (σ (k + 1)).1 = next t (σ k).1 (σ k).2) (k : Nat) :
    Inv t (σ k).1 :=
  ABCBehaviour.always (next t) σ hnext (Inv t) (inv_next t) 0 k (Nat.zero_le k)
    (inv_init t _ hinit)

theorem agreement (t : Nat) (st : State) (h : Inv t st)
    (hq : st.nodes.length + (AbstractAC.dishonest (acNodes st.nodes)).card <
      2 * ABCCommon.quorum st.nodes.length)
    (i j : Nat) (ni nj : Node) (hi : HonestNode st.nodes i ni)
    (hj : HonestNode st.nodes j nj) (v v' : ByteArray)
    (hc : ni.ac.confirmed = some v) (hc' : nj.ac.confirmed = some v') :
    v = v' := by
  rw [← acNodes_length] at hq
  exact AbstractAC.agreement t _ h.ac hq i j ni.ac nj.ac
    (honestNode_acNodes.2 ⟨ni, hi, rfl⟩) (honestNode_acNodes.2 ⟨nj, hj, rfl⟩)
    v v' hc hc'

theorem leader_validity (t : Nat) (st : State) (h : Inv t st)
    (hl : HonestLeader st) (i : Nat) (node : Node)
    (hn : HonestNode st.nodes i node) (v : ByteArray)
    (hc : node.ac.confirmed = some v) : st.extra.proposal = some v :=
  h.decided_proposal i node hn v (h.submitted_decided i node hn v
      (AbstractAC.validity t _ h.ac i node.ac
        (honestNode_acNodes.2 ⟨node, hn, rfl⟩) v hc)) hl

theorem weak_validity (t : Nat) (st : State) (h : Inv t st)
    (hall : AbstractAC.dishonest (acNodes st.nodes) = ∅)
    (hlt : st.extra.leader < st.nodes.length) (i : Nat) (node : Node)
    (hn : HonestNode st.nodes i node) (v : ByteArray)
    (hc : node.ac.confirmed = some v) : st.extra.proposal = some v := by
  refine leader_validity t st h ?_ i node hn v hc
  unfold HonestLeader HonestNode
  have hmem : st.extra.leader ∉ AbstractAC.dishonest (acNodes st.nodes) := by
    simp [hall]
  rw [mem_dishonest_acNodes, not_and] at hmem
  have hne := hmem hlt
  rw [List.getElem?_eq_getElem hlt] at hne ⊢
  cases hx : st.nodes[st.extra.leader] with
  | none => rw [hx] at hne; exact absurd rfl hne
  | some l => exact ⟨l, rfl⟩

theorem detection (t : Nat) (st : State) (h : Inv t st) (k : Nat) (node : Node)
    (hn : HonestNode st.nodes k node) (F : List (NodeID × ByteArray))
    (hd : node.ac.detected = some F) : (F.map Prod.fst).Nodup ∧
      (∀ j ∈ F.map Prod.fst, j < st.nodes.length ∧ st.nodes[j]? = some none) ∧
      2 * ABCCommon.quorum st.nodes.length - st.nodes.length ≤ F.length := by
  obtain ⟨hnd, hdis, hsz⟩ := h.ac.detected_detectable k node.ac
    (honestNode_acNodes.2 ⟨node, hn, rfl⟩) F hd
  rw [acNodes_length, List.length_map] at hsz
  exact ⟨hnd, fun j hj => (mem_dishonest_acNodes _ j).1 (hdis j hj), by omega⟩

theorem detection_checkable (st : State) (id : NodeID) (evt : Event)
    (query : ABCAPI.Query) (node : Node) (hn : HonestNode st.nodes id node)
    (h : QueryValid st id evt query) : query.detected () = node.ac.detected ∧
    (∀ (k : Nat) (nk : Node) (F : List (NodeID × ByteArray)),
      HonestNode st.nodes k nk → nk.ac.detected = some F →
        ∀ jp ∈ F, query.checkCulprit jp.1 jp.2 = true) ∧
    (∀ j pf, query.checkCulprit j pf = true →
      j < st.nodes.length ∧ st.nodes[j]? = some none) := by
  unfold QueryValid at h
  rw [ifHonest_of_honestNode hn] at h
  exact ⟨h.2.1, h.2.2.2.1,
    fun j pf hc => (mem_dishonest_acNodes _ j).1 (h.2.2.2.2 j pf hc)⟩

theorem decided_stable (t : Nat) (st : State) (tr : Transition Nonce) (i : Nat)
    (node : Node) (hn : HonestNode st.nodes i node) (v : ByteArray)
    (hc : node.ac.confirmed = some v) :
    ∃ node', HonestNode (next t st tr).nodes i node' ∧
      node'.ac.confirmed = some v :=
  ⟨_, honestNode_next hn, AbstractAC.stepNode_confirmed_mono _ _ _ _ _ _ hc⟩

theorem detected_stable (t : Nat) (st : State) (tr : Transition Nonce) (i : Nat)
    (node : Node) (hn : HonestNode st.nodes i node)
    (F : List (NodeID × ByteArray)) (hd : node.ac.detected = some F) :
    ∃ node', HonestNode (next t st tr).nodes i node' ∧
      node'.ac.detected = some F :=
  ⟨_, honestNode_next hn, AbstractAC.stepNode_detected_mono _ _ _ _ _ _ hd⟩

theorem ac_behaviour (t : Nat) (σ : Nat → State × Transition Nonce)
    (hnext : ∀ k, (σ (k + 1)).1 = next t (σ k).1 (σ k).2)
    (hfair : ∀ task k, ∃ j, Fair t task (σ (k + j)).1 (σ (k + j)).2) :
    let σ' : Nat → AbstractAC.Nodes × Option AbstractAC.Step := fun k =>
      (acNodes (σ k).1.nodes, stepOf (σ k).1 (σ k).2)
    (∀ k, (σ' (k + 1)).1 = AbstractAC.stepNodes t (σ' k).1 (σ' k).2) ∧
      ∀ task k, ∃ j, AbstractAC.Fair t task (σ' (k + j)).1 (σ' (k + j)).2 := by
  refine ⟨fun k => ?_, fun task k => hfair (.ac task) k⟩
  simp only [hnext]
  exact acNodes_next t _ _

theorem termination (t : Nat) (σ : Nat → State × Transition Nonce)
    (hnext : ∀ k, (σ (k + 1)).1 = next t (σ k).1 (σ k).2)
    (hfair : ∀ task k, ∃ j, Fair t task (σ (k + j)).1 (σ (k + j)).2)
    (k : Nat) (hinv : Inv t (σ k).1) (hl : HonestLeader (σ k).1)
    (p : ByteArray) (hp : (σ k).1.extra.proposal = some p)
    (hq : ABCCommon.quorum (σ k).1.nodes.length ≤
      (AbstractAC.honest (acNodes (σ k).1.nodes)).card)
    (i : Nat) (node : Node) (hn : HonestNode (σ k).1.nodes i node) :
    ∃ j, k ≤ j ∧ ∃ node', HonestNode (σ j).1.nodes i node' ∧
      node'.ac.confirmed = some p := by
  refine ABCBehaviour.eventually (next t) σ hnext (Fair t (.decideF i))
    (hfair _)
    (fun st => Inv t st ∧ HonestLeader st ∧ st.extra.proposal = some p ∧
      ABCCommon.quorum st.nodes.length ≤
        (AbstractAC.honest (acNodes st.nodes)).card ∧
      ∃ node, HonestNode st.nodes i node)
    (fun st => ∃ node', HonestNode st.nodes i node' ∧
      node'.ac.confirmed = some p)
    ?_ ?_ k ⟨hinv, hl, hp, hq, node, hn⟩
  · rintro st tr ⟨hI, hL, hP, hQ, n, hN⟩ -
    refine ⟨inv_next t st tr hI, (honestLeader_next t st tr).2 hL,
      next_proposal_mono t st tr p hP, ?_, _, honestNode_next hN⟩
    rw [next_length, acNodes_next, honest_stepNodes]
    exact hQ
  · rintro st tr ⟨hI, hL, hP, hQ, n, hN⟩ hf
    have hI' := inv_next t st tr hI
    have hN' := honestNode_next (t := t) (tr := tr) hN
    refine ⟨_, hN', ?_⟩
    have hsome : (nextNode t st tr i n).ac.confirmed.isSome = true := by
      cases hcn : n.ac.confirmed with
      | some w =>
        show (AbstractAC.stepNode t _ _ i n.ac).confirmed.isSome = true
        rw [AbstractAC.stepNode_confirmed_mono t _ _ i n.ac w hcn]
        rfl
      | none =>
        obtain ⟨a, ha, h0⟩ := hf ⟨hL, by simp [hP], hQ, n, hN, hcn⟩
        obtain rfl := HonestNode.unique ha (honestNode_acNodes.2 ⟨n, hN, rfl⟩)
        exact h0
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hsome
    have := leader_validity t _ hI' ((honestLeader_next t st tr).2 hL) i _ hN'
      w hw
    rw [next_proposal_mono t st tr p hP] at this
    rw [hw, Option.some.inj this]

theorem convergence (t : Nat) (σ : Nat → State × Transition Nonce)
    (hnext : ∀ k, (σ (k + 1)).1 = next t (σ k).1 (σ k).2)
    (hfair : ∀ task k, ∃ j, Fair t task (σ (k + j)).1 (σ (k + j)).2)
    (k : Nat) (hinv : Inv t (σ k).1) (v : ByteArray)
    (hq : ABCCommon.quorum (σ k).1.nodes.length ≤
      (AbstractAC.honest (acNodes (σ k).1.nodes)).card)
    (hsub : ∀ (i : Nat) (node : Node), HonestNode (σ k).1.nodes i node →
      node.ac.submitted = some v)
    (i : Nat) (node : Node) (hn : HonestNode (σ k).1.nodes i node) :
    ∃ j, k ≤ j ∧ ∃ node', HonestNode (σ j).1.nodes i node' ∧
      node'.ac.confirmed = some v := by
  obtain ⟨h1, h2⟩ := ac_behaviour t σ hnext hfair
  rw [← acNodes_length] at hq
  obtain ⟨j, hj, a, ha, hc⟩ := AbstractAC.terminating_convergence t
    (fun k => (acNodes (σ k).1.nodes, stepOf (σ k).1 (σ k).2)) h1 h2 k
    hinv.ac v hq
    (fun i a ha => by
      obtain ⟨n, hn, rfl⟩ := honestNode_acNodes.1 ha
      exact hsub i n hn)
    i node.ac (honestNode_acNodes.2 ⟨node, hn, rfl⟩)
  obtain ⟨n, hn', rfl⟩ := honestNode_acNodes.1 ha
  exact ⟨j, hj, n, hn', hc⟩

theorem accountability (t : Nat) (σ : Nat → State × Transition Nonce)
    (hnext : ∀ k, (σ (k + 1)).1 = next t (σ k).1 (σ k).2)
    (hfair : ∀ task k, ∃ j, Fair t task (σ (k + j)).1 (σ (k + j)).2)
    (k : Nat) (hinv : Inv t (σ k).1)
    (ht : t ≤ ABCCommon.quorum (σ k).1.nodes.length)
    (i j : Nat) (ni nj : Node) (hi : HonestNode (σ k).1.nodes i ni)
    (hj : HonestNode (σ k).1.nodes j nj) (v v' : ByteArray)
    (hc : ni.ac.confirmed = some v) (hc' : nj.ac.confirmed = some v')
    (hne : v ≠ v') (m : Nat) (nm : Node) (hm : HonestNode (σ k).1.nodes m nm) :
    ∃ l, k ≤ l ∧ ∃ nm' F, HonestNode (σ l).1.nodes m nm' ∧
      nm'.ac.detected = some F ∧
      AbstractAC.Detectable (acNodes (σ l).1.nodes) (F.map Prod.fst) := by
  obtain ⟨h1, h2⟩ := ac_behaviour t σ hnext hfair
  rw [← acNodes_length] at ht
  obtain ⟨l, hl, a, F, ha, hd, hF⟩ := AbstractAC.accountability t
    (fun k => (acNodes (σ k).1.nodes, stepOf (σ k).1 (σ k).2)) h1 h2 k
    hinv.ac ht i j ni.ac nj.ac (honestNode_acNodes.2 ⟨ni, hi, rfl⟩)
    (honestNode_acNodes.2 ⟨nj, hj, rfl⟩) v v' hc hc' hne m nm.ac
    (honestNode_acNodes.2 ⟨nm, hm, rfl⟩)
  obtain ⟨n, hn', rfl⟩ := honestNode_acNodes.1 ha
  exact ⟨l, hl, n, F, hn', hd, hF⟩

noncomputable abbrev abstractSpec {Message : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (init : State → Prop) :=
  ProofBuilder.abstractSpec init (nextExtra (Nonce := Nonce))
    (nextNode crypto.threshold) (Fair crypto.threshold) codec

theorem termination_temporal {Message : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (init : State → Prop)
    (trace : Trace.T (State × Transition Nonce))
    (hnext : BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (abstractSpec crypto codec init)) .next) trace)
    (hfair : ∀ task, BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (abstractSpec crypto codec init))
      (.fair (.extraF task))) trace)
    (k : Nat) (hinv : Inv crypto.threshold (Trace.at_ trace k).1)
    (hl : HonestLeader (Trace.at_ trace k).1) (p : ByteArray)
    (hp : (Trace.at_ trace k).1.extra.proposal = some p)
    (hq : ABCCommon.quorum (Trace.at_ trace k).1.nodes.length ≤
      (AbstractAC.honest (acNodes (Trace.at_ trace k).1.nodes)).card)
    (i : Nat) (node : Node)
    (hn : HonestNode (Trace.at_ trace k).1.nodes i node) :
    ∃ j, k ≤ j ∧ ∃ node', HonestNode (Trace.at_ trace j).1.nodes i node' ∧
      node'.ac.confirmed = some p := by
  obtain ⟨h1, h2⟩ := ABCBehaviour.behaviour_of_trace init nextExtra
    (nextNode crypto.threshold) (Fair crypto.threshold) codec trace hnext hfair
  exact termination crypto.threshold (fun k => Trace.at_ trace k) h1 h2 k hinv
    hl p hp hq i node hn

theorem accountability_temporal {Message : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (init : State → Prop)
    (trace : Trace.T (State × Transition Nonce))
    (hnext : BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (abstractSpec crypto codec init)) .next) trace)
    (hfair : ∀ task, BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (abstractSpec crypto codec init))
      (.fair (.extraF task))) trace)
    (k : Nat) (hinv : Inv crypto.threshold (Trace.at_ trace k).1)
    (ht : crypto.threshold ≤
      ABCCommon.quorum (Trace.at_ trace k).1.nodes.length)
    (i j : Nat) (ni nj : Node)
    (hi : HonestNode (Trace.at_ trace k).1.nodes i ni)
    (hj : HonestNode (Trace.at_ trace k).1.nodes j nj) (v v' : ByteArray)
    (hc : ni.ac.confirmed = some v) (hc' : nj.ac.confirmed = some v')
    (hne : v ≠ v') (m : Nat) (nm : Node)
    (hm : HonestNode (Trace.at_ trace k).1.nodes m nm) :
    ∃ l, k ≤ l ∧ ∃ nm' F, HonestNode (Trace.at_ trace l).1.nodes m nm' ∧
      nm'.ac.detected = some F ∧
      AbstractAC.Detectable (acNodes (Trace.at_ trace l).1.nodes)
        (F.map Prod.fst) := by
  obtain ⟨h1, h2⟩ := ABCBehaviour.behaviour_of_trace init nextExtra
    (nextNode crypto.threshold) (Fair crypto.threshold) codec trace hnext hfair
  exact accountability crypto.threshold (fun k => Trace.at_ trace k) h1 h2 k
    hinv ht i j ni nj hi hj v v' hc hc' hne m nm hm

end Async.AbstractABC
