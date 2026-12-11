import ABC.Consensus.Edge.Join

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.ConsensusRestriction

theorem acStep_global {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (g : Network.GlobalTransition)
    (hb : tr.base = .global g) : acStep crypto codec st tr query = none := by
  rcases tr with ⟨base, abs⟩
  simp only at hb
  subst hb
  rfl

theorem acStep_local {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : ConsensusAPI.Context)
    (l : Network.LocalTransition Nonce) (hb : tr.base = .local_ d ctx l) :
    ∃ s, acStep crypto codec st tr query = some s ∧ s.dest = d := by
  obtain ⟨c, l', hcb, -⟩ := child2_base crypto codec st tr query d ctx l hb
  unfold acStep AbstractAC.stepOf
  rw [hcb]
  cases l' <;> exact ⟨_, rfl, rfl⟩

theorem acStep_some {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (s : AbstractAC.Step)
    (h : acStep crypto codec st tr query = some s) :
    ∃ ctx l, tr.base = .local_ s.dest ctx l := by
  rcases hb : tr.base with g | ⟨d, ctx, l⟩
  · rw [acStep_global crypto codec st tr query g hb] at h
    cases h
  · obtain ⟨s', hs', hd⟩ := acStep_local crypto codec st tr query d ctx l hb
    rw [hs'] at h
    cases h
    exact ⟨ctx, l, by rw [hd]⟩

theorem acStep_present {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : ConsensusAPI.Context)
    (l : Network.LocalTransition Nonce) (q : Query)
    (hb : tr.base = .local_ d ctx l) (hx : ∃ x, st.nodes[d]! = some x)
    (hq : query = some q) :
    ∃ s, acStep crypto codec st tr query = some s ∧ s.dest = d ∧
      s.offer = q.first.recorded () ∧ s.label = tr.abs.second := by
  obtain ⟨l', hcb, -⟩ := child2_present crypto codec st tr query d ctx l q hb hx
    hq
  unfold acStep AbstractAC.stepOf
  rw [hcb]
  cases l' <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem postAC_other {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : ConsensusAPI.Context)
    (l : Network.LocalTransition Nonce) (hb : tr.base = .local_ d ctx l)
    (i : NodeID) (hi : d ≠ i) (x : AbstractAC.Node) :
    postAC crypto codec st tr query i x = x := by
  obtain ⟨s, hs, hd⟩ := acStep_local crypto codec st tr query d ctx l hb
  unfold postAC AbstractAC.stepNode
  rw [hs]
  simp only
  rw [ite_eq_right_iff]
  intro h
  exact absurd (hd ▸ h) hi

theorem submitStep_notified (o : Option ByteArray) (node : AbstractAC.Node) :
    (AbstractAC.submitStep o node).notified = node.notified := by
  unfold AbstractAC.submitStep
  split <;> rfl

theorem confirmStep_notified (t : Nat) (nodes : AbstractAC.Nodes)
    (lbl : AbstractAC.ExtraTransition) (node : AbstractAC.Node) :
    (AbstractAC.confirmStep t nodes lbl node).notified = node.notified := by
  unfold AbstractAC.confirmStep
  split
  · split_ifs <;> rfl
  · rfl

theorem alarmStep_notified (lbl : AbstractAC.ExtraTransition)
    (node : AbstractAC.Node) :
    (AbstractAC.alarmStep lbl node).notified = node.notified := by
  unfold AbstractAC.alarmStep
  split_ifs <;> rfl

theorem detectStep_notified (nodes : AbstractAC.Nodes)
    (lbl : AbstractAC.ExtraTransition) (node : AbstractAC.Node) :
    (AbstractAC.detectStep nodes lbl node).notified = node.notified := by
  unfold AbstractAC.detectStep
  split
  · split_ifs <;> rfl
  · rfl

theorem stepNode_confirmed_new (t : Nat) (nodes : AbstractAC.Nodes)
    (s : Option AbstractAC.Step) (i : NodeID) (node : AbstractAC.Node)
    (v : ByteArray) (hn : node.confirmed = none)
    (h : (AbstractAC.stepNode t nodes s i node).confirmed = some v) :
    ∃ st, s = some st ∧ st.dest = i ∧ AbstractAC.Confirmable nodes v ∧
      (AbstractAC.submitStep st.offer node).submitted = some v := by
  unfold AbstractAC.stepNode at h
  split at h
  · rename_i st
    split_ifs at h with hd
    · refine ⟨st, rfl, hd, ?_⟩
      unfold AbstractAC.localStep at h
      rw [(AbstractAC.notifyStep_rest _ _ _ _).1,
        (AbstractAC.detectStep_rest _ _ _).1,
        (AbstractAC.alarmStep_rest _ _).1] at h
      have hn' : (AbstractAC.submitStep st.offer node).confirmed = none := by
        rw [(AbstractAC.submitStep_rest _ _).1]
        exact hn
      generalize AbstractAC.submitStep st.offer node = m at h hn'
      unfold AbstractAC.confirmStep at h
      split at h
      · rename_i w hw
        split at h
        · rename_i hc
          have h' : w = v := Option.some.inj h
          subst h'
          exact ⟨hc.2.2, hw⟩
        · rw [hn'] at h
          cases h
      · rw [hn'] at h
        cases h
    · rw [hn] at h
      cases h
  · rw [hn] at h
    cases h

theorem stepNode_notified_new (t : Nat) (nodes : AbstractAC.Nodes)
    (s : Option AbstractAC.Step) (i : NodeID) (node : AbstractAC.Node)
    (hn : node.notified = false)
    (h : (AbstractAC.stepNode t nodes s i node).notified = true) :
    node.confirmed.isSome = true := by
  unfold AbstractAC.stepNode at h
  split at h
  · rename_i st
    split_ifs at h with hd
    · unfold AbstractAC.localStep AbstractAC.notifyStep at h
      split_ifs at h with hc
      · exact hc.2.2
      · rw [detectStep_notified, alarmStep_notified, confirmStep_notified,
          submitStep_notified, hn] at h
        cases h
    · rw [hn] at h
      cases h
  · rw [hn] at h
    cases h

theorem stepNode_notified_mono (t : Nat) (nodes : AbstractAC.Nodes)
    (s : Option AbstractAC.Step) (i : NodeID) (node : AbstractAC.Node)
    (hn : node.notified = true) :
    (AbstractAC.stepNode t nodes s i node).notified = true := by
  unfold AbstractAC.stepNode
  split
  · split_ifs
    · unfold AbstractAC.localStep AbstractAC.notifyStep
      split_ifs
      · rfl
      · rw [detectStep_notified, alarmStep_notified, confirmStep_notified,
          submitStep_notified, hn]
    · exact hn
  · exact hn

theorem stepNode_submitted_cases (t : Nat) (nodes : AbstractAC.Nodes)
    (s : Option AbstractAC.Step) (i : NodeID) (node : AbstractAC.Node)
    (v : ByteArray)
    (h : (AbstractAC.stepNode t nodes s i node).submitted = some v) :
    node.submitted = some v ∨
      ∃ st, s = some st ∧ st.dest = i ∧ st.offer = some v := by
  unfold AbstractAC.stepNode at h
  split at h
  · rename_i st
    split_ifs at h with hd
    · unfold AbstractAC.localStep at h
      rw [AbstractAC.notifyStep_submitted, AbstractAC.detectStep_submitted,
        AbstractAC.alarmStep_submitted, AbstractAC.confirmStep_submitted] at h
      unfold AbstractAC.submitStep at h
      split at h
      · rename_i w hs ho
        exact Or.inr ⟨st, rfl, hd, by rw [ho]; exact h⟩
      · exact Or.inl h
    · exact Or.inl h
  · exact Or.inl h

theorem stepNode_submitted_isSome (t : Nat) (nodes : AbstractAC.Nodes)
    (s : AbstractAC.Step) (node : AbstractAC.Node) (r : ByteArray)
    (ho : s.offer = some r) :
    (AbstractAC.stepNode t nodes (some s) s.dest node).submitted.isSome =
      true := by
  cases hs : node.submitted with
  | some w =>
    rw [AbstractAC.stepNode_submitted_mono t nodes _ _ node w hs]
    rfl
  | none =>
    rw [AbstractAC.stepNode_submitted_offer t nodes s node r hs ho]
    rfl

theorem dissem_recorded_mono {Nonce : Type} (st : AbstractDissem.State)
    (tr : AbstractDissem.Transition Nonce) (i : NodeID)
    (node : AbstractDissem.Node) (v : ByteArray) (h : node.recorded = some v) :
    (AbstractDissem.nextNode st tr i node).recorded = some v := by
  unfold AbstractDissem.nextNode
  split
  · split
    · rw [AbstractDissem.notifyStep_recorded]
      unfold AbstractDissem.recordStep
      split
      · split_ifs with hc
        · rw [hc.1] at h
          cases h
        · exact h
      · exact h
    · exact h
  · exact h

theorem dissem_notified_cases {Nonce : Type} (st : AbstractDissem.State)
    (tr : AbstractDissem.Transition Nonce) (i : NodeID)
    (node : AbstractDissem.Node)
    (h : (AbstractDissem.nextNode st tr i node).notified = true) :
    node.notified = true ∨
      (node.recorded.isSome = true ∧ ∃ c l, tr.base = .local_ i c l) := by
  unfold AbstractDissem.nextNode at h
  split at h
  · rename_i d c src msg ps hb
    split_ifs at h with hd
    · unfold AbstractDissem.notifyStep at h
      split_ifs at h with hc
      · exact Or.inr ⟨hc.2, c, _, by rw [hb, hd]⟩
      · left
        unfold AbstractDissem.recordStep at h
        split at h
        · split_ifs at h <;> exact h
        · exact h
    · exact Or.inl h
  · exact Or.inl h

theorem child1_local {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (c : DissemAPI.Context)
    (l' : Network.LocalTransition Nonce)
    (h : (child1 crypto codec st tr query).base = .local_ d c l') :
    ∃ ctx l, tr.base = .local_ d ctx l := by
  rcases hb : tr.base with g | ⟨d', ctx, l⟩
  · have hw := wrap_global crypto codec st tr query g hb
    have h1 : (child1 crypto codec st tr query).base = .global g := by
      show AbstractProtocol2Sum.lockstep1 codec
        (AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
          (restricted crypto codec tr query).base) = _
      rw [hw]
      rfl
    rw [h1] at h
    cases h
  · obtain ⟨c', l'', hcb, -⟩ := child1_base crypto codec st tr query d' ctx l hb
    rw [hcb] at h
    injection h with hd
    exact ⟨ctx, l, by rw [hd]⟩

theorem query_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State)
    (tr : Transition Nonce) (query : Option Query) (d : NodeID)
    (c : ConsensusAPI.Context) (l : Network.LocalTransition Nonce)
    (x : CSig.Node) (h : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base query)
    (hb : tr.base = .local_ d c l) (hx : st.nodes[d]! = some x) :
    ∃ q, query = some q ∧ q.first.recorded () = x.first.recorded ∧
      q.second.confirmed () = x.second.confirmed := by
  obtain ⟨hiff, hq⟩ := h
  rw [hb] at hiff hq
  have hl : d < st.nodes.length := by
    by_contra hc
    rw [getElem!_neg st.nodes d hc] at hx
    exact absurd hx (by simp)
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp (hiff.mp ⟨hl, by simp [hx]⟩)
  refine ⟨q, rfl, ?_⟩
  have hn : HonestNode st.nodes d x := honestNode_iff_getElem!.2 hx
  have h1 := (hq q rfl).1
  have h2 := (hq q rfl).2
  simp only [AbstractDissem.spec, AbstractAC.spec,
    ProofBuilder.Vertex.build] at h1 h2
  unfold AbstractDissem.QueryValid at h1
  unfold AbstractAC.QueryValid at h2
  rw [show (AbstractProtocol2Sum.state1 st).nodes = st.nodes.map
      (Option.map (·.first)) from nodes1_eq _, ifHonest_map,
    ifHonest_of_honestNode hn] at h1
  rw [show (AbstractProtocol2Sum.state2 st).nodes = st.nodes.map
      (Option.map (·.second)) from nodes2_eq _, ifHonest_map,
    ifHonest_of_honestNode hn] at h2
  exact ⟨h1, h2.1⟩

end Async.ConsensusRestriction
