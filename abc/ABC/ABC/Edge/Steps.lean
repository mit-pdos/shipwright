import ABC.ABC.Edge.Join

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.ABCRestriction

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
    (query : Option Query) (d : NodeID) (ctx : ABCAPI.Context)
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

theorem acStep_present_msg {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : ABCAPI.Context)
    (l : Network.LocalTransition Nonce) (q : Query)
    (hb : tr.base = .local_ d ctx l) (hx : ∃ x, st.nodes[d]! = some x)
    (hq : query = some q) :
    ∃ s, acStep crypto codec st tr query = some s ∧ s.dest = d ∧
      s.offer = q.first.decided () ∧ s.label = tr.abs.second ∧
      (s.message = true → l ≠ .interrupt) := by
  obtain ⟨l', hcb, hl'⟩ := child2_present crypto codec st tr query d ctx l q hb
    hx hq
  unfold acStep AbstractAC.stepOf
  rw [hcb]
  cases l' with
  | interrupt => exact ⟨_, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  | message src m p =>
    refine ⟨_, rfl, rfl, rfl, rfl, fun _ => ?_⟩
    rcases hl' with h | h
    · cases h
    · rw [← h]
      intro h'
      cases h'

theorem acStep_present {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : ABCAPI.Context)
    (l : Network.LocalTransition Nonce) (q : Query)
    (hb : tr.base = .local_ d ctx l) (hx : ∃ x, st.nodes[d]! = some x)
    (hq : query = some q) :
    ∃ s, acStep crypto codec st tr query = some s ∧ s.dest = d ∧
      s.offer = q.first.decided () ∧ s.label = tr.abs.second := by
  obtain ⟨l', hcb, -⟩ := child2_present crypto codec st tr query d ctx l q hb hx
    hq
  unfold acStep AbstractAC.stepOf
  rw [hcb]
  cases l' <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem postAC_other {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : ABCAPI.Context)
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

theorem bc_decided_mono {Nonce : Type} (st : AbstractConsensus.State)
    (tr : AbstractConsensus.Transition Nonce) (i : NodeID)
    (node : AbstractConsensus.Node) (v : ByteArray)
    (h : node.decided = some v) :
    (AbstractConsensus.nextNode st tr i node).decided = some v :=
  AbstractConsensus.nextNode_decided_mono st tr i node v h

theorem bc_notified_cases {Nonce : Type} (st : AbstractConsensus.State)
    (tr : AbstractConsensus.Transition Nonce) (i : NodeID)
    (node : AbstractConsensus.Node)
    (h : (AbstractConsensus.nextNode st tr i node).notified = true) :
    node.notified = true ∨
      (node.decided.isSome = true ∧ ∃ c l, tr.base = .local_ i c l) := by
  unfold AbstractConsensus.nextNode at h
  split at h
  · rename_i d c l hb
    split_ifs at h with hd
    · unfold AbstractConsensus.notifyStep at h
      split_ifs at h with hc
      · exact Or.inr ⟨hc.2, c, l, by rw [hb, hd]⟩
      · left
        unfold AbstractConsensus.decideStep at h
        split at h
        · split_ifs at h <;> exact h
        · exact h
    · exact Or.inl h
  · exact Or.inl h

theorem child1_local {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (c : ConsensusAPI.Context)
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
    (c : ABCAPI.Context) (l : Network.LocalTransition Nonce)
    (x : CSig.Node) (h : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base query)
    (hb : tr.base = .local_ d c l) (hx : st.nodes[d]! = some x) :
    ∃ q, query = some q ∧ q.first.decided () = x.first.decided ∧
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
  simp only [AbstractConsensus.spec, AbstractAC.spec,
    ProofBuilder.Vertex.build] at h1 h2
  unfold AbstractConsensus.QueryValid at h1
  unfold AbstractAC.QueryValid at h2
  rw [show (AbstractProtocol2Sum.state1 st).nodes = st.nodes.map
      (Option.map (·.first)) from nodes1_eq _, ifHonest_map,
    ifHonest_of_honestNode hn] at h1
  rw [show (AbstractProtocol2Sum.state2 st).nodes = st.nodes.map
      (Option.map (·.second)) from nodes2_eq _, ifHonest_map,
    ifHonest_of_honestNode hn] at h2
  exact ⟨h1, h2.1⟩

theorem localStep_mask (t : Nat) (nodes : AbstractAC.Nodes)
    (s : AbstractAC.Step) (m : Bool) (hm : s.message = true → m = true)
    (node : AbstractAC.Node) : AbstractAC.localStep t nodes
        { dest := s.dest, offer := s.offer, message := m,
          label := maskLabel s } node =
      AbstractAC.localStep t nodes s node := by
  rcases s with ⟨dest, offer, message, ⟨c, li, a, de, no⟩⟩
  unfold AbstractAC.localStep AbstractAC.notifyStep maskLabel
  simp only at hm ⊢
  cases no <;> cases message <;> cases m <;>
    first | rfl | exact absurd (hm rfl) (by decide)

theorem stepOf_abc {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State)
    (tr : Transition Nonce) (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base qy)
    (d : NodeID) (ctx : ABCAPI.Context) (l : Network.LocalTransition Nonce)
    (hb : tr.base = .local_ d ctx l) (x : CSig.Node)
    (hx : HonestNode st.nodes d x) :
    ∃ s m, acStep crypto codec st tr qy = some s ∧ s.dest = d ∧
      (s.message = true → m = true) ∧
      AbstractABC.stepOf (interp codec st)
          { base := tr.base,
            abs := interpretTransition crypto codec st tr qy } =
        some { dest := s.dest, offer := s.offer, message := m,
               label := maskLabel s } := by
  have hx' := honestNode_iff_getElem!.1 hx
  obtain ⟨q, hq, hdec, -⟩ := query_at crypto codec pc st tr qy d ctx l x hqv
    hb hx'
  obtain ⟨s, hs, hd, hoff, -, hmsg⟩ :=
    acStep_present_msg crypto codec st tr qy d ctx l q hb ⟨x, hx'⟩ hq
  have hlbl : interpretTransition crypto codec st tr qy =
      { bc := (postBC crypto codec st tr qy d x.first).decided,
        ac := maskLabel s } := by
    unfold interpretTransition
    rw [hb]
    simp only
    rw [show st.nodes[d]? = some (some x) from hx]
    simp only [acLabel, hs]
  have hoffer : AbstractABC.offerAt (interp codec st).nodes d = s.offer := by
    rw [hoff, hdec]
    unfold AbstractABC.offerAt
    rw [ifHonest_of_honestNode (honestNode_abs hx)]
    rfl
  rw [hlbl]
  unfold AbstractABC.stepOf
  rw [hb]
  cases l with
  | interrupt =>
    refine ⟨s, false, hs, hd, fun h => absurd rfl (hmsg h), ?_⟩
    simp only
    rw [hoffer, hd]
  | message src msg p =>
    refine ⟨s, true, hs, hd, fun _ => rfl, ?_⟩
    simp only
    rw [hoffer, hd]

theorem stepNode_abc {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State)
    (tr : Transition Nonce) (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base qy)
    (i : NodeID) (x : CSig.Node) (hx : HonestNode st.nodes i x) :
    AbstractAC.stepNode crypto.threshold (nodes2 st)
        (AbstractABC.stepOf (interp codec st)
          { base := tr.base,
            abs := interpretTransition crypto codec st tr qy }) i x.second =
      postAC crypto codec st tr qy i x.second := by
  rcases hb : tr.base with g | ⟨d, ctx, l⟩
  · unfold postAC
    rw [acStep_global crypto codec st tr qy g hb]
    rfl
  · by_cases hd : d = i
    · subst hd
      obtain ⟨s, m, hs, hsd, hm, habc⟩ :=
        stepOf_abc crypto codec pc st tr qy hqv d ctx l hb x hx
      rw [← hb, habc]
      unfold postAC
      rw [hs]
      unfold AbstractAC.stepNode
      simp only [hsd, ↓reduceIte]
      exact localStep_mask _ _ s m hm _
    · rw [postAC_other crypto codec st tr qy d ctx l hb i hd]
      unfold AbstractABC.stepOf AbstractAC.stepNode
      cases l <;> simp [hd]

theorem stepNode_abc' {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State)
    (tr : Transition Nonce) (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) st tr.base qy)
    (i : NodeID) (y : AbstractAC.Node) (hy : HonestNode (nodes2 st) i y) :
    AbstractAC.stepNode crypto.threshold (nodes2 st)
        (AbstractABC.stepOf (interp codec st)
          { base := tr.base,
            abs := interpretTransition crypto codec st tr qy }) i y =
      AbstractAC.stepNode crypto.threshold (nodes2 st)
        (acStep crypto codec st tr qy) i y := by
  obtain ⟨x, hx, rfl⟩ := honestNode_of_second hy
  exact stepNode_abc crypto codec pc st tr qy hqv i x hx

theorem acts_congr (t : Nat) (nodes : AbstractAC.Nodes)
    (s s' : Option AbstractAC.Step) (h : ∀ i y, HonestNode nodes i y →
      AbstractAC.stepNode t nodes s i y = AbstractAC.stepNode t nodes s' i y)
    (P : AbstractAC.Node → Prop) (i : NodeID) :
    (∃ y, HonestNode nodes i y ∧ P (AbstractAC.stepNode t nodes s i y)) ↔
      (∃ y, HonestNode nodes i y ∧ P (AbstractAC.stepNode t nodes s' i y)) := by
  constructor
  · rintro ⟨y, hy, hp⟩
    exact ⟨y, hy, by rw [← h i y hy]; exact hp⟩
  · rintro ⟨y, hy, hp⟩
    exact ⟨y, hy, by rw [h i y hy]; exact hp⟩

theorem confirms_congr (t : Nat) (nodes : AbstractAC.Nodes)
    (s s' : Option AbstractAC.Step) (h : ∀ i y, HonestNode nodes i y →
      AbstractAC.stepNode t nodes s i y = AbstractAC.stepNode t nodes s' i y)
    (i : NodeID) :
    AbstractAC.Confirms t nodes s i ↔ AbstractAC.Confirms t nodes s' i :=
  acts_congr t nodes s s' h (fun y => y.confirmed.isSome = true) i

theorem fair_congr (t : Nat) (task : AbstractAC.Task) (nodes : AbstractAC.Nodes)
    (s s' : Option AbstractAC.Step) (h : ∀ i y, HonestNode nodes i y →
      AbstractAC.stepNode t nodes s i y = AbstractAC.stepNode t nodes s' i y) :
    AbstractAC.Fair t task nodes s ↔ AbstractAC.Fair t task nodes s' := by
  cases task with
  | confirmF i => exact imp_congr_right fun _ => confirms_congr t nodes s s' h i
  | notifyF i =>
    exact imp_congr_right fun _ =>
      acts_congr t nodes s s' h (fun y => y.notified = true) i
  | alarmF i =>
    exact imp_congr_right fun _ =>
      acts_congr t nodes s s' h (fun y => y.alarmed.isSome = true) i
  | detectF k =>
    exact imp_congr_right fun _ =>
      acts_congr t nodes s s' h (fun y => y.detected.isSome = true) k

end Async.ABCRestriction
