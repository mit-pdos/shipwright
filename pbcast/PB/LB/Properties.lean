import PB.LB.Spec
import Framework.HonestNodeProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.AbstractLB

variable {Nonce : Type}

theorem nextNode1_echoed1_mono (st : State) (tr : Transition Nonce)
    (id : NodeID) (node : Node) (vp : Value) (h : node.echoed1 = some vp) :
    (nextNode1 st tr id node).echoed1 = some vp := by
  unfold nextNode1
  split
  · split
    · split_ifs with hc
      · rw [hc.2.1] at h; exact absurd h (by simp)
      · exact h
    · exact h
  · exact h

theorem nextNode1_locked (st : State) (tr : Transition Nonce) (id : NodeID)
    (node : Node) : (nextNode1 st tr id node).locked = node.locked := by
  unfold nextNode1
  split
  · split
    · split_ifs <;> rfl
    · rfl
  · rfl

theorem nextNode1_cert (st : State) (tr : Transition Nonce) (id : NodeID)
    (node : Node) : (nextNode1 st tr id node).cert = node.cert := by
  unfold nextNode1
  split
  · split
    · split_ifs <;> rfl
    · rfl
  · rfl

theorem nextNode2_echoed1 (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (id : NodeID) (node : Node) :
    (nextNode2 crypto st tr id node).echoed1 = node.echoed1 := by
  unfold nextNode2
  split
  · split
    · split_ifs <;> rfl
    · rfl
  · split
    · split_ifs <;> rfl
    · rfl
  · rfl

theorem nextNode2_locked_mono (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (id : NodeID) (node : Node) (vt : Value)
    (h : node.locked = some vt) :
    (nextNode2 crypto st tr id node).locked = some vt := by
  unfold nextNode2
  split
  · split
    · split_ifs with hc
      · rw [hc.2.1] at h; exact absurd h (by simp)
      · exact h
    · exact h
  · split
    · split_ifs <;> exact h
    · exact h
  · exact h

theorem nextNode2_cert_mono (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (id : NodeID) (node : Node) (vt : Value)
    (h : node.cert = some vt) :
    (nextNode2 crypto st tr id node).cert = some vt := by
  unfold nextNode2
  split
  · split
    · split_ifs <;> exact h
    · exact h
  · split
    · split_ifs with hc
      · rw [hc.2.1] at h; exact absurd h (by simp)
      · exact h
    · exact h
  · exact h

theorem nextNode_echoed1_mono (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (id : NodeID) (node : Node) (vp : Value)
    (h : node.echoed1 = some vp) :
    (nextNode crypto st tr id node).echoed1 = some vp := by
  unfold nextNode
  rw [nextNode2_echoed1]
  exact nextNode1_echoed1_mono st tr id node vp h

theorem nextNode_locked_mono (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (id : NodeID) (node : Node) (vt : Value)
    (h : node.locked = some vt) :
    (nextNode crypto st tr id node).locked = some vt := by
  unfold nextNode
  apply nextNode2_locked_mono
  rw [nextNode1_locked]
  exact h

theorem nextNode_cert_mono (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (id : NodeID) (node : Node) (vt : Value)
    (h : node.cert = some vt) :
    (nextNode crypto st tr id node).cert = some vt := by
  unfold nextNode
  apply nextNode2_cert_mono
  rw [nextNode1_cert]
  exact h

theorem external_validity (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (id : NodeID) (node : Node) (v p : ByteArray)
    (h0 : node.echoed1 ≠ some (v, p))
    (h : (nextNode crypto st tr id node).echoed1 = some (v, p)) :
    ∃ (ctx : LBAPI.Context) (src : NodeID) (msg : Async.Network.Message)
      (presigs : List (Async.Network.LazySignature × Nonce)),
      tr.base = .local_ id ctx (.message src msg presigs) ∧
      (HonestSender st → st.extra.proposal = some v) := by
  unfold nextNode at h
  rw [nextNode2_echoed1] at h
  obtain ⟨base, abs⟩ := tr
  obtain ⟨abs1, abs2⟩ := abs
  cases abs1 with
  | noop => exact absurd h h0
  | propose v' p' => exact absurd h h0
  | certify v' p' => exact absurd h h0
  | notify => exact absurd h h0
  | echo v' p' =>
    cases base with
    | global g => exact absurd h h0
    | local_ dest ctx l =>
      cases l with
      | interrupt => exact absurd h h0
      | message src msg presigs =>
        simp only [nextNode1] at h
        split_ifs at h with hc
        · obtain ⟨rfl, -, hprop⟩ := hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨ctx, src, msg, presigs, rfl, hprop⟩
        · exact absurd h h0

theorem lock_justified (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (id : NodeID) (node : Node) (v ts : ByteArray)
    (h0 : node.locked ≠ some (v, ts))
    (h : (nextNode crypto st tr id node).locked = some (v, ts)) :
    ∃ (ctx : LBAPI.Context) (src : NodeID) (msg : Async.Network.Message)
      (presigs : List (Async.Network.LazySignature × Nonce)),
      tr.base = .local_ id ctx (.message src msg presigs) ∧
      Lockable crypto st (v, ByteArray.empty) := by
  unfold nextNode at h
  have h0' : (nextNode1 st tr id node).locked ≠ some (v, ts) := by
    rw [nextNode1_locked]; exact h0
  generalize nextNode1 st tr id node = node1 at h h0'
  obtain ⟨base, abs⟩ := tr
  obtain ⟨abs1, abs2⟩ := abs
  cases abs2 with
  | noop => exact absurd h h0'
  | propose v' p' => exact absurd h h0'
  | notify => exact absurd h h0'
  | certify v' p' =>
    cases base with
    | global g => exact absurd h h0'
    | local_ dest ctx l =>
      simp only [nextNode2] at h
      split_ifs at h <;> exact absurd h h0'
  | echo v' p' =>
    cases base with
    | global g => exact absurd h h0'
    | local_ dest ctx l =>
      cases l with
      | interrupt => exact absurd h h0'
      | message src msg presigs =>
        simp only [nextNode2] at h
        split_ifs at h with hc
        · obtain ⟨rfl, -, hl⟩ := hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨ctx, src, msg, presigs, rfl, hl⟩
        · exact absurd h h0'

theorem nextNodes_getElem? (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (i : Nat) :
    (ProofBuilder.nextNodes (nextNode crypto) st tr)[i]? =
      st.nodes[i]?.map (Option.map (nextNode crypto st tr i)) := by
  by_cases hi : i < st.nodes.length
  · rw [List.getElem?_eq_getElem (by simpa [ProofBuilder.nextNodes] using hi),
      List.getElem?_eq_getElem hi]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Option.map_some]
    split <;> simp_all
  · rw [List.getElem?_eq_none (by simpa [ProofBuilder.nextNodes] using hi),
      List.getElem?_eq_none (by simpa using hi)]
    rfl

theorem next_nodes_getElem? (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (i : Nat) :
    (ProofBuilder.next nextExtra (nextNode crypto) st tr).nodes[i]? =
      st.nodes[i]?.map (Option.map (nextNode crypto st tr i)) ∨
    (ProofBuilder.next nextExtra (nextNode crypto) st tr).nodes = st.nodes := by
  unfold ProofBuilder.next
  split
  · split
    right; rfl
  · left; exact nextNodes_getElem? crypto st tr i

theorem next_nodes_length (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) :
    (ProofBuilder.next nextExtra (nextNode crypto) st tr).nodes.length =
      st.nodes.length := by
  unfold ProofBuilder.next
  split
  · split; rfl
  · simp [ProofBuilder.nextNodes]

theorem nextExtra_sender (st : State) (tr : Transition Nonce) :
    (nextExtra st tr).sender = st.extra.sender := by
  unfold nextExtra
  split
  · split
    · split_ifs <;> rfl
    · rfl
  · split
    · split_ifs <;> rfl
    · rfl
  · rfl

theorem next_sender (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) :
    (ProofBuilder.next nextExtra (nextNode crypto) st tr).extra.sender =
      st.extra.sender := by
  unfold ProofBuilder.next
  split
  · split; rfl
  · exact nextExtra_sender st tr

theorem nextExtra_proposal_mono (st : State) (tr : Transition Nonce)
    (v : ByteArray) (h : st.extra.proposal = some v) :
    (nextExtra st tr).proposal = some v := by
  unfold nextExtra
  split
  · split
    · split_ifs with hc
      · rw [hc.2.2] at h; exact absurd h (by simp)
      · exact h
    · exact h
  · split
    · split_ifs with hc
      · rw [hc.2.1] at h; exact absurd h (by simp)
      · exact h
    · exact h
  · exact h

theorem nextExtra_interrupt (st : State) (dest : NodeID) (ctx : LBAPI.Context)
    (abs : ExtraTransition) (v : ByteArray) (hd : dest = st.extra.sender)
    (hh : HonestSender st) (hp : st.extra.proposal = none)
    (hin : ctx.propose () = some v) :
    (nextExtra st ({ base := .local_ dest ctx .interrupt, abs := abs } :
      Transition Nonce)).proposal = some v := by
  simp only [nextExtra, hin, hd, hh, hp, and_self, ↓reduceIte]

theorem proposal_of_input (crypto : Cryptosystem Nonce) (st : State)
    (dest : NodeID) (ctx : LBAPI.Context) (abs : ExtraTransition)
    (v : ByteArray) (hd : dest = st.extra.sender) (hh : HonestSender st)
    (hp : st.extra.proposal = none) (hin : ctx.propose () = some v) :
    (ProofBuilder.next nextExtra (nextNode crypto) st
      ({ base := .local_ dest ctx .interrupt, abs := abs } :
        Transition Nonce)).extra.proposal = some v :=
  nextExtra_interrupt (Nonce := Nonce) st dest ctx abs v hd hh hp hin

theorem next_proposal_mono (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (v : ByteArray) (h : st.extra.proposal = some v) :
    (ProofBuilder.next nextExtra (nextNode crypto) st tr).extra.proposal =
      some v := by
  unfold ProofBuilder.next
  split
  · split; exact h
  · exact nextExtra_proposal_mono st tr v h

theorem honest_next (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (id : NodeID) :
    (∃ s, HonestNode (ProofBuilder.next nextExtra (nextNode crypto) st tr).nodes
        id s) ↔ ∃ s, HonestNode st.nodes id s := by
  rcases next_nodes_getElem? crypto st tr id with h | h
  · constructor
    · rintro ⟨s, hs⟩
      unfold HonestNode at hs
      rw [h] at hs
      cases ho : st.nodes[id]? with
      | none => simp [ho] at hs
      | some o =>
        cases o with
        | none => simp [ho] at hs
        | some n => exact ⟨n, ho⟩
    · rintro ⟨s, hs⟩
      refine ⟨nextNode crypto st tr id s, ?_⟩
      unfold HonestNode at hs ⊢
      rw [h, hs]
      rfl
  · rw [h]

theorem honestSender_next (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) :
    HonestSender (ProofBuilder.next nextExtra (nextNode crypto) st tr) ↔
      HonestSender st := by
  unfold HonestSender
  rw [next_sender]
  exact honest_next crypto st tr _

theorem dishonest_next (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) :
    dishonest (ProofBuilder.next nextExtra (nextNode crypto) st tr) =
      dishonest st := by
  ext i
  simp only [dishonest, Finset.mem_filter, Finset.mem_range, next_nodes_length]
  rcases next_nodes_getElem? crypto st tr i with h | h
  · rw [h]
    constructor
    · rintro ⟨hi, hd⟩
      refine ⟨hi, ?_⟩
      cases ho : st.nodes[i]? with
      | none => simp [ho] at hd
      | some o => cases o <;> simp [ho] at hd ⊢
    · rintro ⟨hi, hd⟩
      exact ⟨hi, by simp [hd]⟩
  · rw [h]

theorem echoers1_next (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (vp : Value) : echoers1 st vp ⊆
      echoers1 (ProofBuilder.next nextExtra (nextNode crypto) st tr) vp := by
  intro i
  simp only [echoers1, Finset.mem_filter, Finset.mem_range, next_nodes_length]
  rintro ⟨hi, n, hn, he⟩
  refine ⟨hi, ?_⟩
  rcases next_nodes_getElem? crypto st tr i with h | h
  · refine ⟨nextNode crypto st tr i n, ?_, nextNode_echoed1_mono _ _ _ _ _ _ he⟩
    unfold HonestNode at hn ⊢
    rw [h, hn]
    rfl
  · rw [h]
    exact ⟨n, hn, he⟩

theorem lockers_next (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (vt : Value) : lockers st vt ⊆
      lockers (ProofBuilder.next nextExtra (nextNode crypto) st tr) vt := by
  intro i
  simp only [lockers, Finset.mem_filter, Finset.mem_range, next_nodes_length]
  rintro ⟨hi, n, hn, he⟩
  refine ⟨hi, ?_⟩
  rcases next_nodes_getElem? crypto st tr i with h | h
  · refine ⟨nextNode crypto st tr i n, ?_, nextNode_locked_mono _ _ _ _ _ _ he⟩
    unfold HonestNode at hn ⊢
    rw [h, hn]
    rfl
  · rw [h]
    exact ⟨n, hn, he⟩

theorem lockable_next (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (vp : Value) (h : Lockable crypto st vp) :
    Lockable crypto (ProofBuilder.next nextExtra (nextNode crypto) st tr)
      vp := by
  unfold Lockable at h ⊢
  rw [dishonest_next]
  exact le_trans h
    (Nat.add_le_add_right (Finset.card_le_card (echoers1_next crypto st tr vp))
      _)

theorem deliverable_next (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (vt : Value) (h : Deliverable crypto st vt) :
    Deliverable crypto (ProofBuilder.next nextExtra (nextNode crypto) st tr)
      vt := by
  unfold Deliverable at h ⊢
  rw [dishonest_next]
  exact le_trans h
    (Nat.add_le_add_right (Finset.card_le_card (lockers_next crypto st tr vt))
      _)

theorem dishonest_card_le (st : State) :
    (dishonest st).card ≤ st.nodes.length := by
  have := Finset.card_le_card (Finset.filter_subset _ _ :
    dishonest st ⊆ Finset.range st.nodes.length)
  rwa [Finset.card_range] at this

theorem echoers1_disjoint (st : State) (vp vp' : Value) (hne : vp ≠ vp') :
    Disjoint (echoers1 st vp) (echoers1 st vp') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [echoers1, Finset.mem_filter] at hi hi'
  obtain ⟨-, n, hn, he⟩ := hi
  obtain ⟨-, n', hn', he'⟩ := hi'
  obtain rfl := HonestNode.unique hn hn'
  rw [he] at he'
  exact hne (Option.some.inj he')

theorem echoers1_disjoint_dishonest (st : State) (vp : Value) :
    Disjoint (echoers1 st vp) (dishonest st) := by
  rw [Finset.disjoint_left]
  intro i hi hd
  simp only [echoers1, dishonest, Finset.mem_filter] at hi hd
  obtain ⟨-, n, hn, -⟩ := hi
  unfold HonestNode at hn
  rw [hd.2] at hn
  simp at hn

theorem lockers_disjoint (st : State) (vt vt' : Value) (hne : vt ≠ vt') :
    Disjoint (lockers st vt) (lockers st vt') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [lockers, Finset.mem_filter] at hi hi'
  obtain ⟨-, n, hn, he⟩ := hi
  obtain ⟨-, n', hn', he'⟩ := hi'
  obtain rfl := HonestNode.unique hn hn'
  rw [he] at he'
  exact hne (Option.some.inj he')

theorem lockers_disjoint_dishonest (st : State) (vt : Value) :
    Disjoint (lockers st vt) (dishonest st) := by
  rw [Finset.disjoint_left]
  intro i hi hd
  simp only [lockers, dishonest, Finset.mem_filter] at hi hd
  obtain ⟨-, n, hn, -⟩ := hi
  unfold HonestNode at hn
  rw [hd.2] at hn
  simp at hn

theorem card_three_le (st : State) (A B : Finset NodeID)
    (hA : A ⊆ Finset.range st.nodes.length)
    (hB : B ⊆ Finset.range st.nodes.length) (hAB : Disjoint A B)
    (hAd : Disjoint A (dishonest st)) (hBd : Disjoint B (dishonest st)) :
    A.card + B.card + (dishonest st).card ≤ st.nodes.length := by
  have hdD : Disjoint (A ∪ B) (dishonest st) := by
    rw [Finset.disjoint_union_left]
    exact ⟨hAd, hBd⟩
  have hsub : A ∪ B ∪ dishonest st ⊆ Finset.range st.nodes.length := by
    intro i
    simp only [dishonest, Finset.mem_union, Finset.mem_filter]
    rintro ((hi | hi) | hi)
    · exact hA hi
    · exact hB hi
    · exact hi.1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdD, Finset.card_union_of_disjoint hAB,
    Finset.card_range] at hcard
  exact hcard

theorem lock_uniqueness (crypto : Cryptosystem Nonce) (st : State)
    (vp vp' : Value)
    (hq : st.nodes.length + (dishonest st).card < 2 * crypto.threshold)
    (h : Lockable crypto st vp) (h' : Lockable crypto st vp') : vp = vp' := by
  by_contra hne
  have hcard : (echoers1 st vp).card + (echoers1 st vp').card +
      (dishonest st).card ≤ st.nodes.length :=
    card_three_le st _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (echoers1_disjoint st vp vp' hne) (echoers1_disjoint_dishonest st vp)
      (echoers1_disjoint_dishonest st vp')
  unfold Lockable at h h'
  omega

theorem uniqueness (crypto : Cryptosystem Nonce) (st : State) (vt vt' : Value)
    (hq : st.nodes.length + (dishonest st).card < 2 * crypto.threshold)
    (h : Deliverable crypto st vt) (h' : Deliverable crypto st vt') :
    vt = vt' := by
  by_contra hne
  have hcard : (lockers st vt).card + (lockers st vt').card +
      (dishonest st).card ≤ st.nodes.length :=
    card_three_le st _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (lockers_disjoint st vt vt' hne) (lockers_disjoint_dishonest st vt)
      (lockers_disjoint_dishonest st vt')
  unfold Deliverable at h h'
  omega

theorem weak_availability (crypto : Cryptosystem Nonce) (st : State)
    (vt : Value) (h : Deliverable crypto st vt) :
    crypto.threshold - (dishonest st).card ≤ (lockers st vt).card := by
  unfold Deliverable at h
  omega

def CertsDeliverable (crypto : Cryptosystem Nonce) (st : State) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode st.nodes id node →
    ∀ vt, node.cert = some vt → Deliverable crypto st vt

def LocksLockable (crypto : Cryptosystem Nonce) (st : State) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode st.nodes id node →
    ∀ v ts, node.locked = some (v, ts) → Lockable crypto st (v, ByteArray.empty)

def Echoed1Proposal (st : State) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode st.nodes id node →
    ∀ v p, node.echoed1 = some (v, p) → HonestSender st →
      st.extra.proposal = some v

theorem certsDeliverable_init (crypto : Cryptosystem Nonce) (st : State)
    (h : Init st) : CertsDeliverable crypto st := by
  intro id node hn vt hc
  rw [h.1 id node hn] at hc
  simp at hc

theorem locksLockable_init (crypto : Cryptosystem Nonce) (st : State)
    (h : Init st) : LocksLockable crypto st := by
  intro id node hn v ts hl
  rw [h.1 id node hn] at hl
  simp at hl

theorem echoed1Proposal_init (st : State) (h : Init st) :
    Echoed1Proposal st := by
  intro id node hn v p he
  rw [h.1 id node hn] at he
  simp at he

theorem honestNode_next (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (id : Nat) (node : Node)
    (hn : HonestNode (ProofBuilder.next nextExtra (nextNode crypto) st tr).nodes
      id node) :
    (∃ n0, HonestNode st.nodes id n0 ∧ node = nextNode crypto st tr id n0) ∨
      HonestNode st.nodes id node := by
  rcases next_nodes_getElem? crypto st tr id with hg | hg
  · unfold HonestNode at hn
    rw [hg] at hn
    cases ho : st.nodes[id]? with
    | none => simp [ho] at hn
    | some o =>
      cases o with
      | none => simp [ho] at hn
      | some n0 =>
        simp only [ho, Option.map_some, Option.some.injEq] at hn
        exact Or.inl ⟨n0, ho, hn.symm⟩
  · unfold HonestNode at hn ⊢
    rw [hg] at hn
    exact Or.inr hn

theorem certsDeliverable_next (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (h : CertsDeliverable crypto st) :
    CertsDeliverable crypto
      (ProofBuilder.next nextExtra (nextNode crypto) st tr) := by
  intro id node hn vt hc
  apply deliverable_next
  rcases honestNode_next crypto st tr id node hn with ⟨n0, hn0, rfl⟩ | hn0
  · by_cases h0 : n0.cert = some vt
    · exact h id n0 hn0 vt h0
    · unfold nextNode at hc
      have h0' : (nextNode1 st tr id n0).cert ≠ some vt := by
        rw [nextNode1_cert]; exact h0
      clear h0
      generalize nextNode1 st tr id n0 = n1 at hc h0'
      rename' h0' => h0
      unfold nextNode2 at hc
      split at hc
      · split at hc
        · split_ifs at hc <;> exact absurd hc h0
        · exact absurd hc h0
      · split at hc
        · split_ifs at hc with hcnd
          · obtain ⟨-, -, hd⟩ := hcnd
            simp only at hc
            rw [← Option.some.inj hc]
            exact hd
          · exact absurd hc h0
        · exact absurd hc h0
      · exact absurd hc h0
  · exact h id node hn0 vt hc

theorem locksLockable_next (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (h : LocksLockable crypto st) : LocksLockable crypto
      (ProofBuilder.next nextExtra (nextNode crypto) st tr) := by
  intro id node hn v ts hl
  apply lockable_next
  rcases honestNode_next crypto st tr id node hn with ⟨n0, hn0, rfl⟩ | hn0
  · by_cases h0 : n0.locked = some (v, ts)
    · exact h id n0 hn0 v ts h0
    · obtain ⟨-, -, -, -, -, hlk⟩ :=
          lock_justified crypto st tr id n0 v ts h0 hl
      exact hlk
  · exact h id node hn0 v ts hl

theorem echoed1Proposal_next (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (h : Echoed1Proposal st) :
    Echoed1Proposal (ProofBuilder.next nextExtra (nextNode crypto) st tr) := by
  intro id node hn v p he hs
  rw [honestSender_next] at hs
  apply next_proposal_mono
  rcases honestNode_next crypto st tr id node hn with ⟨n0, hn0, rfl⟩ | hn0
  · by_cases h0 : n0.echoed1 = some (v, p)
    · exact h id n0 hn0 v p h0 hs
    · obtain ⟨-, -, -, -, -, hprop⟩ :=
        external_validity crypto st tr id n0 v p h0 he
      exact hprop hs
  · exact h id node hn0 v p he hs

theorem certs_unique (crypto : Cryptosystem Nonce) (st : State)
    (hq : st.nodes.length + (dishonest st).card < 2 * crypto.threshold)
    (hI : CertsDeliverable crypto st) (id id' : Nat) (node node' : Node)
    (hn : HonestNode st.nodes id node) (hn' : HonestNode st.nodes id' node')
    (vt vt' : Value) (hc : node.cert = some vt) (hc' : node'.cert = some vt') :
    vt = vt' :=
  uniqueness crypto st vt vt' hq (hI id node hn vt hc)
    (hI id' node' hn' vt' hc')

theorem external_validity_lockable (crypto : Cryptosystem Nonce) (st : State)
    (hI : Echoed1Proposal st) (hs : HonestSender st)
    (hd : (dishonest st).card < crypto.threshold) (v p : ByteArray)
    (h : Lockable crypto st (v, p)) : st.extra.proposal = some v := by
  unfold Lockable at h
  have hpos : 0 < (echoers1 st (v, p)).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
  simp only [echoers1, Finset.mem_filter] at hi
  obtain ⟨-, n, hn, he⟩ := hi
  exact hI i n hn v p he hs

theorem unique_lock_availability (crypto : Cryptosystem Nonce) (st : State)
    (hq : st.nodes.length + (dishonest st).card < 2 * crypto.threshold)
    (hI : LocksLockable crypto st) (v ts : ByteArray)
    (h : Deliverable crypto st (v, ts)) :
    (∀ v' p', Lockable crypto st (v', p') → v' = v) ∧
      crypto.threshold - (dishonest st).card ≤ (lockers st (v, ts)).card := by
  refine ⟨fun v' p' hl => ?_, weak_availability crypto st (v, ts) h⟩
  have hd := dishonest_card_le st
  have hpos : 0 < (lockers st (v, ts)).card := by
    unfold Deliverable at h
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
  simp only [lockers, Finset.mem_filter] at hi
  obtain ⟨-, n, hn, hlk⟩ := hi
  have hv := hI i n hn v ts hlk
  exact (Prod.mk.inj (lock_uniqueness crypto st _ _ hq hl hv)).1

theorem nextNode_global (crypto : Cryptosystem Nonce) (st : State)
    (g : Network.GlobalTransition) (a : ExtraTransition) (id : NodeID)
    (node : Node) :
    nextNode crypto st { base := .global g, abs := a } id node = node := by
  obtain ⟨a1, a2⟩ := a
  cases a1 <;> cases a2 <;> rfl

theorem honest_set_next (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) :
    honest (ProofBuilder.next nextExtra (nextNode crypto) st tr) =
      honest st := by
  ext i
  simp only [honest, Finset.mem_filter, Finset.mem_range, next_nodes_length]
  rw [honest_next]

theorem honestNode_next_of (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (id : NodeID) (n0 : Node)
    (h : HonestNode st.nodes id n0) :
    HonestNode (ProofBuilder.next nextExtra (nextNode crypto) st tr).nodes id
        (nextNode crypto st tr id n0) ∨
      (ProofBuilder.next nextExtra (nextNode crypto) st tr).nodes =
        st.nodes := by
  rcases next_nodes_getElem? crypto st tr id with hg | hg
  · left
    unfold HonestNode at h ⊢
    rw [hg, h]
    rfl
  · right; exact hg

def HoldsCert (st : State) : Prop :=
  ∃ s, HonestNode st.nodes st.extra.sender s ∧ s.cert.isSome

theorem holdsCert_of_certifies (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (h : Certifies crypto st tr) :
    HoldsCert (ProofBuilder.next nextExtra (nextNode crypto) st tr) := by
  obtain ⟨s, hs, hc⟩ := h
  unfold HoldsCert
  rw [next_sender]
  rcases honestNode_next_of crypto st tr st.extra.sender s hs with h' | h'
  · exact ⟨_, h', hc⟩
  · rw [h']
    refine ⟨s, hs, ?_⟩
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => rw [nextNode_global] at hc; exact hc
    | local_ dest ctx l =>
      have hl := nextNodes_getElem? crypto st ⟨.local_ dest ctx l, abs⟩
        st.extra.sender
      have hn' : (ProofBuilder.next nextExtra (nextNode crypto) st
          ⟨.local_ dest ctx l, abs⟩).nodes =
          ProofBuilder.nextNodes (nextNode crypto) st
            ⟨.local_ dest ctx l, abs⟩ := rfl
      rw [← hn', h', hs] at hl
      simp only [Option.map_some, Option.some.injEq] at hl
      rw [← hl] at hc
      exact hc

theorem certifyEnabled_next (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition Nonce) (h : CertifyEnabled crypto st)
    (hno : ¬ HoldsCert (ProofBuilder.next nextExtra (nextNode crypto) st tr)) :
    CertifyEnabled crypto (ProofBuilder.next nextExtra (nextNode crypto) st tr)
    := by
  obtain ⟨ht, hp, s, hs, -⟩ := h
  refine ⟨by rw [honest_set_next]; exact ht, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hp
    rw [next_proposal_mono crypto st tr v hv]
    rfl
  · rw [next_sender]
    rcases honestNode_next_of crypto st tr st.extra.sender s hs with h' | h'
    · refine ⟨_, h', ?_⟩
      by_contra hc
      apply hno
      unfold HoldsCert
      rw [next_sender]
      exact ⟨_, h', Option.ne_none_iff_isSome.1 hc⟩
    · rw [h']
      refine ⟨s, hs, ?_⟩
      by_contra hc
      apply hno
      unfold HoldsCert
      rw [next_sender, h']
      exact ⟨s, hs, Option.ne_none_iff_isSome.1 hc⟩

theorem termination (crypto : Cryptosystem Nonce)
    (σ : Nat → State × Transition Nonce) (hnext : ∀ k, (σ (k + 1)).1 =
      ProofBuilder.next nextExtra (nextNode crypto) (σ k).1 (σ k).2)
    (hfair : ∀ k, ∃ j, Fair crypto .certifyF (σ (k + j)).1 (σ (k + j)).2)
    (k : Nat) (h : CertifyEnabled crypto (σ k).1) :
    ∃ j, k ≤ j ∧ HoldsCert (σ j).1 := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hen : ∀ m, CertifyEnabled crypto (σ (k + m)).1 := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih =>
      rw [show k + (m + 1) = (k + m) + 1 by omega, hnext]
      refine certifyEnabled_next crypto _ _ ih ?_
      rw [← hnext]
      exact hno _ (by omega)
  obtain ⟨j, hf⟩ := hfair k
  apply hno (k + j + 1) (by omega)
  rw [hnext]
  exact holdsCert_of_certifies crypto _ _ (hf (hen j))

theorem termination_temporal (crypto : Cryptosystem Nonce) {Message : Type}
    (codec : Codec.Bytes Message) (init : State → Prop)
    (trace : Trace.T (State × Transition Nonce))
    (hnext : BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (ProofBuilder.abstractSpec init nextExtra
        (nextNode crypto) (Fair crypto) codec)) .next) trace)
    (hfair : BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (ProofBuilder.abstractSpec init nextExtra
        (nextNode crypto) (Fair crypto) codec))
      (.fair (.extraF .certifyF))) trace)
    (k : Nat) (h : CertifyEnabled crypto (Trace.at_ trace k).1) :
    ∃ j, k ≤ j ∧ HoldsCert (Trace.at_ trace j).1 := by
  refine termination crypto (fun k => Trace.at_ trace k) ?_ ?_ k h
  · intro m
    have := hnext m
    simpa [Spec.temporalInterpretation, BaseTemporal.Property,
      Spec.TemporalNext,
      Function_.arity1, Trace.at_, Trace.shift, SimpleSpec.embed,
      ProofBuilder.abstractSpec, Nat.add_assoc] using this
  · intro m
    obtain ⟨j, hj⟩ := hfair m
    refine ⟨j, ?_⟩
    simpa [Spec.temporalInterpretation, BaseTemporal.Property,
      Spec.TemporalFair,
      Function_.arity1, Function.uncurry_def, Trace.at_, Trace.shift,
      SimpleSpec.embed, ProofBuilder.abstractSpec, ProofBuilder.Fair,
      Nat.add_assoc] using hj

end Async.AbstractLB
