import PB.Spec
import Framework.HonestNodeProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.AbstractPB

variable {C Nonce : Type}

theorem nextNode_echoed_mono (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) (id : NodeID) (node : Node)
    (vp : Value) (h : node.echoed = some vp) :
    (nextNode rd crypto st tr id node).echoed = some vp := by
  unfold nextNode
  split
  · split
    · split_ifs with hc
      · rw [hc.2.1] at h; exact absurd h (by simp)
      · exact h
    · exact h
  · split
    · split_ifs <;> exact h
    · exact h
  · split
    · split_ifs <;> exact h
    · exact h
  · exact h

theorem nextNode_cert_mono (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) (id : NodeID) (node : Node)
    (vp : Value) (h : node.cert = some vp) :
    (nextNode rd crypto st tr id node).cert = some vp := by
  unfold nextNode
  split
  · split
    · split_ifs <;> exact h
    · exact h
  · split
    · split_ifs with hc
      · rw [hc.2.1] at h; exact absurd h (by simp)
      · exact h
    · exact h
  · split
    · split_ifs <;> exact h
    · exact h
  · exact h

theorem nextNode_notified_mono (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) (id : NodeID) (node : Node)
    (h : node.notified = true) :
    (nextNode rd crypto st tr id node).notified = true := by
  unfold nextNode
  split
  · split
    · split_ifs <;> exact h
    · exact h
  · split
    · split_ifs <;> exact h
    · exact h
  · split
    · split_ifs <;> first | rfl | exact h
    · exact h
  · exact h

theorem nextNode_global (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (g : Network.GlobalTransition) (a : ExtraTransition)
    (id : NodeID) (node : Node) :
    nextNode rd crypto st { base := .global g, abs := a } id node = node := by
  cases a <;> rfl

theorem external_validity (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) (id : NodeID) (node : Node)
    (v p : ByteArray) (h0 : node.echoed ≠ some (v, p))
    (h : (nextNode rd crypto st tr id node).echoed = some (v, p)) :
    ∃ (ctx : C) (src : NodeID) (msg : Async.Network.Message)
      (presigs : List (Async.Network.LazySignature × Nonce)),
      tr.base = .local_ id ctx (.message src msg presigs) ∧
        rd.ev ctx v p = true ∧
        (HonestSender st → st.extra.proposal = some (v, p)) := by
  obtain ⟨base, abs⟩ := tr
  cases abs with
  | noop => exact absurd h h0
  | propose v' p' => exact absurd h h0
  | echo v' p' =>
    cases base with
    | global g => exact absurd h h0
    | local_ dest ctx l =>
      cases l with
      | interrupt => exact absurd h h0
      | message src msg presigs =>
        simp only [nextNode] at h
        split_ifs at h with hc
        · obtain ⟨rfl, -, hev, hprop⟩ := hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨ctx, src, msg, presigs, rfl, hev, hprop⟩
        · exact absurd h h0
  | certify v' p' =>
    cases base with
    | global g => exact absurd h h0
    | local_ dest ctx l =>
      simp only [nextNode] at h
      split_ifs at h <;> exact absurd h h0
  | notify =>
    cases base with
    | global g => exact absurd h h0
    | local_ dest ctx l =>
      cases l with
      | interrupt => exact absurd h h0
      | message src msg presigs =>
        simp only [nextNode] at h
        split_ifs at h <;> exact absurd h h0

theorem nextNodes_getElem? (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) (i : Nat) :
    (ProofBuilder.nextNodes (nextNode rd crypto) st tr)[i]? =
      st.nodes[i]?.map (Option.map (nextNode rd crypto st tr i)) := by
  by_cases hi : i < st.nodes.length
  · rw [List.getElem?_eq_getElem (by simpa [ProofBuilder.nextNodes] using hi),
      List.getElem?_eq_getElem hi]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Option.map_some]
    split <;> simp_all
  · rw [List.getElem?_eq_none (by simpa [ProofBuilder.nextNodes] using hi),
      List.getElem?_eq_none (by simpa using hi)]
    rfl

noncomputable abbrev next (rd : Reader C)
    (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition C Nonce) : State :=
  ProofBuilder.next (nextExtra rd) (nextNode rd crypto) st tr

theorem next_nodes_getElem? (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) (i : Nat) :
    (next rd crypto st tr).nodes[i]? =
      st.nodes[i]?.map (Option.map (nextNode rd crypto st tr i)) ∨
    (next rd crypto st tr).nodes = st.nodes := by
  unfold next ProofBuilder.next
  split
  · split
    right; rfl
  · left; exact nextNodes_getElem? rd crypto st tr i

theorem next_nodes_length (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) :
    (next rd crypto st tr).nodes.length = st.nodes.length := by
  unfold next ProofBuilder.next
  split
  · split; rfl
  · simp [ProofBuilder.nextNodes]

theorem dishonest_next (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) :
    dishonest (next rd crypto st tr) = dishonest st := by
  ext i
  simp only [dishonest, Finset.mem_filter, Finset.mem_range, next_nodes_length]
  rcases next_nodes_getElem? rd crypto st tr i with h | h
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

theorem honest_next (rd : Reader C) (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition C Nonce) : honest (next rd crypto st tr) = honest st := by
  ext i
  simp only [honest, Finset.mem_filter, Finset.mem_range, next_nodes_length]
  rcases next_nodes_getElem? rd crypto st tr i with h | h
  · simp only [HonestNode, h]
    constructor
    · rintro ⟨hi, n, hn⟩
      refine ⟨hi, ?_⟩
      cases ho : st.nodes[i]? with
      | none => simp [ho] at hn
      | some o => cases o <;> simp [ho] at hn ⊢
    · rintro ⟨hi, n, hn⟩
      exact ⟨hi, nextNode rd crypto st tr i n, by rw [hn]; rfl⟩
  · rw [h]

theorem honest_card_add_dishonest_card (st : State) :
    (honest st).card + (dishonest st).card = st.nodes.length := by
  have hd : Disjoint (honest st) (dishonest st) := by
    rw [Finset.disjoint_left]
    intro i hi hd
    simp only [honest, dishonest, Finset.mem_filter] at hi hd
    obtain ⟨-, n, hn⟩ := hi
    unfold HonestNode at hn
    rw [hd.2] at hn
    simp at hn
  have hu : honest st ∪ dishonest st = Finset.range st.nodes.length := by
    ext i
    simp only [honest, dishonest, Finset.mem_union, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hi
      cases ho : st.nodes[i]? with
      | none => rw [List.getElem?_eq_getElem hi] at ho; cases ho
      | some o =>
        cases o with
        | none => exact Or.inr ⟨hi, rfl⟩
        | some n => exact Or.inl ⟨hi, n, ho⟩
  rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_range]

theorem echoers_next (rd : Reader C) (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition C Nonce) (vp : Value) :
    echoers st vp ⊆ echoers (next rd crypto st tr) vp := by
  intro i
  simp only [echoers, Finset.mem_filter, Finset.mem_range, next_nodes_length]
  rintro ⟨hi, n, hn, he⟩
  refine ⟨hi, ?_⟩
  rcases next_nodes_getElem? rd crypto st tr i with h | h
  · refine ⟨nextNode rd crypto st tr i n, ?_,
      nextNode_echoed_mono _ _ _ _ _ _ _ he⟩
    unfold HonestNode at hn ⊢
    rw [h, hn]
    rfl
  · rw [h]
    exact ⟨n, hn, he⟩

theorem certifiable_next (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) (vp : Value)
    (h : Certifiable crypto st vp) :
    Certifiable crypto (next rd crypto st tr) vp := by
  unfold Certifiable at h ⊢
  rw [dishonest_next]
  exact le_trans h
    (Nat.add_le_add_right
      (Finset.card_le_card (echoers_next rd crypto st tr vp)) _)

theorem nextExtra_sender (rd : Reader C) (st : State)
    (tr : Transition C Nonce) :
    (nextExtra rd st tr).sender = st.extra.sender := by
  unfold nextExtra
  split
  · split
    · split_ifs <;> rfl
    · rfl
  · rfl

theorem next_sender (rd : Reader C) (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition C Nonce) :
    (next rd crypto st tr).extra.sender = st.extra.sender := by
  unfold next ProofBuilder.next
  split
  · split; rfl
  · exact nextExtra_sender rd st tr

theorem nextExtra_proposal_mono (rd : Reader C) (st : State)
    (tr : Transition C Nonce) (vp : Value) (h : st.extra.proposal = some vp) :
    (nextExtra rd st tr).proposal = some vp := by
  unfold nextExtra
  split
  · split
    · split_ifs with hc
      · rw [hc.2.2] at h; exact absurd h (by simp)
      · exact h
    · exact h
  · exact h

theorem next_proposal_mono (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) (vp : Value)
    (h : st.extra.proposal = some vp) :
    (next rd crypto st tr).extra.proposal = some vp := by
  unfold next ProofBuilder.next
  split
  · split; exact h
  · exact nextExtra_proposal_mono rd st tr vp h

theorem honestNode_next (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) (id : NodeID) (node : Node)
    (h : HonestNode (next rd crypto st tr).nodes id node) :
    ∃ n0, HonestNode st.nodes id n0 ∧
      (node = nextNode rd crypto st tr id n0 ∨ node = n0) := by
  rcases next_nodes_getElem? rd crypto st tr id with hg | hg
  · unfold HonestNode at h
    rw [hg] at h
    cases ho : st.nodes[id]? with
    | none => simp [ho] at h
    | some o =>
      cases o with
      | none => simp [ho] at h
      | some n0 =>
        simp only [ho, Option.map_some, Option.some.injEq] at h
        exact ⟨n0, ho, Or.inl h.symm⟩
  · unfold HonestNode at h
    rw [hg] at h
    exact ⟨node, h, Or.inr rfl⟩

theorem honestNode_next_of (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) (id : NodeID) (n0 : Node)
    (h : HonestNode st.nodes id n0) :
    HonestNode (next rd crypto st tr).nodes id (nextNode rd crypto st tr id n0)
      ∨ (next rd crypto st tr).nodes = st.nodes := by
  rcases next_nodes_getElem? rd crypto st tr id with hg | hg
  · left
    unfold HonestNode at h ⊢
    rw [hg, h]
    rfl
  · right; exact hg

theorem weak_availability (crypto : Cryptosystem Nonce) (st : State)
    (vp : Value) (h : Certifiable crypto st vp) :
    crypto.threshold - (dishonest st).card ≤ (echoers st vp).card := by
  unfold Certifiable at h
  omega

theorem echoers_disjoint (st : State) (vp vp' : Value) (hne : vp ≠ vp') :
    Disjoint (echoers st vp) (echoers st vp') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [echoers, Finset.mem_filter] at hi hi'
  obtain ⟨-, n, hn, he⟩ := hi
  obtain ⟨-, n', hn', he'⟩ := hi'
  obtain rfl := HonestNode.unique hn hn'
  rw [he] at he'
  exact hne (Option.some.inj he')

theorem echoers_disjoint_dishonest (st : State) (vp : Value) :
    Disjoint (echoers st vp) (dishonest st) := by
  rw [Finset.disjoint_left]
  intro i hi hd
  simp only [echoers, dishonest, Finset.mem_filter] at hi hd
  obtain ⟨-, n, hn, -⟩ := hi
  unfold HonestNode at hn
  rw [hd.2] at hn
  simp at hn

theorem uniqueness (crypto : Cryptosystem Nonce) (st : State) (vp vp' : Value)
    (hq : st.nodes.length + (dishonest st).card < 2 * crypto.threshold)
    (h : Certifiable crypto st vp) (h' : Certifiable crypto st vp') :
    vp = vp' := by
  by_contra hne
  have hd := echoers_disjoint st vp vp' hne
  have hdD : Disjoint (echoers st vp ∪ echoers st vp') (dishonest st) := by
    rw [Finset.disjoint_union_left]
    exact ⟨echoers_disjoint_dishonest st vp, echoers_disjoint_dishonest st vp'⟩
  have hsub : echoers st vp ∪ echoers st vp' ∪ dishonest st ⊆
      Finset.range st.nodes.length := by
    intro i
    simp only [echoers, dishonest, Finset.mem_union, Finset.mem_filter]
    rintro ((hi | hi) | hi) <;> exact hi.1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdD, Finset.card_union_of_disjoint hd,
    Finset.card_range] at hcard
  unfold Certifiable at h h'
  omega

def CertsCertifiable (crypto : Cryptosystem Nonce) (st : State) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode st.nodes id node →
    ∀ vp, node.cert = some vp → Certifiable crypto st vp

theorem certsCertifiable_init (crypto : Cryptosystem Nonce) (st : State)
    (h : Init st) : CertsCertifiable crypto st := by
  intro id node hn vp hc
  rw [h.1 id node hn] at hc
  simp at hc

theorem nextNode_cert (rd : Reader C) (crypto : Cryptosystem Nonce) (st : State)
    (tr : Transition C Nonce) (id : NodeID) (n0 : Node) (vp : Value)
    (hc : (nextNode rd crypto st tr id n0).cert = some vp) :
    n0.cert = some vp ∨ Certifiable crypto st vp := by
  by_cases h0 : n0.cert = some vp
  · exact Or.inl h0
  · right
    unfold nextNode at hc
    split at hc
    · split at hc
      · split_ifs at hc <;> exact absurd hc h0
      · exact absurd hc h0
    · split at hc
      · split_ifs at hc with hcnd
        · obtain ⟨-, -, hcert, -⟩ := hcnd
          simp only at hc
          rw [← Option.some.inj hc]
          exact hcert
        · exact absurd hc h0
      · exact absurd hc h0
    · split at hc
      · split_ifs at hc <;> exact absurd hc h0
      · exact absurd hc h0
    · exact absurd hc h0

theorem nextNode_cert_proposal (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) (id : NodeID) (n0 : Node)
    (vp : Value) (h0 : n0.cert ≠ some vp)
    (hc : (nextNode rd crypto st tr id n0).cert = some vp)
    (hs : HonestSender st) : st.extra.proposal = some vp := by
  unfold nextNode at hc
  split at hc
  · split at hc
    · split_ifs at hc <;> exact absurd hc h0
    · exact absurd hc h0
  · split at hc
    · split_ifs at hc with hcnd
      · obtain ⟨-, -, -, hprop⟩ := hcnd
        simp only at hc
        rw [← Option.some.inj hc]
        exact hprop hs
      · exact absurd hc h0
    · exact absurd hc h0
  · split at hc
    · split_ifs at hc <;> exact absurd hc h0
    · exact absurd hc h0
  · exact absurd hc h0

def CertsProposal (st : State) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode st.nodes id node →
    ∀ vp, node.cert = some vp → HonestSender st → st.extra.proposal = some vp

theorem certsProposal_init (st : State) (h : Init st) : CertsProposal st := by
  intro id node hn vp hc
  rw [h.1 id node hn] at hc
  simp at hc

theorem honestSender_next (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce)
    (h : HonestSender (next rd crypto st tr)) : HonestSender st := by
  obtain ⟨s, hs⟩ := h
  rw [next_sender] at hs
  obtain ⟨n0, hn0, -⟩ := honestNode_next rd crypto st tr _ s hs
  exact ⟨n0, hn0⟩

theorem certsProposal_next (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) (h : CertsProposal st) :
    CertsProposal (next rd crypto st tr) := by
  intro id node hn vp hc hs
  have hs' := honestSender_next rd crypto st tr hs
  obtain ⟨n0, hn0, h1 | h1⟩ := honestNode_next rd crypto st tr id node hn
  · rw [h1] at hc
    by_cases h0 : n0.cert = some vp
    · exact next_proposal_mono rd crypto st tr vp (h id n0 hn0 vp h0 hs')
    · exact next_proposal_mono rd crypto st tr vp
        (nextNode_cert_proposal rd crypto st tr id n0 vp h0 hc hs')
  · rw [h1] at hc
    exact next_proposal_mono rd crypto st tr vp (h id n0 hn0 vp hc hs')

theorem certsCertifiable_next (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) (h : CertsCertifiable crypto st) :
    CertsCertifiable crypto (next rd crypto st tr) := by
  intro id node hn vp hc
  obtain ⟨n0, hn0, h1 | h1⟩ := honestNode_next rd crypto st tr id node hn
  · rw [h1] at hc
    rcases nextNode_cert rd crypto st tr id n0 vp hc with h0 | h0
    · exact certifiable_next rd crypto st tr vp (h id n0 hn0 vp h0)
    · exact certifiable_next rd crypto st tr vp h0
  · rw [h1] at hc
    exact certifiable_next rd crypto st tr vp (h id n0 hn0 vp hc)

theorem certs_unique (crypto : Cryptosystem Nonce) (st : State)
    (hq : st.nodes.length + (dishonest st).card < 2 * crypto.threshold)
    (hI : CertsCertifiable crypto st) (id id' : Nat) (node node' : Node)
    (hn : HonestNode st.nodes id node) (hn' : HonestNode st.nodes id' node')
    (vp vp' : Value) (hc : node.cert = some vp) (hc' : node'.cert = some vp') :
    vp = vp' :=
  uniqueness crypto st vp vp' hq (hI id node hn vp hc)
    (hI id' node' hn' vp' hc')

def HoldsCert (st : State) : Prop :=
  ∃ s, HonestNode st.nodes st.extra.sender s ∧ s.cert.isSome

theorem holdsCert_of_certifies (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) (h : Certifies rd crypto st tr) :
    HoldsCert (next rd crypto st tr) := by
  obtain ⟨s, hs, hc⟩ := h
  unfold HoldsCert
  rw [next_sender]
  rcases honestNode_next_of rd crypto st tr st.extra.sender s hs with h' | h'
  · exact ⟨_, h', hc⟩
  · rw [h']
    refine ⟨s, hs, ?_⟩
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => rw [nextNode_global] at hc; exact hc
    | local_ dest ctx l =>
      have hl := nextNodes_getElem? rd crypto st ⟨.local_ dest ctx l, abs⟩
        st.extra.sender
      have hn' : (next rd crypto st ⟨.local_ dest ctx l, abs⟩).nodes =
          ProofBuilder.nextNodes (nextNode rd crypto) st
            ⟨.local_ dest ctx l, abs⟩ := rfl
      rw [← hn', h', hs] at hl
      simp only [Option.map_some, Option.some.injEq] at hl
      rw [← hl] at hc
      exact hc

theorem certifyEnabled_next (rd : Reader C) (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition C Nonce) (h : CertifyEnabled crypto st)
    (hno : ¬ HoldsCert (next rd crypto st tr)) :
    CertifyEnabled crypto (next rd crypto st tr) := by
  obtain ⟨ht, hp, s, hs, -⟩ := h
  refine ⟨by rw [honest_next]; exact ht, ?_, ?_⟩
  · obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.1 hp
    rw [next_proposal_mono rd crypto st tr vp hvp]
    rfl
  · rw [next_sender]
    rcases honestNode_next_of rd crypto st tr st.extra.sender s hs with h' | h'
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

theorem termination (rd : Reader C) (crypto : Cryptosystem Nonce)
    (σ : Nat → State × Transition C Nonce)
    (hnext : ∀ k, (σ (k + 1)).1 = next rd crypto (σ k).1 (σ k).2)
    (hfair : ∀ k, ∃ j, Fair rd crypto .certifyF (σ (k + j)).1 (σ (k + j)).2)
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
      refine certifyEnabled_next rd crypto _ _ ih ?_
      rw [← hnext]
      exact hno _ (by omega)
  obtain ⟨j, hf⟩ := hfair k
  apply hno (k + j + 1) (by omega)
  rw [hnext]
  exact holdsCert_of_certifies rd crypto _ _ (hf (hen j))

theorem termination_temporal (rd : Reader C) (crypto : Cryptosystem Nonce)
    {Message : Type} (codec : Codec.Bytes Message) (init : State → Prop)
    (trace : Trace.T (State × Transition C Nonce))
    (hnext : BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (ProofBuilder.abstractSpec init (nextExtra rd)
        (nextNode rd crypto) (Fair rd crypto) codec)) .next) trace)
    (hfair : BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (ProofBuilder.abstractSpec init (nextExtra rd)
        (nextNode rd crypto) (Fair rd crypto) codec))
      (.fair (.extraF .certifyF))) trace)
    (k : Nat) (h : CertifyEnabled crypto (Trace.at_ trace k).1) :
    ∃ j, k ≤ j ∧ HoldsCert (Trace.at_ trace j).1 := by
  refine termination rd crypto (fun k => Trace.at_ trace k) ?_ ?_ k h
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

end Async.AbstractPB
