import ABC.AC.Spec
import Framework.HonestNodeProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.AbstractAC

theorem stepNodes_none (t : Nat) (nodes : Nodes) :
    stepNodes t nodes none = nodes := by
  apply List.ext_getElem?
  intro i
  simp only [stepNodes, List.getElem?_mapIdx]
  cases nodes[i]? with
  | none => rfl
  | some o => cases o <;> rfl

theorem stepNodes_getElem? (t : Nat) (nodes : Nodes) (s : Option Step)
    (i : Nat) : (stepNodes t nodes s)[i]? =
      nodes[i]?.map (Option.map (stepNode t nodes s i)) := by
  simp [stepNodes, List.getElem?_mapIdx]

theorem stepNodes_length (t : Nat) (nodes : Nodes) (s : Option Step) :
    (stepNodes t nodes s).length = nodes.length := by
  simp [stepNodes]

noncomputable abbrev next {PC Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message) (pcall : PC)
    (st : State) (tr : Transition Nonce) : State :=
  ProofBuilder.next
    ((spec (PC := PC) (Message := Message)).extra' crypto codec pcall)
    ((spec (PC := PC) (Message := Message)).node' crypto codec pcall) st tr

theorem next_nodes {PC Message Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pcall : PC) (st : State)
    (tr : Transition Nonce) : (next crypto codec pcall st tr).nodes =
      stepNodes crypto.threshold st.nodes (stepOf tr) := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g =>
    cases g
    simp only [next, ProofBuilder.next, stepOf, stepNodes_none]
  | local_ dest ctx l =>
    apply List.ext_getElem?
    intro i
    rw [stepNodes_getElem?]
    simp only [next, ProofBuilder.next]
    by_cases hi : i < st.nodes.length
    · rw [List.getElem?_eq_getElem (by simpa [ProofBuilder.nextNodes] using hi),
        List.getElem?_eq_getElem hi]
      simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Option.map_some]
      split <;> simp_all [spec]
    · rw [List.getElem?_eq_none (by simpa [ProofBuilder.nextNodes] using hi),
        List.getElem?_eq_none (by simpa using hi)]
      rfl

structure Inv (t : Nat) (nodes : Nodes) : Prop where
  confirmed_submitted : ∀ (i : Nat) (node : Node), HonestNode nodes i node →
    ∀ v, node.confirmed = some v → node.submitted = some v
  confirmed_confirmable : ∀ (i : Nat) (node : Node), HonestNode nodes i node →
    ∀ v, node.confirmed = some v → Confirmable nodes v
  light_confirmed : ∀ (i : Nat) (node : Node), HonestNode nodes i node →
    ∀ v, node.light = some v → node.confirmed = some v
  light_forced : t ≤ ABCCommon.quorum nodes.length →
    ∀ (i : Nat) (node : Node), HonestNode nodes i node →
      ∀ v, node.confirmed = some v → node.light = some v
  alarmed_confirmed : ∀ (i : Nat) (node : Node), HonestNode nodes i node →
    ∀ v, node.alarmed = some v → node.confirmed = some v
  detected_detectable : ∀ (i : Nat) (node : Node), HonestNode nodes i node →
    ∀ F, node.detected = some F → Detectable nodes (F.map Prod.fst)

theorem inv_init (t : Nat) (nodes : Nodes) (h : InitNodes nodes) :
    Inv t nodes := by
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_, ?_⟩ <;>
    (intro i node hn x hx; rw [h i node hn] at hx; simp [Node.init] at hx)

structure NodeInv (t : Nat) (nodes : Nodes) (node : Node) : Prop where
  h1 : ∀ v, node.confirmed = some v → node.submitted = some v
  h2 : ∀ v, node.confirmed = some v → Confirmable nodes v
  h3 : ∀ v, node.light = some v → node.confirmed = some v
  h4 : t ≤ ABCCommon.quorum nodes.length →
    ∀ v, node.confirmed = some v → node.light = some v
  h5 : ∀ v, node.alarmed = some v → node.confirmed = some v
  h6 : ∀ F, node.detected = some F → Detectable nodes (F.map Prod.fst)

theorem submitStep_inv (t : Nat) (nodes : Nodes) (o : Option ByteArray)
    (node : Node) (h : NodeInv t nodes node) :
    NodeInv t nodes (submitStep o node) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold submitStep
  split
  · refine ⟨?_, h2, h3, h4, h5, h6⟩
    intro v hv
    have := h1 v hv
    simp_all
  · exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem confirmStep_inv (t : Nat) (nodes : Nodes) (lbl : ExtraTransition)
    (node : Node) (h : NodeInv t nodes node) :
    NodeInv t nodes (confirmStep t nodes lbl node) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold confirmStep
  split
  · rename_i v0 hs
    by_cases hc : lbl.confirm = true ∧ node.confirmed = none ∧
        Confirmable nodes v0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      obtain ⟨-, hnone, hcf⟩ := hc
      refine ⟨?_, ?_, ?_, ?_, ?_, h6⟩
      · intro v hv
        simp only [Option.some.injEq] at hv
        subst hv
        exact hs
      · intro v hv
        simp only [Option.some.injEq] at hv
        subst hv
        exact hcf
      · intro v hv
        dsimp only at hv ⊢
        split_ifs at hv with hl
        · exact hv
        · have := h3 v hv
          rw [hnone] at this
          cases this
      · intro ht v hv
        dsimp only at hv ⊢
        rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl ht))]
        exact hv
      · intro v hv
        have := h5 v hv
        rw [hnone] at this
        cases this
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      exact ⟨h1, h2, h3, h4, h5, h6⟩
  · exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem alarmStep_inv (t : Nat) (nodes : Nodes) (lbl : ExtraTransition)
    (node : Node) (h : NodeInv t nodes node) :
    NodeInv t nodes (alarmStep lbl node) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold alarmStep
  split_ifs with hc
  · exact ⟨h1, h2, h3, h4, fun v hv => hv, h6⟩
  · exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem detectStep_inv (t : Nat) (nodes : Nodes) (lbl : ExtraTransition)
    (node : Node) (h : NodeInv t nodes node) :
    NodeInv t nodes (detectStep nodes lbl node) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold detectStep
  split
  · split_ifs with hc
    · refine ⟨h1, h2, h3, h4, h5, ?_⟩
      intro F hF
      simp only [Option.some.injEq] at hF
      exact hF ▸ hc.2
    · exact ⟨h1, h2, h3, h4, h5, h6⟩
  · exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem notifyStep_inv (t : Nat) (nodes : Nodes) (m : Bool)
    (lbl : ExtraTransition) (pre node : Node) (h : NodeInv t nodes node) :
    NodeInv t nodes (notifyStep m lbl pre node) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold notifyStep
  split_ifs
  · exact ⟨h1, h2, h3, h4, h5, h6⟩
  · exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem stepNode_inv (t : Nat) (nodes : Nodes) (s : Option Step) (i : NodeID)
    (node : Node) (h : NodeInv t nodes node) :
    NodeInv t nodes (stepNode t nodes s i node) := by
  unfold stepNode
  split
  · split_ifs
    · exact notifyStep_inv _ _ _ _ _ _ (detectStep_inv _ _ _ _
        (alarmStep_inv _ _ _ _ (confirmStep_inv _ _ _ _
          (submitStep_inv _ _ _ _ h))))
    · exact h
  · exact h

theorem submitStep_submitted (o : Option ByteArray) (node : Node)
    (v : ByteArray) (h : node.submitted = some v) :
    (submitStep o node).submitted = some v := by
  simp [submitStep, h]

theorem confirmStep_submitted (t : Nat) (nodes : Nodes) (lbl : ExtraTransition)
    (node : Node) :
    (confirmStep t nodes lbl node).submitted = node.submitted := by
  unfold confirmStep
  split
  · split_ifs <;> rfl
  · rfl

theorem alarmStep_submitted (lbl : ExtraTransition) (node : Node) :
    (alarmStep lbl node).submitted = node.submitted := by
  unfold alarmStep
  split_ifs <;> rfl

theorem detectStep_submitted (nodes : Nodes) (lbl : ExtraTransition)
    (node : Node) : (detectStep nodes lbl node).submitted = node.submitted := by
  unfold detectStep
  split
  · split_ifs <;> rfl
  · rfl

theorem notifyStep_submitted (m : Bool) (lbl : ExtraTransition)
    (pre node : Node) :
    (notifyStep m lbl pre node).submitted = node.submitted := by
  unfold notifyStep
  split_ifs <;> rfl

theorem stepNode_submitted_mono (t : Nat) (nodes : Nodes) (s : Option Step)
    (i : NodeID) (node : Node) (v : ByteArray) (h : node.submitted = some v) :
    (stepNode t nodes s i node).submitted = some v := by
  unfold stepNode
  split
  · split_ifs
    · unfold localStep
      rw [notifyStep_submitted, detectStep_submitted, alarmStep_submitted,
        confirmStep_submitted]
      exact submitStep_submitted _ _ _ h
    · exact h
  · exact h

theorem honestNode_stepNodes {t : Nat} {nodes : Nodes} {s : Option Step}
    {i : Nat} {node : Node} (h : HonestNode nodes i node) :
    HonestNode (stepNodes t nodes s) i (stepNode t nodes s i node) := by
  unfold HonestNode at h ⊢
  rw [stepNodes_getElem?, h]
  rfl

theorem honestNode_of_stepNodes {t : Nat} {nodes : Nodes} {s : Option Step}
    {i : Nat} {node' : Node} (h : HonestNode (stepNodes t nodes s) i node') :
    ∃ node, HonestNode nodes i node ∧ node' = stepNode t nodes s i node := by
  unfold HonestNode at h ⊢
  rw [stepNodes_getElem?] at h
  cases hn : nodes[i]? with
  | none => rw [hn] at h; simp at h
  | some o =>
    rw [hn] at h
    cases o with
    | none => simp at h
    | some node => exact ⟨node, rfl, by simpa using h.symm⟩

theorem dishonest_stepNodes (t : Nat) (nodes : Nodes) (s : Option Step) :
    dishonest (stepNodes t nodes s) = dishonest nodes := by
  unfold dishonest
  rw [stepNodes_length]
  apply Finset.filter_congr
  intro i _
  rw [stepNodes_getElem?]
  cases hn : nodes[i]? with
  | none => simp
  | some o => cases o <;> simp

theorem submitters_stepNodes (t : Nat) (nodes : Nodes) (s : Option Step)
    (v : ByteArray) :
    submitters nodes v ⊆ submitters (stepNodes t nodes s) v := by
  intro i hi
  simp only [submitters, Finset.mem_filter, stepNodes_length] at hi ⊢
  obtain ⟨hr, n, hn, hv⟩ := hi
  exact ⟨hr, _, honestNode_stepNodes hn,
    stepNode_submitted_mono t nodes s i n v hv⟩

theorem confirmable_stepNodes (t : Nat) (nodes : Nodes) (s : Option Step)
    (v : ByteArray) (h : Confirmable nodes v) :
    Confirmable (stepNodes t nodes s) v := by
  unfold Confirmable at h ⊢
  rw [stepNodes_length, dishonest_stepNodes]
  have := Finset.card_le_card (submitters_stepNodes t nodes s v)
  omega

theorem detectable_stepNodes (t : Nat) (nodes : Nodes) (s : Option Step)
    (F : List NodeID) (h : Detectable nodes F) :
    Detectable (stepNodes t nodes s) F := by
  unfold Detectable at h ⊢
  rw [stepNodes_length, dishonest_stepNodes]
  exact h

theorem inv_step (t : Nat) (nodes : Nodes) (s : Option Step)
    (h : Inv t nodes) : Inv t (stepNodes t nodes s) := by
  have key : ∀ (i : Nat) (node' : Node),
      HonestNode (stepNodes t nodes s) i node' → NodeInv t nodes node' := by
    intro i node' hn'
    obtain ⟨node, hn, rfl⟩ := honestNode_of_stepNodes hn'
    exact stepNode_inv t nodes s i node
      ⟨h.confirmed_submitted i node hn, h.confirmed_confirmable i node hn,
        h.light_confirmed i node hn, fun ht => h.light_forced ht i node hn,
        h.alarmed_confirmed i node hn, h.detected_detectable i node hn⟩
  refine ⟨fun i n hn => (key i n hn).h1,
    fun i n hn v hv => confirmable_stepNodes t nodes s v ((key i n hn).h2 v hv),
    fun i n hn => (key i n hn).h3, ?_, fun i n hn => (key i n hn).h5,
    fun i n hn F hF => detectable_stepNodes t nodes s _ ((key i n hn).h6 F hF)⟩
  intro ht i n hn
  rw [stepNodes_length] at ht
  exact (key i n hn).h4 ht

theorem inv_of_behaviour (t : Nat) (σ : Nat → Nodes × Option Step)
    (hinit : InitNodes (σ 0).1)
    (hnext : ∀ k, (σ (k + 1)).1 = stepNodes t (σ k).1 (σ k).2) (k : Nat) :
    Inv t (σ k).1 := by
  induction k with
  | zero => exact inv_init t _ hinit
  | succ k ih =>
    rw [hnext]
    exact inv_step t _ _ ih

theorem validity (t : Nat) (nodes : Nodes) (h : Inv t nodes) (i : Nat)
    (node : Node) (hn : HonestNode nodes i node) (v : ByteArray)
    (hc : node.confirmed = some v) : node.submitted = some v :=
  h.confirmed_submitted i node hn v hc

theorem submitters_disjoint (nodes : Nodes) (v v' : ByteArray) (hne : v ≠ v') :
    Disjoint (submitters nodes v) (submitters nodes v') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [submitters, Finset.mem_filter] at hi hi'
  obtain ⟨-, n, hn, he⟩ := hi
  obtain ⟨-, n', hn', he'⟩ := hi'
  obtain rfl := HonestNode.unique hn hn'
  rw [he] at he'
  exact hne (Option.some.inj he')

theorem submitters_disjoint_dishonest (nodes : Nodes) (v : ByteArray) :
    Disjoint (submitters nodes v) (dishonest nodes) := by
  rw [Finset.disjoint_left]
  intro i hi hd
  simp only [submitters, dishonest, Finset.mem_filter] at hi hd
  obtain ⟨-, n, hn, -⟩ := hi
  unfold HonestNode at hn
  rw [hd.2] at hn
  simp at hn

theorem confirmable_unique (nodes : Nodes) (v v' : ByteArray)
    (hq : nodes.length + (dishonest nodes).card <
      2 * ABCCommon.quorum nodes.length)
    (h : Confirmable nodes v) (h' : Confirmable nodes v') : v = v' := by
  by_contra hne
  have hd := submitters_disjoint nodes v v' hne
  have hdD : Disjoint (submitters nodes v ∪ submitters nodes v')
      (dishonest nodes) := by
    rw [Finset.disjoint_union_left]
    exact ⟨submitters_disjoint_dishonest nodes v,
      submitters_disjoint_dishonest nodes v'⟩
  have hsub : submitters nodes v ∪ submitters nodes v' ∪ dishonest nodes ⊆
      Finset.range nodes.length := by
    intro i
    simp only [submitters, dishonest, Finset.mem_union, Finset.mem_filter]
    rintro ((hi | hi) | hi) <;> exact hi.1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdD, Finset.card_union_of_disjoint hd,
    Finset.card_range] at hcard
  unfold Confirmable at h h'
  omega

theorem agreement (t : Nat) (nodes : Nodes) (h : Inv t nodes)
    (hq : nodes.length + (dishonest nodes).card <
      2 * ABCCommon.quorum nodes.length)
    (i j : Nat) (ni nj : Node) (hi : HonestNode nodes i ni)
    (hj : HonestNode nodes j nj) (v v' : ByteArray)
    (hc : ni.confirmed = some v) (hc' : nj.confirmed = some v') : v = v' :=
  confirmable_unique nodes v v' hq (h.confirmed_confirmable i ni hi v hc)
    (h.confirmed_confirmable j nj hj v' hc')

theorem detection (t : Nat) (nodes : Nodes) (h : Inv t nodes) (k : Nat)
    (node : Node) (hn : HonestNode nodes k node)
    (F : List (NodeID × ByteArray)) (hd : node.detected = some F) :
    (F.map Prod.fst).Nodup ∧
      (∀ j ∈ F.map Prod.fst, j < nodes.length ∧ nodes[j]? = some none) ∧
      2 * ABCCommon.quorum nodes.length - nodes.length ≤ F.length := by
  obtain ⟨hnd, hdis, hsz⟩ := h.detected_detectable k node hn F hd
  rw [List.length_map] at hsz
  refine ⟨hnd, fun j hj => ?_, by omega⟩
  have := hdis j hj
  simp only [dishonest, Finset.mem_filter, Finset.mem_range] at this
  exact this

theorem detection_checkable (st : State) (id : NodeID) (evt : Event)
    (query : ACAPI.Query) (node : Node) (hn : HonestNode st.nodes id node)
    (h : QueryValid st id evt query) : query.detected () = node.detected ∧
    (∀ (k : Nat) (nk : Node) (F : List (NodeID × ByteArray)),
      HonestNode st.nodes k nk → nk.detected = some F →
        ∀ jp ∈ F, query.checkCulprit jp.1 jp.2 = true) ∧
    (∀ j pf, query.checkCulprit j pf = true →
      j < st.nodes.length ∧ st.nodes[j]? = some none) := by
  unfold QueryValid ifHonest at h
  unfold HonestNode at hn
  rw [hn] at h
  refine ⟨h.2.1, h.2.2.2.1, fun j pf hc => ?_⟩
  have := h.2.2.2.2 j pf hc
  simp only [dishonest, Finset.mem_filter, Finset.mem_range] at this
  exact this

theorem submitStep_rest (o : Option ByteArray) (node : Node) :
    (submitStep o node).confirmed = node.confirmed ∧
      (submitStep o node).alarmed = node.alarmed ∧
      (submitStep o node).detected = node.detected := by
  unfold submitStep
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem confirmStep_rest (t : Nat) (nodes : Nodes) (lbl : ExtraTransition)
    (node : Node) : (confirmStep t nodes lbl node).alarmed = node.alarmed ∧
      (confirmStep t nodes lbl node).detected = node.detected := by
  unfold confirmStep
  split
  · split_ifs <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem confirmStep_confirmed (t : Nat) (nodes : Nodes) (lbl : ExtraTransition)
    (node : Node) (v : ByteArray) (h : node.confirmed = some v) :
    (confirmStep t nodes lbl node).confirmed = some v := by
  unfold confirmStep
  split
  · rename_i v0 _
    by_cases hc : lbl.confirm = true ∧ node.confirmed = none ∧
        Confirmable nodes v0
    · rw [hc.2.1] at h
      cases h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      exact h
  · exact h

theorem alarmStep_rest (lbl : ExtraTransition) (node : Node) :
    (alarmStep lbl node).confirmed = node.confirmed ∧
      (alarmStep lbl node).detected = node.detected := by
  unfold alarmStep
  split_ifs <;> exact ⟨rfl, rfl⟩

theorem alarmStep_alarmed (lbl : ExtraTransition) (node : Node) (v : ByteArray)
    (h : node.alarmed = some v) : (alarmStep lbl node).alarmed = some v := by
  unfold alarmStep
  split_ifs with hc
  · rw [hc.2.1] at h
    cases h
  · exact h

theorem detectStep_rest (nodes : Nodes) (lbl : ExtraTransition) (node : Node) :
    (detectStep nodes lbl node).confirmed = node.confirmed ∧
      (detectStep nodes lbl node).alarmed = node.alarmed := by
  unfold detectStep
  split
  · split_ifs <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem detectStep_detected (nodes : Nodes) (lbl : ExtraTransition)
    (node : Node) (F : List (NodeID × ByteArray)) (h : node.detected = some F) :
    (detectStep nodes lbl node).detected = some F := by
  unfold detectStep
  split
  · split_ifs with hc
    · rw [hc.1] at h
      cases h
    · exact h
  · exact h

theorem notifyStep_rest (m : Bool) (lbl : ExtraTransition) (pre node : Node) :
    (notifyStep m lbl pre node).confirmed = node.confirmed ∧
      (notifyStep m lbl pre node).alarmed = node.alarmed ∧
      (notifyStep m lbl pre node).detected = node.detected := by
  unfold notifyStep
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem stepNode_confirmed_mono (t : Nat) (nodes : Nodes) (s : Option Step)
    (i : NodeID) (node : Node) (v : ByteArray) (h : node.confirmed = some v) :
    (stepNode t nodes s i node).confirmed = some v := by
  unfold stepNode
  split
  · split_ifs
    · unfold localStep
      rw [(notifyStep_rest _ _ _ _).1, (detectStep_rest _ _ _).1,
        (alarmStep_rest _ _).1]
      apply confirmStep_confirmed
      rw [(submitStep_rest _ _).1]
      exact h
    · exact h
  · exact h

theorem stepNode_alarmed_mono (t : Nat) (nodes : Nodes) (s : Option Step)
    (i : NodeID) (node : Node) (v : ByteArray) (h : node.alarmed = some v) :
    (stepNode t nodes s i node).alarmed = some v := by
  unfold stepNode
  split
  · split_ifs
    · unfold localStep
      rw [(notifyStep_rest _ _ _ _).2.1, (detectStep_rest _ _ _).2]
      apply alarmStep_alarmed
      rw [(confirmStep_rest _ _ _ _).1, (submitStep_rest _ _).2.1]
      exact h
    · exact h
  · exact h

theorem stepNode_detected_mono (t : Nat) (nodes : Nodes) (s : Option Step)
    (i : NodeID) (node : Node) (F : List (NodeID × ByteArray))
    (h : node.detected = some F) :
    (stepNode t nodes s i node).detected = some F := by
  unfold stepNode
  split
  · split_ifs
    · unfold localStep
      rw [(notifyStep_rest _ _ _ _).2.2]
      apply detectStep_detected
      rw [(alarmStep_rest _ _).2, (confirmStep_rest _ _ _ _).2,
        (submitStep_rest _ _).2.2]
      exact h
    · exact h
  · exact h

theorem stable (t : Nat) (σ : Nat → Nodes × Option Step)
    (hnext : ∀ k, (σ (k + 1)).1 = stepNodes t (σ k).1 (σ k).2)
    (P : Nodes → Prop) (hP : ∀ nodes s, P nodes → P (stepNodes t nodes s))
    (k l : Nat) (hkl : k ≤ l) (h : P (σ k).1) : P (σ l).1 := by
  induction l with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact h
  | succ l ih =>
    by_cases hk : k = l + 1
    · subst hk
      exact h
    · rw [hnext]
      exact hP _ _ (ih (by omega))

theorem eventually (t : Nat) (σ : Nat → Nodes × Option Step)
    (hnext : ∀ k, (σ (k + 1)).1 = stepNodes t (σ k).1 (σ k).2) (task : Task)
    (hfair : ∀ k, ∃ j, Fair t task (σ (k + j)).1 (σ (k + j)).2)
    (E D : Nodes → Prop)
    (hpers : ∀ nodes s, E nodes → ¬ D (stepNodes t nodes s) →
      E (stepNodes t nodes s))
    (hact : ∀ nodes s, E nodes → Fair t task nodes s → D (stepNodes t nodes s))
    (k : Nat) (h : E (σ k).1) : ∃ j, k ≤ j ∧ D (σ j).1 := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hen : ∀ m, E (σ (k + m)).1 := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih =>
      rw [show k + (m + 1) = (k + m) + 1 by omega, hnext]
      refine hpers _ _ ih ?_
      rw [← hnext]
      exact hno _ (by omega)
  obtain ⟨j, hf⟩ := hfair k
  apply hno (k + j + 1) (by omega)
  rw [hnext]
  exact hact _ _ (hen j) hf

theorem terminating_convergence (t : Nat) (σ : Nat → Nodes × Option Step)
    (hnext : ∀ k, (σ (k + 1)).1 = stepNodes t (σ k).1 (σ k).2)
    (hfair : ∀ task k, ∃ j, Fair t task (σ (k + j)).1 (σ (k + j)).2)
    (k : Nat) (hinv : Inv t (σ k).1) (v : ByteArray)
    (hq : ABCCommon.quorum (σ k).1.length ≤ (honest (σ k).1).card)
    (hsub : ∀ (i : Nat) (node : Node), HonestNode (σ k).1 i node →
      node.submitted = some v)
    (i : Nat) (node : Node) (hn : HonestNode (σ k).1 i node) :
    ∃ j, k ≤ j ∧ ∃ node', HonestNode (σ j).1 i node' ∧
      node'.confirmed = some v := by
  refine eventually t σ hnext (.confirmF i) (hfair _)
    (fun nodes => Inv t nodes ∧
      ABCCommon.quorum nodes.length ≤ (submitters nodes v).card ∧
      ∃ node, HonestNode nodes i node ∧ node.submitted = some v)
    (fun nodes => ∃ node', HonestNode nodes i node' ∧
      node'.confirmed = some v) ?_ ?_ k ?_
  · rintro nodes s ⟨hI, hc, n, hn, hs⟩ -
    refine ⟨inv_step t nodes s hI, ?_, _, honestNode_stepNodes hn,
      stepNode_submitted_mono t nodes s i n v hs⟩
    rw [stepNodes_length]
    exact hc.trans (Finset.card_le_card (submitters_stepNodes t nodes s v))
  · rintro nodes s ⟨hI, hc, n, hn, hs⟩ hf
    have hI' := inv_step t nodes s hI
    have hn' := honestNode_stepNodes (t := t) (s := s) hn
    have hs' := stepNode_submitted_mono t nodes s i n v hs
    refine ⟨_, hn', ?_⟩
    have hsome : (stepNode t nodes s i n).confirmed.isSome = true := by
      cases hcn : n.confirmed with
      | some w =>
        rw [stepNode_confirmed_mono t nodes s i n w hcn]
        rfl
      | none =>
        obtain ⟨n0, hn0, h0⟩ := hf ⟨n, v, hn, hs, hcn, hc⟩
        obtain rfl := HonestNode.unique hn hn0
        exact h0
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hsome
    have := hI'.confirmed_submitted i _ hn' w hw
    rw [hs'] at this
    rw [hw, Option.some.inj this]
  · refine ⟨hinv, hq.trans (Finset.card_le_card ?_), node, hn, hsub i node hn⟩
    intro a ha
    simp only [honest, submitters, Finset.mem_filter] at ha ⊢
    obtain ⟨hr, n, hna⟩ := ha
    exact ⟨hr, n, hna, hsub a n hna⟩

def Split (t : Nat) (i j : Nat) (v v' : ByteArray) (nodes : Nodes) : Prop :=
  Inv t nodes ∧ t ≤ ABCCommon.quorum nodes.length ∧
    (∃ ni, HonestNode nodes i ni ∧ ni.confirmed = some v) ∧
    ∃ nj, HonestNode nodes j nj ∧ nj.confirmed = some v'

theorem split_step (t : Nat) (i j : Nat) (v v' : ByteArray) (nodes : Nodes)
    (s : Option Step) (h : Split t i j v v' nodes) :
    Split t i j v v' (stepNodes t nodes s) := by
  obtain ⟨hI, ht, ⟨ni, hi, hc⟩, nj, hj, hc'⟩ := h
  refine ⟨inv_step t nodes s hI, by rw [stepNodes_length]; exact ht,
    ⟨_, honestNode_stepNodes hi, stepNode_confirmed_mono t nodes s i ni v hc⟩,
    _, honestNode_stepNodes hj, stepNode_confirmed_mono t nodes s j nj v' hc'⟩

def Alarmed (i : Nat) (v : ByteArray) (nodes : Nodes) : Prop :=
  ∃ ni, HonestNode nodes i ni ∧ ni.alarmed = some v

theorem alarmed_step (t : Nat) (i : Nat) (v : ByteArray) (nodes : Nodes)
    (s : Option Step) (h : Alarmed i v nodes) :
    Alarmed i v (stepNodes t nodes s) := by
  obtain ⟨ni, hi, ha⟩ := h
  exact ⟨_, honestNode_stepNodes hi, stepNode_alarmed_mono t nodes s i ni v ha⟩

theorem alarm_eventually (t : Nat) (σ : Nat → Nodes × Option Step)
    (hnext : ∀ k, (σ (k + 1)).1 = stepNodes t (σ k).1 (σ k).2)
    (hfair : ∀ task k, ∃ j, Fair t task (σ (k + j)).1 (σ (k + j)).2)
    (k : Nat) (i j : Nat) (v v' : ByteArray) (hne : v ≠ v')
    (h : Split t i j v v' (σ k).1) : ∃ l, k ≤ l ∧ Alarmed i v (σ l).1 := by
  refine eventually t σ hnext (.alarmF i) (hfair _) (Split t i j v v')
    (Alarmed i v) (fun nodes s h _ => split_step t i j v v' nodes s h) ?_ k h
  rintro nodes s ⟨hI, ht, ⟨ni, hi, hc⟩, nj, hj, hc'⟩ hf
  have hI' := inv_step t nodes s hI
  have hi' := honestNode_stepNodes (t := t) (s := s) hi
  refine ⟨_, hi', ?_⟩
  have hsome : (stepNode t nodes s i ni).alarmed.isSome = true := by
    cases han : ni.alarmed with
    | some w =>
      rw [stepNode_alarmed_mono t nodes s i ni w han]
      rfl
    | none =>
      obtain ⟨n0, hn0, h0⟩ := hf ⟨ni, v, hi, hc, han, j, nj, v', hj,
        hI.light_forced ht j nj hj v' hc', fun e => hne e.symm⟩
      obtain rfl := HonestNode.unique hi hn0
      exact h0
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hsome
  have := hI'.alarmed_confirmed i _ hi' w hw
  rw [stepNode_confirmed_mono t nodes s i ni v hc] at this
  rw [hw, Option.some.inj this]

theorem accountability (t : Nat) (σ : Nat → Nodes × Option Step)
    (hnext : ∀ k, (σ (k + 1)).1 = stepNodes t (σ k).1 (σ k).2)
    (hfair : ∀ task k, ∃ j, Fair t task (σ (k + j)).1 (σ (k + j)).2)
    (k : Nat) (hinv : Inv t (σ k).1) (ht : t ≤ ABCCommon.quorum (σ k).1.length)
    (i j : Nat) (ni nj : Node) (hi : HonestNode (σ k).1 i ni)
    (hj : HonestNode (σ k).1 j nj) (v v' : ByteArray)
    (hc : ni.confirmed = some v) (hc' : nj.confirmed = some v') (hne : v ≠ v')
    (m : Nat) (nm : Node) (hm : HonestNode (σ k).1 m nm) :
    ∃ l, k ≤ l ∧ ∃ nm' F, HonestNode (σ l).1 m nm' ∧
      nm'.detected = some F ∧ Detectable (σ l).1 (F.map Prod.fst) := by
  have hS : Split t i j v v' (σ k).1 := ⟨hinv, ht, ⟨ni, hi, hc⟩, nj, hj, hc'⟩
  have hS' : Split t j i v' v (σ k).1 := ⟨hinv, ht, ⟨nj, hj, hc'⟩, ni, hi, hc⟩
  obtain ⟨l1, hl1, ha1⟩ := alarm_eventually t σ hnext hfair k i j v v' hne hS
  obtain ⟨l2, hl2, ha2⟩ :=
    alarm_eventually t σ hnext hfair k j i v' v (fun e => hne e.symm) hS'
  let E : Nodes → Prop := fun nodes =>
    Inv t nodes ∧ (∃ n, HonestNode nodes m n) ∧ Alarmed i v nodes ∧
      Alarmed j v' nodes
  have hE : ∀ nodes s, E nodes → E (stepNodes t nodes s) := by
    rintro nodes s ⟨hI, ⟨n, hn⟩, h1, h2⟩
    exact ⟨inv_step t nodes s hI, ⟨_, honestNode_stepNodes hn⟩,
      alarmed_step t i v nodes s h1, alarmed_step t j v' nodes s h2⟩
  have hEl : E (σ (max l1 l2)).1 :=
    ⟨stable t σ hnext (Inv t) (fun nodes s => inv_step t nodes s) k _
        (by omega) hinv,
      stable t σ hnext (fun nodes => ∃ n, HonestNode nodes m n)
        (fun nodes s h => ⟨_, honestNode_stepNodes h.choose_spec⟩) k _
        (by omega) ⟨nm, hm⟩,
      stable t σ hnext (Alarmed i v) (alarmed_step t i v) l1 _ (by omega) ha1,
      stable t σ hnext (Alarmed j v') (alarmed_step t j v') l2 _ (by omega) ha2⟩
  have hact : ∀ nodes s, E nodes → Fair t (.detectF m) nodes s →
      ∃ nm' F, HonestNode (stepNodes t nodes s) m nm' ∧ nm'.detected = some F ∧
          Detectable (stepNodes t nodes s) (F.map Prod.fst) := by
    rintro nodes s ⟨hI, ⟨n, hn⟩, ⟨ai, hai, hav⟩, aj, haj, hav'⟩ hf
    have hI' := inv_step t nodes s hI
    have hn' := honestNode_stepNodes (t := t) (s := s) hn
    have hsome : (stepNode t nodes s m n).detected.isSome = true := by
      cases hdn : n.detected with
      | some F =>
        rw [stepNode_detected_mono t nodes s m n F hdn]
        rfl
      | none =>
        obtain ⟨n0, hn0, h0⟩ := hf ⟨n, hn, hdn, i, ai, j, aj, v, v', hai, haj,
          hav, hav', hne⟩
        obtain rfl := HonestNode.unique hn hn0
        exact h0
    obtain ⟨F, hF⟩ := Option.isSome_iff_exists.1 hsome
    exact ⟨_, F, hn', hF, hI'.detected_detectable m _ hn' F hF⟩
  obtain ⟨l, hl, hD⟩ := eventually t σ hnext (.detectF m) (hfair _) E
    (fun nodes => ∃ nm' F, HonestNode nodes m nm' ∧ nm'.detected = some F ∧
      Detectable nodes (F.map Prod.fst)) (fun nodes s h _ => hE nodes s h) hact
    (max l1 l2)
    hEl
  exact ⟨l, by omega, hD⟩

theorem confirmed_stable {PC Message Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pcall : PC) (st : State)
    (tr : Transition Nonce) (i : Nat) (node : Node)
    (hn : HonestNode st.nodes i node) (v : ByteArray)
    (hc : node.confirmed = some v) :
    ∃ node', HonestNode (next crypto codec pcall st tr).nodes i node' ∧
      node'.confirmed = some v := by
  rw [next_nodes]
  exact ⟨_, honestNode_stepNodes hn, stepNode_confirmed_mono _ _ _ _ _ _ hc⟩

theorem detected_stable {PC Message Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pcall : PC) (st : State)
    (tr : Transition Nonce) (i : Nat) (node : Node)
    (hn : HonestNode st.nodes i node) (F : List (NodeID × ByteArray))
    (hd : node.detected = some F) :
    ∃ node', HonestNode (next crypto codec pcall st tr).nodes i node' ∧
      node'.detected = some F := by
  rw [next_nodes]
  exact ⟨_, honestNode_stepNodes hn, stepNode_detected_mono _ _ _ _ _ _ hd⟩

theorem stepNode_submitted_offer (t : Nat) (nodes : Nodes) (s : Step)
    (node : Node) (v : ByteArray) (hs : node.submitted = none)
    (ho : s.offer = some v) :
    (stepNode t nodes (some s) s.dest node).submitted = some v := by
  simp [stepNode, localStep, notifyStep_submitted, detectStep_submitted,
    alarmStep_submitted, confirmStep_submitted, submitStep, hs, ho]

theorem submitted_of_offer {PC Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message) (pcall : PC)
    (st : State) (tr : Transition Nonce) (dest : NodeID) (ctx : ACAPI.Context)
    (l : Network.LocalTransition Nonce) (node : Node) (v : ByteArray)
    (hb : tr.base = .local_ dest ctx l) (hn : HonestNode st.nodes dest node)
    (hs : node.submitted = none) (hv : ctx.submit () = some v) :
    ∃ node', HonestNode (next crypto codec pcall st tr).nodes dest node' ∧
      node'.submitted = some v := by
  rw [next_nodes]
  refine ⟨_, honestNode_stepNodes hn, ?_⟩
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  cases l <;>
    exact stepNode_submitted_offer crypto.threshold st.nodes _ node v hs hv

noncomputable abbrev abstractSpec {PC Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message) (pcall : PC)
    (init : State → Prop) :=
  ProofBuilder.abstractSpec init
    ((spec (PC := PC) (Message := Message)).extra' crypto codec pcall)
    ((spec (PC := PC) (Message := Message)).node' crypto codec pcall)
    ((spec (PC := PC) (Message := Message)).Fair crypto codec pcall) codec

theorem behaviour_of_trace {PC Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message) (pcall : PC)
    (init : State → Prop) (trace : Trace.T (State × Transition Nonce))
    (hnext : BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (abstractSpec crypto codec pcall init)) .next) trace)
    (hfair : ∀ task, BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (abstractSpec crypto codec pcall init))
      (.fair (.extraF task))) trace) :
    let σ : Nat → Nodes × Option Step := fun k =>
      ((Trace.at_ trace k).1.nodes, stepOf (Trace.at_ trace k).2)
    (∀ k, (σ (k + 1)).1 = stepNodes crypto.threshold (σ k).1 (σ k).2) ∧
      ∀ task k, ∃ j,
        Fair crypto.threshold task (σ (k + j)).1 (σ (k + j)).2 := by
  refine ⟨fun m => ?_, fun task m => ?_⟩
  · have := hnext m
    rw [← next_nodes crypto codec pcall]
    simpa [Spec.temporalInterpretation, BaseTemporal.Property,
      Spec.TemporalNext, Function_.arity1, Trace.at_, Trace.shift,
      SimpleSpec.embed, ProofBuilder.abstractSpec, Nat.add_assoc] using
      congrArg (·.nodes) this
  · obtain ⟨j, hj⟩ := hfair task m
    refine ⟨j, ?_⟩
    simpa [Spec.temporalInterpretation, BaseTemporal.Property,
      Spec.TemporalFair, Function_.arity1, Function.uncurry_def, Trace.at_,
      Trace.shift, SimpleSpec.embed, ProofBuilder.abstractSpec,
      ProofBuilder.Fair, spec, Nat.add_assoc] using hj

theorem terminating_convergence_temporal {PC Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message) (pcall : PC)
    (init : State → Prop) (trace : Trace.T (State × Transition Nonce))
    (hnext : BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (abstractSpec crypto codec pcall init)) .next) trace)
    (hfair : ∀ task, BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (abstractSpec crypto codec pcall init))
      (.fair (.extraF task))) trace)
    (k : Nat) (hinv : Inv crypto.threshold (Trace.at_ trace k).1.nodes)
    (v : ByteArray) (hq : ABCCommon.quorum (Trace.at_ trace k).1.nodes.length ≤
      (honest (Trace.at_ trace k).1.nodes).card)
    (hsub : ∀ (i : Nat) (node : Node),
      HonestNode (Trace.at_ trace k).1.nodes i node → node.submitted = some v)
    (i : Nat) (node : Node)
    (hn : HonestNode (Trace.at_ trace k).1.nodes i node) :
    ∃ j, k ≤ j ∧ ∃ node', HonestNode (Trace.at_ trace j).1.nodes i node' ∧
      node'.confirmed = some v := by
  obtain ⟨h1, h2⟩ :=
    behaviour_of_trace crypto codec pcall init trace hnext hfair
  exact terminating_convergence crypto.threshold
    (fun k => ((Trace.at_ trace k).1.nodes, stepOf (Trace.at_ trace k).2))
    h1 h2 k hinv v hq hsub i node hn

theorem accountability_temporal {PC Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message) (pcall : PC)
    (init : State → Prop) (trace : Trace.T (State × Transition Nonce))
    (hnext : BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (abstractSpec crypto codec pcall init)) .next) trace)
    (hfair : ∀ task, BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (abstractSpec crypto codec pcall init))
      (.fair (.extraF task))) trace)
    (k : Nat) (hinv : Inv crypto.threshold (Trace.at_ trace k).1.nodes)
    (ht : crypto.threshold ≤
      ABCCommon.quorum (Trace.at_ trace k).1.nodes.length)
    (i j : Nat) (ni nj : Node)
    (hi : HonestNode (Trace.at_ trace k).1.nodes i ni)
    (hj : HonestNode (Trace.at_ trace k).1.nodes j nj) (v v' : ByteArray)
    (hc : ni.confirmed = some v) (hc' : nj.confirmed = some v') (hne : v ≠ v')
    (m : Nat) (nm : Node) (hm : HonestNode (Trace.at_ trace k).1.nodes m nm) :
    ∃ l, k ≤ l ∧ ∃ nm' F, HonestNode (Trace.at_ trace l).1.nodes m nm' ∧
      nm'.detected = some F ∧
      Detectable (Trace.at_ trace l).1.nodes (F.map Prod.fst) := by
  obtain ⟨h1, h2⟩ :=
    behaviour_of_trace crypto codec pcall init trace hnext hfair
  exact accountability crypto.threshold
    (fun k => ((Trace.at_ trace k).1.nodes, stepOf (Trace.at_ trace k).2))
    h1 h2 k hinv ht i j ni nj hi hj v v' hc hc' hne m nm hm

end Async.AbstractAC
