import Framework.Linkaux.ZeroExtensionSpec
import Framework.Linkaux.ZeroExtensionNetwork
import Framework.Link.AbstractProof
import Framework.Pbftaux.AbstractProtocolImplementation

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem)
open ZeroExtensionRanks ZeroExtensionSpec
open Classical

namespace ZeroExtensionLift

theorem count_gen_eq_card (n : Nat) (f : Fin n → Bool) :
    Partition.count (Dafny.Seq.gen n f) =
      (Finset.univ.filter fun i : Fin n => f i = true).card := by
  simp only [Partition.count, Dafny.Seq.gen, List.count_eq_countP,
    List.ofFn_eq_map, List.countP_eq_length_filter, List.filter_map,
    List.length_map]
  rw [Finset.card_def, Finset.filter_val, Finset.univ, Fin.fintype]
  simp [Multiset.filter_coe, Function.comp_def]

theorem count_gen_members {d dA : Runtime.Members} (hs : Sub dA d)
    {n m : Nat} (hn : n = dA.size) (hm : m = d.size)
    (f : Fin n → Bool) (g : Fin m → Bool)
    (h1 : ∀ i (hi : i < dA.size),
      g ⟨toFull d dA i, hm ▸ toFull_lt hs hi⟩ = f ⟨i, hn ▸ hi⟩)
    (h2 : ∀ j (hj : j < d.size), toMember d dA j = none → g ⟨j, hm ▸ hj⟩ = false) :
    Partition.count (Dafny.Seq.gen n f) = Partition.count (Dafny.Seq.gen m g) := by
  subst hn hm
  rw [count_gen_eq_card, count_gen_eq_card]
  apply Finset.card_bij
    (fun (i : Fin dA.size) _ => (⟨toFull d dA i, toFull_lt hs i.2⟩ : Fin d.size))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [h1 i i.2]; exact hi
  · intro i _ i' _ he
    simp only [Fin.mk.injEq] at he
    exact Fin.ext (toFull_inj hs i.2 i'.2 he)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hv : toMember d dA j.1 with _ | i
    · rw [h2 j.1 j.2 hv] at hj; cases hj
    · obtain ⟨hi, -, he⟩ := toMember_some hv
      refine ⟨⟨i, hi⟩, ?_, Fin.ext he⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← h1 i hi]
      have : (⟨toFull d dA i, toFull_lt hs hi⟩ : Fin d.size) = j := Fin.ext he
      rw [this]; exact hj

theorem honestNodes_eq_gen {T : Type} (nodes : List (Option T)) :
    EnumeratedNetwork.honestNodes nodes =
      Dafny.Seq.gen nodes.length (fun i : Fin nodes.length => nodes[i].isSome) := by
  apply List.ext_getElem
  · simp [EnumeratedNetwork.honestNodes]
  · intro i h1 h2
    simp [EnumeratedNetwork.honestNodes]

theorem getElem_eq_get! {α : Type} [Inhabited α] (l : List α) {i : Nat}
    (hk : i < l.length) : l[i]'hk = l[i]?.get! := by
  simp [List.getElem?_eq_getElem hk]

section
variable {PP PC M : Type} {S : ProofBuilder.Sig PP PC M} {NN : Type}

def unseat (z : S.Node) : Seat S.Node → S.Node
  | .member n => n
  | .zero => z

def liftNodes (z : S.Node) (st : (sig S).State) : List (Option S.Node) :=
  st.nodes.map (Option.map (unseat z))

variable (z : S.Node) (st : (sig S).State)

@[simp] theorem liftNodes_length : (liftNodes z st).length = st.nodes.length := by
  simp [liftNodes]

theorem liftNodes_getElem? (j : Nat) :
    (liftNodes z st)[j]? = (st.nodes[j]?).map (Option.map (unseat z)) := by
  simp [liftNodes]

@[simp] theorem projAbs_extra : (projAbs st).extra = st.extra.a := rfl
@[simp] theorem projAbs_time : (projAbs st).time = st.time := rfl
@[simp] theorem projAbs_stable : (projAbs st).stable = st.stable := rfl
@[simp] theorem projAbs_delay : (projAbs st).delay = st.delay := rfl
@[simp] theorem projAbs_nodes :
    (projAbs st).nodes = projSeats st.extra.dir st.extra.pub.2 st.nodes := rfl

theorem honestNode_projAbs {i : Nat} {n : S.Node} :
    HonestNode (projAbs st).nodes i n ↔
      i < st.extra.pub.2.size ∧
        HonestNode st.nodes (toFull st.extra.dir st.extra.pub.2 i) (.member n) := by
  simp only [HonestNode, projAbs_nodes, projSeats_getElem?]
  split_ifs with hi
  · simp only [hi, true_and, Option.some.injEq]
    rcases st.nodes[toFull st.extra.dir st.extra.pub.2 i]? with _ | _ | s
    · simp
    · simp
    · rcases s with n' | _
      · simp
      · simp
  · simp [hi]

variable {z st}
variable (hsub : Sub st.extra.pub.2 st.extra.dir)
  (hs : SeatsOk st.extra.dir st.extra.pub.2 st.nodes)

include hs in
theorem honestLift_iff {j : Nat} {n : S.Node} :
    (HonestNode (liftNodes z st) j n ∧
        (toMember st.extra.dir st.extra.pub.2 j).isSome = true) ↔
      ((toMember st.extra.dir st.extra.pub.2 j).isSome = true ∧
        HonestNode st.nodes j (.member n)) := by
  simp only [HonestNode, liftNodes_getElem?]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rcases hj : st.nodes[j]? with _ | _ | s
    · simp [hj] at h1
    · simp [hj] at h1
    · obtain ⟨n', hn'⟩ := (hs.2 j s hj).2 h2
      subst hn'
      simp only [hj, Option.map_some, unseat, Option.some.injEq] at h1
      rw [h1]
  · rintro ⟨h2, h1⟩
    exact ⟨by simp [h1, unseat], h2⟩

include hsub hs in
theorem honestLift_toFull {i : Nat} (hi : i < st.extra.pub.2.size) {n : S.Node} :
    (HonestNode (liftNodes z st) (toFull st.extra.dir st.extra.pub.2 i) n ∧
        (toMember st.extra.dir st.extra.pub.2
          (toFull st.extra.dir st.extra.pub.2 i)).isSome = true) ↔
      HonestNode (projAbs st).nodes i n := by
  rw [honestLift_iff hs, honestNode_projAbs, toMember_toFull hsub hi]
  simp [hi]

include hsub hs in
theorem honestLift_of_toMember {dest i : Nat}
    (hv : toMember st.extra.dir st.extra.pub.2 dest = some i) {n : S.Node} :
    (HonestNode (liftNodes z st) dest n ∧
        (toMember st.extra.dir st.extra.pub.2 dest).isSome = true) ↔
      HonestNode (projAbs st).nodes i n := by
  obtain ⟨hi, -, he⟩ := toMember_some hv
  rw [← he]
  exact honestLift_toFull hsub hs hi

include hsub hs in
theorem forall_honestLift_iff (P : Nat → S.Node → Prop) :
    (∀ j n, HonestNode (liftNodes z st) j n ∧
        (toMember st.extra.dir st.extra.pub.2 j).isSome = true → P j n) ↔
      (∀ i n, HonestNode (projAbs st).nodes i n →
        P (toFull st.extra.dir st.extra.pub.2 i) n) := by
  constructor
  · intro h i n hn
    have hi := (honestNode_projAbs st).1 hn |>.1
    exact h _ n ((honestLift_toFull hsub hs hi).2 hn)
  · intro h j n hj
    obtain ⟨hm, hj'⟩ := (honestLift_iff hs).1 hj
    obtain ⟨i, hv⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨hi, -, he⟩ := toMember_some hv
    have := h i n ((honestLift_toFull hsub hs hi).1 (he ▸ hj))
    rwa [he] at this

include hsub hs in
theorem exists_honestLift_iff (P : Nat → S.Node → Prop) :
    (∃ j n, (HonestNode (liftNodes z st) j n ∧
        (toMember st.extra.dir st.extra.pub.2 j).isSome = true) ∧ P j n) ↔
      (∃ i n, HonestNode (projAbs st).nodes i n ∧
        P (toFull st.extra.dir st.extra.pub.2 i) n) := by
  constructor
  · rintro ⟨j, n, hj, hp⟩
    obtain ⟨hm, hj'⟩ := (honestLift_iff hs).1 hj
    obtain ⟨i, hv⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨hi, -, he⟩ := toMember_some hv
    exact ⟨i, n, (honestLift_toFull hsub hs hi).1 (he ▸ hj), he ▸ hp⟩
  · rintro ⟨i, n, hn, hp⟩
    have hi := (honestNode_projAbs st).1 hn |>.1
    exact ⟨_, n, (honestLift_toFull hsub hs hi).2 hn, hp⟩

include hsub hs in
theorem liftNodes_toFull {i : Nat} (hi : i < st.extra.pub.2.size) :
    (liftNodes z st)[toFull st.extra.dir st.extra.pub.2 i]? =
      some ((projAbs st).nodes[i]?.get!) := by
  rw [liftNodes_getElem?]
  simp only [projAbs_nodes, projSeats_getElem?, hi, ↓reduceIte, Option.get!_some]
  rcases hj : st.nodes[toFull st.extra.dir st.extra.pub.2 i]? with _ | _ | s
  · exfalso
    have := List.getElem?_eq_none_iff.1 hj
    have := toFull_lt hsub hi
    have := hs.1
    omega
  · rfl
  · rcases s with n | _
    · rfl
    · exfalso
      have h := (hs.2 _ _ hj).2 (by rw [toMember_toFull hsub hi]; rfl)
      obtain ⟨n, hn⟩ := h
      cases hn

include hsub hs in
theorem liftNodes_getElem_toFull {i : Nat} (hi : i < st.extra.pub.2.size)
    (hk : toFull st.extra.dir st.extra.pub.2 i < (liftNodes z st).length) :
    (liftNodes z st)[toFull st.extra.dir st.extra.pub.2 i]'hk =
      (projAbs st).nodes[i]?.get! := by
  rw [List.getElem_eq_iff hk]
  exact liftNodes_toFull hsub hs hi

include hsub hs in
theorem count_honest_lift :
    Partition.count (EnumeratedNetwork.honestNodes (projAbs st).nodes) =
      Partition.count (Dafny.Seq.gen (liftNodes z st).length
        (fun j : Fin (liftNodes z st).length => (liftNodes z st)[j].isSome &&
          (toMember st.extra.dir st.extra.pub.2 j.val).isSome)) := by
  rw [honestNodes_eq_gen]
  apply count_gen_members hsub (by simp) (by simp [hs.1])
  · intro i hi
    have hk : toFull st.extra.dir st.extra.pub.2 i < (liftNodes z st).length := by
      rw [liftNodes_length, hs.1]; exact toFull_lt hsub hi
    have hk2 : i < (projSeats st.extra.dir st.extra.pub.2 st.nodes).length := by
      simpa using hi
    have e1 := liftNodes_getElem_toFull hsub hs hi hk
    have e2 := getElem_eq_get! _ hk2
    simp only [Fin.getElem_fin, projAbs_nodes, e1, e2, toMember_toFull hsub hi,
      Option.isSome_some, Bool.and_true]
  · intro j hj hv
    simp [hv]

theorem projBase_member {dest i : Nat}
    (hv : toMember st.extra.dir st.extra.pub.2 dest = some i)
    (ctx : S.Context) (l : EnumeratedNetwork.LocalTransition NN) :
    projBase st.extra.dir st.extra.pub.2
        (EnumeratedNetwork.Transition.local_ dest ctx l) =
      .local_ i ctx (projLocal st.extra.dir st.extra.pub.2 l) := by
  simp [projBase, hv]

theorem projBase_nonmember {dest : Nat}
    (hv : toMember st.extra.dir st.extra.pub.2 dest = none)
    (ctx : S.Context) (l : EnumeratedNetwork.LocalTransition NN) :
    projBase st.extra.dir st.extra.pub.2
        (EnumeratedNetwork.Transition.local_ dest ctx l) = .global .noop := by
  simp [projBase, hv]

theorem projAtr_member {dest i : Nat}
    (hv : toMember st.extra.dir st.extra.pub.2 dest = some i)
    (ctx : S.Context) (l : EnumeratedNetwork.LocalTransition NN)
    (abs : S.ExtraTransition) :
    projAtr st (⟨.local_ dest ctx l, abs⟩ : (sig S).Transition NN) =
      ⟨.local_ i ctx (projLocal st.extra.dir st.extra.pub.2 l), abs⟩ := by
  simp [projAtr, projBase_member hv]

theorem projAtr_nonmember {dest : Nat}
    (hv : toMember st.extra.dir st.extra.pub.2 dest = none)
    (ctx : S.Context) (l : EnumeratedNetwork.LocalTransition NN)
    (abs : S.ExtraTransition) :
    projAtr st (⟨.local_ dest ctx l, abs⟩ : (sig S).Transition NN) =
      ⟨.global .noop, abs⟩ := by
  simp [projAtr, projBase_nonmember hv]

theorem projAtr_global (g : EnumeratedNetwork.GlobalTransition)
    (abs : S.ExtraTransition) :
    projAtr st (⟨.global g, abs⟩ : (sig S).Transition NN) = ⟨.global g, abs⟩ := by
  simp [projAtr, projBase]

theorem transitionEvent_dest {C : Type} (crypto : Cryptosystem NN) (i dest : Nat)
    (ctx : C) (l : EnumeratedNetwork.LocalTransition NN) :
    EnumeratedNetwork.transitionEvent crypto (.local_ i ctx l) =
      EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) := by
  rcases l with _ | t | ⟨c, src, msg, ps⟩ <;> rfl

theorem transitionEvent_member (crypto : Cryptosystem NN) {dest i : Nat}
    (hv : toMember st.extra.dir st.extra.pub.2 dest = some i)
    (ctx : S.Context) (l : EnumeratedNetwork.LocalTransition NN) :
    EnumeratedNetwork.transitionEvent
        (memberCryptoAt st.extra.dir crypto st.extra.pub.2)
        (.local_ i ctx (projLocal st.extra.dir st.extra.pub.2 l)) =
      EnumeratedNetwork.transitionEvent crypto (.local_ i ctx l) := by
  rw [← ZeroExtensionNetwork.transitionEvent_projAt crypto hv,
    transitionEvent_dest]

variable (vx : ProofBuilder.Vertex S NN) (crypto : Cryptosystem NN)
  (codec : Codec.Bytes M) (pc : PrivateCall PC)

theorem node'_member_iff (tr : (sig S).Transition NN) (id : Nat) (s : Seat S.Node) :
    (∃ n, (vertex vx).node' crypto codec pc st tr id s = .member n) ↔
      ∃ n, s = .member n := by
  rcases s with n | _
  · simp only [vertex, node']
    constructor
    · intro _; exact ⟨n, rfl⟩
    · intro _
      split_ifs
      · exact ⟨n, rfl⟩
      · split <;> exact ⟨_, rfl⟩
  · simp [vertex, node']

theorem extra'_dir (tr : (sig S).Transition NN) :
    ((vertex vx).extra' crypto codec pc st tr).dir = st.extra.dir := by
  simp only [vertex, extra']
  split <;> rfl

theorem extra'_pub (tr : (sig S).Transition NN) :
    ((vertex vx).extra' crypto codec pc st tr).pub = st.extra.pub := by
  simp only [vertex, extra']
  split <;> rfl

noncomputable abbrev znext (tr : (sig S).Transition NN) : (sig S).State :=
  ProofBuilder.next (vertex vx).Tickp ((vertex vx).extra' crypto codec pc)
    ((vertex vx).node' crypto codec pc) st tr

theorem znext_extra (tr : (sig S).Transition NN) :
    (znext (st := st) vx crypto codec pc tr).extra = st.extra ∨
      (znext (st := st) vx crypto codec pc tr).extra =
        (vertex vx).extra' crypto codec pc st tr := by
  simp only [znext, ProofBuilder.next]
  split_ifs
  · exact Or.inl rfl
  · rcases tr with ⟨base, abs⟩
    rcases base with g | ⟨dest, ctx, l⟩
    · rcases g <;> simp
    · simp

theorem znext_extra_local (tr : (sig S).Transition NN) {dest : Nat}
    {c : S.Context} {l : EnumeratedNetwork.LocalTransition NN}
    (hb : tr.base = .local_ dest c l) :
    (znext (st := st) vx crypto codec pc tr).extra =
      (vertex vx).extra' crypto codec pc st tr := by
  simp only [znext, ProofBuilder.next, hb]
  simp

theorem znext_nodes (tr : (sig S).Transition NN) :
    (znext (st := st) vx crypto codec pc tr).nodes = st.nodes ∨
      (znext (st := st) vx crypto codec pc tr).nodes =
        ProofBuilder.nextNodes ((vertex vx).node' crypto codec pc) st tr := by
  simp only [znext, ProofBuilder.next]
  split_ifs
  · exact Or.inl rfl
  · rcases tr with ⟨base, abs⟩
    rcases base with g | ⟨dest, ctx, l⟩
    · rcases g <;> simp
    · simp

include hs in
theorem seatsOk_znext (tr : (sig S).Transition NN) :
    SeatsOk (znext (st := st) vx crypto codec pc tr).extra.dir
      (znext (st := st) vx crypto codec pc tr).extra.pub.2
      (znext (st := st) vx crypto codec pc tr).nodes := by
  have hd : (znext (st := st) vx crypto codec pc tr).extra.dir = st.extra.dir := by
    rcases znext_extra (st := st) vx crypto codec pc tr with h | h <;> rw [h]
    exact extra'_dir vx crypto codec pc tr
  have hp : (znext (st := st) vx crypto codec pc tr).extra.pub = st.extra.pub := by
    rcases znext_extra (st := st) vx crypto codec pc tr with h | h <;> rw [h]
    exact extra'_pub vx crypto codec pc tr
  rw [hd, hp]
  rcases znext_nodes (st := st) vx crypto codec pc tr with h | h <;> rw [h]
  · exact hs
  · refine ⟨?_, fun j s hj => ?_⟩
    · rw [ProofBuilder.nextNodes_spec]
      exact hs.1
    · rw [AbstractProtocolImplementation.nextNodes_getElem?] at hj
      rcases hj' : st.nodes[j]? with _ | _ | s0
      · simp [hj'] at hj
      · simp [hj'] at hj
      · simp only [hj', Option.map_some, Option.some.injEq] at hj
        subst hj
        rw [node'_member_iff]
        exact hs.2 j s0 hj'

end

end ZeroExtensionLift
