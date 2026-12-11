import Framework.Link.Abstract

open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace JoinNetwork2

def computeParams0 {PP0 PP1 : Type} (params : List (Option (PP0 × PP1))) :
    List (Option PP0) :=
  Dafny.Seq.gen params.length (fun i : Fin params.length =>
    match params[i] with
    | some p => some p.1
    | none => none)

def computeParams1 {PP0 PP1 : Type} (params : List (Option (PP0 × PP1))) :
    List (Option PP1) :=
  Dafny.Seq.gen params.length (fun i : Fin params.length =>
    match params[i] with
    | some p => some p.2
    | none => none)

inductive Sum2 (TT0 TT1 : Type) where
  | t0 (v : TT0)
  | t1 (v : TT1)
  deriving DecidableEq

def Less {P0 P1 : Type} (less0 : Order.T P0) (less1 : Order.T P1) :
    Order.T (Sum2 P0 P1) :=
  fun (mu : Sum2 P0 P1) (mu' : Sum2 P0 P1) =>
    (match mu, mu' with | .t0 x, .t0 x' => less0 x x' | _, _ => False) ∨
    (match mu, mu' with | .t1 x, .t1 x' => less1 x x' | _, _ => False)

end JoinNetwork2

namespace JoinNetwork2Implementation

theorem wellFoundedTrace {Carrier : Type} (less : Order.T Carrier)
    (tr : Trace.T Carrier) (fn : Trace.T Carrier → Trace.T Nat)
    (h : Order.WellFoundedTraceMeasure less tr fn) :
    Order.WellFoundedTrace less tr :=
  ⟨fn, h⟩

theorem less_side_measure0 {P0 P1 : Type} (less0 : Order.T P0)
    (h : Order.WellFounded less0) (tr : Trace.T (JoinNetwork2.Sum2 P0 P1)) :
    ∃ m : Nat → Nat, ∀ k x x', Trace.at_ tr k = .t0 x →
      Trace.at_ tr (k+1) = .t0 x' → less0 x' x → m (k+1) < m k := by
  by_cases hx : ∃ k x, Trace.at_ tr k = .t0 x
  · obtain ⟨_, x0, -⟩ := hx
    let fn : JoinNetwork2.Sum2 P0 P1 → P0 :=
        fun x => match x with | .t0 a => a | .t1 _ => x0
    obtain ⟨g, hg⟩ := h (Trace.map fn tr)
    refine ⟨fun k => Trace.at_ (g (Trace.map fn tr)) k, ?_⟩
    intro k x x' hk hk' hl
    apply hg k
    simp only [Order.TraceLess, SpecContextual.trace_map_at, hk, hk', fn]
    exact hl
  · exact ⟨fun _ => 0, fun k x _ hk => absurd ⟨k, x, hk⟩ hx⟩

theorem less_side_measure1 {P0 P1 : Type} (less1 : Order.T P1)
    (h : Order.WellFounded less1) (tr : Trace.T (JoinNetwork2.Sum2 P0 P1)) :
    ∃ m : Nat → Nat, ∀ k x x', Trace.at_ tr k = .t1 x →
      Trace.at_ tr (k+1) = .t1 x' → less1 x' x → m (k+1) < m k := by
  by_cases hx : ∃ k x, Trace.at_ tr k = .t1 x
  · obtain ⟨_, x1, -⟩ := hx
    let fn : JoinNetwork2.Sum2 P0 P1 → P1 :=
        fun x => match x with | .t1 a => a | .t0 _ => x1
    obtain ⟨g, hg⟩ := h (Trace.map fn tr)
    refine ⟨fun k => Trace.at_ (g (Trace.map fn tr)) k, ?_⟩
    intro k x x' hk hk' hl
    apply hg k
    simp only [Order.TraceLess, SpecContextual.trace_map_at, hk, hk', fn]
    exact hl
  · exact ⟨fun _ => 0, fun k x _ hk => absurd ⟨k, x, hk⟩ hx⟩

theorem less_wellFounded {P0 P1 : Type} (less0 : Order.T P0)
    (less1 : Order.T P1) (h1 : Order.WellFounded less0)
    (h2 : Order.WellFounded less1) :
    Order.WellFounded (JoinNetwork2.Less less0 less1) := by
  intro tr
  obtain ⟨m0, hm0⟩ := less_side_measure0 (P1 := P1) less0 h1 tr
  obtain ⟨m1, hm1⟩ := less_side_measure1 (P0 := P0) less1 h2 tr
  let fnn : Trace.T (JoinNetwork2.Sum2 P0 P1) → Trace.T Nat := fun _ =>
    { states := fun k => match Trace.at_ tr
        k with | .t0 _ => m0 k | .t1 _ => m1 k, offset := 0 }
  refine wellFoundedTrace _ tr fnn ?_
  intro k hk
  have hfnn : ∀ j, Trace.at_ (fnn tr) j =
      (match Trace.at_ tr j with | .t0 _ => m0 j | .t1 _ => m1 j) := fun j => by
    simp only [Trace.at_, fnn, Nat.zero_add]
  simp only [Order.TraceLess, JoinNetwork2.Less, Order.NatLess, hfnn] at hk ⊢
  rcases hA : Trace.at_ tr k with x | x <;> rcases hB : Trace.at_ tr (k+1) with x' | x' <;>
    simp only [hA, hB] at hk ⊢ <;> simp only [or_false, false_or] at hk
  · exact hm0 k x x' hA hB hk
  · exact hm1 k x x' hA hB hk

noncomputable def localInput {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (st : EnumeratedNetwork.State Node) (dest : Nat) (ctx : Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    Runtime.Input Buffer Context LazySignature :=
  { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed
      (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0),
    env := ∅, ctx := ctx,
    evt :=
      EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l) }

theorem nextState_local_ok {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (handle : EnumeratedNetwork.Handler Node Context Nonce)
    (st : EnumeratedNetwork.State Node) (dest : Nat)
    (ctx : Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l)) (n : Node)
    (hn : st.nodes[dest]! = some n) :
    EnumeratedNetwork.nextState crypto addr handle st (.local_ dest ctx l) =
      { st with
        sched := EnumeratedNetwork.schedTransmit crypto
          addr (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l))
          (handle n (localInput crypto st dest ctx l)).2 dest,
        nodes := st.nodes.set dest
            (some (handle n (localInput crypto st dest ctx l)).1) } := by
  unfold EnumeratedNetwork.nextState
  simp only [hok, not_true_eq_false, ↓reduceDIte]
  have e : ∀ (o : Option Node) (ho : o.isSome = true), o = some n →
      o.get ho = n := by intro o ho e; subst e; rfl
  rw [e _ _ hn]
  rfl

end JoinNetwork2Implementation

namespace AbstractProtocol2Implementation

theorem honestNodes_eq_length {A B : Type} {a : List (Option A)}
    {b : List (Option B)}
    (h : ProofBuilder.honestNodes a = ProofBuilder.honestNodes b) :
    a.length = b.length := by
  have := congrArg List.length h
  simpa [ProofBuilder.honestNodes, EnumeratedNetwork.honestNodes] using this

theorem honestNodes_eq_isSome {A B : Type} {a : List (Option A)}
    {b : List (Option B)}
    (h : ProofBuilder.honestNodes a = ProofBuilder.honestNodes b) (i : Nat)
    (ha : i < a.length) (hb : i < b.length) : a[i].isSome = b[i].isSome := by
  have := congrArg (fun l => l[i]?) h
  simp [ProofBuilder.honestNodes, EnumeratedNetwork.honestNodes, ha, hb] at this
  exact this

end AbstractProtocol2Implementation

namespace JoinNetwork2

theorem computeParams0_get {A B : Type} (p : List (Option (A × B))) (i : Nat) :
    (JoinNetwork2.computeParams0 p)[i]? = p[i]?.map (Option.map (·.1)) := by
  by_cases hi : i < p.length
  · simp only [JoinNetwork2.computeParams0, Dafny.Seq.gen,
      List.getElem?_ofFn, hi, dite_true,
      List.getElem?_eq_getElem hi, Option.map_some, Fin.getElem_fin]
    split <;> simp_all
  · simp [JoinNetwork2.computeParams0, Dafny.Seq.gen, hi]

theorem computeParams1_get {A B : Type} (p : List (Option (A × B))) (i : Nat) :
    (JoinNetwork2.computeParams1 p)[i]? = p[i]?.map (Option.map (·.2)) := by
  by_cases hi : i < p.length
  · simp only [JoinNetwork2.computeParams1, Dafny.Seq.gen,
      List.getElem?_ofFn, hi, dite_true,
      List.getElem?_eq_getElem hi, Option.map_some, Fin.getElem_fin]
    split <;> simp_all
  · simp [JoinNetwork2.computeParams1, Dafny.Seq.gen, hi]

end JoinNetwork2
