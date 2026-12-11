import Async.Link.Abstract
import Framework.HonestNodeProof

open Runtime (NodeID)

namespace ABCBehaviour

theorem always {S T : Type} (next : S → T → S) (σ : Nat → S × T)
    (hnext : ∀ k, (σ (k + 1)).1 = next (σ k).1 (σ k).2) (P : S → Prop)
    (hP : ∀ s t, P s → P (next s t)) (k l : Nat) (hkl : k ≤ l)
    (h : P (σ k).1) : P (σ l).1 := by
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

theorem eventually {S T : Type} (next : S → T → S) (σ : Nat → S × T)
    (hnext : ∀ k, (σ (k + 1)).1 = next (σ k).1 (σ k).2) (F : S → T → Prop)
    (hfair : ∀ k, ∃ j, F (σ (k + j)).1 (σ (k + j)).2) (E D : S → Prop)
    (hpers : ∀ s t, E s → ¬ D (next s t) → E (next s t))
    (hact : ∀ s t, E s → F s t → D (next s t)) (k : Nat) (h : E (σ k).1) :
    ∃ j, k ≤ j ∧ D (σ j).1 := by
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

theorem nextNodes_getElem? {E T N C Nonce : Type}
    (g : Async.ProofBuilder.AbstractState E N →
      Async.AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (s : Async.ProofBuilder.AbstractState E N)
    (t : Async.AbstractNetwork.Transition C Nonce T) (i : Nat) :
    (Async.ProofBuilder.nextNodes g s t)[i]? =
      s.nodes[i]?.map (Option.map (g s t i)) := by
  by_cases hi : i < s.nodes.length
  · rw [List.getElem?_eq_getElem
        (by simpa [Async.ProofBuilder.nextNodes] using hi),
      List.getElem?_eq_getElem hi]
    simp only [Async.ProofBuilder.nextNodes, Dafny.Seq.getElem_gen,
      Option.map_some]
    split <;> simp_all
  · rw [List.getElem?_eq_none
        (by simpa [Async.ProofBuilder.nextNodes] using hi),
      List.getElem?_eq_none (by simpa using hi)]
    rfl

theorem next_getElem? {E T N C Nonce : Type}
    (f : Async.ProofBuilder.AbstractState E N →
      Async.AbstractNetwork.Transition C Nonce T → E)
    (g : Async.ProofBuilder.AbstractState E N →
      Async.AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (s : Async.ProofBuilder.AbstractState E N)
    (t : Async.AbstractNetwork.Transition C Nonce T)
    (hg : ∀ gl, t.base = .global gl → ∀ id n, g s t id n = n) (i : Nat) :
    (Async.ProofBuilder.next f g s t).nodes[i]? =
      s.nodes[i]?.map (Option.map (g s t i)) := by
  obtain ⟨base, abs⟩ := t
  cases base with
  | global gl =>
    have hid := hg gl rfl
    cases gl
    simp only [Async.ProofBuilder.next]
    cases hn : s.nodes[i]? with
    | none => rfl
    | some o =>
      cases o with
      | none => rfl
      | some n => simp [hid]
  | local_ dest ctx l =>
    simp only [Async.ProofBuilder.next]
    exact nextNodes_getElem? g s _ i

theorem next_extra {E T N C Nonce : Type}
    (f : Async.ProofBuilder.AbstractState E N →
      Async.AbstractNetwork.Transition C Nonce T → E)
    (g : Async.ProofBuilder.AbstractState E N →
      Async.AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (s : Async.ProofBuilder.AbstractState E N)
    (t : Async.AbstractNetwork.Transition C Nonce T)
    (hg : ∀ gl, t.base = .global gl → f s t = s.extra) :
    (Async.ProofBuilder.next f g s t).extra = f s t := by
  obtain ⟨base, abs⟩ := t
  cases base with
  | global gl =>
    have hid := hg gl rfl
    cases gl
    simp only [Async.ProofBuilder.next]
    exact hid.symm
  | local_ dest ctx l => rfl

theorem behaviour_of_trace {E T N M C Nonce Task : Type}
    (init : Async.ProofBuilder.AbstractState E N → Prop)
    (f : Async.ProofBuilder.AbstractState E N →
      Async.AbstractNetwork.Transition C Nonce T → E)
    (g : Async.ProofBuilder.AbstractState E N →
      Async.AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (fair : Task → Async.ProofBuilder.AbstractState E N →
      Async.AbstractNetwork.Transition C Nonce T → Prop) (codec : Codec.Bytes M)
    (trace : Trace.T (Async.ProofBuilder.AbstractState E N ×
      Async.AbstractNetwork.Transition C Nonce T))
    (hnext : BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (Async.ProofBuilder.abstractSpec init f g fair codec))
      .next) trace)
    (hfair : ∀ task, BaseTemporal.Property (Spec.temporalInterpretation
      (SimpleSpec.embed (Async.ProofBuilder.abstractSpec init f g fair codec))
      (.fair (.extraF task))) trace) : (∀ k, (Trace.at_ trace (k + 1)).1 =
        Async.ProofBuilder.next f g (Trace.at_ trace k).1
          (Trace.at_ trace k).2) ∧
      ∀ task k, ∃ j, fair task (Trace.at_ trace (k + j)).1
        (Trace.at_ trace (k + j)).2 := by
  refine ⟨fun m => ?_, fun task m => ?_⟩
  · have := hnext m
    simpa [Spec.temporalInterpretation, BaseTemporal.Property,
      Spec.TemporalNext, Function_.arity1, Trace.at_, Trace.shift,
      SimpleSpec.embed, Async.ProofBuilder.abstractSpec, Nat.add_assoc] using
      this
  · obtain ⟨j, hj⟩ := hfair task m
    refine ⟨j, ?_⟩
    simpa [Spec.temporalInterpretation, BaseTemporal.Property,
      Spec.TemporalFair, Function_.arity1, Function.uncurry_def, Trace.at_,
      Trace.shift, SimpleSpec.embed, Async.ProofBuilder.abstractSpec,
      Async.ProofBuilder.Fair, Nat.add_assoc] using hj

end ABCBehaviour
