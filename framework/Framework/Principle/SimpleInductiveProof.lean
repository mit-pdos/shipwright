import Framework.Principle.SimpleInductive
import Framework.Principle.PairOrderProof

open Classical

namespace SimpleInductive

theorem identity_refines {State Transition Task : Type}
    (spec : SimpleSpec.T State Transition Task) :
    Refines identityRefinement spec spec := by
  refine ⟨Orders.nat_spec, ?_, ?_, ?_⟩
  · intro st h
    exact ⟨trivial, h⟩
  · intro st trans _
    exact ⟨trivial, rfl⟩
  · intro atask st trans
    simp only [RefinesTask]
    intro _
    by_cases hf : spec.Fair atask st trans
    · exact Or.inl hf
    · exact Or.inr (Or.inr ⟨hf, rfl, rfl⟩)

theorem congruence {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix)
    (ref' : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask)
    (h1 : Refines ref cspec aspec)
    (h2 : ref' = { ref with st := ref'.st, tr := ref'.tr })
    (h3 : Function_.Equiv ref.st ref'.st)
    (h4 : TransitionEquiv ref.tr ref'.tr) :
    Refines ref' cspec aspec := by
  have hst : ref'.st = ref.st := (funext h3).symm
  have htr : ref'.tr = ref.tr := funext fun a => funext fun b => (h4 a b).symm
  rw [hst, htr] at h2
  subst h2
  exact h1

theorem transitivity
    {State1 Transition1 Task1 Prefix1 State2 Transition2 Task2 Prefix2 State3
    Transition3 Task3 : Type}
    (ref12 : Refinement State1 Transition1 Task1 State2
        Transition2 Task2 Prefix1)
    (ref23 : Refinement State2 Transition2 Task2 State3
        Transition3 Task3 Prefix2)
    (spec1 : SimpleSpec.T State1 Transition1 Task1)
    (spec2 : SimpleSpec.T State2 Transition2 Task2)
    (spec3 : SimpleSpec.T State3 Transition3 Task3)
    (h1 : Refines ref12 spec1 spec2) (h2 : Refines ref23 spec2 spec3) :
    Refines (compose ref12 ref23) spec1 spec3 := by
  obtain ⟨hwf12, hinit12, hlocal12, htask12⟩ := h1
  obtain ⟨hwf23, hinit23, hlocal23, htask23⟩ := h2
  refine ⟨PairOrder.f_spec _ _ ⟨hwf23, hwf12⟩, ?_, ?_, ?_⟩
  ·
    intro st1 hinit1
    obtain ⟨hinv1, hinit2⟩ := hinit12 st1 hinit1
    obtain ⟨hinv2, hinit3⟩ := hinit23 _ hinit2
    exact ⟨⟨hinv1, hinv2⟩, hinit3⟩
  ·
    intro st1 trans1 hinv
    obtain ⟨hinv1, hinv2⟩ := hinv
    obtain ⟨hinv1', hst2'⟩ := hlocal12 st1 trans1 hinv1
    obtain ⟨hinv2', hst3'⟩ :=
        hlocal23 (ref12.st st1) (ref12.tr st1 trans1) hinv2
    refine ⟨⟨hinv1', ?_⟩, ?_⟩
    · show ref23.Invar (ref12.st (spec1.next st1 trans1))
      rw [hst2']; exact hinv2'
    · show ref23.st (ref12.st (spec1.next st1 trans1)) = _
      rw [hst2']; exact hst3'
  ·
    intro task3 st1 trans1 hinv
    obtain ⟨hinv1, hinv2⟩ := hinv
    have hl12 := hlocal12 st1 trans1 hinv1
    have hst2' := hl12.2
    have ht23 := htask23 task3 (ref12.st st1) (ref12.tr st1 trans1) hinv2
    rw [← hst2'] at ht23
    simp only [compose, composeMeasure, Function_.compose,
      SimpleInductiveExtended.composeTransition, PairOrder.F,
        Function.comp_apply]
    rcases ht23 with hf3 | hlt | ⟨hnf2, hpfx, htask⟩
    · exact Or.inl hf3
    · exact Or.inr (Or.inl (Or.inl hlt))
    · have ht12 :=
          htask12 (ref23.measure task3 (ref12.st st1)).2 st1 trans1 hinv1
      rcases ht12 with hf2 | hlt | ⟨hnf1, hpfx1, htask1⟩
      · exact absurd hf2 hnf2
      · refine Or.inr (Or.inl (Or.inr ⟨hpfx.symm, ?_⟩))
        rw [← htask]; exact hlt
      · refine Or.inr (Or.inr ⟨hnf1, ?_, ?_⟩)
        · rw [hpfx, hpfx1, htask]
        · rw [htask1, htask]

theorem refines_embedded
    {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix Carrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask)
    (h : Refines ref cspec aspec) :
    SimpleInductiveExtended.Refines (embed (Carrier := Carrier) ref)
      cspec aspec := by
  obtain ⟨hwf, hinit, hlocal, htask⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro less hless
    exact PairOrder.f_spec _ _ ⟨hwf, hless⟩
  · intro st hi
    exact hinit st hi
  · intro st trans hi
    exact hlocal st trans hi
  · intro less atask st st' trans trans' mu mu' hla
    obtain ⟨hst', hinv, _, hmf⟩ := hla
    have ht := htask atask st trans hinv
    rw [← hst'] at ht
    simp only [SimpleInductiveExtended.MeasuresFor, embed,
      EmbedLess, embedMeasure, PairOrder.F]
    rcases ht with hf | hlt | ⟨hnf, hpfx, hct⟩
    · exact Or.inl hf
    · exact Or.inr (Or.inl hlt)
    · rcases hmf (ref.measure atask st).2 with hcf | hcl
      · exact absurd hcf hnf
      · refine Or.inr (Or.inr ⟨hpfx.symm, ?_⟩)
        rw [← hct]; exact hcl

theorem refines_embedded_c
    {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix Carrier : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask)
    (h : Refines ref cspec aspec) :
    SimpleInductiveExtended.Refines (embed (Carrier := Carrier) ref) cspec
      aspec :=
  refines_embedded ref cspec aspec h

theorem refines_of_semirefines
    {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask)
    (cond : ConcreteState → ConcreteTransition → Prop)
    (hcond : ∀ st trans, cond st trans)
    (h : Semirefines (withCond ref cond) cspec aspec) :
    Refines ref cspec aspec := by
  obtain ⟨hwf, hinit, hlocal, htask⟩ := h
  exact
    ⟨hwf, hinit, fun st trans hinv => hlocal st trans ⟨hcond st trans, hinv⟩,
    fun atask st trans hinv => htask atask st trans ⟨hcond st trans, hinv⟩⟩

theorem semirefines_of_refines
    {ConcreteState ConcreteTransition ConcreteTask AbstractState
    AbstractTransition AbstractTask Prefix : Type}
    (ref : Refinement ConcreteState ConcreteTransition
      ConcreteTask AbstractState AbstractTransition AbstractTask Prefix)
    (cspec : SimpleSpec.T ConcreteState ConcreteTransition ConcreteTask)
    (aspec : SimpleSpec.T AbstractState AbstractTransition AbstractTask)
    (cond : ConcreteState → ConcreteTransition → Prop)
    (h : Refines ref cspec aspec) :
    Semirefines (withCond ref cond) cspec aspec := by
  obtain ⟨hwf, hinit, hlocal, htask⟩ := h
  exact ⟨hwf, hinit, fun st trans hinv => hlocal st trans hinv.2,
    fun atask st trans hinv => htask atask st trans hinv.2⟩

theorem extension
    {State1 Transition1 Task1 Prefix1 State2 Transition2 Task2 Prefix2 State3
    Transition3 Task3 : Type}
    (ref12 : Refinement State1 Transition1 Task1 State2
        Transition2 Task2 Prefix1)
    (ref23 : Semirefinement State2 Transition2 Task2 State3
        Transition3 Task3 Prefix2)
    (spec1 : SimpleSpec.T State1 Transition1 Task1)
    (spec2 : SimpleSpec.T State2 Transition2 Task2)
    (spec3 : SimpleSpec.T State3 Transition3 Task3)
    (h1 : Extensible ref12 ref23) (h2 : Refines ref12 spec1 spec2)
    (h3 : Semirefines ref23 spec2 spec3) :
    Refines (extend ref12 ref23) spec1 spec3 := by
  obtain ⟨hwf12, hinit12, hlocal12, htask12⟩ := h2
  obtain ⟨hwf23, hinit23, hlocal23, htask23⟩ := h3
  refine ⟨PairOrder.f_spec _ _ ⟨hwf23, hwf12⟩, ?_, ?_, ?_⟩
  ·
    intro st1 hinit1
    obtain ⟨hinv1, hinit2⟩ := hinit12 st1 hinit1
    obtain ⟨hinv2, hinit3⟩ := hinit23 _ hinit2
    exact ⟨⟨hinv1, hinv2⟩, hinit3⟩
  ·
    intro st1 trans1 hinv
    obtain ⟨hinv1, hinv2⟩ := hinv
    have hcond := h1 st1 trans1 hinv1
    obtain ⟨hinv1', hst2'⟩ := hlocal12 st1 trans1 hinv1
    obtain ⟨hinv2', hst3'⟩ :=
        hlocal23 (ref12.st st1) (ref12.tr st1 trans1) ⟨hcond, hinv2⟩
    refine ⟨⟨hinv1', ?_⟩, ?_⟩
    · show ref23.Invar (ref12.st (spec1.next st1 trans1))
      rw [hst2']; exact hinv2'
    · show ref23.st (ref12.st (spec1.next st1 trans1)) = _
      rw [hst2']; exact hst3'
  ·
    intro task3 st1 trans1 hinv
    obtain ⟨hinv1, hinv2⟩ := hinv
    have hcond := h1 st1 trans1 hinv1
    have hst2' := (hlocal12 st1 trans1 hinv1).2
    have ht23 :=
        htask23 task3 (ref12.st st1) (ref12.tr st1 trans1) ⟨hcond, hinv2⟩
    rw [← hst2'] at ht23
    simp only [extend, composeMeasure, Function_.compose,
      SimpleInductiveExtended.composeTransition, PairOrder.F,
        Function.comp_apply]
    rcases ht23 with hf3 | hlt | ⟨hnf2, hpfx, htask⟩
    · exact Or.inl hf3
    · exact Or.inr (Or.inl (Or.inl hlt))
    · have ht12 :=
          htask12 (ref23.measure task3 (ref12.st st1)).2 st1 trans1 hinv1
      rcases ht12 with hf2 | hlt | ⟨hnf1, hpfx1, htask1⟩
      · exact absurd hf2 hnf2
      · refine Or.inr (Or.inl (Or.inr ⟨hpfx.symm, ?_⟩))
        rw [← htask]; exact hlt
      · refine Or.inr (Or.inr ⟨hnf1, ?_, ?_⟩)
        · rw [hpfx, hpfx1, htask]
        · rw [htask1, htask]

end SimpleInductive
