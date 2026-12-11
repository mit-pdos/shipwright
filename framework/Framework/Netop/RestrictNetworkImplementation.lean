import Framework.Netop.Spec.RestrictNetwork
import Framework.Netaux.NetworkAbstractionProof

open EnumeratedNetwork (Cryptosystem LazySignature)
open Classical

namespace RestrictNetworkImplementation

abbrev RefinementAtT (N C NN AS AT AF AS2 AT2 AF2 P2 : Type) :=
  SimpleInductive.Refinement (AbstractNetwork.State N AS)
  (AbstractNetwork.Transition C NN AT)
  AF
  AS2
  AT2
  AF2
  P2

abbrev RefinementT (N M C NN AS AT AF AS2 AT2 AF2 P2 : Type) :=
  Codec.Bytes M → RefinementAtT N C NN AS AT AF AS2 AT2 AF2 P2

def extendState {N AS AS2 : Type} (ref : EnumeratedNetwork.State N → AS)
    (ref2 : AbstractNetwork.State N AS → AS2) (st : EnumeratedNetwork.State N) : AS2 :=
  ref2 { base := st, abs := ref st }

noncomputable def extendTransition {N M C C0 NN AS AT AT2 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : C)
    (rst : EnumeratedNetwork.State N → AS)
    (rtr : EnumeratedNetwork.State N → EnumeratedNetwork.Transition C NN → AT)
    (rtr2 : AbstractNetwork.State N AS → AbstractNetwork.Transition C0 NN AT →
        AT2) (st : EnumeratedNetwork.State N) (tr : EnumeratedNetwork.Transition C0 NN) : AT2 :=
  let ast : AbstractNetwork.State N AS := { base := st, abs := rst st }
  let wtr := RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr
  let ytr := NetworkAbstraction.interpretTransition rtr st wtr
  let ftr := NetworkAbstraction.filterTransition st tr

  let aytr : AbstractNetwork.Transition C0 NN AT :=
      { base := ftr, abs := ytr.abs }
  rtr2 ast aytr

def extendMeasure {N AS AF P AF2 P2 : Type} (st1 : EnumeratedNetwork.State N → AS)
    (measure1 : AF → EnumeratedNetwork.State N → P × EnumeratedNetwork.Task)
    (measure2 : AF2 → AbstractNetwork.State N AS → P2 × AF) (task2 : AF2)
    (st : EnumeratedNetwork.State N) : (P2 × P) × EnumeratedNetwork.Task :=
  let ast := st1 st
  let p2 := (measure2 task2 { base := st, abs := ast }).1
  let task1 := (measure2 task2 { base := st, abs := ast }).2
  let p1 := (measure1 task1 st).1
  let task := (measure1 task1 st).2
  ((p2, p1), task)

def ExtendInvar {N AS : Type} (ref : EnumeratedNetwork.State N → AS)
    (invar : EnumeratedNetwork.State N → Prop)
    (invar2 : AbstractNetwork.State N AS → Prop)
    (xinvar : EnumeratedNetwork.State N → AS → Prop) (st : EnumeratedNetwork.State N) : Prop :=
  let ast := ref st

  invar st ∧
  invar2 { base := st, abs := ast } ∧
  xinvar st ast

noncomputable def extend {N M C NN AS AT AF P C0 AS2 AT2 AF2 P2 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : C)
    (ref : NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)
    (ref2 : RefinementT N M C0 NN AS AT AF AS2 AT2 AF2 P2)
    (xinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop) :
    NetworkAbstraction.AbstractRefinement N M C0 NN AS2 AT2 AF2 (P2 × P) :=
  fun (codec : Codec.Bytes M) =>
    let eref := ref codec
    let eref2 := ref2 codec
    let exinvar := NetworkAbstraction.EncodeCrossInvar codec xinvar

    { Less := PairOrder.F eref2.Less eref.Less,
      st := extendState eref.st eref2.st,
      tr := extendTransition fn crypto codec ctx0 eref.st eref.tr eref2.tr,
      measure := extendMeasure eref.st eref.measure eref2.measure,
      Invar := ExtendInvar eref.st eref.Invar eref2.Invar exinvar }

theorem filter_wrap {N M C NN C0 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : C)
    (st : EnumeratedNetwork.State N) (tr : EnumeratedNetwork.Transition C0 NN) :
    NetworkAbstraction.filterTransition st
        (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) =
      RestrictNetwork.wrapTransition fn crypto codec ctx0 st
        (NetworkAbstraction.filterTransition st tr) := by
  rcases tr with g | ⟨dest, c, l⟩
  · by_cases h : EnumeratedNetwork.TickOk st.sched st.nodes.length <;> cases g <;> simp
        [h, RestrictNetwork.wrapTransition, NetworkAbstraction.filterTransition]
  · have hf : NetworkAbstraction.filterTransition st
        (EnumeratedNetwork.Transition.local_ dest c l) =
        .local_ dest c l := by simp [NetworkAbstraction.filterTransition]
    rw [hf]
    simp only [RestrictNetwork.wrapTransition]
    split <;> cases l <;> simp [NetworkAbstraction.filterTransition]

theorem fair_wrap {N M C NN C0 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : C)
    (task : EnumeratedNetwork.Task) (st : EnumeratedNetwork.State N)
    (tr : EnumeratedNetwork.Transition C0 NN) : SimpleNetwork.Fair task st
      (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) ↔
      SimpleNetwork.Fair task st tr := by
  rcases tr with g | ⟨dest, c, l⟩
  · simp only [RestrictNetwork.wrapTransition]
    cases g <;> cases task <;> rfl
  · simp only [RestrictNetwork.wrapTransition]
    split <;> cases l <;> rfl

theorem next_wrap {PP N M C NN C0 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes M) (ctx0 : C)
    (prog1 : NetworkAbstraction.Program PP N M C)
    (st : EnumeratedNetwork.State N) (tr : EnumeratedNetwork.Transition C0 NN) :
    EnumeratedNetwork.next crypto addr (RestrictProgram.handle fn prog1.handle codec) st tr =
      EnumeratedNetwork.next crypto addr (prog1.handle codec) st
        (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) := by
  rcases tr with g | ⟨dest, c, l⟩
  · simp only [RestrictNetwork.wrapTransition, EnumeratedNetwork.next, EnumeratedNetwork.nextState,
      EnumeratedNetwork.TransitionOk]
    by_cases h : EnumeratedNetwork.TickOk st.sched st.nodes.length <;>
        cases g <;> simp [h]
  · simp only [RestrictNetwork.wrapTransition]
    split
    next hd =>
      cases l <;>
        simp [EnumeratedNetwork.next, EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk, hd,
        RestrictProgram.handle, RestrictProgram.input, EnumeratedNetwork.transitionEvent,
        EnumeratedNetwork.schedHandle]
    next hd =>
      have h1 : ∀ l : EnumeratedNetwork.LocalTransition NN,
          ¬ EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest c l) := by
        intro l h; exact hd ⟨h.1, h.2.1⟩
      have h2 : ∀ l : EnumeratedNetwork.LocalTransition NN,
          ¬ EnumeratedNetwork.TransitionOk st
            (EnumeratedNetwork.Transition.local_ dest ctx0 l) := by
        intro l h; exact hd ⟨h.1, h.2.1⟩
      cases l <;>
        simp only [EnumeratedNetwork.next, EnumeratedNetwork.nextState, h1, h2, not_false_eq_true,
        dite_true] <;> rfl

theorem extension {PP N M C NN AS AT AF P C0 AS2 AT2 AF2 P2 : Type}
    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes M)
    (params : List (Option PP)) (ctx0 : C)

    (ref1 : NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)
    (prog1 : NetworkAbstraction.Program PP N M C)

    (ref2 : RefinementT N M C0 NN AS AT AF AS2 AT2 AF2 P2)
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature → C)
    (eqv1 : C → C → Prop)
    (eqv2 : C0 → C0 → Prop)

    (spec1 : Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF)
    (xinvar1 : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)

    (spec2 : Codec.Bytes M → SimpleSpec.T AS2
        (AbstractNetwork.Transition C0 NN AT2) AF2)
    (xinvar2 : Codec.Bytes M → EnumeratedNetwork.State N → AS2 → Prop)

    (cond1 : AS → AbstractNetwork.Transition C NN AT → Prop)
    (cond2 : AS2 → AbstractNetwork.Transition C0 NN AT2 → Prop)

    (h1 : NetworkAbstraction.SoundnessConditions crypto addr codec eqv1 params ref1
        prog1 spec1 xinvar1 cond1)
    (h2 : RestrictNetwork.SoundnessConditions crypto addr codec ctx0 ref2 fn eqv1
      eqv2 spec1 xinvar1 spec2 xinvar2
      { Binit := (SimpleNetwork.spec (ProgramCodec.program prog1 codec)
          crypto addr params).Init,
        handle := prog1.handle } cond1 cond2) :
    NetworkAbstraction.SoundnessConditions crypto addr codec eqv2 params
      (extend fn crypto codec ctx0 ref1 ref2 xinvar1)
        (RestrictProgram.program fn prog1) spec2
      xinvar2 cond2 := by
  obtain ⟨⟨h1wf, h1rinit, h1rlocal, h1rtask⟩, h1init, h1next, h1hv⟩ := h1
  obtain ⟨hce, hcep, ⟨h2wf, h2sinit, h2slocal, h2stask⟩, h2uinit, h2unext,
    h2ctx⟩ := h2
  have hc1 :
      ∀ st tr, (ref2 codec).Invar { base := st, abs := (ref1 codec).st st } →
      cond2 ((ref2 codec).st { base := st, abs := (ref1 codec).st st })
        (RestrictNetwork.semiInterpretTransition (ref2 codec).tr
          { base := st, abs := (ref1 codec).st st }
          { base := NetworkAbstraction.filterTransition st tr,
            abs := (ref1 codec).tr st
              (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) }) →
      cond1 ((ref1 codec).st st)
        (NetworkAbstraction.interpretTransition (ref1 codec).tr st
          (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr)) := by
    intro st tr hinv2 hcond
    have := h2ctx _ _ ⟨hinv2, hcond⟩
    simp only [RestrictNetwork.abstractTransition,
      NetworkAbstraction.interpretTransition] at this ⊢
    rw [filter_wrap]
    exact this
  have hvalid : ∀ st tr, (ref1 codec).Invar st →
      xinvar1 codec st ((ref1 codec).st st) →
      cond1 ((ref1 codec).st st)
        (NetworkAbstraction.interpretTransition (ref1 codec).tr st
          (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr)) →
      RestrictNetwork.ValidTransition fn (spec1 codec).next
        (NetworkAbstraction.EncodeCrossInvar codec xinvar1) crypto addr codec ctx0
        (RestrictProgram.handle fn prog1.handle codec)
        { base := st, abs := (ref1 codec).st st }
        { base := NetworkAbstraction.filterTransition st tr,
          abs := (ref1 codec).tr st
            (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) } := by
    intro st tr hinv hx hc
    have hn :=
        h1next st (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr)
        ⟨hinv, hx, hc⟩
    simp only [NetworkAbstraction.interpretState,
      NetworkAbstraction.interpretTransition,
      AbstractNetwork.nextHelper, filter_wrap] at hn
    refine ⟨?_, ?_⟩
    · simp only [RestrictNetwork.abstractTransition, AbstractNetwork.nextHelper,
        NetworkAbstraction.EncodeCrossInvar]
      rw [next_wrap fn crypto addr codec ctx0 prog1]
      exact hn
    · intro htick
      simp only [NetworkAbstraction.filterTransition] at htick
      split at htick
      · cases htick
      next hnot =>
        subst htick
        by_contra hc
        exact hnot ⟨hc, rfl⟩
  have hanext : ∀ st tr, (ref1 codec).Invar st →
      xinvar1 codec st ((ref1 codec).st st) →
      cond1 ((ref1 codec).st st)
        (NetworkAbstraction.interpretTransition (ref1 codec).tr st
          (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr)) →
      (RestrictNetwork.abstractSpec fn crypto addr codec ctx0 spec1 xinvar1
        { Binit := (SimpleNetwork.spec (ProgramCodec.program prog1 codec)
            crypto addr params).Init,
          handle := prog1.handle }).next
        { base := st, abs := (ref1 codec).st st }
        { base := NetworkAbstraction.filterTransition st tr,
          abs := (ref1 codec).tr st
            (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) } =
      { base := EnumeratedNetwork.next crypto
          addr (RestrictProgram.handle fn prog1.handle codec) st tr,
        abs := (ref1 codec).st
          (EnumeratedNetwork.next crypto addr (RestrictProgram.handle fn prog1.handle codec) st
              tr) } := by
    intro st tr hinv hx hc
    have hv := (hvalid st tr hinv hx hc).1
    have hl :=
        (h1rlocal st (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr)
        ⟨hc, hinv⟩).2
    simp only [RestrictNetwork.abstractTransition,
      AbstractNetwork.nextHelper, NetworkAbstraction.EncodeCrossInvar] at hv
    simp only [NetworkAbstraction.innerRefinement,
      NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      NetworkAbstraction.interpretTransition,
      SimpleNetwork.spec, ProgramCodec.program, filter_wrap] at hl
    rw [next_wrap fn crypto addr codec ctx0 prog1] at hv
    simp only [RestrictNetwork.abstractSpec, SpecNext.spec, SpecNext.next,
      AbstractNetwork.spec,
      AbstractNetwork.next, RestrictNetwork.abstractTransition,
        AbstractNetwork.nextHelper]
    simp only [hv, ↓reduceIte]
    rw [← hl, ← next_wrap fn crypto addr codec ctx0 prog1 st
      (NetworkAbstraction.filterTransition st tr),
        NetworkAbstraction.next_filterTransition,
      next_wrap fn crypto addr codec ctx0 prog1]
  have hxnext : ∀ st tr, (ref1 codec).Invar st →
      xinvar1 codec st ((ref1 codec).st st) →
      cond1 ((ref1 codec).st st)
        (NetworkAbstraction.interpretTransition (ref1 codec).tr st
          (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr)) →
      xinvar1 codec
        (EnumeratedNetwork.next crypto addr (RestrictProgram.handle fn prog1.handle codec) st
        tr)
        ((ref1 codec).st
          (EnumeratedNetwork.next crypto addr (RestrictProgram.handle fn prog1.handle codec) st
              tr)) := by
    intro st tr hinv hx hc
    have hv := (hvalid st tr hinv hx hc).1
    have hl :=
        (h1rlocal st (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr)
        ⟨hc, hinv⟩).2
    simp only [RestrictNetwork.abstractTransition,
      AbstractNetwork.nextHelper, NetworkAbstraction.EncodeCrossInvar] at hv
    simp only [NetworkAbstraction.innerRefinement,
      NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      NetworkAbstraction.interpretTransition,
      SimpleNetwork.spec, ProgramCodec.program, filter_wrap] at hl
    rw [NetworkAbstraction.next_filterTransition, ← hl,
        next_wrap fn crypto addr codec ctx0 prog1] at hv
    rw [next_wrap fn crypto addr codec ctx0 prog1]
    exact hv
  refine ⟨⟨?wf, ?init, ?loc, ?task⟩, ?oinit, ?onext, ?hv⟩
  case wf => exact PairOrder.f_spec _ _ ⟨h2wf, h1wf⟩
  case init =>
    intro st hst
    obtain ⟨hinv1, hai⟩ := h1rinit st hst
    have hx := h1init st ⟨hst, hst.1⟩
    obtain ⟨hinv2, hai2⟩ :=
        h2sinit { base := st, abs := (ref1 codec).st st } ⟨hst, hai, hx⟩
    exact ⟨⟨hinv1, hinv2, hx⟩, hai2⟩
  case loc =>
    rintro st tr ⟨hcond, hinv⟩
    obtain ⟨hinv1, hinv2, hx⟩ := hinv
    have hc := hc1 st tr hinv2 hcond
    have hl :=
        (h1rlocal st (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr)
        ⟨hc, hinv1⟩).1
    have hv := hvalid st tr hinv1 hx hc
    have hs := h2slocal { base := st, abs := (ref1 codec).st st }
      { base := NetworkAbstraction.filterTransition st tr,
        abs := (ref1 codec).tr st
          (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) }
      ⟨⟨hv, hcond⟩, hinv2⟩
    simp only [hanext st tr hinv1 hx hc] at hs
    simp only [NetworkAbstraction.innerRefinement,
      NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      SimpleNetwork.spec, ProgramCodec.program, RestrictProgram.program]
      at hl ⊢
    rw [← next_wrap fn crypto addr codec ctx0 prog1] at hl
    exact ⟨⟨hl, hs.1, hxnext st tr hinv1 hx hc⟩, hs.2⟩
  case task =>
    rintro atask st tr ⟨hcond, hinv⟩
    obtain ⟨hinv1, hinv2, hx⟩ := hinv
    have hc := hc1 st tr hinv2 hcond
    have hv := hvalid st tr hinv1 hx hc
    have ht2 := h2stask atask { base := st, abs := (ref1 codec).st st }
      { base := NetworkAbstraction.filterTransition st tr,
        abs := (ref1 codec).tr st
          (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) }
      ⟨⟨hv, hcond⟩, hinv2⟩
    simp only [hanext st tr hinv1 hx hc, RestrictNetwork.abstractSemirefinement]
        at ht2
    have ht1 := h1rtask
      ((ref2 codec).measure atask { base := st, abs := (ref1 codec).st st }).2
      st (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) ⟨hc, hinv1⟩
    simp only [NetworkAbstraction.innerRefinement,
      NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      SimpleNetwork.spec, ProgramCodec.program,
        NetworkAbstraction.interpretTransition,
      filter_wrap] at ht1
    rw [← next_wrap fn crypto addr codec ctx0 prog1] at ht1
    simp only [NetworkAbstraction.innerRefinement,
      NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      SimpleNetwork.spec, ProgramCodec.program, RestrictProgram.program,
        extend, extendMeasure,
      PairOrder.F]
    rcases ht2 with hf | hlt | ⟨hnf, hp, ht⟩
    · exact Or.inl hf
    · exact Or.inr (Or.inl (Or.inl hlt))
    · rw [← ht]
      rcases ht1 with hf1 | hlt1 | ⟨hnf1, hp1, ht1⟩
      · exact absurd hf1 hnf
      · exact Or.inr (Or.inl (Or.inr ⟨hp.symm, hlt1⟩))
      · refine Or.inr (Or.inr
          ⟨fun h => hnf1 ((fair_wrap fn crypto codec ctx0 _ st tr).mpr h),
          ?_, ht1⟩)
        rw [hp, hp1]
  case oinit =>
    intro st hst
    exact h2uinit { base := st, abs := (ref1 codec).st st }
      ⟨hst.1, (h1rinit st hst.1).2, h1init st hst⟩
  case onext =>
    rintro st tr ⟨⟨hinv1, hinv2, hx⟩, hx2, hcond⟩
    have hc := hc1 st tr hinv2 hcond
    exact h2unext { base := st, abs := (ref1 codec).st st }
      { base := NetworkAbstraction.filterTransition st tr,
        abs := (ref1 codec).tr st
          (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) }
      ⟨hx2, hinv2, hvalid st tr hinv1 hx hc, hcond⟩
  case hv =>
    intro node inputb ctx honest signed time
    let X1 := RestrictProgram.input fn codec node
      { inputb with sys := EnumeratedNetwork.procedures crypto honest signed time }
    have hA := h1hv node X1 X1.ctx honest signed time
    refine ⟨hA.1, hA.2.1, ?_, ?_⟩
    · rcases hce node inputb honest signed time with heq | heqv
      · refine hA.2.2.1.trans ?_
        simp only [ProgramCodec.program, RestrictProgram.program,
          RestrictProgram.handle,
          RestrictProgram.input, X1, RestrictNetwork.systemEnv,
            EnumeratedNetwork.procedures] at heq ⊢
        rw [heq]
      · let c2 := fn codec node
          { sys := { sign :=
                      (EnumeratedNetwork.procedures crypto honest signed time).sign,
                     verify := EnumeratedNetwork.verifyKey crypto honest
                       (NetworkAbstraction.signedFilter codec signed),
                     hash :=
                      (EnumeratedNetwork.procedures crypto honest signed time).hash },
            ctx := inputb.ctx, evt := inputb.evt }
        have hB := (h1hv node X1 c2 honest signed time).2.2.2 heqv
        have hC := (h1hv node { X1 with ctx := c2 } c2 honest signed time).2.2.1
        refine hB.trans (hC.trans ?_)
        rfl
    · intro h
      exact (h1hv node X1 _ honest signed time).2.2.2
          (hcep node inputb honest signed time ctx h)

end RestrictNetworkImplementation
