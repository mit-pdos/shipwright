import Async.Netop.Spec.RestrictNetwork
import Async.Netaux.NetworkAbstractionProof
import Async.Progop.RestrictProgram

open Async.Network (Cryptosystem LazySignature)
open Classical

namespace Async.RestrictNetworkImplementation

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

def extendState {N AS AS2 : Type} (ref : Network.State N → AS)
    (ref2 : AbstractNetwork.State N AS → AS2) (st : Network.State N) : AS2 :=
  ref2 { base := st, abs := ref st }

noncomputable def extendTransition {N M C C0 NN AS AT AT2 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : C)
    (rst : Network.State N → AS)
    (rtr : Network.State N → Network.Transition C NN → AT)
    (rtr2 : AbstractNetwork.State N AS → AbstractNetwork.Transition C0 NN AT →
        AT2) (st : Network.State N) (tr : Network.Transition C0 NN) : AT2 :=
  let ast : AbstractNetwork.State N AS := { base := st, abs := rst st }
  let wtr := RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr
  let ytr := NetworkAbstraction.interpretTransition rtr st wtr

  let aytr : AbstractNetwork.Transition C0 NN AT :=
      { base := tr, abs := ytr.abs }
  rtr2 ast aytr

def extendMeasure {N AS AF P AF2 P2 : Type} (st1 : Network.State N → AS)
    (measure1 : AF → Network.State N → P × Network.Task)
    (measure2 : AF2 → AbstractNetwork.State N AS → P2 × AF) (task2 : AF2)
    (st : Network.State N) : (P2 × P) × Network.Task :=
  let ast := st1 st
  let p2 := (measure2 task2 { base := st, abs := ast }).1
  let task1 := (measure2 task2 { base := st, abs := ast }).2
  let p1 := (measure1 task1 st).1
  let task := (measure1 task1 st).2
  ((p2, p1), task)

def ExtendInvar {N AS : Type} (ref : Network.State N → AS)
    (invar : Network.State N → Prop)
    (invar2 : AbstractNetwork.State N AS → Prop)
    (xinvar : Network.State N → AS → Prop) (st : Network.State N) : Prop :=
  let ast := ref st

  invar st ∧
  invar2 { base := st, abs := ast } ∧
  xinvar st ast

noncomputable def extend {N M C NN AS AT AF P C0 AS2 AT2 AF2 P2 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : C)
    (ref : NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)
    (ref2 : RefinementT N M C0 NN AS AT AF AS2 AT2 AF2 P2)
    (xinvar : Codec.Bytes M → Network.State N → AS → Prop) :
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

theorem fair_wrap {N M C NN C0 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : C)
    (task : Network.Task) (st : Network.State N)
    (tr : Network.Transition C0 NN) : SimpleNetwork.Fair task st
      (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) ↔
      SimpleNetwork.Fair task st tr := by
  rcases tr with g | ⟨dest, c, l⟩
  · rfl
  · simp only [RestrictNetwork.wrapTransition]
    split <;> cases l <;> rfl

theorem next_wrap {PP N M C NN C0 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
        (codec : Codec.Bytes M) (ctx0 : C)
    (prog1 : NetworkAbstraction.Program PP N M C)
    (st : Network.State N) (tr : Network.Transition C0 NN) :
    Network.next crypto addr (RestrictProgram.handle fn prog1.handle codec) st
        tr = Network.next crypto addr (prog1.handle codec) st
        (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) := by
  rcases tr with g | ⟨dest, c, l⟩
  · simp only [RestrictNetwork.wrapTransition, Network.next, Network.nextState,
      Network.TransitionOk]
    cases g; simp
  · simp only [RestrictNetwork.wrapTransition]
    split
    next hd =>
      cases l <;>
        simp [Network.next, Network.nextState, Network.TransitionOk, hd,
        RestrictProgram.handle, RestrictProgram.input, Network.transitionEvent,
        Network.schedHandle]
    next hd =>
      have h1 : ∀ l : Network.LocalTransition NN,
          ¬ Network.TransitionOk st (Network.Transition.local_ dest c l) := by
        intro l h; exact hd ⟨h.1, h.2⟩
      have h2 : ∀ l : Network.LocalTransition NN,
          ¬ Network.TransitionOk st
            (Network.Transition.local_ dest ctx0 l) := by
        intro l h; exact hd ⟨h.1, h.2⟩
      cases l with
      | interrupt =>
        simp only [Network.next, Network.nextState, h1, h2, not_false_eq_true,
          dite_true]
      | message =>
        simp only [Network.next, Network.nextState, h1, h2, not_false_eq_true,
          dite_true]
        rfl

theorem extension {PP N M C NN AS AT AF P C0 AS2 AT2 AF2 P2 : Type}
    (crypto : Cryptosystem NN) (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes M) (params : List (Option PP)) (ctx0 : C)

    (ref1 : NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)
    (prog1 : NetworkAbstraction.Program PP N M C)

    (ref2 : RefinementT N M C0 NN AS AT AF AS2 AT2 AF2 P2)
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature → C)
    (eqv1 : C → C → Prop)
    (eqv2 : C0 → C0 → Prop)

    (spec1 : Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF)
    (xinvar1 : Codec.Bytes M → Network.State N → AS → Prop)

    (spec2 : Codec.Bytes M → SimpleSpec.T AS2
        (AbstractNetwork.Transition C0 NN AT2) AF2)
    (xinvar2 : Codec.Bytes M → Network.State N → AS2 → Prop)

    (cond1 : AS → AbstractNetwork.Transition C NN AT → Prop)
    (cond2 : AS2 → AbstractNetwork.Transition C0 NN AT2 → Prop)

    (h1 : NetworkAbstraction.SoundnessConditions crypto addr codec
        eqv1 params ref1 prog1 spec1 xinvar1 cond1)
    (h2 : RestrictNetwork.SoundnessConditions crypto addr codec ctx0 ref2 fn
      eqv1 eqv2 spec1 xinvar1 spec2 xinvar2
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
          { base := tr,
            abs := (ref1 codec).tr st
              (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) }) →
      cond1 ((ref1 codec).st st)
        (NetworkAbstraction.interpretTransition (ref1 codec).tr st
          (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr)) := by
    intro st tr hinv2 hcond
    have := h2ctx _ _ ⟨hinv2, hcond⟩
    simp only [RestrictNetwork.abstractTransition,
      NetworkAbstraction.interpretTransition] at this ⊢
    exact this
  have hvalid : ∀ st tr, (ref1 codec).Invar st →
      xinvar1 codec st ((ref1 codec).st st) →
      cond1 ((ref1 codec).st st)
        (NetworkAbstraction.interpretTransition (ref1 codec).tr st
          (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr)) →
      RestrictNetwork.ValidTransition fn (spec1 codec).next
        (NetworkAbstraction.EncodeCrossInvar codec xinvar1) crypto addr codec
        ctx0 (RestrictProgram.handle fn prog1.handle codec)
        { base := st, abs := (ref1 codec).st st }
        { base := tr,
          abs := (ref1 codec).tr st
            (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) } := by
    intro st tr hinv hx hc
    have hn :=
        h1next st (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr)
        ⟨hinv, hx, hc⟩
    simp only [NetworkAbstraction.interpretState,
      NetworkAbstraction.interpretTransition,
      AbstractNetwork.nextHelper] at hn
    simp only [RestrictNetwork.ValidTransition,
      RestrictNetwork.abstractTransition, AbstractNetwork.nextHelper,
      NetworkAbstraction.EncodeCrossInvar]
    rw [next_wrap fn crypto addr codec ctx0 prog1]
    exact hn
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
        { base := tr,
          abs := (ref1 codec).tr st
            (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) } =
      { base := Network.next crypto addr
          (RestrictProgram.handle fn prog1.handle codec) st tr,
        abs := (ref1 codec).st
          (Network.next crypto addr (RestrictProgram.handle fn prog1.handle
            codec) st tr) } := by
    intro st tr hinv hx hc
    have hv := hvalid st tr hinv hx hc
    have hl := (h1rlocal st
            (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr)
        ⟨hc, hinv⟩).2
    simp only [RestrictNetwork.ValidTransition,
      RestrictNetwork.abstractTransition,
      AbstractNetwork.nextHelper, NetworkAbstraction.EncodeCrossInvar] at hv
    simp only [NetworkAbstraction.innerRefinement,
      NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      NetworkAbstraction.interpretTransition,
      SimpleNetwork.spec, ProgramCodec.program] at hl
    rw [next_wrap fn crypto addr codec ctx0 prog1] at hv
    simp only [RestrictNetwork.abstractSpec, SpecNext.spec, SpecNext.next,
      AbstractNetwork.spec,
      AbstractNetwork.next, RestrictNetwork.abstractTransition,
        AbstractNetwork.nextHelper]
    simp only [hv, ↓reduceIte]
    rw [← hl, next_wrap fn crypto addr codec ctx0 prog1]
  have hxnext : ∀ st tr, (ref1 codec).Invar st →
      xinvar1 codec st ((ref1 codec).st st) →
      cond1 ((ref1 codec).st st)
        (NetworkAbstraction.interpretTransition (ref1 codec).tr st
          (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr)) →
      xinvar1 codec
        (Network.next crypto addr (RestrictProgram.handle fn prog1.handle
          codec) st tr)
        ((ref1 codec).st
          (Network.next crypto addr (RestrictProgram.handle fn prog1.handle
            codec) st tr)) := by
    intro st tr hinv hx hc
    have hv := hvalid st tr hinv hx hc
    have hl := (h1rlocal st
            (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr)
        ⟨hc, hinv⟩).2
    simp only [RestrictNetwork.ValidTransition,
      RestrictNetwork.abstractTransition,
      AbstractNetwork.nextHelper, NetworkAbstraction.EncodeCrossInvar] at hv
    simp only [NetworkAbstraction.innerRefinement,
      NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      NetworkAbstraction.interpretTransition,
      SimpleNetwork.spec, ProgramCodec.program] at hl
    rw [← hl, next_wrap fn crypto addr codec ctx0 prog1] at hv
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
    have hl := (h1rlocal st
            (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr)
        ⟨hc, hinv1⟩).1
    have hv := hvalid st tr hinv1 hx hc
    have hs := h2slocal { base := st, abs := (ref1 codec).st st }
      { base := tr,
        abs := (ref1 codec).tr st
          (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) }
      ⟨⟨hv, hcond⟩, hinv2⟩
    simp only [hanext st tr hinv1 hx hc] at hs
    simp only [NetworkAbstraction.innerRefinement,
      NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      SimpleNetwork.spec, ProgramCodec.program,
      RestrictProgram.program]
      at hl ⊢
    rw [← next_wrap fn crypto addr codec ctx0 prog1] at hl
    exact ⟨⟨hl, hs.1, hxnext st tr hinv1 hx hc⟩, hs.2⟩
  case task =>
    rintro atask st tr ⟨hcond, hinv⟩
    obtain ⟨hinv1, hinv2, hx⟩ := hinv
    have hc := hc1 st tr hinv2 hcond
    have hv := hvalid st tr hinv1 hx hc
    have ht2 := h2stask atask { base := st, abs := (ref1 codec).st st }
      { base := tr,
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
        NetworkAbstraction.interpretTransition] at ht1
    rw [← next_wrap fn crypto addr codec ctx0 prog1] at ht1
    simp only [NetworkAbstraction.innerRefinement,
      NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
      SimpleNetwork.spec, ProgramCodec.program,
      RestrictProgram.program, extend, extendMeasure,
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
      { base := tr,
        abs := (ref1 codec).tr st
          (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) }
      ⟨hx2, hinv2, hvalid st tr hinv1 hx hc, hcond⟩
  case hv =>
    intro node inputb ctx honest signed shared
    let X1 := RestrictProgram.input fn codec node
      { inputb with sys := Network.procedures crypto honest signed shared }
    have hA := h1hv node X1 X1.ctx honest signed shared
    refine ⟨hA.1, hA.2.1, ?_, ?_⟩
    · rcases hce node inputb honest signed shared with heq | heqv
      · refine hA.2.2.1.trans ?_
        simp only [ProgramCodec.program, RestrictProgram.program]
        simp only [RestrictProgram.handle,
          RestrictProgram.input, X1, RestrictNetwork.systemEnv,
            Network.procedures] at heq ⊢
        rw [heq]
      · let c2 := fn codec node
          { sys := { sign := (Network.procedures crypto honest signed
                       shared).sign,
                     verify := Network.verifyKey crypto honest
                       (NetworkAbstraction.signedFilter codec signed),
                     hash := (Network.procedures crypto honest signed
                       shared).hash,
                     threshold := (Network.procedures crypto honest signed
                       (NetworkAbstraction.signedFilter codec
                         shared)).threshold },
            ctx := inputb.ctx, evt := inputb.evt }
        have hB := (h1hv node X1 c2 honest signed shared).2.2.2 heqv
        have hC := (h1hv node { X1 with ctx := c2 } c2 honest signed
          shared).2.2.1
        refine hB.trans (hC.trans ?_)
        rfl
    · intro h
      exact (h1hv node X1 _ honest signed shared).2.2.2
          (hcep node inputb honest signed shared ctx h)

end Async.RestrictNetworkImplementation
