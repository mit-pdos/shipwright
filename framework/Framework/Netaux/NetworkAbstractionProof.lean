import Framework.Netaux.NetworkAbstraction
import Framework.Netaux.NetworkSimplificationProof

open Runtime (Time Event)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)

namespace NetworkAbstraction

theorem next_filterTransition {N C NN : Type} (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler N C NN) (st : EnumeratedNetwork.State N)
    (tr : EnumeratedNetwork.Transition C NN) :
    EnumeratedNetwork.next crypto addr handle st (filterTransition st tr) =
      EnumeratedNetwork.next crypto addr handle st tr := by
  unfold filterTransition
  split
  next h =>
    obtain ⟨hok, rfl⟩ := h
    have h1 : ¬ EnumeratedNetwork.TransitionOk st
        (EnumeratedNetwork.Transition.global (Context := C) (Nonce := NN) .tick) := by
      simp only [EnumeratedNetwork.TransitionOk]; exact fun h => hok (h trivial)
    have h2 : EnumeratedNetwork.TransitionOk st
        (EnumeratedNetwork.Transition.global (Context := C) (Nonce := NN) .noop) := by
      simp only [EnumeratedNetwork.TransitionOk]; intro h; exact h.elim
    simp only [EnumeratedNetwork.next, EnumeratedNetwork.nextState, h1, h2, not_true_eq_false,
      not_false_eq_true, dite_true, dite_false]
  · rfl

theorem soundness {PP N M C NN AS AT AF P : Type} (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes M) (eqv : C → C → Prop) (params : List (Option PP))
    (ref0 : AbstractRefinement N M C NN AS AT AF P)
    (prog : Program PP N M C)
    (spec : Codec.Bytes M → SimpleSpec.T AS (AbstractNetwork.Transition C NN AT)
        AF) (xinvar : Codec.Bytes M → EnumeratedNetwork.State N → AS → Prop)
    (cond : AS → AbstractNetwork.Transition C NN AT → Prop)
    (h : SoundnessConditions crypto addr codec eqv params ref0 prog spec xinvar
      cond) :
    Refines crypto addr codec params (ref0 codec) prog spec xinvar cond := by
  obtain ⟨⟨hwf, hinit, hlocal, htask⟩, hokinit, hoknext, _⟩ := h
  have hcross : ∀ st, (ref0 codec).Invar st →
      xinvar codec st ((ref0 codec).st st) →
      CrossInvarPreserved crypto addr (ProgramCodec.program prog codec).handle
        (spec codec).next
        (EncodeCrossInvar codec xinvar) (ref0 codec).st (ref0 codec).tr cond
        st := by
    intro st hinv hx tr hcond
    exact hoknext st tr ⟨hinv, hx, hcond⟩
  refine ⟨hwf, ?_, ?_, ?_⟩
  ·
    intro st hi
    obtain ⟨hinv, hai⟩ := hinit st hi
    have hx : xinvar codec st ((ref0 codec).st st) := hokinit st ⟨hi, hi.1⟩
    exact ⟨⟨hinv, hx, hcross st hinv hx⟩, hi, hai, hx⟩
  ·
    rintro st tr ⟨hcond, hinv⟩
    obtain ⟨hinv0, _, hc⟩ := hinv
    obtain ⟨hinv0', hst'⟩ := hlocal st tr ⟨hcond, hinv0⟩
    have hc' := hc tr hcond
    simp only [CrossInvarPreservedAt, AbstractNetwork.nextHelper,
      interpretState,
      interpretTransition, next_filterTransition, EncodeCrossInvar] at hc'
    simp only [innerRefinement, innerSemirefinement, SimpleInductive.withCond,
      SimpleNetwork.spec, interpretTransition] at hst' hinv0'
    rw [← hst'] at hc'
    refine ⟨⟨hinv0', hc', hcross _ hinv0' hc'⟩, ?_⟩
    simp only [refinement, SimpleInductive.withCond, SimpleNetwork.spec,
      AbstractNetwork.spec,
      AbstractNetwork.next,
      AbstractNetwork.nextHelper, interpretState, ProgramCodec.program,
        interpretTransition,
      next_filterTransition]
    simp only [ProgramCodec.program] at hst' hc'
    rw [hst'] at hc' ⊢
    have hc2 : xinvar codec
        (EnumeratedNetwork.next crypto addr (prog.handle codec) st (filterTransition st tr))
        ((spec codec).next ((ref0 codec).st st)
          { base := filterTransition st tr, abs :=
              (ref0 codec).tr st tr }) := by
      rw [next_filterTransition]; exact hc'
    exact (ite_eq_left_of_eq_true _ _ (eq_true hc2)).symm
  ·
    rintro atask st tr ⟨hcond, hinv⟩
    exact htask atask st tr ⟨hcond, hinv.1⟩

end NetworkAbstraction

namespace NetworkAbstraction

theorem signedFilter_eq {M : Type} (codec : Codec.Bytes M)
    (signed : Finset EnumeratedNetwork.Envelope) :
    NetworkAbstraction.signedFilter codec signed =
      signed.filter (fun env => (codec.dec env.msg).isSome) := by
  unfold NetworkAbstraction.signedFilter
  convert Finset.image_id (s := signed.filter _) using 2
  funext env; rfl

theorem signedFilter_idem {M : Type} (mcodec : Codec.Bytes M)
    (signed : Finset EnumeratedNetwork.Envelope) : NetworkAbstraction.signedFilter mcodec
      (NetworkAbstraction.signedFilter mcodec signed) =
      NetworkAbstraction.signedFilter mcodec signed := by
  simp only [signedFilter_eq, Finset.filter_filter, and_self]

theorem signedFilter_union {M : Type} (mcodec : Codec.Bytes M)
    (s1 : Finset EnumeratedNetwork.Envelope) (s2 : Finset EnumeratedNetwork.Envelope) :
    NetworkAbstraction.signedFilter mcodec (s1 ∪ s2) =
      NetworkAbstraction.signedFilter mcodec s1 ∪
        NetworkAbstraction.signedFilter mcodec s2 := by
  simp only [signedFilter_eq, Finset.filter_union]

theorem handle_canonical {N C M NN : Type}
    (h : Runtime.Handler N Buffer C LazySignature)
    (crypto : Cryptosystem NN) (mcodec : Codec.Bytes M)
    (eqv : C → C → Prop) (n : N) (cx : C) (cx' : C) (evt : Event)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (altsigned : Finset EnumeratedNetwork.Envelope) (time : Time) (env : Buffer)
    (h1 : NetworkAbstraction.ProgramHandleValid h crypto mcodec eqv)
    (h2 : NetworkAbstraction.signedFilter mcodec altsigned =
      NetworkAbstraction.signedFilter mcodec signed) :
    let sys := EnumeratedNetwork.procedures crypto honest signed time
    let alt := EnumeratedNetwork.procedures crypto honest altsigned time
    let base := h n { sys := sys, env := ∅, ctx := cx, evt := evt }
    h n { sys := sys, env := env, ctx := cx, evt := evt } =
      (base.1, env ∪ base.2) ∧
    h n { sys := alt, env := env, ctx := cx, evt := evt } =
      (base.1, env ∪ base.2) ∧
    NetworkAbstraction.TransmissionEncodingValidBuffer mcodec base.2 ∧
    (eqv cx cx' →
      h n { sys := sys, env := env, ctx := cx', evt := evt } =
        (base.1, env ∪ base.2)) := by
  intro sys alt base
  obtain ⟨a1, a2, a3, a4⟩ :=
    h1 n { sys := sys, env := env, ctx := cx, evt := evt } cx' honest
    signed time
  obtain ⟨-, -, c3, -⟩ :=
    h1 n { sys := alt, env := env, ctx := cx, evt := evt } cx' honest
    altsigned time
  simp only at a1 a2 a3 a4 c3
  rw [h2] at c3
  refine ⟨a1, ?_, a2, fun he => (a4 he).symm.trans a1⟩
  exact c3.trans (a3.symm.trans a1)

end NetworkAbstraction

namespace EnumeratedNetwork

theorem sealMessages_union (b1 : Buffer)
    (b2 : Buffer) (src : Nat) : EnumeratedNetwork.sealMessages (b1 ∪ b2) src =
      EnumeratedNetwork.sealMessages b1 src ∪ EnumeratedNetwork.sealMessages b2 src := by
  simp only [EnumeratedNetwork.sealMessages, Finset.union_biUnion]

theorem transmitMessages_union {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (b1 : Buffer) (b2 : Buffer) (src : Nat)
    (time : Nat) : EnumeratedNetwork.transmitMessages crypto addr (b1 ∪ b2) src time =
      EnumeratedNetwork.transmitMessages crypto addr b1 src time ∪ EnumeratedNetwork.transmitMessages
        crypto addr b2 src time := by
  simp only [EnumeratedNetwork.transmitMessages, Finset.union_biUnion]

theorem mem_transmitMessages {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (b : Buffer) (src time : Nat) (e : EnumeratedNetwork.MessageEvent) :
    e ∈ EnumeratedNetwork.transmitMessages crypto addr b src time ↔
      ∃ tx ∈ b, ∃ dest, ((crypto.directory addr).keyOfAddress? tx.dest).bind
        crypto.members.rank? = some dest ∧
        e = { created := time, dest := dest, src := src, msg := tx.msg,
              sigs := tx.sigs } := by

  simp only [EnumeratedNetwork.transmitMessages, Finset.mem_biUnion]
  constructor
  · rintro ⟨tx, htx, h⟩
    split at h
    · rename_i dest hdest
      exact ⟨tx, htx, dest, hdest, Finset.mem_singleton.1 h⟩
    · simp at h
  · rintro ⟨tx, htx, dest, hdest, rfl⟩
    refine ⟨tx, htx, ?_⟩
    rw [hdest]
    exact Finset.mem_singleton_self _

theorem initNodes_get {P N : Type} (init : Runtime.Initializer P N)
    (p : List (Option P)) (i : Nat) : (EnumeratedNetwork.initNodes init p)[i]? =
      p[i]?.map (Option.map init) := by
  by_cases hi : i < p.length
  · simp only [EnumeratedNetwork.initNodes, Dafny.Seq.gen,
      List.getElem?_ofFn, hi, dite_true,
      List.getElem?_eq_getElem hi, Option.map_some, Fin.getElem_fin]
    split <;> simp_all
  · simp [EnumeratedNetwork.initNodes, Dafny.Seq.gen, hi]

theorem schedHandle_pending_subset {C NN : Type} (s : EnumeratedNetwork.Schedule)
    (tr : EnumeratedNetwork.Transition C NN) :
    (EnumeratedNetwork.schedHandle s tr).pendingm ⊆ s.pendingm := by
  unfold EnumeratedNetwork.schedHandle
  split
  · exact Finset.sdiff_subset
  · split_ifs <;> exact subset_rfl
  · exact subset_rfl

end EnumeratedNetwork

namespace SimpleNetwork

theorem fair_local_of {N N' C C' NN : Type} (cst : EnumeratedNetwork.State N)
    (pst : EnumeratedNetwork.State N')
    (d : Nat) (c : C) (c' : C') (l l' : EnumeratedNetwork.LocalTransition NN)
    (task : EnumeratedNetwork.Task) (htimeout : ∀ t, l = .timeout t → l' = .timeout t)
    (hmsg : ∀ e ∈ pst.sched.pendingm, ∀ cr s m ps,
      l = .message cr s m ps → m = e.msg → l' = .message cr s m ps)
    (hlen : pst.nodes.length = cst.nodes.length)
    (htime : pst.sched.time = cst.sched.time)
    (hdonet : pst.sched.donet = cst.sched.donet)
    (hpend : pst.sched.pendingm ⊆ cst.sched.pendingm) :
    SimpleNetwork.Fair task cst (.local_ d c l) →
      SimpleNetwork.Fair task pst (.local_ d c' l') := by
  intro hf
  cases task with
  | stabilizeF => simp [SimpleNetwork.Fair] at hf
  | tickF => simp [SimpleNetwork.Fair] at hf
  | timeoutF tdest =>
    simp only [SimpleNetwork.Fair, hlen, htime, hdonet] at hf ⊢
    intro ha
    have hf' := hf ha
    cases l with
    | timeout t => rw [htimeout t rfl]; exact hf'
    | _ => simp at hf'
  | messageF mevt =>
    simp only [SimpleNetwork.Fair] at hf ⊢
    intro hm
    have hf' := hf (hpend hm)
    cases l with
    | message cr s m ps =>
      rw [hmsg mevt hm cr s m ps rfl hf'.2.2.2.1]
      exact hf'
    | _ => simp at hf'

theorem fair_global_of {N N' C C' NN : Type} (cst : EnumeratedNetwork.State N)
    (pst : EnumeratedNetwork.State N')
    (g : EnumeratedNetwork.GlobalTransition) (task : EnumeratedNetwork.Task)
    (hok : EnumeratedNetwork.TickOk cst.sched cst.nodes.length → EnumeratedNetwork.TickOk pst.sched
        pst.nodes.length) (hlen : pst.nodes.length = cst.nodes.length)
    (htime : pst.sched.time = cst.sched.time)
    (hdonet : pst.sched.donet = cst.sched.donet)
    (hpend : pst.sched.pendingm ⊆ cst.sched.pendingm) :
    SimpleNetwork.Fair task cst
      (EnumeratedNetwork.Transition.global (Context := C) (Nonce := NN) g) →
      SimpleNetwork.Fair task pst
        (EnumeratedNetwork.Transition.global (Context := C') (Nonce := NN) g) := by
  intro hf
  cases task with
  | stabilizeF => cases g <;> simp [SimpleNetwork.Fair] at hf ⊢
  | tickF =>
    cases g <;> simp only [SimpleNetwork.Fair, true_and, false_and] at hf ⊢
    exact hok hf
  | timeoutF tdest =>
    simp only [SimpleNetwork.Fair, hlen, htime, hdonet] at hf ⊢
    exact hf
  | messageF mevt =>
    simp only [SimpleNetwork.Fair] at hf ⊢
    exact fun hm => hf (hpend hm)

end SimpleNetwork
