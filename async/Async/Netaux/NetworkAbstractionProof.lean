import Async.Netaux.NetworkAbstraction
import Async.Netaux.NetworkSimplificationProof

open Async.Runtime (Event)
open Async.Network (Cryptosystem LazySignature Buffer)

namespace Async.NetworkAbstraction

theorem soundness {PP N M C NN AS AT AF P : Type} (crypto : Cryptosystem NN)
    (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes M) (eqv : C → C → Prop) (params : List (Option PP))
    (ref0 : AbstractRefinement N M C NN AS AT AF P)
    (prog : Program PP N M C)
    (spec : Codec.Bytes M → SimpleSpec.T AS (AbstractNetwork.Transition C NN AT)
        AF) (xinvar : Codec.Bytes M → Network.State N → AS → Prop)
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
      interpretTransition, EncodeCrossInvar] at hc'
    simp only [innerRefinement, innerSemirefinement, SimpleInductive.withCond,
      SimpleNetwork.spec, interpretTransition] at hst' hinv0'
    rw [← hst'] at hc'
    refine ⟨⟨hinv0', hc', hcross _ hinv0' hc'⟩, ?_⟩
    simp only [refinement, SimpleInductive.withCond, SimpleNetwork.spec,
      AbstractNetwork.spec,
      AbstractNetwork.next,
      AbstractNetwork.nextHelper, interpretState, ProgramCodec.program,
        interpretTransition]
    simp only [ProgramCodec.program] at hst' hc'
    rw [hst'] at hc' ⊢
    exact (ite_eq_left_of_eq_true _ _ (eq_true hc')).symm
  ·
    rintro atask st tr ⟨hcond, hinv⟩
    exact htask atask st tr ⟨hcond, hinv.1⟩

end Async.NetworkAbstraction

namespace Async.NetworkAbstraction

theorem sealMessages_validEncoding {M : Type} (codec : Codec.Bytes M)
    (b : Buffer) (src : Nat)
    (hv : NetworkAbstraction.TransmissionEncodingValidBuffer codec b)
    (env : EnumeratedNetwork.Envelope) (he : env ∈ Network.sealMessages b src) :
    NetworkAbstraction.ValidEncoding codec env.msg := by
  obtain ⟨-, tx, htx, hm⟩ := (Network.mem_sealMessages b src env).1 he
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hm
  have := (hv tx htx).2 i hi
  rw [hie] at this
  exact this

theorem sealShares_validEncoding {M : Type} (codec : Codec.Bytes M)
    (b : Buffer) (src : Nat)
    (hv : NetworkAbstraction.TransmissionEncodingValidBuffer codec b)
    (env : EnumeratedNetwork.Envelope) (he : env ∈ Network.sealShares b src) :
    NetworkAbstraction.ValidEncoding codec env.msg := by
  obtain ⟨-, tx, htx, hm⟩ := (Network.mem_sealShares b src env).1 he
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hm
  have := (hv tx htx).2 i hi
  rw [hie] at this
  exact this

theorem handle_canonical {N C M NN : Type}
    (h : Runtime.Handler N Buffer C LazySignature)
    (crypto : Cryptosystem NN) (mcodec : Codec.Bytes M)
    (eqv : C → C → Prop) (n : N) (cx : C) (cx' : C) (evt : Event)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (altsigned : Finset EnumeratedNetwork.Envelope)
    (shared : Finset EnumeratedNetwork.Envelope)
    (altshared : Finset EnumeratedNetwork.Envelope) (env : Buffer)
    (h1 : NetworkAbstraction.ProgramHandleValid h crypto mcodec eqv)
    (h2 : NetworkAbstraction.signedFilter mcodec altsigned =
      NetworkAbstraction.signedFilter mcodec signed)
    (h3 : NetworkAbstraction.signedFilter mcodec altshared =
      NetworkAbstraction.signedFilter mcodec shared) :
    let sys := Network.procedures crypto honest signed shared
    let alt := Network.procedures crypto honest altsigned altshared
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
    signed shared
  obtain ⟨-, -, c3, -⟩ :=
    h1 n { sys := alt, env := env, ctx := cx, evt := evt } cx' honest
    altsigned altshared
  simp only at a1 a2 a3 a4 c3
  rw [h2, h3] at c3
  refine ⟨a1, ?_, a2, fun he => (a4 he).symm.trans a1⟩
  exact c3.trans (a3.symm.trans a1)

end Async.NetworkAbstraction

namespace Async.Network

theorem sealMessages_union (b1 : Buffer)
    (b2 : Buffer) (src : Nat) : Network.sealMessages (b1 ∪ b2) src =
      Network.sealMessages b1 src ∪ Network.sealMessages b2 src := by
  simp only [Network.sealMessages, Finset.union_biUnion]

theorem sealShares_union (b1 : Buffer)
    (b2 : Buffer) (src : Nat) : Network.sealShares (b1 ∪ b2) src =
      Network.sealShares b1 src ∪ Network.sealShares b2 src := by
  simp only [Network.sealShares, Finset.union_biUnion]

theorem transmitMessages_union {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members) (b1 : Buffer) (b2 : Buffer)
    (src : Nat) : Network.transmitMessages crypto addr (b1 ∪ b2) src =
      Network.transmitMessages crypto addr b1 src ∪
        Network.transmitMessages crypto addr b2 src := by
  simp only [Network.transmitMessages, Finset.union_biUnion]

theorem mem_transmitMessages {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Network.Addresses crypto.members) (b : Buffer) (src : Nat)
    (e : Network.MessageEvent) :
    e ∈ Network.transmitMessages crypto addr b src ↔
      ∃ tx ∈ b, ∃ dest, ((crypto.directory addr).keyOfAddress? tx.dest).bind
        crypto.members.rank? = some dest ∧
        e = { dest := dest, src := src, msg := tx.msg, sigs := tx.sigs } := by
  simp only [Network.transmitMessages, Finset.mem_biUnion]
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

theorem schedHandle_pending_subset {C NN : Type} (s : Network.Schedule)
    (tr : Network.Transition C NN) :
    (Network.schedHandle s tr).pendingm ⊆ s.pendingm := by
  unfold Network.schedHandle
  split
  · exact Finset.sdiff_subset
  · exact subset_rfl

end Async.Network

namespace Async.SimpleNetwork

theorem fair_local_of {N N' C C' NN : Type} (cst : Network.State N)
    (pst : Network.State N')
    (d : Nat) (c : C) (c' : C') (l l' : Network.LocalTransition NN)
    (task : Network.Task) (hmsg : ∀ e ∈ pst.sched.pendingm, ∀ s m ps,
      l = .message s m ps → m = e.msg → l' = .message s m ps)
    (hlen : pst.nodes.length = cst.nodes.length)
    (hpend : pst.sched.pendingm ⊆ cst.sched.pendingm) :
    SimpleNetwork.Fair task cst (.local_ d c l) →
      SimpleNetwork.Fair task pst (.local_ d c' l') := by
  intro hf
  cases task with
  | messageF mevt =>
    simp only [SimpleNetwork.Fair] at hf ⊢
    intro hm
    have hf' := hf (hpend hm)
    cases l with
    | message s m ps =>
      rw [hmsg mevt hm s m ps rfl hf'.2.2.1]
      exact hf'
    | _ => simp at hf'

theorem fair_global_of {N N' C C' NN : Type} (cst : Network.State N)
    (pst : Network.State N')
    (g : Network.GlobalTransition) (task : Network.Task)
    (hlen : pst.nodes.length = cst.nodes.length)
    (hpend : pst.sched.pendingm ⊆ cst.sched.pendingm) :
    SimpleNetwork.Fair task cst
      (Network.Transition.global (Context := C) (Nonce := NN) g) →
      SimpleNetwork.Fair task pst
        (Network.Transition.global (Context := C') (Nonce := NN) g) := by
  intro hf
  cases task with
  | messageF mevt =>
    simp only [SimpleNetwork.Fair] at hf ⊢
    exact fun hm => hf (hpend hm)

end Async.SimpleNetwork
