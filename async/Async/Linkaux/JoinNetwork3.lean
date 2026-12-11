import Async.Linkaux.Spec
import Async.Pbftaux.Spec.AbstractProtocol3
import Framework.Netaux.NetworkAbstractionProof
import Framework.Linkaux.JoinNetwork3
import Async.Netaux.NetworkAbstractionProof

open Runtime (NodeID)
open Classical
open NetworkAbstraction (signedFilter_eq)
open Async.SimpleNetwork (fair_local_of fair_global_of)

namespace Async.JoinNetwork3

export _root_.JoinNetwork3 (Less3 Sum3 projNodes1 projNodes1_spec projNodes2
  projNodes2_spec projNodes3 projNodes3_spec proj_nodes_honest proj_nodes_update
  signedFilter_absorb1 signedFilter_absorb2 signedFilter_absorb3)

def pendingFor {M : Type} (codec : Codec.Bytes M)
    (pending : Finset Network.MessageEvent) : Finset Network.MessageEvent :=
  (pending.filter (fun evt => (codec.dec evt.msg).isSome)).image (fun evt =>
    Network.MessageEvent.mk evt.dest evt.src evt.msg evt.sigs)

def scheduleFor {M : Type} (codec : Codec.Bytes M) (sched : Network.Schedule) :
    Network.Schedule :=
  { signed := NetworkAbstraction.signedFilter codec sched.signed,
    shared := NetworkAbstraction.signedFilter codec sched.shared,
    pendingm := pendingFor codec sched.pendingm }

def projState1 {N1 N2 N3 M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : Network.State ((N1 × N2) × N3)) : Network.State N1 :=
  ⟨scheduleFor (SumCodec3.codec1 codec) st.sched, projNodes1 st.nodes⟩

def projState2 {N1 N2 N3 M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : Network.State ((N1 × N2) × N3)) : Network.State N2 :=
  ⟨scheduleFor (SumCodec3.codec2 codec) st.sched, projNodes2 st.nodes⟩

def projState3 {N1 N2 N3 M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : Network.State ((N1 × N2) × N3)) : Network.State N3 :=
  ⟨scheduleFor (SumCodec3.codec3 codec) st.sched, projNodes3 st.nodes⟩

def CrossInvar {N1 N2 N3 M1 M2 M3 AS1 AS2 AS3 : Type}
    (xinvar1 : Codec.Bytes M1 → Network.State N1 → AS1 → Prop)
    (xinvar2 : Codec.Bytes M2 → Network.State N2 → AS2 → Prop)
    (xinvar3 : Codec.Bytes M3 → Network.State N3 → AS3 → Prop)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : Network.State ((N1 × N2) × N3)) (ast : JoinProgram3.X3 AS1 AS2 AS3) :
    Prop :=
  xinvar1 (SumCodec3.codec1 codec) (projState1 codec st) ast.pp ∧
  xinvar2 (SumCodec3.codec2 codec) (projState2 codec st) ast.p ∧
  xinvar3 (SumCodec3.codec3 codec) (projState3 codec st) ast.c

theorem pendingFor_eq {M : Type} (codec : Codec.Bytes M)
    (pending : Finset Network.MessageEvent) : pendingFor codec pending =
      pending.filter (fun evt => (codec.dec evt.msg).isSome) := by
  unfold pendingFor
  convert Finset.image_id (s := pending.filter _) using 2
  funext evt; rfl

theorem pendingFor_subset {M : Type} (mcodec : Codec.Bytes M)
    (pending : Finset Network.MessageEvent) :
    pendingFor mcodec pending ⊆ pending := by
  rw [pendingFor_eq]; exact Finset.filter_subset _ _

def noopFor (C NN : Type) : Network.Transition C NN :=
  .global .noop

theorem proj_state_facts {N1 N2 N3 M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : Network.State ((N1 × N2) × N3)) :
    ((projState1 codec cst).nodes.length = cst.nodes.length ∧
      (projState1 codec cst).sched.pendingm ⊆ cst.sched.pendingm) ∧
    ((projState2 codec cst).nodes.length = cst.nodes.length ∧
      (projState2 codec cst).sched.pendingm ⊆ cst.sched.pendingm) ∧
    ((projState3 codec cst).nodes.length = cst.nodes.length ∧
      (projState3 codec cst).sched.pendingm ⊆ cst.sched.pendingm) := by
  simp only [projState1, projState2, projState3, scheduleFor, ← projNodes1_spec,
    ← projNodes2_spec, ← projNodes3_spec, true_and]
  exact ⟨pendingFor_subset _ _, pendingFor_subset _ _, pendingFor_subset _ _⟩

theorem pendingFor_decodes {N1 N2 N3 M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : Network.State ((N1 × N2) × N3)) (e : Network.MessageEvent) :
    (e ∈ (projState1 codec cst).sched.pendingm → ∃ x, codec.dec e.msg =
        some (.preprepare x)) ∧
    (e ∈ (projState2 codec cst).sched.pendingm → ∃ x, codec.dec e.msg =
        some (.prepare x)) ∧
    (e ∈ (projState3 codec cst).sched.pendingm → ∃ x, codec.dec e.msg =
        some (.commit x)) := by
  simp only [projState1, projState2, projState3, scheduleFor, pendingFor_eq,
    SumCodec3.codec1, SumCodec3.codec2, SumCodec3.codec3,
      _root_.AbstractProtocol3.decode1,
    _root_.AbstractProtocol3.decode2, _root_.AbstractProtocol3.decode3]
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro h
    have h := (Finset.mem_filter.mp h).2
    revert h
    rcases codec.dec e.msg with _ | ⟨x⟩ | ⟨x⟩ | ⟨x⟩ <;> simp

theorem lockstep1_message {NN M1 M2 M3 C1 C2 C3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (c : JoinProgram3.X3 C1 C2 C3) (s : NodeID) (m : Network.Message)
    (ps : List (Network.LazySignature × NN)) :
    ((∃ x, codec.dec m = some (.preprepare x)) ∧
      AbstractProtocol3.lockstep1 codec (.local_ d c (.message s m ps)) =
        .local_ d c.pp (.message s m ps)) ∨
    ((¬ ∃ x, codec.dec m = some (.preprepare x)) ∧
      AbstractProtocol3.lockstep1 codec (.local_ d c (.message s m ps)) =
        .local_ d c.pp .interrupt) := by
  rcases hd : codec.dec
      m with _ | ⟨x⟩ | ⟨x⟩ | ⟨x⟩ <;> simp [AbstractProtocol3.lockstep1, hd]

theorem lockstep2_message {NN M1 M2 M3 C1 C2 C3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (c : JoinProgram3.X3 C1 C2 C3) (s : NodeID) (m : Network.Message)
    (ps : List (Network.LazySignature × NN)) :
    ((∃ x, codec.dec m = some (.prepare x)) ∧
      AbstractProtocol3.lockstep2 codec (.local_ d c (.message s m ps)) =
        .local_ d c.p (.message s m ps)) ∨
    ((¬ ∃ x, codec.dec m = some (.prepare x)) ∧
      AbstractProtocol3.lockstep2 codec (.local_ d c (.message s m ps)) =
        .local_ d c.p .interrupt) := by
  rcases hd : codec.dec
      m with _ | ⟨x⟩ | ⟨x⟩ | ⟨x⟩ <;> simp [AbstractProtocol3.lockstep2, hd]

theorem lockstep3_message {NN M1 M2 M3 C1 C2 C3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (c : JoinProgram3.X3 C1 C2 C3) (s : NodeID) (m : Network.Message)
    (ps : List (Network.LazySignature × NN)) :
    ((∃ x, codec.dec m = some (.commit x)) ∧
      AbstractProtocol3.lockstep3 codec (.local_ d c (.message s m ps)) =
        .local_ d c.c (.message s m ps)) ∨
    ((¬ ∃ x, codec.dec m = some (.commit x)) ∧
      AbstractProtocol3.lockstep3 codec (.local_ d c (.message s m ps)) =
        .local_ d c.c .interrupt) := by
  rcases hd : codec.dec
      m with _ | ⟨x⟩ | ⟨x⟩ | ⟨x⟩ <;> simp [AbstractProtocol3.lockstep3, hd]

theorem fair_project_local {N1 N2 N3 M1 M2 M3 C1 C2 C3 NN : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : Network.State ((N1 × N2) × N3))
    (ctr : Network.Transition (JoinProgram3.X3 C1 C2 C3) NN)
    (wtr : Network.Transition (JoinProgram3.X3 C1 C2 C3) NN)
    (task : Network.Task)
    (h1 : match ctr with | .local_ .. => True | _ => False)
    (h2 : match wtr with | .local_ .. => True | _ => False)
    (h3 : match wtr,
        ctr with | .local_ d _ _, .local_ d' _ _ => d = d' | _, _ => False)
    (h4 : match wtr,
        ctr with | .local_ _ _ l, .local_ _ _ l' => l = l' | _, _ => False) :
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (projState1 codec cst)
        (AbstractProtocol3.lockstep1 codec wtr)) ∧
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (projState2 codec cst)
        (AbstractProtocol3.lockstep2 codec wtr)) ∧
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (projState3 codec cst)
        (AbstractProtocol3.lockstep3 codec wtr)) := by
  cases ctr with
  | global => simp at h1
  | local_ d c l =>
  cases wtr with
  | global => simp at h2
  | local_ d' c' l' =>
  simp only at h3 h4
  subst h3 h4
  obtain ⟨⟨a1, d1⟩, ⟨a2, d2⟩, ⟨a3, d3⟩⟩ := proj_state_facts codec cst
  refine ⟨?_, ?_, ?_⟩
  · cases l' with
    | interrupt => exact fair_local_of _ _ _ _ _ _ _ _ (by simp) a1 d1
    | message s m ps =>
      rcases lockstep1_message codec d' c' s m
          ps with ⟨_, hl⟩ | ⟨hm, hl⟩ <;> rw [hl]
      · exact fair_local_of _ _ _ _ _ _ _ _ (fun _ _ _ _ _ h _ => h) a1 d1
      · refine fair_local_of _ _ _ _ _ _ _ _ ?_ a1 d1
        intro e he s' m' ps' hl' hme
        simp only [Network.LocalTransition.message.injEq] at hl'
        obtain ⟨-, rfl, -⟩ := hl'
        exact absurd (hme ▸ (pendingFor_decodes codec cst e).1 he) hm
  · cases l' with
    | interrupt => exact fair_local_of _ _ _ _ _ _ _ _ (by simp) a2 d2
    | message s m ps =>
      rcases lockstep2_message codec d' c' s m
          ps with ⟨_, hl⟩ | ⟨hm, hl⟩ <;> rw [hl]
      · exact fair_local_of _ _ _ _ _ _ _ _ (fun _ _ _ _ _ h _ => h) a2 d2
      · refine fair_local_of _ _ _ _ _ _ _ _ ?_ a2 d2
        intro e he s' m' ps' hl' hme
        simp only [Network.LocalTransition.message.injEq] at hl'
        obtain ⟨-, rfl, -⟩ := hl'
        exact absurd (hme ▸ (pendingFor_decodes codec cst e).2.1 he) hm
  · cases l' with
    | interrupt => exact fair_local_of _ _ _ _ _ _ _ _ (by simp) a3 d3
    | message s m ps =>
      rcases lockstep3_message codec d' c' s m
          ps with ⟨_, hl⟩ | ⟨hm, hl⟩ <;> rw [hl]
      · exact fair_local_of _ _ _ _ _ _ _ _ (fun _ _ _ _ _ h _ => h) a3 d3
      · refine fair_local_of _ _ _ _ _ _ _ _ ?_ a3 d3
        intro e he s' m' ps' hl' hme
        simp only [Network.LocalTransition.message.injEq] at hl'
        obtain ⟨-, rfl, -⟩ := hl'
        exact absurd (hme ▸ (pendingFor_decodes codec cst e).2.2 he) hm

theorem pendingFor_union {M : Type} (mcodec : Codec.Bytes M)
    (p1 : Finset Network.MessageEvent) (p2 : Finset Network.MessageEvent) :
    pendingFor mcodec (p1 ∪ p2) =
      pendingFor mcodec p1 ∪ pendingFor mcodec p2 := by
  simp only [pendingFor_eq, Finset.filter_union]

theorem pendingFor_remove {M : Type} (mcodec : Codec.Bytes M)
    (p : Finset Network.MessageEvent) (e : Network.MessageEvent) :
    pendingFor mcodec (p \ {e}) = pendingFor mcodec p \ {e} := by
  ext x
  simp only [pendingFor_eq, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_singleton]
  tauto

theorem fair_project_global {N1 N2 N3 M1 M2 M3 C1 C2 C3 NN : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : Network.State ((N1 × N2) × N3))
    (ctr : Network.Transition (JoinProgram3.X3 C1 C2 C3) NN)
    (task : Network.Task)
    (h : match ctr with | .global _ => True | _ => False) :
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (projState1 codec cst)
        (AbstractProtocol3.lockstep1 codec ctr)) ∧
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (projState2 codec cst)
        (AbstractProtocol3.lockstep2 codec ctr)) ∧
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (projState3 codec cst)
        (AbstractProtocol3.lockstep3 codec ctr)) := by
  cases ctr with
  | local_ => simp at h
  | global g =>
    obtain ⟨⟨a1, d1⟩, ⟨a2, d2⟩, ⟨a3, d3⟩⟩ := proj_state_facts codec cst
    exact ⟨fair_global_of _ _ g task a1 d1, fair_global_of _ _ g task a2 d2,
      fair_global_of _ _ g task a3 d3⟩

end Async.JoinNetwork3
