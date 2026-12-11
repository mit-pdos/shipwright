import Framework.Linkaux.Spec
import Framework.Netaux.NetworkAbstractionProof

open Runtime (NodeID Time)
open Classical
open NetworkAbstraction (signedFilter_eq)
open SimpleNetwork (fair_local_of fair_global_of)

namespace JoinNetwork3

inductive Sum3 (TT1 TT2 TT3 : Type) where
  | t1 (v1 : TT1)
  | t2 (v2 : TT2)
  | t3 (v3 : TT3)

def Less3 {P1 P2 P3 : Type} (less1 : Order.T P1) (less2 : Order.T P2)
    (less3 : Order.T P3) : Order.T (Sum3 P1 P2 P3) :=
  fun (mu : Sum3 P1 P2 P3) (mu' : Sum3 P1 P2 P3) =>
    (match mu, mu' with | .t1 x, .t1 x' => less1 x x' | _, _ => False) ∨
    (match mu, mu' with | .t2 x, .t2 x' => less2 x x' | _, _ => False) ∨
    (match mu, mu' with | .t3 x, .t3 x' => less3 x x' | _, _ => False)

def projNodes1 {N1 N2 N3 : Type} (nodes : List (Option ((N1 × N2) × N3))) :
    List (Option N1) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => some n.1.1
    | none => none)

theorem projNodes1_spec {N1 N2 N3 : Type}
    (nodes : List (Option ((N1 × N2) × N3))) :
    nodes.length = (projNodes1 nodes).length := by
  simp [projNodes1]

def projNodes2 {N1 N2 N3 : Type} (nodes : List (Option ((N1 × N2) × N3))) :
    List (Option N2) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => some n.1.2
    | none => none)

theorem projNodes2_spec {N1 N2 N3 : Type}
    (nodes : List (Option ((N1 × N2) × N3))) :
    nodes.length = (projNodes2 nodes).length := by
  simp [projNodes2]

def projNodes3 {N1 N2 N3 : Type} (nodes : List (Option ((N1 × N2) × N3))) :
    List (Option N3) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => some n.2
    | none => none)

theorem projNodes3_spec {N1 N2 N3 : Type}
    (nodes : List (Option ((N1 × N2) × N3))) :
    nodes.length = (projNodes3 nodes).length := by
  simp [projNodes3]

def pendingFor {M : Type} (codec : Codec.Bytes M)
    (pending : Finset EnumeratedNetwork.MessageEvent) : Finset EnumeratedNetwork.MessageEvent :=
  (pending.filter (fun evt => (codec.dec evt.msg).isSome)).image (fun evt =>
    EnumeratedNetwork.MessageEvent.mk evt.created evt.dest evt.src evt.msg evt.sigs)

def scheduleFor {M : Type} (codec : Codec.Bytes M) (sched : EnumeratedNetwork.Schedule) :
    EnumeratedNetwork.Schedule :=
  { stable := sched.stable,
    delay := sched.delay,
    time := sched.time,
    signed := NetworkAbstraction.signedFilter codec sched.signed,
    pendingm := pendingFor codec sched.pendingm,
    donet := sched.donet }

def projState1 {N1 N2 N3 M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : EnumeratedNetwork.State ((N1 × N2) × N3)) : EnumeratedNetwork.State N1 :=
  ⟨scheduleFor (SumCodec3.codec1 codec) st.sched, projNodes1 st.nodes⟩

def projState2 {N1 N2 N3 M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : EnumeratedNetwork.State ((N1 × N2) × N3)) : EnumeratedNetwork.State N2 :=
  ⟨scheduleFor (SumCodec3.codec2 codec) st.sched, projNodes2 st.nodes⟩

def projState3 {N1 N2 N3 M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : EnumeratedNetwork.State ((N1 × N2) × N3)) : EnumeratedNetwork.State N3 :=
  ⟨scheduleFor (SumCodec3.codec3 codec) st.sched, projNodes3 st.nodes⟩

def CrossInvar {N1 N2 N3 M1 M2 M3 AS1 AS2 AS3 : Type}
    (xinvar1 : Codec.Bytes M1 → EnumeratedNetwork.State N1 → AS1 → Prop)
    (xinvar2 : Codec.Bytes M2 → EnumeratedNetwork.State N2 → AS2 → Prop)
    (xinvar3 : Codec.Bytes M3 → EnumeratedNetwork.State N3 → AS3 → Prop)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (st : EnumeratedNetwork.State ((N1 × N2) × N3)) (ast : JoinProgram3.X3 AS1 AS2 AS3) :
    Prop :=
  xinvar1 (SumCodec3.codec1 codec) (projState1 codec st) ast.pp ∧
  xinvar2 (SumCodec3.codec2 codec) (projState2 codec st) ast.p ∧
  xinvar3 (SumCodec3.codec3 codec) (projState3 codec st) ast.c

theorem proj_nodes_honest {N1 N2 N3 : Type}
    (nodes : List (Option ((N1 × N2) × N3))) :
    EnumeratedNetwork.honestNodes (projNodes1 nodes) = EnumeratedNetwork.honestNodes nodes ∧
    EnumeratedNetwork.honestNodes (projNodes2 nodes) = EnumeratedNetwork.honestNodes nodes ∧
    EnumeratedNetwork.honestNodes (projNodes3 nodes) = EnumeratedNetwork.honestNodes nodes ∧
    ProofBuilder.honestNodes (projNodes1 nodes) =
      ProofBuilder.honestNodes nodes ∧
    ProofBuilder.honestNodes (projNodes2 nodes) =
      ProofBuilder.honestNodes nodes ∧
    ProofBuilder.honestNodes (projNodes3 nodes) =
      ProofBuilder.honestNodes nodes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply List.ext_getElem (by simp
                                [EnumeratedNetwork.honestNodes, ProofBuilder.honestNodes,
      projNodes1, projNodes2, projNodes3, Dafny.Seq.gen])
    intro i _ h2
    have hi : i < nodes.length := by
      simpa [EnumeratedNetwork.honestNodes, ProofBuilder.honestNodes, Dafny.Seq.gen]
          using h2
    simp only [EnumeratedNetwork.honestNodes, ProofBuilder.honestNodes,
      projNodes1, projNodes2, projNodes3, Dafny.Seq.gen, List.getElem_ofFn,
        Fin.getElem_fin, List.getElem_map]
    cases nodes[i] <;> rfl

theorem pendingFor_eq {M : Type} (codec : Codec.Bytes M)
    (pending : Finset EnumeratedNetwork.MessageEvent) : pendingFor codec pending =
      pending.filter (fun evt => (codec.dec evt.msg).isSome) := by
  unfold pendingFor
  convert Finset.image_id (s := pending.filter _) using 2
  funext evt; rfl

theorem pendingFor_subset {M : Type} (mcodec : Codec.Bytes M)
    (pending : Finset EnumeratedNetwork.MessageEvent) :
    pendingFor mcodec pending ⊆ pending := by
  rw [pendingFor_eq]; exact Finset.filter_subset _ _

theorem proj_nodes_update {N1 N2 N3 : Type}
    (nodes : List (Option ((N1 × N2) × N3))) (dest : Nat)
    (v : (N1 × N2) × N3) (h : dest < nodes.length) :
    projNodes1 (nodes.set dest (some v)) =
      (projNodes1 nodes).set dest (some v.1.1) ∧
    projNodes2 (nodes.set dest (some v)) =
      (projNodes2 nodes).set dest (some v.1.2) ∧
    projNodes3 (nodes.set dest (some v)) =
      (projNodes3 nodes).set dest (some v.2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply List.ext_getElem
        (by simp [projNodes1, projNodes2, projNodes3, Dafny.Seq.gen])
    intro i h1 h2
    simp only [projNodes1, projNodes2, projNodes3, Dafny.Seq.gen,
      List.getElem_ofFn, List.getElem_set]
    by_cases hi : dest = i <;> simp [hi]

def noopFor (C NN : Type) : EnumeratedNetwork.Transition C NN :=
  .global .noop

theorem proj_state_facts {N1 N2 N3 M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3)) :
    ((projState1 codec cst).nodes.length = cst.nodes.length ∧
      (projState1 codec cst).sched.time = cst.sched.time ∧
      (projState1 codec cst).sched.donet = cst.sched.donet ∧
      (projState1 codec cst).sched.pendingm ⊆ cst.sched.pendingm) ∧
    ((projState2 codec cst).nodes.length = cst.nodes.length ∧
      (projState2 codec cst).sched.time = cst.sched.time ∧
      (projState2 codec cst).sched.donet = cst.sched.donet ∧
      (projState2 codec cst).sched.pendingm ⊆ cst.sched.pendingm) ∧
    ((projState3 codec cst).nodes.length = cst.nodes.length ∧
      (projState3 codec cst).sched.time = cst.sched.time ∧
      (projState3 codec cst).sched.donet = cst.sched.donet ∧
      (projState3 codec cst).sched.pendingm ⊆ cst.sched.pendingm) := by
  simp only [projState1, projState2, projState3, scheduleFor, ← projNodes1_spec,
    ← projNodes2_spec, ← projNodes3_spec, true_and]
  exact ⟨pendingFor_subset _ _, pendingFor_subset _ _, pendingFor_subset _ _⟩

theorem fair_noop_of {N N' C C' NN : Type} (cst : EnumeratedNetwork.State N)
    (pst : EnumeratedNetwork.State N')
    (ctr : EnumeratedNetwork.Transition C NN) (task : EnumeratedNetwork.Task)
    (hctr : ctr = .global .tick)
    (hok : ¬ EnumeratedNetwork.TickOk cst.sched cst.nodes.length)
    (hlen : pst.nodes.length = cst.nodes.length)
    (htime : pst.sched.time = cst.sched.time)
    (hdonet : pst.sched.donet = cst.sched.donet)
    (hpend : pst.sched.pendingm ⊆ cst.sched.pendingm) :
    SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task pst (noopFor C' NN) := by
  subst hctr
  intro hf
  cases task with
  | stabilizeF => simp [SimpleNetwork.Fair] at hf
  | tickF => exact absurd hf.2 hok
  | timeoutF tdest =>
    simp only [SimpleNetwork.Fair, noopFor, hlen, htime, hdonet] at hf ⊢
    exact hf
  | messageF mevt =>
    simp only [SimpleNetwork.Fair, noopFor] at hf ⊢
    exact fun hm => hf (hpend hm)

theorem fair_project_global_noop {N1 N2 N3 M1 M2 M3 C1 C2 C3 NN : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 C1 C2 C3) NN)
    (task : EnumeratedNetwork.Task) (h1 : match ctr with | .global _ => True | _ => False)
    (h2 : match ctr with | .global .tick => True | _ => False)
    (h3 : ¬ EnumeratedNetwork.TickOk cst.sched cst.nodes.length) :
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (projState1 codec cst) (noopFor C1 NN)) ∧
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (projState2 codec cst) (noopFor C2 NN)) ∧
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (projState3 codec cst) (noopFor C3 NN)) := by
  cases ctr with
  | local_ => simp at h1
  | global g =>
    cases g <;> simp at h2
    obtain ⟨⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩, ⟨a3, b3, c3, d3⟩⟩ :=
        proj_state_facts codec cst
    exact ⟨fair_noop_of _ _ _ _ rfl h3 a1 b1 c1 d1, fair_noop_of _ _ _ _ rfl
      h3 a2 b2 c2 d2, fair_noop_of _ _ _ _ rfl h3 a3 b3 c3 d3⟩

theorem pendingFor_decodes {N1 N2 N3 M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3)) (e : EnumeratedNetwork.MessageEvent) :
    (e ∈ (projState1 codec cst).sched.pendingm → ∃ x, codec.dec e.msg =
        some (.preprepare x)) ∧
    (e ∈ (projState2 codec cst).sched.pendingm → ∃ x, codec.dec e.msg =
        some (.prepare x)) ∧
    (e ∈ (projState3 codec cst).sched.pendingm → ∃ x, codec.dec e.msg =
        some (.commit x)) := by
  simp only [projState1, projState2, projState3, scheduleFor, pendingFor_eq,
    SumCodec3.codec1, SumCodec3.codec2, SumCodec3.codec3,
      AbstractProtocol3.decode1,
    AbstractProtocol3.decode2, AbstractProtocol3.decode3]
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro h
    have h := (Finset.mem_filter.mp h).2
    revert h
    rcases codec.dec e.msg with _ | ⟨x⟩ | ⟨x⟩ | ⟨x⟩ <;> simp

theorem lockstep1_message {NN M1 M2 M3 C1 C2 C3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (c : JoinProgram3.X3 C1 C2 C3)
    (cr : Time) (s : NodeID) (m : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × NN)) :
    ((∃ x, codec.dec m = some (.preprepare x)) ∧
      AbstractProtocol3.lockstep1 codec (.local_ d c (.message cr s m ps)) =
        .local_ d c.pp (.message cr s m ps)) ∨
    ((¬ ∃ x, codec.dec m = some (.preprepare x)) ∧
      AbstractProtocol3.lockstep1 codec (.local_ d c (.message cr s m ps)) =
        .local_ d c.pp .interrupt) := by
  rcases hd : codec.dec
      m with _ | ⟨x⟩ | ⟨x⟩ | ⟨x⟩ <;> simp [AbstractProtocol3.lockstep1, hd]

theorem lockstep2_message {NN M1 M2 M3 C1 C2 C3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (c : JoinProgram3.X3 C1 C2 C3)
    (cr : Time) (s : NodeID) (m : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × NN)) :
    ((∃ x, codec.dec m = some (.prepare x)) ∧
      AbstractProtocol3.lockstep2 codec (.local_ d c (.message cr s m ps)) =
        .local_ d c.p (.message cr s m ps)) ∨
    ((¬ ∃ x, codec.dec m = some (.prepare x)) ∧
      AbstractProtocol3.lockstep2 codec (.local_ d c (.message cr s m ps)) =
        .local_ d c.p .interrupt) := by
  rcases hd : codec.dec
      m with _ | ⟨x⟩ | ⟨x⟩ | ⟨x⟩ <;> simp [AbstractProtocol3.lockstep2, hd]

theorem lockstep3_message {NN M1 M2 M3 C1 C2 C3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (d : Nat)
    (c : JoinProgram3.X3 C1 C2 C3)
    (cr : Time) (s : NodeID) (m : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × NN)) :
    ((∃ x, codec.dec m = some (.commit x)) ∧
      AbstractProtocol3.lockstep3 codec (.local_ d c (.message cr s m ps)) =
        .local_ d c.c (.message cr s m ps)) ∨
    ((¬ ∃ x, codec.dec m = some (.commit x)) ∧
      AbstractProtocol3.lockstep3 codec (.local_ d c (.message cr s m ps)) =
        .local_ d c.c .interrupt) := by
  rcases hd : codec.dec
      m with _ | ⟨x⟩ | ⟨x⟩ | ⟨x⟩ <;> simp [AbstractProtocol3.lockstep3, hd]

theorem fair_project_local {N1 N2 N3 M1 M2 M3 C1 C2 C3 NN : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 C1 C2 C3) NN)
    (wtr : EnumeratedNetwork.Transition (JoinProgram3.X3 C1 C2 C3) NN)
    (task : EnumeratedNetwork.Task)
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
  obtain ⟨⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩, ⟨a3, b3, c3, d3⟩⟩ :=
      proj_state_facts codec cst
  refine ⟨?_, ?_, ?_⟩
  · cases l' with
    | interrupt => exact fair_local_of _ _ _ _ _ _ _ _ (by simp)
                    (by simp) a1 b1 c1 d1
    | timeout t => exact fair_local_of _ _ _ _ _ _ _ _ (by simp)
                    (by simp) a1 b1 c1 d1
    | message cr s m ps =>
      rcases lockstep1_message codec d' c' cr s m
          ps with ⟨_, hl⟩ | ⟨hm, hl⟩ <;> rw [hl]
      · exact fair_local_of _ _ _ _ _ _ _ _ (by simp)
            (fun _ _ _ _ _ _ h _ => h) a1 b1 c1 d1
      · refine fair_local_of _ _ _ _ _ _ _ _ (by simp) ?_ a1 b1 c1 d1
        intro e he cr' s' m' ps' hl' hme
        simp only [EnumeratedNetwork.LocalTransition.message.injEq] at hl'
        obtain ⟨-, -, rfl, -⟩ := hl'
        exact absurd (hme ▸ (pendingFor_decodes codec cst e).1 he) hm
  · cases l' with
    | interrupt => exact fair_local_of _ _ _ _ _ _ _ _ (by simp)
                    (by simp) a2 b2 c2 d2
    | timeout t => exact fair_local_of _ _ _ _ _ _ _ _ (by simp)
                    (by simp) a2 b2 c2 d2
    | message cr s m ps =>
      rcases lockstep2_message codec d' c' cr s m
          ps with ⟨_, hl⟩ | ⟨hm, hl⟩ <;> rw [hl]
      · exact fair_local_of _ _ _ _ _ _ _ _ (by simp)
            (fun _ _ _ _ _ _ h _ => h) a2 b2 c2 d2
      · refine fair_local_of _ _ _ _ _ _ _ _ (by simp) ?_ a2 b2 c2 d2
        intro e he cr' s' m' ps' hl' hme
        simp only [EnumeratedNetwork.LocalTransition.message.injEq] at hl'
        obtain ⟨-, -, rfl, -⟩ := hl'
        exact absurd (hme ▸ (pendingFor_decodes codec cst e).2.1 he) hm
  · cases l' with
    | interrupt => exact fair_local_of _ _ _ _ _ _ _ _ (by simp)
                    (by simp) a3 b3 c3 d3
    | timeout t => exact fair_local_of _ _ _ _ _ _ _ _ (by simp)
                    (by simp) a3 b3 c3 d3
    | message cr s m ps =>
      rcases lockstep3_message codec d' c' cr s m
          ps with ⟨_, hl⟩ | ⟨hm, hl⟩ <;> rw [hl]
      · exact fair_local_of _ _ _ _ _ _ _ _ (by simp)
            (fun _ _ _ _ _ _ h _ => h) a3 b3 c3 d3
      · refine fair_local_of _ _ _ _ _ _ _ _ (by simp) ?_ a3 b3 c3 d3
        intro e he cr' s' m' ps' hl' hme
        simp only [EnumeratedNetwork.LocalTransition.message.injEq] at hl'
        obtain ⟨-, -, rfl, -⟩ := hl'
        exact absurd (hme ▸ (pendingFor_decodes codec cst e).2.2 he) hm

theorem pendingFor_union {M : Type} (mcodec : Codec.Bytes M)
    (p1 : Finset EnumeratedNetwork.MessageEvent) (p2 : Finset EnumeratedNetwork.MessageEvent) :
    pendingFor mcodec (p1 ∪ p2) =
      pendingFor mcodec p1 ∪ pendingFor mcodec p2 := by
  simp only [pendingFor_eq, Finset.filter_union]

theorem pendingFor_remove {M : Type} (mcodec : Codec.Bytes M)
    (p : Finset EnumeratedNetwork.MessageEvent) (e : EnumeratedNetwork.MessageEvent) :
    pendingFor mcodec (p \ {e}) = pendingFor mcodec p \ {e} := by
  ext x
  simp only [pendingFor_eq, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_singleton]
  tauto

theorem tickOk_project {M : Type} (mcodec : Codec.Bytes M)
    (sched : EnumeratedNetwork.Schedule) (size : Nat) (h : EnumeratedNetwork.TickOk sched size) :
    EnumeratedNetwork.TickOk (scheduleFor mcodec sched) size := by
  obtain ⟨hm, ht⟩ := h
  refine ⟨?_, ht⟩
  intro evt ⟨he, hd⟩
  exact hm evt ⟨pendingFor_subset mcodec sched.pendingm he, hd⟩

theorem fair_project_global {N1 N2 N3 M1 M2 M3 C1 C2 C3 NN : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (cst : EnumeratedNetwork.State ((N1 × N2) × N3))
    (ctr : EnumeratedNetwork.Transition (JoinProgram3.X3 C1 C2 C3) NN)
    (task : EnumeratedNetwork.Task)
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
    obtain ⟨⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩, ⟨a3, b3, c3, d3⟩⟩ :=
        proj_state_facts codec cst
    refine ⟨fair_global_of _ _ g task ?_ a1 b1 c1 d1, fair_global_of _ _ g task
      ?_ a2 b2 c2 d2, fair_global_of _ _ g task ?_ a3 b3 c3 d3⟩ <;>
    · intro hok
      simp only [projState1, projState2, projState3, ← projNodes1_spec,
        ← projNodes2_spec, ← projNodes3_spec]
      exact tickOk_project _ _ _ hok

theorem signedFilter_absorb1 {M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (signed : Finset EnumeratedNetwork.Envelope) :
    NetworkAbstraction.signedFilter (SumCodec3.codec1 codec)
        (NetworkAbstraction.signedFilter codec signed) =
      NetworkAbstraction.signedFilter (SumCodec3.codec1 codec) signed := by
  simp only [signedFilter_eq, Finset.filter_filter]
  apply Finset.filter_congr
  intro x _
  simp only [SumCodec3.codec1, AbstractProtocol3.decode1]
  split <;> simp_all

theorem signedFilter_absorb2 {M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (signed : Finset EnumeratedNetwork.Envelope) :
    NetworkAbstraction.signedFilter (SumCodec3.codec2 codec)
        (NetworkAbstraction.signedFilter codec signed) =
      NetworkAbstraction.signedFilter (SumCodec3.codec2 codec) signed := by
  simp only [signedFilter_eq, Finset.filter_filter]
  apply Finset.filter_congr
  intro x _
  simp only [SumCodec3.codec2, AbstractProtocol3.decode2]
  split <;> simp_all

theorem signedFilter_absorb3 {M1 M2 M3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (signed : Finset EnumeratedNetwork.Envelope) :
    NetworkAbstraction.signedFilter (SumCodec3.codec3 codec)
        (NetworkAbstraction.signedFilter codec signed) =
      NetworkAbstraction.signedFilter (SumCodec3.codec3 codec) signed := by
  simp only [signedFilter_eq, Finset.filter_filter]
  apply Finset.filter_congr
  intro x _
  simp only [SumCodec3.codec3, AbstractProtocol3.decode3]
  split <;> simp_all

end JoinNetwork3
