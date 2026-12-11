import Framework.Pbftaux.Spec.AbstractProtocol2Sum
import Framework.Netaux.NetworkAbstractionProof

open Runtime (NodeID Time)
open Classical
open NetworkAbstraction (signedFilter_eq)
open SimpleNetwork (fair_local_of fair_global_of)

namespace JoinNetwork2Sum

def projNodes1 {N1 N2 : Type} (nodes : List (Option (N1 × N2))) :
    List (Option N1) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => some n.1
    | none => none)

theorem projNodes1_spec {N1 N2 : Type} (nodes : List (Option (N1 × N2))) :
    nodes.length = (projNodes1 nodes).length := by
  simp [projNodes1]

def projNodes2 {N1 N2 : Type} (nodes : List (Option (N1 × N2))) :
    List (Option N2) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => some n.2
    | none => none)

theorem projNodes2_spec {N1 N2 : Type} (nodes : List (Option (N1 × N2))) :
    nodes.length = (projNodes2 nodes).length := by
  simp [projNodes2]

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

def projState1 {N1 N2 M1 M2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (st : EnumeratedNetwork.State (N1 × N2)) : EnumeratedNetwork.State N1 :=
  ⟨scheduleFor (SumCodec2.codec1 codec) st.sched, projNodes1 st.nodes⟩

def projState2 {N1 N2 M1 M2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (st : EnumeratedNetwork.State (N1 × N2)) : EnumeratedNetwork.State N2 :=
  ⟨scheduleFor (SumCodec2.codec2 codec) st.sched, projNodes2 st.nodes⟩

def CrossInvar {N1 N2 M1 M2 AS1 AS2 : Type}
    (xinvar1 : Codec.Bytes M1 → EnumeratedNetwork.State N1 → AS1 → Prop)
    (xinvar2 : Codec.Bytes M2 → EnumeratedNetwork.State N2 → AS2 → Prop)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (st : EnumeratedNetwork.State (N1 × N2)) (ast : JoinProgram2Sum.X2 AS1 AS2) : Prop :=
  xinvar1 (SumCodec2.codec1 codec) (projState1 codec st) ast.first ∧
  xinvar2 (SumCodec2.codec2 codec) (projState2 codec st) ast.second

theorem proj_nodes_honest {N1 N2 : Type} (nodes : List (Option (N1 × N2))) :
    EnumeratedNetwork.honestNodes (projNodes1 nodes) = EnumeratedNetwork.honestNodes nodes ∧
    EnumeratedNetwork.honestNodes (projNodes2 nodes) = EnumeratedNetwork.honestNodes nodes ∧
    ProofBuilder.honestNodes (projNodes1 nodes) =
      ProofBuilder.honestNodes nodes ∧
    ProofBuilder.honestNodes (projNodes2 nodes) =
      ProofBuilder.honestNodes nodes := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply List.ext_getElem (by simp
                                [EnumeratedNetwork.honestNodes, ProofBuilder.honestNodes,
      projNodes1, projNodes2, Dafny.Seq.gen])
    intro i _ h2
    have hi : i < nodes.length := by
      simpa [EnumeratedNetwork.honestNodes, ProofBuilder.honestNodes, Dafny.Seq.gen]
          using h2
    simp only [EnumeratedNetwork.honestNodes, ProofBuilder.honestNodes,
      projNodes1, projNodes2, Dafny.Seq.gen, List.getElem_ofFn, Fin.getElem_fin,
        List.getElem_map]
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

theorem proj_nodes_update {N1 N2 : Type} (nodes : List (Option (N1 × N2)))
    (dest : Nat) (v : N1 × N2) (h : dest < nodes.length) :
    projNodes1 (nodes.set dest (some v)) =
      (projNodes1 nodes).set dest (some v.1) ∧
    projNodes2 (nodes.set dest (some v)) =
      (projNodes2 nodes).set dest (some v.2) := by
  refine ⟨?_, ?_⟩ <;>
  · apply List.ext_getElem (by simp [projNodes1, projNodes2, Dafny.Seq.gen])
    intro i h1 h2
    simp only [projNodes1, projNodes2, Dafny.Seq.gen, List.getElem_ofFn,
      List.getElem_set]
    by_cases hi : dest = i <;> simp [hi]

def noopFor (C NN : Type) : EnumeratedNetwork.Transition C NN :=
  .global .noop

theorem proj_state_facts {N1 N2 M1 M2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : EnumeratedNetwork.State (N1 × N2)) :
    ((projState1 codec cst).nodes.length = cst.nodes.length ∧
      (projState1 codec cst).sched.time = cst.sched.time ∧
      (projState1 codec cst).sched.donet = cst.sched.donet ∧
      (projState1 codec cst).sched.pendingm ⊆ cst.sched.pendingm) ∧
    ((projState2 codec cst).nodes.length = cst.nodes.length ∧
      (projState2 codec cst).sched.time = cst.sched.time ∧
      (projState2 codec cst).sched.donet = cst.sched.donet ∧
      (projState2 codec cst).sched.pendingm ⊆ cst.sched.pendingm) := by
  simp only [projState1, projState2, scheduleFor, ← projNodes1_spec,
    ← projNodes2_spec, true_and]
  exact ⟨pendingFor_subset _ _, pendingFor_subset _ _⟩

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

theorem fair_project_global_noop {N1 N2 M1 M2 C1 C2 NN : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN)
    (task : EnumeratedNetwork.Task) (h1 : match ctr with | .global _ => True | _ => False)
    (h2 : match ctr with | .global .tick => True | _ => False)
    (h3 : ¬ EnumeratedNetwork.TickOk cst.sched cst.nodes.length) :
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (projState1 codec cst) (noopFor C1 NN)) ∧
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (projState2 codec cst) (noopFor C2 NN)) := by
  cases ctr with
  | local_ => simp at h1
  | global g =>
    cases g <;> simp at h2
    obtain ⟨⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩⟩ := proj_state_facts codec cst
    exact ⟨fair_noop_of _ _ _ _ rfl h3 a1 b1 c1 d1, fair_noop_of _ _ _ _ rfl
        h3 a2 b2 c2 d2⟩

theorem pendingFor_decodes {N1 N2 M1 M2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : EnumeratedNetwork.State (N1 × N2)) (e : EnumeratedNetwork.MessageEvent) :
    (e ∈ (projState1 codec cst).sched.pendingm → ∃ x, codec.dec e.msg =
        some (.first x)) ∧
    (e ∈ (projState2 codec cst).sched.pendingm → ∃ x, codec.dec e.msg =
        some (.second x)) := by
  simp only [projState1, projState2, scheduleFor, pendingFor_eq,
    SumCodec2.codec1, SumCodec2.codec2, SumCodec2.decode1,
    SumCodec2.decode2]
  refine ⟨?_, ?_⟩ <;>
  · intro h
    have h := (Finset.mem_filter.mp h).2
    revert h
    rcases codec.dec e.msg with _ | ⟨x⟩ | ⟨x⟩ <;> simp

theorem lockstep1_message {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (d : Nat)
    (c : JoinProgram2Sum.X2 C1 C2)
    (cr : Time) (s : NodeID) (m : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × NN)) : ((∃ x, codec.dec m = some (.first x)) ∧
      AbstractProtocol2Sum.lockstep1 codec (.local_ d c (.message cr s m ps)) =
        .local_ d c.first (.message cr s m ps)) ∨
    ((¬ ∃ x, codec.dec m = some (.first x)) ∧
      AbstractProtocol2Sum.lockstep1 codec (.local_ d c (.message cr s m ps)) =
        .local_ d c.first .interrupt) := by
  rcases hd : codec.dec m with _ | ⟨x⟩ | ⟨x⟩ <;>
    simp [AbstractProtocol2Sum.lockstep1, hd]

theorem lockstep2_message {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (d : Nat)
    (c : JoinProgram2Sum.X2 C1 C2)
    (cr : Time) (s : NodeID) (m : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × NN)) :
    ((∃ x, codec.dec m = some (.second x)) ∧
      AbstractProtocol2Sum.lockstep2 codec (.local_ d c (.message cr s m ps)) =
        .local_ d c.second (.message cr s m ps)) ∨
    ((¬ ∃ x, codec.dec m = some (.second x)) ∧
      AbstractProtocol2Sum.lockstep2 codec (.local_ d c (.message cr s m ps)) =
        .local_ d c.second .interrupt) := by
  rcases hd : codec.dec m with _ | ⟨x⟩ | ⟨x⟩ <;>
    simp [AbstractProtocol2Sum.lockstep2, hd]

theorem fair_project_local {N1 N2 M1 M2 C1 C2 NN : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN)
    (wtr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN)
    (task : EnumeratedNetwork.Task)
    (h1 : match ctr with | .local_ .. => True | _ => False)
    (h2 : match wtr with | .local_ .. => True | _ => False)
    (h3 : match wtr,
        ctr with | .local_ d _ _, .local_ d' _ _ => d = d' | _, _ => False)
    (h4 : match wtr,
        ctr with | .local_ _ _ l, .local_ _ _ l' => l = l' | _, _ => False) :
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (projState1 codec cst)
        (AbstractProtocol2Sum.lockstep1 codec wtr)) ∧
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (projState2 codec cst)
        (AbstractProtocol2Sum.lockstep2 codec wtr)) := by
  cases ctr with
  | global => simp at h1
  | local_ d c l =>
  cases wtr with
  | global => simp at h2
  | local_ d' c' l' =>
  simp only at h3 h4
  subst h3 h4
  obtain ⟨⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩⟩ := proj_state_facts codec cst
  refine ⟨?_, ?_⟩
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
        exact absurd (hme ▸ (pendingFor_decodes codec cst e).2 he) hm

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

theorem fair_project_global {N1 N2 M1 M2 C1 C2 NN : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (cst : EnumeratedNetwork.State (N1 × N2))
    (ctr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN)
    (task : EnumeratedNetwork.Task)
    (h : match ctr with | .global _ => True | _ => False) :
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (projState1 codec cst)
        (AbstractProtocol2Sum.lockstep1 codec ctr)) ∧
    (SimpleNetwork.Fair task cst ctr →
      SimpleNetwork.Fair task (projState2 codec cst)
        (AbstractProtocol2Sum.lockstep2 codec ctr)) := by
  cases ctr with
  | local_ => simp at h
  | global g =>
    obtain ⟨⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩⟩ := proj_state_facts codec cst
    refine ⟨fair_global_of _ _ g task ?_ a1 b1 c1 d1, fair_global_of _ _ g task
        ?_ a2 b2 c2 d2⟩ <;>
    · intro hok
      simp only [projState1, projState2, ← projNodes1_spec, ← projNodes2_spec]
      exact tickOk_project _ _ _ hok

theorem signedFilter_absorb1 {M1 M2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (signed : Finset EnumeratedNetwork.Envelope) :
    NetworkAbstraction.signedFilter (SumCodec2.codec1 codec)
        (NetworkAbstraction.signedFilter codec signed) =
      NetworkAbstraction.signedFilter (SumCodec2.codec1 codec) signed := by
  simp only [signedFilter_eq, Finset.filter_filter]
  apply Finset.filter_congr
  intro x _
  simp only [SumCodec2.codec1, SumCodec2.decode1]
  split <;> simp_all

theorem signedFilter_absorb2 {M1 M2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (signed : Finset EnumeratedNetwork.Envelope) :
    NetworkAbstraction.signedFilter (SumCodec2.codec2 codec)
        (NetworkAbstraction.signedFilter codec signed) =
      NetworkAbstraction.signedFilter (SumCodec2.codec2 codec) signed := by
  simp only [signedFilter_eq, Finset.filter_filter]
  apply Finset.filter_congr
  intro x _
  simp only [SumCodec2.codec2, SumCodec2.decode2]
  split <;> simp_all

end JoinNetwork2Sum
