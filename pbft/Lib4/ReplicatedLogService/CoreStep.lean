import Lib4.ReplicatedLogService.CoreView.Transition
import Lib4.ReplicatedLogService.CoreView.Query
import Lib4.ReplicatedLogService.CoreView.State
import Lib4.ReplicatedLogService.Pair
import Lib4.Pbft3.ReplicatedLogServiceJoin
import Framework.Pbftaux.AbstractProtocolImplementation

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicatedLogServiceRestriction

theorem nodes1_getElem? {N1 N2 : Type} (nodes : List (Option (JoinProgram2Sum.X2 N1 N2)))
    (i : Nat) : (AbstractProtocol2Sum.nodes1 nodes)[i]? =
      (nodes[i]?).map (Option.map (·.first)) := by
  by_cases hi : i < nodes.length
  · rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem hi]
    simp only [AbstractProtocol2Sum.nodes1, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by omega)]; rfl

theorem nodes2_getElem? {N1 N2 : Type} (nodes : List (Option (JoinProgram2Sum.X2 N1 N2)))
    (i : Nat) : (AbstractProtocol2Sum.nodes2 nodes)[i]? =
      (nodes[i]?).map (Option.map (·.second)) := by
  by_cases hi : i < nodes.length
  · rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem hi]
    simp only [AbstractProtocol2Sum.nodes2, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by omega)]; rfl

theorem relabel_not_msg {NN : Type} (l : EnumeratedNetwork.LocalTransition NN)
    (keep : Prop)
    (h : ¬ (match l with | .message _ _ _ _ => True | _ => False)) :
      relabel l keep = l := by
  unfold relabel
  rw [ite_eq_right_iff]
  intro h'; exact absurd h'.1 h

theorem relabel_interrupt {NN : Type} (keep : Prop) :
    relabel (.interrupt : EnumeratedNetwork.LocalTransition NN) keep = .interrupt :=
  relabel_not_msg _ _ (fun h => h)

theorem relabel_timeout {NN : Type} (t : Time) (keep : Prop) :
    relabel (.timeout t : EnumeratedNetwork.LocalTransition NN) keep = .timeout t :=
  relabel_not_msg _ _ (fun h => h)

theorem relabel_keep {NN : Type} (l : EnumeratedNetwork.LocalTransition NN) (keep : Prop)
    (h : keep) : relabel l keep = l := by
  unfold relabel
  rw [ite_eq_right_iff]
  intro h'; exact absurd h h'.2

theorem relabel_drop {NN : Type} (created : Time) (src : NodeID)
    (msg : EnumeratedNetwork.Message) (presigs : List (EnumeratedNetwork.Message × NN))
    (keep : Prop) (h : ¬ keep) :
    relabel (.message created src msg presigs : EnumeratedNetwork.LocalTransition NN)
      keep = .interrupt := by
  unfold relabel
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨trivial, h⟩)

theorem relabel_true {NN : Type} (l : EnumeratedNetwork.LocalTransition NN) :
    relabel l True = l :=
  relabel_keep _ _ trivial

theorem relabel_false {NN : Type} (created : Time) (src : NodeID)
    (msg : EnumeratedNetwork.Message) (presigs : List (EnumeratedNetwork.Message × NN)) :
    relabel (.message created src msg presigs : EnumeratedNetwork.LocalTransition NN)
      False = .interrupt :=
  relabel_drop _ _ _ _ _ id

theorem wrap_honest {Nonce C S N : Type} (c0 : C)
    (st : ProofBuilder.AbstractState S N)
    (dest : Nat) (c : C) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    AbstractProtocol2OptionalBroadcast.wrapTransition c0 st (.local_ dest c l) =
      .local_ dest c l := by
  unfold AbstractProtocol2OptionalBroadcast.wrapTransition
  simp only [h, and_self, ↓reduceIte]

theorem lockstep1_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (dest : Nat) (c : JoinToExample.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    AbstractProtocol2OptionalBroadcast.lockstep1 codec (.local_ dest c l) =
      .local_ dest c.first (relabel l (match l with
        | .message _ _ msg _ => ∃ x, codec.dec msg = some (.view x)
        | _ => True)) := by
  cases l with
  | interrupt => rw [relabel_not_msg _ _ (fun h => h)]; rfl
  | timeout t => rw [relabel_not_msg _ _ (fun h => h)]; rfl
  | message created src msg presigs =>
    simp only [AbstractProtocol2OptionalBroadcast.lockstep1]
    rcases h : codec.dec msg with _ | (x | x)
    · rw [relabel_drop _ _ _ _ _ (by simp)]
    · rw [relabel_keep _ _ ⟨x, rfl⟩]
    · rw [relabel_drop _ _ _ _ _ (by simp)]

theorem lockstep2_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (dest : Nat) (c : JoinToExample.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    AbstractProtocol2OptionalBroadcast.lockstep2 codec (.local_ dest c l) =
      .local_ dest c.second (relabel l (match l with
        | .message _ _ msg _ => ∃ x, codec.dec msg = some (.client x)
        | _ => True)) := by
  cases l with
  | interrupt => rw [relabel_not_msg _ _ (fun h => h)]; rfl
  | timeout t => rw [relabel_not_msg _ _ (fun h => h)]; rfl
  | message created src msg presigs =>
    simp only [AbstractProtocol2OptionalBroadcast.lockstep2]
    rcases h : codec.dec msg with _ | (x | x)
    · rw [relabel_drop _ _ _ _ _ (by simp)]
    · rw [relabel_drop _ _ _ _ _ (by simp)]
    · rw [relabel_keep _ _ ⟨x, rfl⟩]

theorem next_nodes_getElem? {E T N C Nonce : Type} (tick : ProofBuilder.AbstractState E N → Prop)
    (ex : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T → E)
    (nd : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T →
      NodeID → N → N)
    (st : ProofBuilder.AbstractState E N) (tr : AbstractNetwork.Transition C Nonce T)
    (i : Nat) :
    (ProofBuilder.next tick ex nd st tr).nodes[i]? =
      match tr.base with
      | .global _ => st.nodes[i]?
      | .local_ _ _ _ => (st.nodes[i]?).map (Option.map (nd st tr i)) := by
  rcases tr with ⟨g | ⟨d, c, l⟩, abs⟩
  · simp only [ProofBuilder.next]
    split_ifs
    · rfl
    · cases g <;> rfl
  · simp only [ProofBuilder.next, Bool.false_eq_true, false_and, ↓reduceIte]
    by_cases hi : i < st.nodes.length
    · rw [List.getElem?_eq_getElem (by simpa [ProofBuilder.nextNodes] using hi),
        List.getElem?_eq_getElem hi]
      simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
      split <;> simp_all
    · rw [List.getElem?_eq_none (by simpa [ProofBuilder.nextNodes] using hi),
        List.getElem?_eq_none (by omega : st.nodes.length ≤ i)]
      rfl

variable {M P1 P2 P4 Nonce : Type}

noncomputable abbrev vxJ : ProofBuilder.Vertex (sigJ (PrePrivateCallJ M P1 P2 P4) P1 P2 P4
    (Message M)) Nonce :=
  LogServiceJoin.spec (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)

noncomputable def rtrJ (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (tr : TransitionJ P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ) :
    AbstractNetwork.Transition ReplicatedLogServiceAPI.ContextJ Nonce
      (ExtraTransitionJ P1 P2 P4) :=
  { base := ProofBuilder.restrictTransition (ReplicatedLogServiceImplementation.contextJ wf)
      crypto codec (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).ctx0
      qy tr.base,
    abs := tr.abs }

theorem ctxFn_evt (c : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (c' : Codec.Bytes
    ReplicatedLogServiceAPI.SplitMessage) (e1 e2 : Event)
    (q : JoinProgram2Sum.X2 LogManagerAPI.Query CoreReqAPI.Query) (ctx : CoreAPI.Context)
    (h : (∃ m s, e1 = .message m s) ↔ (∃ m s, e2 = .message m s)) :
    ReplicatedLogServiceImplementation.ctxFn c e1 q ctx =
      ReplicatedLogServiceImplementation.ctxFn c' e2 q ctx := by
  simp only [ReplicatedLogServiceImplementation.ctxFn, ReplicatedLogServiceImplementation.crCtx]
  cases e1 <;> cases e2 <;> simp_all

theorem coreEvent_label (codec : Codec.Bytes (Message M)) (crypto : Cryptosystem Nonce)
    (dest : NodeID) {C C' : Type} (c : C) (c' : C') (l : EnumeratedNetwork.LocalTransition Nonce) :
    let L := coreLabel codec l
    ((∃ m s, ReplicatedLogServiceImplementation.coreEvent codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest c l)) = .message m s) ↔
      (∃ m s, EnumeratedNetwork.transitionEvent crypto (.local_ dest c' L) = .message m s)) ∧
    CoreView.EvtRel (EnumeratedNetwork.transitionEvent crypto (.local_ dest c l))
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest c' L)) := by
  intro L
  cases l with
  | interrupt =>
    simp only [L, coreLabel, relabel_interrupt]
    exact ⟨by simp [EnumeratedNetwork.transitionEvent, ReplicatedLogServiceImplementation.coreEvent,
      ProgramBuilderSum2.eventFor], Or.inl rfl⟩
  | timeout t =>
    simp only [L, coreLabel, relabel_timeout]
    exact ⟨by simp [EnumeratedNetwork.transitionEvent, ReplicatedLogServiceImplementation.coreEvent,
      ProgramBuilderSum2.eventFor], Or.inl rfl⟩
  | message created src msg presigs =>
    rcases hd : codec.dec msg with _ | (v | v)
    · have : L = .interrupt := by
        simp only [L, coreLabel]; rw [relabel_drop _ _ _ _ _ (by simp [hd]), relabel_interrupt]
      rw [this]
      refine ⟨?_, Or.inr ⟨⟨_, _, rfl⟩, rfl⟩⟩
      simp [EnumeratedNetwork.transitionEvent, ReplicatedLogServiceImplementation.coreEvent,
        ProgramBuilderSum2.eventFor, hd]
    · have h1 : relabel (.message created src msg presigs : EnumeratedNetwork.LocalTransition Nonce)
          (∃ x, codec.dec msg = some (.view x)) = .message created src msg presigs :=
        relabel_keep _ _ ⟨v, hd⟩
      have hd1 : (AbstractProtocol2Sum.codec1 codec).dec msg = some v := by
        simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1, SumCodec2.decode1, hd]
      rcases v with w | w
      · have : L = .interrupt := by
          simp only [L, coreLabel]; rw [h1]; rw [relabel_drop _ _ _ _ _ (by simp [hd1])]
        rw [this]
        refine ⟨?_, Or.inr ⟨⟨_, _, rfl⟩, rfl⟩⟩
        simp [EnumeratedNetwork.transitionEvent, ReplicatedLogServiceImplementation.coreEvent,
          ProgramBuilderSum2.eventFor, hd, ProgramBuilderSum2.tagOf, SumCodec2.codec1,
          SumCodec2.decode1]
      · have : L = .message created src msg presigs := by
          simp only [L, coreLabel]; rw [h1]; exact relabel_keep _ _ ⟨w, hd1⟩
        rw [this]
        refine ⟨?_, Or.inl rfl⟩
        simp [EnumeratedNetwork.transitionEvent, ReplicatedLogServiceImplementation.coreEvent,
          ProgramBuilderSum2.eventFor, hd, ProgramBuilderSum2.tagOf, SumCodec2.codec1,
          SumCodec2.decode1]
    · have : L = .interrupt := by
        simp only [L, coreLabel]; rw [relabel_drop _ _ _ _ _ (by simp [hd]), relabel_interrupt]
      rw [this]
      refine ⟨?_, Or.inr ⟨⟨_, _, rfl⟩, rfl⟩⟩
      simp [EnumeratedNetwork.transitionEvent, ReplicatedLogServiceImplementation.coreEvent,
        ProgramBuilderSum2.eventFor, hd, ProgramBuilderSum2.tagOf]

noncomputable def mTrJ {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4)
    (tr : TransitionJ P1 P2 P4 Nonce) (qy : Option ReplicatedLogServiceAPI.QueryJ) :
    AbstractNetwork.Transition CoreAPI.Context Nonce (AbstractCore.ExtraTransition P2) :=
  { base := match tr.base with
      | .global g => .global g
      | .local_ dest ctx l =>
        .local_ dest
          (if dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true then
            match qy with
            | some q => (ReplicatedLogServiceImplementation.context wf codec
                (EnumeratedNetwork.transitionEvent crypto tr.base) (vQ codec q) ctx).first.second
            | none => (lsCoreSpec (P2 := P2) (Nonce := Nonce)).ctx0
          else (lsCoreSpec (P2 := P2) (Nonce := Nonce)).ctx0)
          (coreLabel codec l),
    abs := mergeT tr.abs.first.second }

theorem trCore_eq (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4) (tr : TransitionJ P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ)
    {qok : StateJ P1 P2 P4 → NodeID → Event → ReplicatedLogServiceAPI.QueryJ → Prop}
    (hqv : ProofBuilder.QueryValidity crypto codec qok st tr.base qy) :
    let TJ := AbstractProtocol2Sum.transition2 (AbstractProtocol2Sum.codec1 codec)
        (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).ctx0.first
        (AbstractProtocol2Sum.state1 st)
        (AbstractProtocol2Sum.transition1 codec
          (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).ctx0 st
          (rtrJ wf crypto codec tr qy))
    let T3 := mTrJ (P1 := P1) (P2 := P2) (P4 := P4) wf crypto codec st tr qy
    TJ = { base := ProofBuilder.restrictTransition ReplicatedLogServiceImplementation.ctxFn
              crypto (coreCodec codec) (LogServiceJoin.coreSpec (Private := P2) (Nonce := Nonce)).ctx0
              (qy.map (·.first.second)) T3.base,
           abs := TJ.abs } ∧
    T3.abs = mergeT TJ.abs ∧
    TJ.abs = tr.abs.first.second ∧
    (match tr.base with
      | .local_ _ _ _ => CoreView.EvtRel (EnumeratedNetwork.transitionEvent crypto tr.base)
          (EnumeratedNetwork.transitionEvent crypto T3.base)
      | .global _ => True) := by
  intro TJ T3
  have hlive := hqv.1
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g =>
    refine ⟨rfl, rfl, rfl, trivial⟩
  | local_ dest ctx l =>
    have hlv : ∀ (S N : Type) (st' : ProofBuilder.AbstractState S N),
        st'.nodes.length = st.nodes.length →
        st'.nodes[dest]!.isSome = st.nodes[dest]!.isSome →
        (dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true ↔
          dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) := by
      intro S N st' h1 h2; rw [h1, h2]
    have e2 := hlv _ _ (AbstractProtocol2Sum.state1 st)
      (by simp [AbstractProtocol2Sum.state1])
      (by rw [show (AbstractProtocol2Sum.state1 st).nodes = AbstractProtocol2Sum.nodes1 st.nodes
            from rfl, AbstractProtocol2Sum.nodes1_getElem!, Option.isSome_map])
    by_cases hl : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · obtain ⟨q, rfl⟩ : ∃ q, qy = some q := Option.isSome_iff_exists.1 (hlive.1 hl)
      have hT3 : T3.base = .local_ dest
          ((ReplicatedLogServiceImplementation.context wf codec
            (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) (vQ codec q)
            ctx).first.second) (coreLabel codec l) := by
        simp only [T3, mTrJ, ite_eq_left hl]
      have hTJ : TJ.base = .local_ dest
          ((ReplicatedLogServiceImplementation.contextJ wf codec
            (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q
            ctx).first.second) (coreLabel codec l) := by
        simp only [TJ, coreLabel, AbstractProtocol2Sum.transition1, AbstractProtocol2Sum.transition2,
          rtrJ, ProofBuilder.restrictTransition, wrap_honest _ _ _ _ _ hl,
          lockstep1_local, wrap_honest _ _ _ _ _ (e2.2 hl), lockstep2_local]; rfl
      refine ⟨?_, rfl, rfl, ?_⟩
      · show AbstractNetwork.Transition.mk TJ.base TJ.abs = _
        rw [hTJ, hT3]
        simp only [ProofBuilder.restrictTransition, Option.map_some,
          ReplicatedLogServiceImplementation.contextJ]
        congr 2
        exact ctxFn_evt _ _ _ _ _ _ (coreEvent_label (Nonce := Nonce) codec crypto dest _ _ l).1
      · show CoreView.EvtRel _ (EnumeratedNetwork.transitionEvent crypto T3.base)
        rw [hT3]
        exact (coreEvent_label (Nonce := Nonce) codec crypto dest _ _ l).2
    · have hnone : qy = none := by
        cases qy with
        | none => rfl
        | some q => exact absurd (hlive.2 rfl) hl
      subst hnone
      have hT3 : ∃ c, T3.base = .local_ dest c (coreLabel codec l) := by
        exact ⟨_, rfl⟩
      obtain ⟨c3, hc3⟩ := hT3
      have hTJ : TJ.base = .local_ dest
          (LogServiceJoin.coreSpec (Private := P2) (Nonce := Nonce)).ctx0 (coreLabel codec l) := by
        simp only [TJ, coreLabel, AbstractProtocol2Sum.transition1, AbstractProtocol2Sum.transition2,
          rtrJ, ProofBuilder.restrictTransition, AbstractProtocol2Sum.wrapTransition]
        rw [ite_eq_right hl]
        simp only [lockstep1_local]
        split_ifs <;> simp only [lockstep2_local] <;> rfl
      refine ⟨?_, rfl, rfl, ?_⟩
      · show AbstractNetwork.Transition.mk TJ.base TJ.abs = _
        rw [hTJ, hc3]
        rfl
      · show CoreView.EvtRel _ (EnumeratedNetwork.transitionEvent crypto T3.base)
        rw [hc3]
        exact (coreEvent_label (Nonce := Nonce) codec crypto dest _ _ l).2

theorem trCore_base (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4) (tr : TransitionJ P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ) :
    match tr.base with
    | .local_ dest _ l => ∃ c, (mTrJ (P1 := P1) (P2 := P2) (P4 := P4) wf crypto codec st tr qy).base = .local_ dest c (coreLabel codec l)
    | .global g => (mTrJ (P1 := P1) (P2 := P2) (P4 := P4) wf crypto codec st tr qy).base = .global g := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => rfl
  | local_ dest ctx l => exact ⟨_, rfl⟩

theorem qv_core (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4)
    (tr : TransitionJ P1 P2 P4 Nonce) (qy : Option ReplicatedLogServiceAPI.QueryJ)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).Qyp crypto codec pcJ)
      st tr.base qy) :
    ProofBuilder.QueryValidity crypto (coreCodec codec)
      (CoreView.qokE pcJ.first.second crypto (coreCodec codec)) (coreSt st)
      (mTrJ (P1 := P1) (P2 := P2) (P4 := P4) wf crypto codec st tr qy).base
      (qy.map (·.first.second)) := by
  have hb := trCore_base wf crypto codec st tr qy
  have hrel := (trCore_eq wf crypto codec st tr qy hqv).2.2.2
  obtain ⟨base, abs⟩ := tr
  have hlen : (coreSt st).nodes.length = st.nodes.length := by
    simp [coreSt, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2]
  have hsome : ∀ i : Nat, ((coreSt st).nodes[i]! : Option CoreNodeJ).isSome =
      (st.nodes[i]! : Option NodeJ).isSome := by
    intro i
    simp only [coreSt, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2,
      AbstractProtocol2Sum.nodes2_getElem!, AbstractProtocol2Sum.nodes1_getElem!,
      Option.map_map, Option.isSome_map]
  cases base with
  | global g =>
    simp only at hb
    rw [hb]
    refine ⟨?_, fun q hq => ?_⟩
    · simp only [Option.isSome_map]
      exact hqv.1
    · obtain ⟨q', rfl, -⟩ := Option.map_eq_some_iff.1 hq
      exact (hqv.2 q' rfl).elim
  | local_ dest ctx l =>
    obtain ⟨c, hc⟩ := hb
    simp only at hrel
    rw [hc] at hrel ⊢
    refine ⟨?_, fun q hq => ?_⟩
    · simp only [Option.isSome_map, hlen, hsome]
      exact hqv.1
    · obtain ⟨q', rfl, rfl⟩ := Option.map_eq_some_iff.1 hq
      have h := hqv.2 q' rfl
      simp only [vxJ, LogServiceJoin.spec, AbstractProtocol2Sum.spec, AbstractProtocol2Sum.QueryOk] at h
      exact ⟨_, hrel, h.1.2⟩

theorem core_node_step (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4)
    (tr : TransitionJ P1 P2 P4 Nonce) (qy : Option ReplicatedLogServiceAPI.QueryJ)
    (hinv : CoreView.Invar crypto (coreCodec codec) (coreSt st))
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).Qyp crypto codec pcJ)
      st tr.base qy)
    (hloc : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (i : NodeID) (n : NodeJ) (hn : st.nodes[i]? = some (some n)) :
    CoreView.mergeNode ((LogServiceJoin.coreSpec (Private := P2) (Nonce := Nonce)).node' crypto
        (coreCodec codec) pcJ.first.second (coreSt st)
        (AbstractProtocol2Sum.transition2 (AbstractProtocol2Sum.codec1 codec)
          (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).ctx0.first
          (AbstractProtocol2Sum.state1 st)
          (AbstractProtocol2Sum.transition1 codec
            (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).ctx0 st
            (rtrJ wf crypto codec tr qy))) i n.first.second) =
      AbstractCore.nextNode (CoreView.apcall pcJ.first.second (coreCodec codec)) crypto
        (coreCodec codec) (CoreView.astOf (coreCodec codec) (coreSt st))
        (mTrJ (P1 := P1) (P2 := P2) (P4 := P4) wf crypto codec st tr qy) i (CoreView.mergeNode n.first.second) := by
  obtain ⟨hTJ, hT3a, hTJa, -⟩ := trCore_eq wf crypto codec st tr qy hqv
  have hq := qv_core wf pcJ crypto codec st tr qy hqv
  have hb := trCore_base wf crypto codec st tr qy
  generalize AbstractProtocol2Sum.transition2 (AbstractProtocol2Sum.codec1 codec)
          (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).ctx0.first
          (AbstractProtocol2Sum.state1 st)
          (AbstractProtocol2Sum.transition1 codec
            (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).ctx0 st
            (rtrJ wf crypto codec tr qy)) = TJ at hTJ hT3a hTJa ⊢
  generalize mTrJ (P1 := P1) (P2 := P2) (P4 := P4) wf crypto codec st tr qy = T3 at hTJ hT3a hq hb ⊢
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact hloc.elim
  | local_ dest ctx l =>
  obtain ⟨c, hc⟩ := hb
  have hi : i < (coreSt st).nodes.length := by
    have := (List.getElem?_eq_some_iff.1 hn).1
    simpa [coreSt, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2] using this
  have hcn : (coreSt st).nodes[i]? = some (some n.first.second) := by
    simp [coreSt, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2, nodes2_getElem?,
      nodes1_getElem?, hn]
  have hci : ((coreSt st).nodes[i]! : Option CoreNodeJ) = some n.first.second := by
    rw [getElem!_pos _ i hi]; simpa [List.getElem?_eq_getElem hi] using hcn
  have hsome : ((coreSt st).nodes[i]! : Option CoreNodeJ).isSome = true := by
    rw [hci]; rfl
  have h := CoreView.nodeOk pcJ.first.second crypto (coreCodec codec) (coreSt st)
    ⟨T3.base, TJ.abs⟩ (qy.map (·.first.second)) i ⟨hinv, hq, hi, hsome, trivial⟩
  have hget : (coreSt st).nodes[i]!.get hsome = n.first.second := by
    simp [hci]
  simp only [hc] at h
  rw [hget] at h
  rw [hc] at hTJ
  rw [hTJ]
  have e3 : T3 = ⟨T3.base, mergeT TJ.abs⟩ := by rw [← hT3a]
  rw [e3, hc]
  exact h

theorem next_local_eq {E T N C : Type} (tick : ProofBuilder.AbstractState E N → Prop)
    (ex : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T → E)
    (nd : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T →
      NodeID → N → N) (s : ProofBuilder.AbstractState E N)
    (t : AbstractNetwork.Transition C Nonce T) (d : NodeID) (cc : C)
    (ll : EnumeratedNetwork.LocalTransition Nonce) (ht : t.base = .local_ d cc ll) :
    ProofBuilder.next tick ex nd s t =
      { s with extra := ex s t, nodes := ProofBuilder.nextNodes nd s t } := by
  simp only [ProofBuilder.next, ht, Bool.false_eq_true, false_and, ↓reduceIte]

theorem nextNodes_getElem? {E T N C : Type}
    (nd : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T →
      NodeID → N → N) (s : ProofBuilder.AbstractState E N)
    (t : AbstractNetwork.Transition C Nonce T) (i : Nat) :
    (ProofBuilder.nextNodes nd s t)[i]? = (s.nodes[i]?).map (Option.map (nd s t i)) := by
  by_cases hi : i < s.nodes.length
  · rw [List.getElem?_eq_getElem (by simpa [ProofBuilder.nextNodes] using hi),
      List.getElem?_eq_getElem hi]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [List.getElem?_eq_none (by simpa [ProofBuilder.nextNodes] using hi),
      List.getElem?_eq_none (by omega)]
    rfl

noncomputable abbrev pairTr (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4)
    (rtr : AbstractNetwork.Transition ReplicatedLogServiceAPI.ContextJ Nonce
      (ExtraTransitionJ P1 P2 P4)) :=
  AbstractProtocol2Sum.transition2 (AbstractProtocol2Sum.codec1 codec)
    (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).ctx0.first
    (AbstractProtocol2Sum.state1 st)
    (AbstractProtocol2Sum.transition1 codec
      (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).ctx0 st rtr)

theorem coreSt_next_local (pcJ : PrePrivateCallJ M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4)
    (rtr : AbstractNetwork.Transition ReplicatedLogServiceAPI.ContextJ Nonce
      (ExtraTransitionJ P1 P2 P4))
    (hloc : match rtr.base with | .local_ _ _ _ => True | .global _ => False) :
    coreSt (ProofBuilder.next (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).Tickp
        ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).extra' crypto codec pcJ)
        ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).node' crypto codec pcJ)
        st rtr) =
      ProofBuilder.next (LogServiceJoin.coreSpec (Private := P2) (Nonce := Nonce)).Tickp
        ((LogServiceJoin.coreSpec (Private := P2) (Nonce := Nonce)).extra' crypto (coreCodec codec)
          pcJ.first.second)
        ((LogServiceJoin.coreSpec (Private := P2) (Nonce := Nonce)).node' crypto (coreCodec codec)
          pcJ.first.second)
        (coreSt st) (pairTr codec st rtr) := by
  obtain ⟨base, abs⟩ := rtr
  cases base with
  | global g => exact hloc.elim
  | local_ dest c l =>
  obtain ⟨c2, l2, hpb⟩ : ∃ c2 l2, (pairTr (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) codec st
      ⟨.local_ dest c l, abs⟩).base = .local_ dest c2 l2 := by
    simp only [pairTr, AbstractProtocol2Sum.transition1, AbstractProtocol2Sum.transition2,
      AbstractProtocol2Sum.wrapTransition]
    split_ifs <;> simp only [lockstep1_local] <;> split_ifs <;> simp only [lockstep2_local] <;>
      exact ⟨_, _, rfl⟩
  have e1 : ∀ (E T N C : Type) (tick : ProofBuilder.AbstractState E N → Prop)
      (ex : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T → E)
      (nd : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T →
        NodeID → N → N) (s : ProofBuilder.AbstractState E N)
      (t : AbstractNetwork.Transition C Nonce T) (d : NodeID) (cc : C)
      (ll : EnumeratedNetwork.LocalTransition Nonce), t.base = .local_ d cc ll →
      ProofBuilder.next tick ex nd s t =
        { s with extra := ex s t, nodes := ProofBuilder.nextNodes nd s t } := by
    intro E T N C tick ex nd s t d cc ll ht
    simp only [ProofBuilder.next, ht, Bool.false_eq_true, false_and, ↓reduceIte]
  rw [e1 _ _ _ _ _ _ _ _ _ dest c l rfl, e1 _ _ _ _ _ _ _ _ _ dest c2 l2 hpb]
  simp only [coreSt, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2]
  congr 1
  apply List.ext_getElem?
  intro i
  rw [nodes2_getElem?, nodes1_getElem?]
  rw [show (ProofBuilder.nextNodes _ st ⟨.local_ dest c l, abs⟩)[i]? =
      (st.nodes[i]?).map (Option.map ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4)
        (Nonce := Nonce)).node' crypto codec pcJ st ⟨.local_ dest c l, abs⟩ i)) from by
    have := next_nodes_getElem? (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4)
        (Nonce := Nonce)).Tickp ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4)
        (Nonce := Nonce)).extra' crypto codec pcJ) ((vxJ (M := M) (P1 := P1) (P2 := P2)
        (P4 := P4) (Nonce := Nonce)).node' crypto codec pcJ) st ⟨.local_ dest c l, abs⟩ i
    rw [e1 _ _ _ _ _ _ _ _ _ dest c l rfl] at this
    exact this]
  have := next_nodes_getElem? (LogServiceJoin.coreSpec (Private := P2) (Nonce := Nonce)).Tickp
      ((LogServiceJoin.coreSpec (Private := P2) (Nonce := Nonce)).extra' crypto (coreCodec codec)
        pcJ.first.second)
      ((LogServiceJoin.coreSpec (Private := P2) (Nonce := Nonce)).node' crypto (coreCodec codec)
        pcJ.first.second)
      (coreSt st) (pairTr codec st ⟨.local_ dest c l, abs⟩) i
  rw [e1 _ _ _ _ _ _ _ _ _ dest c2 l2 hpb, hpb] at this
  simp only [coreSt, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2] at this
  rw [this, nodes2_getElem?, nodes1_getElem?]
  rcases st.nodes[i]? with _ | _ | n <;> rfl

theorem core_transition (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4)
    (tr : TransitionJ P1 P2 P4 Nonce) (qy : Option ReplicatedLogServiceAPI.QueryJ)
    (hinv : CoreView.Invar crypto (coreCodec codec) (coreSt st))
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).Qyp crypto codec pcJ)
      st tr.base qy) :
    let S' := ProofBuilder.next (LogServiceJoin.coreSpec (Private := P2) (Nonce := Nonce)).Tickp
        ((LogServiceJoin.coreSpec (Private := P2) (Nonce := Nonce)).extra' crypto (coreCodec codec)
          pcJ.first.second)
        ((LogServiceJoin.coreSpec (Private := P2) (Nonce := Nonce)).node' crypto (coreCodec codec)
          pcJ.first.second)
        (coreSt st) (pairTr codec st (rtrJ wf crypto codec tr qy))
    CoreView.Invar crypto (coreCodec codec) S' ∧
    mergeX S'.extra =
      AbstractCore.nextBase (CoreView.apcall pcJ.first.second (coreCodec codec)) crypto
        (coreCodec codec) (CoreView.astOf (coreCodec codec) (coreSt st))
        (mTrJ (P1 := P1) (P2 := P2) (P4 := P4) wf crypto codec st tr qy) := by
  intro S'
  obtain ⟨hTJ, hT3a, -, -⟩ := trCore_eq wf crypto codec st tr qy hqv
  have hq := qv_core wf pcJ crypto codec st tr qy hqv
  have h := CoreView.transitionOk pcJ.first.second crypto (coreCodec codec) (coreSt st)
    ⟨_, (pairTr codec st (rtrJ wf crypto codec tr qy)).abs⟩ (qy.map (·.first.second))
    ⟨hinv, hq, trivial⟩
  simp only at hTJ hT3a S' ⊢
  dsimp only at h
  rw [← hTJ] at h
  refine ⟨h.1, ?_⟩
  have e3 := hT3a
  generalize mTrJ (P1 := P1) (P2 := P2) (P4 := P4) wf crypto codec st tr qy = T3 at e3 h ⊢
  obtain ⟨b3, a3⟩ := T3
  simp only at e3
  subst e3
  exact h.2

theorem honest_state1_inv {N1 N2 : Type} {nodes : List (Option (JoinProgram2Sum.X2 N1 N2))}
    {i : NodeID} {x : N1} (h : HonestNode (AbstractProtocol2Sum.nodes1 nodes) i x) :
    ∃ n, HonestNode nodes i n ∧ x = n.first := by
  unfold HonestNode at h ⊢
  rw [nodes1_getElem?] at h
  rcases hn : nodes[i]? with _ | _ | n <;> rw [hn] at h <;> simp at h
  exact ⟨n, rfl, h.symm⟩

theorem honest_state2_inv {N1 N2 : Type} {nodes : List (Option (JoinProgram2Sum.X2 N1 N2))}
    {i : NodeID} {x : N2} (h : HonestNode (AbstractProtocol2Sum.nodes2 nodes) i x) :
    ∃ n, HonestNode nodes i n ∧ x = n.second := by
  unfold HonestNode at h ⊢
  rw [nodes2_getElem?] at h
  rcases hn : nodes[i]? with _ | _ | n <;> rw [hn] at h <;> simp at h
  exact ⟨n, rfl, h.symm⟩

theorem tickp_core (crypto : Cryptosystem Nonce)
    (cc : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (S : CoreView.JState P2)
    (hinv : CoreView.Invar crypto cc S) :
    (LogServiceJoin.coreSpec (Private := P2) (Nonce := Nonce)).Tickp S ↔
      AbstractCore.TickOk (CoreView.astOf cc S) := by
  constructor
  · intro h hs
    simp only [LogServiceJoin.coreSpec, AbstractProtocol2Sum.spec, AbstractProtocol2Sum.And,
      AbstractLogManager.spec, AbstractCoreReq.spec, ProofBuilder.Vertex.build] at h
    obtain ⟨ht1, ht2⟩ := h
    obtain ⟨-, hd1, hd2, hd3, hd4⟩ := ht1 hs
    obtain ⟨hc, hl⟩ := ht2 hs
    refine ⟨fun id m hm => ?_, hl, hd1, hd2, hd3, hd4⟩
    obtain ⟨n, hn, rfl⟩ := CoreView.ast_honest_inv cc S id m hm
    exact hc id n.second (CoreView.honest_state2 hn)
  · intro h
    simp only [LogServiceJoin.coreSpec, AbstractProtocol2Sum.spec, AbstractProtocol2Sum.And,
      AbstractLogManager.spec, AbstractCoreReq.spec, ProofBuilder.Vertex.build]
    have hclk := hinv.2.1
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨hc, -, hd1, hd2, hd3, hd4⟩ := h hs
      refine ⟨fun id x hx => ?_, hd1, hd2, hd3, hd4⟩
      obtain ⟨n, hn, rfl⟩ := honest_state1_inv hx
      obtain ⟨hm, hle⟩ := hc id _ (CoreView.ast_honest cc S id n hn)
      refine ⟨by
        show id ∈ S.extra.first.clocks
        rw [hclk]; exact hm, ?_⟩
      show S.time ≤ S.extra.first.clocks.get id _ + S.delay
      simp only [hclk]
      exact hle
    · obtain ⟨hc, hl, -⟩ := h hs
      refine ⟨fun id x hx => ?_, hl⟩
      obtain ⟨n, hn, rfl⟩ := honest_state2_inv hx
      exact hc id _ (CoreView.ast_honest cc S id n hn)

theorem tickp_core_mp (cc : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (S : CoreView.JState P2)
    (h : (LogServiceJoin.coreSpec (Private := P2) (Nonce := Nonce)).Tickp S) :
    AbstractCore.TickOk (CoreView.astOf cc S) := by
  intro hs
  simp only [LogServiceJoin.coreSpec, AbstractProtocol2Sum.spec, AbstractProtocol2Sum.And,
    AbstractLogManager.spec, AbstractCoreReq.spec, ProofBuilder.Vertex.build] at h
  obtain ⟨ht1, ht2⟩ := h
  obtain ⟨-, hd1, hd2, hd3, hd4⟩ := ht1 hs
  obtain ⟨hc, hl⟩ := ht2 hs
  refine ⟨fun id m hm => ?_, hl, hd1, hd2, hd3, hd4⟩
  obtain ⟨n, hn, rfl⟩ := CoreView.ast_honest_inv cc S id m hm
  exact hc id n.second (CoreView.honest_state2 hn)

theorem coreInv_step (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4)
    (tr : TransitionJ P1 P2 P4 Nonce) (qy : Option ReplicatedLogServiceAPI.QueryJ)
    (hinv : CoreView.Invar crypto (coreCodec codec) (coreSt st))
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).Qyp crypto codec pcJ)
      st tr.base qy) :
    CoreView.Invar crypto (coreCodec codec)
      (coreSt (ProofBuilder.next (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4)
        (Nonce := Nonce)).Tickp
        ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).extra' crypto codec pcJ)
        ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).node' crypto codec pcJ)
        st (rtrJ wf crypto codec tr qy))) := by
  have hct := (core_transition wf pcJ crypto codec st tr qy hinv hqv).1
  obtain ⟨base, abs⟩ := tr
  cases base with
  | local_ dest ctx l =>
    rw [coreSt_next_local pcJ crypto codec st _ trivial]
    exact hct
  | global g =>
    cases g with
    | stabilize => exact hct
    | noop => exact hinv
    | tick =>
      simp only [ProofBuilder.next, rtrJ, ProofBuilder.restrictTransition]
      split_ifs
      · exact hinv
      · exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun i hi => Nat.le_succ_of_le (hinv.2.2.2.1 i hi),
          hinv.2.2.2.2⟩

theorem astOf_coreSt (cc : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (st : StateJ P1 P2 P4) : CoreView.astOf cc (coreSt st) = mSt st := by
  have hn : (CoreView.astOf cc (coreSt st)).nodes = (mSt st).nodes := by
    apply List.ext_getElem (by simp [mSt, coreSt, CoreView.astOf, ProofBuilder.semiInterpretStateExtra, ProofBuilder.semiInterpretNodes, AbstractProtocol2Sum.state2, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.nodes2, AbstractProtocol2Sum.nodes1])
    intro i h1 h2
    simp only [CoreView.astOf, ProofBuilder.semiInterpretStateExtra, ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen, mSt, List.getElem_map, coreSt, AbstractProtocol2Sum.state2, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.nodes2, AbstractProtocol2Sum.nodes1]
    have hi : i < st.nodes.length := by simpa [mSt] using h2
    rcases h : st.nodes[i] with _ | n <;> simp [h, CoreView.refn]
  show ProofBuilder.semiInterpretStateExtra cc CoreView.refst CoreView.refn (coreSt st) = mSt st
  rw [show ProofBuilder.semiInterpretStateExtra cc CoreView.refst CoreView.refn (coreSt st) = CoreView.astOf cc (coreSt st) from rfl]
  cases h : mSt st
  rw [h] at hn
  simp only [CoreView.astOf, ProofBuilder.semiInterpretStateExtra] at hn ⊢
  simp only [mSt, ProofBuilder.AbstractState.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  subst h1 h2 h3 h4 h5
  simp only [ProofBuilder.AbstractState.mk.injEq]
  exact ⟨rfl, rfl, rfl, rfl, hn⟩

theorem tick_mSt (cc : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : StateJ P1 P2 P4)
    (h : (LogServiceJoin.coreSpec (Private := P2) (Nonce := Nonce)).Tickp
      (AbstractProtocol2Sum.state2 (AbstractProtocol2Sum.state1 st))) :
    AbstractCore.TickOk (mSt st) := by
  have := tickp_core_mp (Nonce := Nonce) cc (coreSt st) h
  rwa [astOf_coreSt] at this

theorem tickV_of_tickp (wf : Runtime.Message → Bool) (codec : Codec.Bytes (Message M))
    (st : StateJ P1 P2 P4)
    (h : (cVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Tickp st) :
    TickV (M := M) (Nonce := Nonce) st := by
  simp only [cVx, childSpec, LogServiceJoin.spec, AbstractProtocol2Sum.spec,
    AbstractProtocol2Sum.And] at h
  exact ⟨⟨h.1.1, tick_mSt (coreCodec codec) st h.1.2⟩, h.2⟩

theorem tickp_of_tickV (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (st : StateJ P1 P2 P4) (hci : CoreInvar codec st)
    (h : TickV (M := M) (Nonce := Nonce) st) :
    (cVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Tickp st := by
  have hc := (tickp_core (Nonce := Nonce) crypto (coreCodec codec) (coreSt st)
    hci).2 (by rw [astOf_coreSt]; exact h.1.2)
  simp only [cVx, childSpec, LogServiceJoin.spec, AbstractProtocol2Sum.spec,
    AbstractProtocol2Sum.And]
  exact ⟨⟨h.1.1, hc⟩, h.2⟩

theorem mTrJ_eq (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4) (tr : TransitionJ P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ) :
    mTrJ wf crypto codec st tr qy = mTr wf pcall0 cparams crypto codec st tr qy := rfl

theorem core_step_extra (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4) (tr : TransitionJ P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok)
    (hloc : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    mergeX (nextState wf pcall0 cparams crypto codec st tr qy).extra.first.second =
      AbstractCore.nextBase (mpc pcall0 codec) crypto (coreCodec codec) (mSt st)
        (mTr wf pcall0 cparams crypto codec st tr qy) := by
  have hct := (core_transition wf pcall0 crypto codec st tr qy hcore.1 hcore.2).2
  rw [astOf_coreSt] at hct
  have e := coreSt_next_local pcall0 crypto codec st (rtrJ wf crypto codec tr qy) (by
    obtain ⟨b, a⟩ := tr
    cases b with
    | global g => exact hloc.elim
    | local_ d c l => trivial)
  have e2 : (nextState wf pcall0 cparams crypto codec st tr qy).extra.first.second =
      (coreSt (ProofBuilder.next (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4)
        (Nonce := Nonce)).Tickp
        ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).extra' crypto codec
          pcall0)
        ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).node' crypto codec
          pcall0)
        st (rtrJ wf crypto codec tr qy))).extra := rfl
  rw [e2, e]
  exact hct

theorem core_step_node (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4) (tr : TransitionJ P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok)
    (hloc : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (i : NodeID) (n : NodeJ) (hn : st.nodes[i]? = some (some n)) :
    CoreView.mergeNode ((cVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)
        wf).node' crypto codec pcall0 st (rTr wf pcall0 cparams crypto codec tr qy) i
        n).first.second =
      AbstractCore.nextNode (mpc pcall0 codec) crypto (coreCodec codec) (mSt st)
        (mTr wf pcall0 cparams crypto codec st tr qy) i (CoreView.mergeNode n.first.second) := by
  have h := core_node_step wf pcall0 crypto codec st tr qy hcore.1 hcore.2 hloc i n hn
  rw [astOf_coreSt] at h
  exact h

theorem coreInvar_step (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4) (tr : TransitionJ P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    CoreInvar codec (nextState wf pcall0 cparams crypto codec st tr qy) :=
  coreInv_step wf pcall0 crypto codec st tr qy hcore.1 hcore.2

theorem core_query_valid (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4)
    (id : NodeID) (evt : Event) (q : ReplicatedLogServiceAPI.QueryJ)
    (h1 : (cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
      crypto codec pcall0 st id evt q)
    (hci : CoreInvar codec st) :
    AbstractCore.QueryValid (mpc pcall0 codec) (coreCodec codec) (mSt st) id evt (mqy q) := by
  have h := CoreView.queryOk pcall0.first.second crypto (coreCodec codec) (coreSt st) id evt
    q.first.second ⟨hci, h1.1.2⟩
  have e : ProofBuilder.semiInterpretStateExtra (coreCodec codec) CoreView.refst CoreView.refn
      (coreSt st) = mSt st := astOf_coreSt (coreCodec codec) st
  rw [e] at h
  exact h

theorem coreLabel_eq {M Nonce : Type} (codec : Codec.Bytes (Message M))
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    coreLabel codec l =
        (match (generalizing := false) l with
         | .message c s m p =>
           (match codec.dec m with
            | some (.view (.client _)) => .message c s m p
            | _ => .interrupt)
         | l => l) := by
  cases l with
  | interrupt => simp only [coreLabel, relabel_interrupt]
  | timeout t => simp only [coreLabel, relabel_timeout]
  | message c s m p =>
    have e1 : ∀ v, codec.dec m = some (.first v) → (AbstractProtocol2Sum.codec1 codec).dec m = some v := by
      intro v h; simp [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1, SumCodec2.decode1, h]
    simp only [coreLabel]
    cases hd : codec.dec m with
    | none =>
      rw [relabel_drop c s m p (∃ x, (none : Option (Message M)) = some (JoinProgram2Sum.U2.first x))
        (by simp), relabel_interrupt]
    | some u =>
      rcases u with (v | w)
      · rw [relabel_keep (.message c s m p)
          (∃ x, some (JoinProgram2Sum.U2.first v) = some (JoinProgram2Sum.U2.first x)) ⟨v, rfl⟩]
        rcases v with (w | w)
        · rw [relabel_drop c s m p _ (by
            show ¬ ∃ x, (AbstractProtocol2Sum.codec1 codec).dec m = some (JoinProgram2Sum.U2.second x)
            rw [e1 _ hd]; simp)]
        · rw [relabel_keep (.message c s m p) _ (by
            show ∃ x, (AbstractProtocol2Sum.codec1 codec).dec m = some (JoinProgram2Sum.U2.second x)
            rw [e1 _ hd]; exact ⟨w, rfl⟩)]
      · rw [relabel_drop c s m p (∃ x, some (JoinProgram2Sum.U2.second w : Message M) =
          some (JoinProgram2Sum.U2.first x)) (by simp), relabel_interrupt]

@[simp] theorem coreLabel_timeout {M Nonce : Type} (codec : Codec.Bytes (Message M)) (t : Runtime.Time) :
    coreLabel codec (.timeout t : EnumeratedNetwork.LocalTransition Nonce) = .timeout t := by
  simp only [coreLabel, relabel_timeout]
@[simp] theorem coreLabel_interrupt {M Nonce : Type} (codec : Codec.Bytes (Message M)) :
    coreLabel codec (.interrupt : EnumeratedNetwork.LocalTransition Nonce) = .interrupt := by
  simp only [coreLabel, relabel_interrupt]
theorem coreLabel_message {M Nonce : Type} (codec : Codec.Bytes (Message M)) (c : Runtime.Time)
    (s : NodeID) (m : Runtime.Message) (p : List (Runtime.Message × Nonce)) :
    coreLabel codec (.message c s m p) = .message c s m p ∨ coreLabel codec (.message c s m p) = .interrupt := by
  rw [coreLabel_eq]; dsimp only; rcases codec.dec m with _ | ((_ | _) | _) <;> simp

theorem coreLabel_msg {M Nonce : Type} (codec : Codec.Bytes (Message M)) (c : Runtime.Time)
    (s : NodeID) (m : Runtime.Message) (p : List (Runtime.Message × Nonce)) :
    coreLabel codec (.message c s m p) = if IsMCMsg codec m then .message c s m p else .interrupt := by
  rw [coreLabel_eq]; unfold IsMCMsg; dsimp only
  rcases codec.dec m with _ | ((_ | _) | _) <;> simp

theorem coreLabel_keep {M Nonce : Type} (codec : Codec.Bytes (Message M)) (c : Runtime.Time)
    (s : NodeID) (m : Runtime.Message) (p : List (Runtime.Message × Nonce)) (h : IsMCMsg codec m) :
    coreLabel codec (.message c s m p) = .message c s m p := by
  rw [coreLabel_msg, ite_eq_left h]
theorem coreLabel_drop {M Nonce : Type} (codec : Codec.Bytes (Message M)) (c : Runtime.Time)
    (s : NodeID) (m : Runtime.Message) (p : List (Runtime.Message × Nonce)) (h : ¬ IsMCMsg codec m) :
    coreLabel codec (.message c s m p) = .interrupt := by
  rw [coreLabel_msg, ite_eq_right h]

theorem coreLabel_relabel {M Nonce : Type} (codec : Codec.Bytes (Message M))
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    coreLabel codec l = relabel l (match (generalizing := false) l with
      | .message _ _ msg _ => IsMCMsg codec msg | _ => True) := by
  cases l with
  | interrupt => rw [coreLabel_interrupt, relabel_interrupt]
  | timeout t => rw [coreLabel_timeout, relabel_timeout]
  | message c s m p =>
    by_cases h : IsMCMsg codec m
    · rw [coreLabel_keep codec c s m p h, relabel_keep _ _ h]
    · rw [coreLabel_drop codec c s m p h, relabel_drop _ _ _ _ _ h]

theorem coreLabel_timeout_iff {M Nonce : Type} (codec : Codec.Bytes (Message M))
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    (match coreLabel codec l with | .timeout _ => True | _ => False) ↔
      (match l with | .timeout _ => True | _ => False) := by
  cases l with
  | interrupt => simp only [coreLabel_interrupt]
  | timeout t => simp only [coreLabel_timeout]
  | message c s m p =>
    rcases coreLabel_message codec c s m p with h | h <;> rw [h]

@[simp] theorem mqy_epoch (q : Query) : (mqy q).epoch = q.first.second.second.epoch := rfl
@[simp] theorem mqy_ecert (q : Query) : (mqy q).ecert = q.first.second.second.ecert := rfl
@[simp] theorem mqy_suspected (q : Query) : (mqy q).suspected = q.first.second.second.suspected := rfl
@[simp] theorem mqy_top (q : Query) : (mqy q).top = q.first.second.second.top := rfl
@[simp] theorem mqy_slots (q : Query) : (mqy q).slots = q.first.second.second.slots := rfl
@[simp] theorem mqy_leads (q : Query) : (mqy q).leads = q.first.second.second.leads := rfl
@[simp] theorem mqy_woken (q : Query) : (mqy q).woken = q.first.second.second.woken := rfl
@[simp] theorem mqy_pending (q : Query) : (mqy q).pending = q.first.second.second.pending := rfl
@[simp] theorem mqy_heldBatch (q : Query) : (mqy q).heldBatch = q.first.second.second.heldBatch := rfl
@[simp] theorem mqy_holds (q : Query) : (mqy q).holds = q.first.second.second.holds := rfl
@[simp] theorem mqy_relayed (q : Query) : (mqy q).relayed = q.first.second.second.relayed := rfl
@[simp] theorem mqy_admitting (q : Query) : (mqy q).admitting = q.first.second.second.admitting := rfl
@[simp] theorem mqy_self (q : Query) : (mqy q).self = q.first.second.second.self := rfl
@[simp] theorem mqy_wm (q : Query) : (mqy q).wm = q.first.second.second.wm := rfl
@[simp] theorem mqy_wmCert (q : Query) : (mqy q).wmCert = q.first.second.second.wmCert := rfl
@[simp] theorem mqy_delivered (q : Query) : (mqy q).delivered = q.first.second.first.delivered := rfl
@[simp] theorem mqy_executed (q : Query) : (mqy q).executed = q.first.second.first.executed := rfl
@[simp] theorem mqy_expected (q : Query) : (mqy q).expected = q.first.second.first.expected := rfl
@[simp] theorem mqy_expectedAfter (q : Query) : (mqy q).expectedAfter = q.first.second.first.expectedAfter := rfl
@[simp] theorem mqy_progress (q : Query) : (mqy q).progress = q.first.second.first.progress := rfl
@[simp] theorem mqy_recorded (q : Query) : (mqy q).recorded = q.first.second.first.recorded := rfl
@[simp] theorem mqy_recordedCount (q : Query) : (mqy q).recordedCount = q.first.second.first.recordedCount := rfl
@[simp] theorem mqy_hi (q : Query) : (mqy q).hi = q.first.second.first.hi := rfl
@[simp] theorem mqy_low (q : Query) : (mqy q).low = q.first.second.first.low := rfl
@[simp] theorem mqy_stableCert (q : Query) : (mqy q).stableCert = q.first.second.first.stableCert := rfl
@[simp] theorem mqy_stableState (q : Query) : (mqy q).stableState = q.first.second.first.stableState := rfl
@[simp] theorem mqy_checkCheckpoint (q : Query) : (mqy q).checkCheckpoint = q.first.second.first.checkCheckpoint := rfl
@[simp] theorem mqy_window (q : Query) : (mqy q).window = q.first.second.first.window := rfl
@[simp] theorem mqy_nowStable (q : Query) : (mqy q).nowStable = q.first.second.first.nowStable := rfl
@[simp] theorem mqy_progressAfter (q : Query) : (mqy q).progressAfter = q.first.second.first.progressAfter := rfl
@[simp] theorem mergeX_params {P2 : Type} (x : CoreExtraJ P2) : (mergeX x).params = x.second.params := rfl
@[simp] theorem mergeX_clocks {P2 : Type} (x : CoreExtraJ P2) : (mergeX x).clocks = x.second.clocks := rfl
@[simp] theorem mergeX_learn {P2 : Type} (x : CoreExtraJ P2) : (mergeX x).learn = x.second.learn := rfl
@[simp] theorem mergeX_priv {P2 : Type} (x : CoreExtraJ P2) : (mergeX x).priv = x.first.priv := rfl
@[simp] theorem mergeX_ckreach {P2 : Type} (x : CoreExtraJ P2) : (mergeX x).ckreach = x.first.ckreach := rfl
@[simp] theorem mergeX_fetchreach {P2 : Type} (x : CoreExtraJ P2) : (mergeX x).fetchreach = x.first.fetchreach := rfl
@[simp] theorem mergeX_decreach {P2 : Type} (x : CoreExtraJ P2) : (mergeX x).decreach = x.first.decreach := rfl
@[simp] theorem mergeX_stablereach {P2 : Type} (x : CoreExtraJ P2) : (mergeX x).stablereach = x.first.stablereach := rfl
@[simp] theorem mergeX_ckcast {P2 : Type} (x : CoreExtraJ P2) : (mergeX x).ckcast = x.first.ckcast := rfl
@[simp] theorem mSt_extra {P1 P2 P4 : Type} (st : StateJ P1 P2 P4) : (mSt st).extra = mergeX st.extra.first.second := rfl
@[simp] theorem mSt_time {P1 P2 P4 : Type} (st : StateJ P1 P2 P4) : (mSt st).time = st.time := rfl
@[simp] theorem mSt_delay {P1 P2 P4 : Type} (st : StateJ P1 P2 P4) : (mSt st).delay = st.delay := rfl
@[simp] theorem mSt_stable {P1 P2 P4 : Type} (st : StateJ P1 P2 P4) : (mSt st).stable = st.stable := rfl
@[simp] theorem mSt_length {P1 P2 P4 : Type} (st : StateJ P1 P2 P4) : (mSt st).nodes.length = st.nodes.length := by simp [mSt]
theorem mSt_getElem! {P1 P2 P4 : Type} (st : StateJ P1 P2 P4) (i : Nat) :
    (mSt st).nodes[i]! = (st.nodes[i]! : Option NodeJ).map (fun n => CoreView.mergeNode n.first.second) := by
  by_cases h : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [mSt] using h), getElem!_pos _ i h]; simp [mSt]
  · rw [getElem!_neg _ i (by simpa [mSt] using h), getElem!_neg _ i h]; rfl
@[simp] theorem mSt_isSome {P1 P2 P4 : Type} (st : StateJ P1 P2 P4) (i : Nat) :
    (mSt st).nodes[i]!.isSome = st.nodes[i]!.isSome := by rw [mSt_getElem!, Option.isSome_map]
@[simp] theorem mSt_get! {P1 P2 P4 : Type} (st : StateJ P1 P2 P4) (i : Nat)
    (h : st.nodes[i]!.isSome = true) :
    (mSt st).nodes[i]!.get! = CoreView.mergeNode st.nodes[i]!.get!.first.second := by
  rw [mSt_getElem!]; obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h; rw [hn]; rfl

theorem ledgerAfter_mpc {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) :
    CoreStep.ledgerAfter (mpc pcall0 codec) = LeafStep.ledgerAfter (lpc pcall0 codec) := rfl

theorem stabilizes_mpc {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) :
    CoreStep.MCStabilizes (mpc pcall0 codec) = LeafStep.Stabilizes (lpc pcall0 codec) := rfl

syntax "leaf_norm" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| leaf_norm $[$loc]?) => `(tactic| simp -failIfUnchanged only [AbstractCore.QueryValidHelper, AbstractCore.CheckpointQueryValid, AbstractCore.LedgerQueryValid, JoinProgram2Sum.X2.time_def, JoinProgram2Sum.X2.sent_def, JoinProgram2Sum.X2.held_def, JoinProgram2Sum.X2.arrivals_def, JoinProgram2Sum.X2.inflight_def, JoinProgram2Sum.X2.load_def, JoinProgram2Sum.X2.allocation_def, JoinProgram2Sum.X2.since_def, JoinProgram2Sum.X2.proposed_def, JoinProgram2Sum.X2.epoch_def, JoinProgram2Sum.X2.ecert_def, JoinProgram2Sum.X2.suspected_def, JoinProgram2Sum.X2.top_def, JoinProgram2Sum.X2.slots_def, JoinProgram2Sum.X2.fetched_def, JoinProgram2Sum.X2.ledger_def, JoinProgram2Sum.X2.scert_def, JoinProgram2Sum.X2.sstate_def, JoinProgram2Sum.X2.snaps_def, JoinProgram2Sum.X2.ckvotes_def, JoinProgram2Sum.X2.answered_def, JoinProgram2Sum.X2.wm_def, JoinProgram2Sum.X2.wmcert_def, CoreView.mergeNode_time, CoreView.mergeNode_sent, CoreView.mergeNode_held, CoreView.mergeNode_arrivals, CoreView.mergeNode_inflight, CoreView.mergeNode_load, CoreView.mergeNode_allocation, CoreView.mergeNode_since, CoreView.mergeNode_proposed, CoreView.mergeNode_epoch, CoreView.mergeNode_ecert, CoreView.mergeNode_suspected, CoreView.mergeNode_top, CoreView.mergeNode_slots, CoreView.mergeNode_fetched, CoreView.mergeNode_ledger, CoreView.mergeNode_scert, CoreView.mergeNode_sstate, CoreView.mergeNode_snaps, CoreView.mergeNode_ckvotes, CoreView.mergeNode_answered, CoreView.mergeNode_wm, CoreView.mergeNode_wmcert, mqy_epoch, mqy_ecert, mqy_suspected, mqy_top, mqy_slots, mqy_leads, mqy_woken, mqy_pending, mqy_heldBatch, mqy_holds, mqy_relayed, mqy_admitting, mqy_self, mqy_wm, mqy_wmCert, mqy_delivered, mqy_executed, mqy_expected, mqy_expectedAfter, mqy_progress, mqy_recorded, mqy_recordedCount, mqy_hi, mqy_low, mqy_stableCert, mqy_stableState, mqy_checkCheckpoint, mqy_window, mqy_nowStable, mqy_progressAfter, mergeX_params, mergeX_clocks, mergeX_learn, mergeX_priv, mergeX_ckreach, mergeX_fetchreach, mergeX_decreach, mergeX_stablereach, mergeX_ckcast, mSt_extra, mSt_time, mSt_delay, mSt_stable, mSt_length, mSt_isSome, ledgerAfter_mpc, stabilizes_mpc] $[$loc]?)

theorem votes_merge (n : CoreNodeJ) (c : SeqNum) :
    AbstractLogManager.votes n.first c = AbstractCore.votes (CoreView.mergeNode n) c := rfl

def lmOfMc {P2 : Type} (pcall : AbstractCore.PrivateCall P2) :
    AbstractLogManager.PrivateCall P2 :=
  { fetch := pcall.fetch, decision := pcall.decision, ckvote := pcall.ckvote,
    ckcheck := pcall.ckcheck, stablemsg := pcall.stablemsg,
    nowstable := pcall.nowstable }

theorem arrOk_merge (n : CoreNodeJ) :
    LeafStep.ArrOk n.second = CoreStep.ArrOk (CoreView.mergeNode n) := rfl

theorem allocOk_merge (n : CoreNodeJ) (size allotment : Nat) :
    LeafStep.AllocOk n.second size allotment =
      CoreStep.AllocOk (CoreView.mergeNode n) size allotment := rfl

theorem snapsCover_merge (n : CoreNodeJ) (p : SeqNum) :
    LeafStep.SnapsCover n.first p = CoreStep.SnapsCover (CoreView.mergeNode n) p := rfl

theorem timeNodeOk_merge (n : CoreNodeJ) (p : SeqNum) (t : Time) :
    TimeNodeOk n.first p t =
      ((∀ d, d ∈ (CoreView.mergeNode n).answered →
          ((CoreView.mergeNode n).answered.get! d).2 ≤ t) ∧
        CoreStep.SnapsCover (CoreView.mergeNode n) p) := rfl

syntax "merge_norm" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| merge_norm $[$loc]?) => `(tactic| simp -failIfUnchanged only [JoinProgram2Sum.X2.time_def, JoinProgram2Sum.X2.sent_def, JoinProgram2Sum.X2.held_def, JoinProgram2Sum.X2.arrivals_def, JoinProgram2Sum.X2.inflight_def, JoinProgram2Sum.X2.load_def, JoinProgram2Sum.X2.allocation_def, JoinProgram2Sum.X2.since_def, JoinProgram2Sum.X2.proposed_def, JoinProgram2Sum.X2.epoch_def, JoinProgram2Sum.X2.ecert_def, JoinProgram2Sum.X2.suspected_def, JoinProgram2Sum.X2.top_def, JoinProgram2Sum.X2.slots_def, JoinProgram2Sum.X2.fetched_def, JoinProgram2Sum.X2.ledger_def, JoinProgram2Sum.X2.scert_def, JoinProgram2Sum.X2.sstate_def, JoinProgram2Sum.X2.snaps_def, JoinProgram2Sum.X2.ckvotes_def, JoinProgram2Sum.X2.answered_def, ← CoreView.mergeNode_time, ← CoreView.mergeNode_sent, ← CoreView.mergeNode_held, ← CoreView.mergeNode_arrivals, ← CoreView.mergeNode_inflight, ← CoreView.mergeNode_load, ← CoreView.mergeNode_allocation, ← CoreView.mergeNode_since, ← CoreView.mergeNode_proposed, ← CoreView.mergeNode_epoch, ← CoreView.mergeNode_ecert, ← CoreView.mergeNode_suspected, ← CoreView.mergeNode_top, ← CoreView.mergeNode_slots, ← CoreView.mergeNode_fetched, ← CoreView.mergeNode_ledger, ← CoreView.mergeNode_scert, ← CoreView.mergeNode_sstate, ← CoreView.mergeNode_snaps, ← CoreView.mergeNode_ckvotes, ← CoreView.mergeNode_answered, ← mergeX_params, ← mergeX_clocks, ← mergeX_learn, ← mergeX_priv, ← mergeX_ckreach, ← mergeX_fetchreach, ← mergeX_decreach, ← mergeX_stablereach, ← mergeX_ckcast, arrOk_merge, allocOk_merge, snapsCover_merge, timeNodeOk_merge, votes_merge] $[$loc]?)

theorem tr1_local {Nonce M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (c0 : JoinProgram2Sum.X2 C1 C2)
    (S : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2) (JoinProgram2Sum.X2 N1 N2))
    (T : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce (JoinProgram2Sum.X2 T1 T2))
    (dest : NodeID)
    (h : ∃ c l, T.base = .local_ dest c l) :
    ∃ c' l', (AbstractProtocol2Sum.transition1 cd c0 S T).base = .local_ dest c' l' := by
  obtain ⟨c, l, h⟩ := h
  simp only [AbstractProtocol2Sum.transition1, AbstractProtocol2Sum.wrapTransition, h]
  split_ifs <;> simp only [lockstep1_local] <;> exact ⟨_, _, rfl⟩
theorem tr2_local {Nonce M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (cd : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (c0 : JoinProgram2Sum.X2 C1 C2)
    (S : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2) (JoinProgram2Sum.X2 N1 N2))
    (T : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce (JoinProgram2Sum.X2 T1 T2))
    (dest : NodeID)
    (h : ∃ c l, T.base = .local_ dest c l) :
    ∃ c' l', (AbstractProtocol2Sum.transition2 cd c0 S T).base = .local_ dest c' l' := by
  obtain ⟨c, l, h⟩ := h
  simp only [AbstractProtocol2Sum.transition2, AbstractProtocol2Sum.wrapTransition, h]
  split_ifs <;> simp only [lockstep2_local] <;> exact ⟨_, _, rfl⟩
theorem lm_other {P2 Nonce : Type} (pc : AbstractLogManager.PrivateCall P2)
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) (cd : Codec.Bytes LogManagerAPI.Message)
    (S : AbstractLogManager.State P2) (T : AbstractLogManager.Transition P2 Nonce) (i dest : NodeID)
    (x : AbstractLogManager.Node) (hne : i ≠ dest) (h : ∃ c l, T.base = .local_ dest c l) :
    AbstractLogManager.nextNode pc crypto cd S T i x = x := by
  obtain ⟨c, l, h⟩ := h
  simp only [AbstractLogManager.nextNode, h, hne, ite_false]
theorem cr_other {Nonce : Type} (pc : AbstractCoreReq.PrivateCall)
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) (cd : Codec.Bytes CoreReqAPI.Message)
    (S : AbstractCoreReq.State) (T : AbstractCoreReq.Transition Nonce) (i dest : NodeID)
    (x : AbstractCoreReq.Node) (hne : i ≠ dest) (h : ∃ c l, T.base = .local_ dest c l) :
    AbstractCoreReq.nextNode pc crypto cd S T i x = x := by
  obtain ⟨c, l, h⟩ := h
  simp only [AbstractCoreReq.nextNode, h, hne, ite_false]
theorem core_other_node {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l)
    (i : NodeID) (hne : i ≠ dest) (n : Node) :
    ((cVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).node' crypto codec
      pcall0 st (rTr wf pcall0 cparams crypto codec tr qy) i n).first.second = n.first.second := by
  have hr : ∃ c l', (rTr wf pcall0 cparams crypto codec tr qy).base = .local_ dest c l' := by
    simp only [rTr, ProofBuilder.restrictTransition, hb]; exact ⟨_, _, rfl⟩
  show JoinProgram2Sum.X2.mk (AbstractLogManager.nextNode _ crypto _ _ _ i n.first.second.first)
      (AbstractCoreReq.nextNode _ crypto _ _ _ i n.first.second.second) = n.first.second
  rw [lm_other _ _ _ _ _ i dest _ hne (tr1_local _ _ _ _ dest (tr2_local _ _ _ _ dest
      (tr1_local _ _ _ _ dest hr))),
    cr_other _ _ _ _ _ i dest _ hne (tr2_local _ _ _ _ dest (tr2_local _ _ _ _ dest
      (tr1_local _ _ _ _ dest hr)))]

theorem core_dest_node {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (q : Query)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l)
    (hl : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) (n : Node) :
    let C := (ReplicatedLogServiceImplementation.contextJ wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx).first.second
    let L := coreLabel codec l
    ((cVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).node' crypto codec
      pcall0 st (rTr wf pcall0 cparams crypto codec tr (some q)) dest n).first.second =
    JoinProgram2Sum.X2.mk
      (AbstractLogManager.nextNodeLocal (lpc pcall0 codec) crypto
        (AbstractProtocol2Sum.codec1 (coreCodec codec)) (lmSt st)
        (CoreView.tr1Of (coreCodec codec) dest C L tr.abs.first.second.first)
        n.first.second.first)
      (AbstractCoreReq.nextNodeLocal (cpc pcall0 codec) crypto
        (AbstractProtocol2Sum.codec2 (coreCodec codec)) (crSt st)
        (CoreView.tr2Of (coreCodec codec) dest C L tr.abs.first.second.second)
        n.first.second.second) := by
  intro C L
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  have hl1 : dest < (AbstractProtocol2Sum.state1 st).nodes.length ∧
      (AbstractProtocol2Sum.state1 st).nodes[dest]!.isSome = true := by
    simp only [AbstractProtocol2Sum.state1, AbstractProtocol2Sum.nodes1_length,
      AbstractProtocol2Sum.nodes1_getElem!, Option.isSome_map]; exact hl
  have hl2 : dest < (AbstractProtocol2Sum.state2 (AbstractProtocol2Sum.state1 st)).nodes.length ∧
      (AbstractProtocol2Sum.state2 (AbstractProtocol2Sum.state1 st)).nodes[dest]!.isSome = true := by
    simp only [AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2,
      AbstractProtocol2Sum.nodes1_length, AbstractProtocol2Sum.nodes2_length,
      AbstractProtocol2Sum.nodes1_getElem!, AbstractProtocol2Sum.nodes2_getElem!,
      Option.map_map, Option.isSome_map]; exact hl
  show JoinProgram2Sum.X2.mk (AbstractLogManager.nextNode _ crypto _ _ _ dest n.first.second.first)
      (AbstractCoreReq.nextNode _ crypto _ _ _ dest n.first.second.second) = _
  simp only [AbstractLogManager.nextNode, AbstractCoreReq.nextNode,
    AbstractProtocol2Sum.transition1, AbstractProtocol2Sum.transition2, rTr,
    ProofBuilder.restrictTransition, wrap_honest _ _ _ _ _ hl, lockstep1_local,
    wrap_honest _ _ _ _ _ hl1, lockstep2_local, wrap_honest _ _ _ _ _ hl2, ↓reduceIte, C, L, CoreView.tr1Of, CoreView.tr2Of, coreLabel]
  rfl
theorem relabel_nt {NN : Type} (l : EnumeratedNetwork.LocalTransition NN) (keep : Prop)
    (h : ¬ (match l with | .timeout _ => True | _ => False)) :
    ¬ (match relabel l keep with | .timeout _ => True | _ => False) := by
  unfold relabel; split_ifs
  · exact fun h => h
  · exact h

theorem tr2Of_eq {Nonce : Type} (cc : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (dest : NodeID) (C : JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (ab : AbstractCoreReq.ExtraTransition) :
    CoreView.tr2Of cc dest C l ab = (⟨.local_ dest C.second (relabel l (match l with
      | .message _ _ msg _ => ∃ x, cc.dec msg = some (.client x)
      | _ => True)), ab⟩ : AbstractCoreReq.Transition Nonce) := by
  simp only [CoreView.tr2Of, lockstep2_local]

theorem tr2Of_base {Nonce : Type} (cc : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (dest : NodeID) (C : JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (ab : AbstractCoreReq.ExtraTransition)
    (h : ¬ (match l with | .timeout _ => True | _ => False)) :
    ∃ l', CoreView.tr2Of cc dest C l ab = (⟨.local_ dest C.second l', ab⟩ :
        AbstractCoreReq.Transition Nonce) ∧
      ¬ (match l' with | .timeout _ => True | _ => False) :=
  ⟨_, tr2Of_eq cc dest C l ab, relabel_nt _ _ h⟩

theorem cr_nextBase_params {Nonce : Type} (pc : AbstractCoreReq.PrivateCall)
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) (cd : Codec.Bytes CoreReqAPI.Message)
    (S : AbstractCoreReq.State) (T : AbstractCoreReq.Transition Nonce) :
    (AbstractCoreReq.nextBase pc crypto cd S T).params = S.extra.params := by
  unfold AbstractCoreReq.nextBase; split <;> (try split_ifs) <;> rfl

theorem cr_nextBase_clocks {Nonce : Type} (pc : AbstractCoreReq.PrivateCall)
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) (cd : Codec.Bytes CoreReqAPI.Message)
    (S : AbstractCoreReq.State) (T : AbstractCoreReq.Transition Nonce) :
    (AbstractCoreReq.nextBase pc crypto cd S T).clocks = S.extra.clocks ∨
      (AbstractCoreReq.nextBase pc crypto cd S T).clocks = AbstractCoreReq.nextClocks S T := by
  unfold AbstractCoreReq.nextBase; split <;> (try split_ifs) <;> simp

theorem lm_nextBase_ckcheck {P2 Nonce : Type} (pc : AbstractLogManager.PrivateCall P2)
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) (cd : Codec.Bytes LogManagerAPI.Message)
    (S : AbstractLogManager.State P2) (T : AbstractLogManager.Transition P2 Nonce)
    (num : SeqNum) (cert : Runtime.Message)
    (h : (pc.ckcheck S.extra.priv num cert).isSome = true) :
    pc.ckcheck (AbstractLogManager.nextBase pc crypto cd S T).priv num cert =
      pc.ckcheck S.extra.priv num cert := by
  unfold AbstractLogManager.nextBase
  split
  · rfl
  · split_ifs with h0 hm
    · exact hm.1 num cert h
    · rfl
    · rfl

theorem core_extra_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l) :
    ∃ (S1 : AbstractLogManager.State P2) (T1 : AbstractLogManager.Transition P2 Nonce)
      (S2 : AbstractCoreReq.State) (T2 : AbstractCoreReq.Transition Nonce),
      S1.extra = st.extra.first.second.first ∧ S2.extra = st.extra.first.second.second ∧
      (∃ c l', T1.base = .local_ dest c l') ∧ (∃ c l', T2.base = .local_ dest c l') ∧
      (S1.nodes.length = st.nodes.length ∧ ∀ i : Nat, S1.nodes[i]!.isSome = st.nodes[i]!.isSome) ∧
      (S2.nodes.length = st.nodes.length ∧ ∀ i : Nat, S2.nodes[i]!.isSome = st.nodes[i]!.isSome) ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).extra.first.second =
        ⟨AbstractLogManager.nextBase
            (pcall0.first.second.first (AbstractProtocol2Sum.codec1 (coreCodec codec)))
            crypto (AbstractProtocol2Sum.codec1 (coreCodec codec)) S1 T1,
          AbstractCoreReq.nextBase
            (pcall0.first.second.second (AbstractProtocol2Sum.codec2 (coreCodec codec)))
            crypto (AbstractProtocol2Sum.codec2 (coreCodec codec)) S2 T2⟩ := by
  obtain ⟨c, hr⟩ : ∃ c, (rTr wf pcall0 cparams crypto codec tr qy).base = .local_ dest c l := by
    simp only [rTr, ProofBuilder.restrictTransition, hb]; exact ⟨_, rfl⟩
  have e : (nextState wf pcall0 cparams crypto codec st tr qy).extra =
      (cVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).extra' crypto codec
        pcall0 st (rTr wf pcall0 cparams crypto codec tr qy) := by
    simp only [nextState, ProofBuilder.next, hr]; rfl
  have hr' : ∃ c l', (rTr wf pcall0 cparams crypto codec tr qy).base = .local_ dest c l' :=
    ⟨_, _, hr⟩
  rw [e]
  refine ⟨_, _, _, _, rfl, rfl, tr1_local _ _ _ _ dest (tr2_local _ _ _ _ dest
      (tr1_local _ _ _ _ dest hr')), tr2_local _ _ _ _ dest (tr2_local _ _ _ _ dest
      (tr1_local _ _ _ _ dest hr')), ⟨?_, fun i => ?_⟩, ⟨?_, fun i => ?_⟩, rfl⟩ <;>
    simp only [AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2,
      AbstractProtocol2Sum.nodes1_length, AbstractProtocol2Sum.nodes2_length,
      AbstractProtocol2Sum.nodes1_getElem!, AbstractProtocol2Sum.nodes2_getElem!,
      Option.map_map, Option.isSome_map]

abbrev coreParams
    (ap : List (Option ReplicatedLogServiceImplementation.ImplParameters)) :
    List (Option CoreAPI.Parameters) :=
  ap.map (Option.map fun a => (ReplicatedLogServiceImplementation.ppJ a).1.2.1)

theorem params_coreJ
    (ap : List (Option ReplicatedLogServiceImplementation.ImplParameters)) :
    JoinNetwork2.computeParams1 (JoinNetwork2.computeParams0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ ap)) =
      ProofBuilder.mapParams CoreView.pp (coreParams ap) := by
  simp only [ProofBuilder.Params.computeParams0_map, ProofBuilder.Params.computeParams1_map,
    ProofBuilder.Params.mapParams_map, List.map_map, Option.map_comp_map]
  rfl

theorem honest_coreSt {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    ProofBuilder.honestNodes (coreSt st).nodes = ProofBuilder.honestNodes st.nodes := by
  rw [ProofBuilder.honestNodes_eq_map, ProofBuilder.honestNodes_eq_map]
  apply List.ext_getElem?
  intro i
  simp only [coreSt, AbstractProtocol2Sum.state2, AbstractProtocol2Sum.state1, List.getElem?_map,
    nodes2_getElem?, nodes1_getElem?]
  rcases st.nodes[i]? with _ | _ | n <;> rfl

theorem core_init {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4)
    (hpat : ProofBuilder.honestNodes st.nodes = ProofBuilder.honestNodes aparams)
    (h : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
        wf).Init pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams))
        st) :
    CoreInvar codec st ∧
    ProofBuilder.Params.PublicAt (fun p : CoreAPI.Parameters => p.toPublicParameters)
      (mSt st).extra.params (coreParams aparams) ∧
    AbstractCore.Init (mSt st) := by
  have hcorePI := h.1.2.2
  rw [params_coreJ] at hcorePI
  have hpatC : ProofBuilder.honestNodes (coreSt st).nodes = ProofBuilder.honestNodes
      (ProofBuilder.mapParams CoreView.pp (coreParams aparams)) := by
    rw [honest_coreSt, hpat, ProofBuilder.honestNodes_mapParams]
    simp only [ProofBuilder.honestNodes_eq_map, List.map_map]
    congr 1
    funext o; cases o <;> rfl
  obtain ⟨hinvC, hcore3⟩ := (CoreView.stateOk pcall0.first.second crypto (coreCodec codec)
    _ (coreSt st)).1 ⟨hpatC, hcorePI⟩
  rw [show ProofBuilder.semiInterpretStateExtra (coreCodec codec) CoreView.refst CoreView.refn
      (coreSt st) = mSt st from astOf_coreSt _ st] at hcore3
  exact ⟨hinvC, hcore3.1, hcore3.2⟩

end ReplicatedLogServiceRestriction
