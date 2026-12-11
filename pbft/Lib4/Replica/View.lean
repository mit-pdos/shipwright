import Lib4.Replica.Spec
import Lib4.ReplicatedLogService.Spec
import Lib4.Pbft3.ReplicatedLogServiceImplementation
import Framework.HonestNodeProof

open Runtime (NodeID Event)
open Classical

namespace AbstractReplica

variable {P1 P3 LM Nonce : Type}

abbrev LSSig (P1 LM : Type) :=
  AbstractReplicatedLogService.sig
    (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters)
    (Codec.Bytes LM → AbstractReplicatedLogService.PrivateCall P1) P1
    LM

def toLS (n : Node) : AbstractReplicatedLogService.Node :=
  { exec := 0, held := n.held }

def lsState {Machine Result : Type} (st : State P1 P3 Machine Result) :
    AbstractReplicatedLogService.State P1 :=
  { stable := st.stable, delay := st.delay, time := st.time,
    extra :=
      { params := st.extra.first.params
        priv := st.extra.first.priv
        log := fun _ => none
        checkpoints := ∅
        vouched := st.extra.first.vouched
        vouchedVals := ∅ },
    nodes := st.nodes.map (Option.map toLS) }

def lsWitness (w : LogWitness P1) : AbstractReplicatedLogService.ExtraTransition P1 :=
  { priv := w.priv, entry := none, vouched := w.vouched,
    vouchedVals := ∅, relayed := w.relayed }

def lsTr (codec : Codec.Bytes (MessageL LM)) (tr : Transition P1 P3 Nonce) :
    AbstractReplicatedLogService.Transition P1 Nonce :=
  { base := lsBase codec tr, abs := lsWitness tr.abs.first }

def Task.toLS : Task → AbstractReplicatedLogService.Task
  | .advanceF h src => .advanceF h src

def checkedReqsAt {P : Type} (st : AbstractReplicatedLogService.State P)
    (tr : AbstractReplicatedLogService.Transition P Nonce) :
    Set ClientValueCodec.ClientValue :=
  match tr.base with
  | .local_ dest ctx _ =>
    if ∃ node, HonestNode st.nodes dest node then
      {cv | ∃ p, ctx.checkRequest p () = some (ClientValueCodec.encode cv)}
    else ∅
  | .global _ => ∅

def ReqsContext {P : Type} (st : AbstractReplicatedLogService.State P)
    (tr : AbstractReplicatedLogService.Transition P Nonce)
    (R : Set ClientValueCodec.ClientValue) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    (∃ node, HonestNode st.nodes dest node) →
      (∀ cv ∈ R, ∃ p, ctx.checkRequest p () = some (ClientValueCodec.encode cv)) ∧
      (∀ p v, ctx.checkRequest p () = some v →
        ClientValueCodec.encode (ClientValueCodec.decode v) = v)
  | .global _ => True

theorem honest_lsState {Machine Result : Type} (st : State P1 P3 Machine Result)
    (i : NodeID) :
    (∃ n, HonestNode (lsState st).nodes i n) ↔ ∃ n, HonestNode st.nodes i n := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb, -⟩ := honestNode_map.1 ha
    exact ⟨b, hb⟩
  · rintro ⟨a, ha⟩
    exact ⟨toLS a, honestNode_map.2 ⟨a, ha, rfl⟩⟩

theorem checkedReqsOf_eq {Machine Result : Type} (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 Machine Result) (tr : Transition P1 P3 Nonce) :
    checkedReqsOf st tr = checkedReqsAt (lsState st) (lsTr codec tr) := by
  rcases tr with ⟨g | ⟨d, c, l⟩, w⟩
  · rfl
  · simp only [checkedReqsOf, checkedReqsAt, lsTr, lsBase, lsCtxOf,
      honest_lsState]

theorem nextVouched_eq {Machine Result : Type} (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 Machine Result) (tr : Transition P1 P3 Nonce) :
    nextVouched st tr =
      AbstractReplicatedLogService.nextVouched (lsState st) (lsTr codec tr) := by
  have hc : checkedPairsOf st tr =
      AbstractReplicatedLogService.checkedAt (lsState st) (lsTr codec tr) := by
    rcases tr with ⟨g | ⟨d, c, l⟩, w⟩
    · rfl
    · simp only [checkedPairsOf, AbstractReplicatedLogService.checkedAt, lsTr,
        lsBase, lsCtxOf, honest_lsState]
  unfold nextVouched AbstractReplicatedLogService.nextVouched
  rw [hc]
  rfl

theorem logContextStep_iff {Machine Result : Type} (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 Machine Result) (tr : Transition P1 P3 Nonce) :
    LogContextStep codec st tr ↔
      AbstractReplicatedLogService.ContextStep (lsState st) (lsTr codec tr) := by
  unfold LogContextStep AbstractReplicatedLogService.ContextStep
  simp only [lsTr]
  generalize lsBase codec tr = b
  rcases b with g | ⟨d, c, l⟩
  · exact Iff.rfl
  · simp only []
    rw [honest_lsState]
    constructor
    · intro h hh
      obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h hh
      exact ⟨⟨h1, fun x hx => absurd hx (Set.notMem_empty x), h2, h3, h4, h5⟩, h6⟩
    · intro h hh
      obtain ⟨⟨h1, -, h2, h3, h4, h5⟩, h6⟩ := h hh
      exact ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩

theorem reqsContextOf_iff {Machine Result : Type} (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 Machine Result) (tr : Transition P1 P3 Nonce)
    (R : Set ClientValueCodec.ClientValue) :
    ReqsContextOf st tr R ↔ ReqsContext (lsState st) (lsTr codec tr) R := by
  rcases tr with ⟨g | ⟨d, c, l⟩, w⟩
  · exact Iff.rfl
  · simp only [ReqsContextOf, ReqsContext, lsTr, lsBase, lsCtxOf, honest_lsState]

theorem lsInit_iff {Machine Result : Type}
    (params : List (Option (ReplicaAPI.Parameters
      ReplicatedLogServiceImplementation.PrivateParameters Machine)))
    (st : State P1 P3 Machine Result) :
    LSInit params st ↔
      ProofBuilder.PublicInit (S := LSSig P1 LM) (JoinNetwork2.computeParams0 params)
        AbstractReplicatedLogService.Init (lsState st) := by
  unfold LSInit ProofBuilder.PublicInit AbstractReplicatedLogService.Init
    AbstractReplicatedLogService.InitNodes
  have hn : (∀ i n, HonestNode st.nodes i n → n.held = ∅) ↔
      ∀ id (node : AbstractReplicatedLogService.Node),
        HonestNode (lsState st).nodes id node → node = { exec := 0, held := ∅ } := by
    constructor
    · intro h id node hnode
      obtain ⟨n, hn, rfl⟩ := honestNode_map.1 hnode
      simp only [toLS, h id n hn]
    · intro h i n hn
      have := h i (toLS n) (honestNode_map.2 ⟨n, hn, rfl⟩)
      simp only [toLS, AbstractReplicatedLogService.Node.mk.injEq] at this
      exact this.2
  rw [hn]
  simp only [lsState, and_true, true_and]

end AbstractReplica
