import Lib4.Replica.SpecStep
import Lib4.Replica.View
import Lib4.Replica.Step
import Lib4.OptionalBroadcast.AbstractProtocol2OptionalBroadcast
import Framework.HonestNodeProof
import Framework.Link.ParamsProof
import Framework.Link.AbstractProof

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open Classical
open AbstractReplica
open ReplicationServiceRestriction

namespace ReplicaRestriction

variable {P1 P3 LM Nonce : Type}

abbrev XSig (P3 Machine Result : Type) :=
  AbstractExecutor.sig AbstractExecutor.PrivateCall P3 Machine Result
    ExecutorAPI.Message

abbrev JSig (P1 P3 LM Machine Result : Type) :=
  AbstractProtocol2Sum.sig (LSSig P1 LM) (XSig P3 Machine Result)

abbrev JNode (Machine Result : Type) :=
  JoinToExample.X2 AbstractReplicatedLogService.Node
    (AbstractExecutor.Node Machine Result)

abbrev JExtra (P1 P3 Machine : Type) :=
  JoinToExample.X2 (AbstractReplicatedLogService.ExtraState P1)
    (AbstractExecutor.ExtraState P3 Machine)

abbrev JWitness (P1 P3 : Type) :=
  JoinToExample.X2 (AbstractReplicatedLogService.ExtraTransition P1)
    (AbstractExecutor.ExtraTransition P3)

abbrev JState (P1 P3 Machine Result : Type) :=
  ProofBuilder.AbstractState (JExtra P1 P3 Machine) (JNode Machine Result)

abbrev JTransition (P1 P3 Nonce : Type) :=
  AbstractNetwork.Transition ReplicaAPI.Context Nonce (JWitness P1 P3)

variable (A : ReplicationServiceAPI.App)

noncomputable def jspec (wf : Runtime.Message → Bool) :
    ProofBuilder.Vertex (JSig P1 P3 LM A.Machine A.Result) Nonce :=
  AbstractProtocol2OptionalBroadcast.spec
    (AbstractReplicatedLogService.spec (Private := P1)
      (Message := LM) (Nonce := Nonce) wf)
    (AbstractExecutor.spec (Private := P3)
      (Message := ExecutorAPI.Message) (Nonce := Nonce) A)

noncomputable def jcontextStep (wf : Runtime.Message → Bool) :
    (JSig P1 P3 LM A.Machine A.Result).ContextStep Nonce :=
  AbstractProtocol2Sum.contextStep
    (AbstractReplicatedLogService.spec (Private := P1)
      (Message := LM) (Nonce := Nonce) wf)
    (AbstractExecutor.spec (Private := P3)
      (Message := ExecutorAPI.Message) (Nonce := Nonce) A)
    AbstractReplicatedLogService.contextStep none

noncomputable def stepQuery (wf : Runtime.Message → Bool)
    (pcall : AbstractReplicatedLogService.PrivateCall P1) (st : JState P1 P3 A.Machine A.Result) (id : NodeID)
    (evt : Event) (n : JNode A.Machine A.Result) :
    ReplicaImplementation.Query2 A.Result :=
  let lst := AbstractProtocol2OptionalBroadcast.state1 st
  let xst := AbstractProtocol2OptionalBroadcast.state2 st
  { first :=
      { delivered := fun chk =>
          match AbstractReplicatedLogService.advancedAt pcall lst id evt chk n.first with
          | some a => AbstractReplicatedLogService.cmdsOf wf lst.extra.log
              lst.extra.params.issuers n.first.exec a.stepped
          | none => [],
        install := fun chk =>
          match AbstractReplicatedLogService.advancedAt pcall lst id evt chk n.first with
          | some a => a.install
          | none => none,
        epoch := fun _ => 0 },
    second := ExecutorImplementation.interfaceHelper A
      (AbstractExecutor.concrete xst.extra.params.dir xst.nodes.length id
        xst.extra.params.allotment n.second) }

noncomputable def wire (wf : Runtime.Message → Bool) (pcall : AbstractReplicatedLogService.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : JState P1 P3 A.Machine A.Result) (tr : JTransition P1 P3 Nonce) :
    (JSig P1 P3 LM A.Machine A.Result).Transition Nonce :=
  { base :=
      match tr.base with
      | .global g => .global g
      | .local_ dest ctx l =>
        let evt := EnumeratedNetwork.transitionEvent crypto tr.base
        match st.nodes[dest]? with
        | some (some n) =>
          .local_ dest (ReplicaImplementation.context codec evt
            (stepQuery A wf pcall st dest evt n) ctx) l
        | _ =>
          .local_ dest (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce)
            A wf).ctx0 l,
    abs := tr.abs }

noncomputable def slotOf (lg : SeqNum → Option ViewValue) (n : SeqNum) :
    List ClientValueCodec.ClientValue :=
  if h : Dafny.IMap.Mem lg n then
    match Dafny.IMap.get lg n h with
    | some x => ClientValueCodec.decodeBatch x
    | none => []
  else []

noncomputable def slotReqs (lg : SeqNum → Option ViewValue) (a b : Nat) :
    List ClientValueCodec.ClientValue :=
  if b ≤ a then [] else slotOf lg a ++ slotReqs lg (a + 1) b
termination_by b - a

def reqsOfLog (lg : SeqNum → Option ViewValue) : Set ClientValueCodec.ClientValue :=
  {cv | ∃ n, cv ∈ slotOf lg n}

def reqsOf (V : Set ProtocolDefinitions.Value) : Set ClientValueCodec.ClientValue :=
  {cv | ∃ x ∈ V, cv ∈ ClientValueCodec.decodeBatch x}

def Canon (x : ProtocolDefinitions.Value) : Prop :=
  (if ClientValueCodec.isBatch x then
    ClientValueCodec.encodeBatch
      ((ClientValueCodec.decodeBatch x).map ClientValueCodec.encode)
  else ClientValueCodec.encode (ClientValueCodec.decode x)) = x

def CanonCheck (chk : ReplicatedLogServiceAPI.CheckQ) : Prop :=
  ∀ p v, chk p () = some v →
    ClientValueCodec.encode (ClientValueCodec.decode v) = v

abbrev ChildPC (P1 LM : Type) :=
  JoinToExample.X2
    (Codec.Bytes LM → AbstractReplicatedLogService.PrivateCall P1)
    AbstractExecutor.PrivateCall

def lsCall (pcall0 : ChildPC P1 LM) (codec : Codec.Bytes (MessageL LM)) :
    AbstractReplicatedLogService.PrivateCall P1 :=
  pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec)

noncomputable def advanceOf {Machine Result : Type} (wf : Runtime.Message → Bool)
    (pcall : AbstractReplicatedLogService.PrivateCall P1)
    (pr : JState P1 P3 Machine Result) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) : Option Advance :=
  match pr.nodes[id]? with
  | some (some n) =>
    let lst := AbstractProtocol2OptionalBroadcast.state1 pr
    (AbstractReplicatedLogService.advancedAt pcall lst id evt chk n.first).map
      (fun a => { stepped := AbstractReplicatedLogService.frontierAt wf lst a.stepped,
                  reach := AbstractReplicatedLogService.frontierAt wf lst a.reach })
  | _ => none

noncomputable def interpretPrivateCall (pcall0 : ChildPC P1 LM) :
    Codec.Bytes (MessageL LM) → PrivateCall (JState P1 P3 A.Machine A.Result) :=
  fun codec => { advance := advanceOf (wf A.opcodec) (lsCall pcall0 codec) }

noncomputable def absExtra (st : JState P1 P3 A.Machine A.Result) :
    ExtraState (JState P1 P3 A.Machine A.Result) P3 A.Machine A.Result :=
  let e := st.extra.first
  let xp := st.extra.second.params
  let f := fold A xp.dir.dir e.log e.params.issuers xp.init (contig e.log)
  { first :=
      { params := e.params, priv := st, mach := f.mach, done := f.done,
        logReqs := reqsOfLog e.log, vouched := e.vouched,
        vouchedReqs := reqsOf e.vouchedVals },
    second := { params := st.extra.second.params, priv := st.extra.second.priv } }

noncomputable def ofLS (st : JState P1 P3 A.Machine A.Result)
    (n : AbstractReplicatedLogService.Node) : Node :=
  { frontier := AbstractReplicatedLogService.frontierAt (wf A.opcodec)
      (AbstractProtocol2OptionalBroadcast.state1 st) n.exec,
    held := n.held }

noncomputable def nextJ (pcall0 : ChildPC P1 LM) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result)
    (tr : JTransition P1 P3 Nonce) : JState P1 P3 A.Machine A.Result :=
  let vx := jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)
  ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall0)
    (vx.node' crypto codec pcall0) st
    (wire A (wf A.opcodec) (lsCall pcall0 codec) crypto codec st tr)

noncomputable def interpretTransition {Q : Type} (pcall0 : ChildPC P1 LM)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : JState P1 P3 A.Machine A.Result) (tr : JTransition P1 P3 Nonce)
    (_qy : Option Q) : ExtraTransition (JState P1 P3 A.Machine A.Result) P3 :=
  let st' := nextJ A pcall0 crypto codec st tr
  let lg := st.extra.first.log
  let lg' := st'.extra.first.log
  { first :=
      { priv := st',
        ops := slotReqs lg' (contig lg) (contig lg'),
        logReqs := reqsOfLog lg',
        vouched := match tr.base with
          | .global .noop => st.extra.first.vouched
          | _ => tr.abs.first.vouched,
        vouchedReqs := match tr.base with
          | .global .noop => reqsOf st.extra.first.vouchedVals
          | _ => reqsOf st'.extra.first.vouchedVals,
        relayed := match tr.base with
          | .global .noop => none
          | _ => tr.abs.first.relayed },
    second := match tr.base with
      | .global .noop => { priv := st.extra.second.priv }
      | _ => { priv := tr.abs.second.priv } }

noncomputable def Invar (st : JState P1 P3 A.Machine A.Result) : Prop :=
  let I := st.extra.first.params.issuers
  let xp := st.extra.second.params
  (∀ i n, HonestNode st.nodes i n → I = xp.dir.size ∧ i < I) ∧
  CastsOk A xp.dir.dir st.extra.first.log st.extra.first.checkpoints I xp.init
    xp.allotment ∧
  (∀ i n, HonestNode st.nodes i n →
    CoreOk A xp.dir.dir st.extra.first.log I xp.init xp.allotment i n.first
      n.second) ∧
  LogBounded st.extra.first.log ∧
  ∀ x ∈ st.extra.first.vouchedVals, Canon x

noncomputable def absSt (st : JState P1 P3 A.Machine A.Result) :
    State (JState P1 P3 A.Machine A.Result) P3 A.Machine A.Result :=
  { stable := st.stable, delay := st.delay, time := st.time,
    extra := absExtra A st,
    nodes := st.nodes.map (Option.map (fun n => ofLS A st n.first)) }

abbrev Edge (P1 P3 LM Nonce Machine Result : Type) :=
  ProofBuilder.AbstractEdge (JExtra P1 P3 Machine)
    (ExtraState (JState P1 P3 Machine Result) P3 Machine Result)
    (JWitness P1 P3) (ExtraTransition (JState P1 P3 Machine Result) P3)
    (JNode Machine Result)
    Node (MessageL LM) (ReplicaImplementation.Query2 Result)
    ReplicaAPI.Context Nonce
    (JoinToExample.U2 AbstractReplicatedLogService.Task AbstractExecutor.Task)
    Task Nat

noncomputable def refinement (pcall0 : ChildPC P1 LM) :
    Edge P1 P3 LM Nonce A.Machine A.Result :=
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := fun _ st => absExtra A st,
    refn := fun _ st _ n => ofLS A st n.first,
    reftr := interpretTransition A pcall0,
    measure := fun _ t _ => (0, .extraF (.first t.toLS)),
    Invar := fun _ _ st => Invar A st }

def ChildParamsOk {Machine : Type} :
    List (Option (ReplicaImplementation.Parameters Machine)) → Prop :=
  ProofBuilder.TreeFrom2ParamsOk
    (ProofBuilder.Params.Agree
      ReplicatedLogServiceAPI.Parameters.toPublicParameters)
    (ProofBuilder.Params.Agree
      (fun p : ExecutorAPI.Parameters Machine => p.toPublicParameters))

def SizesAgree {Machine : Type}
    (params : List (Option (ReplicaImplementation.Parameters Machine))) : Prop :=
  ∀ i p, HonestNode params i p → p.1.issuers = p.2.dir.size ∧ i < p.1.issuers

noncomputable def proof (init0 : A.Machine) :
    ProofBuilder.Edge Nonce Nat (JSig P1 P3 LM A.Machine A.Result)
      (sig (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters)
        (Codec.Bytes (MessageL LM) → PrivateCall (JState P1 P3 A.Machine A.Result))
        (JState P1 P3 A.Machine A.Result) P3 A.Machine A.Result (MessageL LM)) :=
  { ref := fun pcall0 _ _ => refinement A pcall0,
    cspec := { ParamsOk := ChildParamsOk, vx := jspec A (wf A.opcodec) },
    aspec := proofSpec (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) A (wf A.opcodec),
    apcall := interpretPrivateCall A,
    prog := ReplicaImplementation.edge init0,
    ImplParamsOk := fun _ params => SizesAgree params,
    cContextStep := jcontextStep A (wf A.opcodec),
    aContextStep := contextStep (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) A }

theorem mapParams_pp {Machine : Type}
    (params : List (Option (ReplicaImplementation.Parameters Machine))) :
    ProofBuilder.mapParams ReplicaImplementation.pp params = params := by
  rw [ProofBuilder.Params.mapParams_map]
  have : Option.map (ReplicaImplementation.pp (Machine := Machine)) = id := by
    funext o; cases o <;> rfl
  rw [this, List.map_id]

theorem interp_eq (codec : Codec.Bytes (MessageL LM))
    (st : JState P1 P3 A.Machine A.Result) :
    ProofBuilder.semiInterpretStateExtra codec
      (fun (_ : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result) =>
        absExtra A st)
      (fun _ st _ n => ofLS A st n.first) st = absSt A st := by
  obtain ⟨stable, delay, time, extra, nodes⟩ := st
  simp only [ProofBuilder.semiInterpretStateExtra, absSt,
    ProofBuilder.AbstractState.mk.injEq, true_and]
  apply List.ext_getElem
  · simp [ProofBuilder.semiInterpretNodes]
  · intro i h1 h2
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
      List.getElem_map]
    split <;> simp_all

theorem absSt_getElem? (st : JState P1 P3 A.Machine A.Result)
    (i : Nat) : (absSt A st).nodes[i]? =
      (st.nodes[i]?).map (Option.map (fun n => ofLS A st n.first)) := by
  simp [absSt]

theorem absSt_honest (st : JState P1 P3 A.Machine A.Result)
    {i : Nat} {n : JNode A.Machine A.Result} (hn : st.nodes[i]? = some (some n)) :
    HonestNode (absSt A st).nodes i (ofLS A st n.first) := by
  show (absSt A st).nodes[i]? = _
  rw [absSt_getElem?, hn]; rfl

theorem absSt_honest_iff (st : JState P1 P3 A.Machine A.Result)
    (i : Nat) : (∃ a, HonestNode (absSt A st).nodes i a) ↔
      ∃ n, HonestNode st.nodes i n := by
  constructor
  · rintro ⟨a, ha⟩
    have ha' : (absSt A st).nodes[i]? = _ := ha
    rw [absSt_getElem?] at ha'
    rcases h : st.nodes[i]? with _ | _ | n
    · rw [h] at ha'; cases ha'
    · rw [h] at ha'; cases ha'
    · exact ⟨n, h⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, absSt_honest A st hn⟩

theorem honest_parts {Machine Result : Type}
    {nodes : List (Option (JNode Machine Result))} {i : Nat}
    {n : JNode Machine Result} (h : nodes[i]? = some (some n)) :
    HonestNode (AbstractProtocol2OptionalBroadcast.nodes1 nodes) i n.first ∧
      HonestNode (AbstractProtocol2OptionalBroadcast.nodes2 nodes) i n.second := by
  have h' : HonestNode nodes i n := h
  constructor
  · rw [honestNode_iff_getElem!, AbstractProtocol2OptionalBroadcast.nodes1_getElem!,
      honestNode_iff_getElem!.1 h']
    rfl
  · rw [honestNode_iff_getElem!, AbstractProtocol2OptionalBroadcast.nodes2_getElem!,
      honestNode_iff_getElem!.1 h']
    rfl

theorem nodes1_getElem? {Machine Result : Type}
    (nodes : List (Option (JNode Machine Result))) (i : Nat) :
    (AbstractProtocol2OptionalBroadcast.nodes1 nodes)[i]? =
      (nodes[i]?).map (Option.map (·.first)) := by
  by_cases h : i < nodes.length
  · rw [List.getElem?_eq_getElem (by simpa using h), List.getElem?_eq_getElem h]
    simp only [AbstractProtocol2OptionalBroadcast.nodes1, Dafny.Seq.getElem_gen,
      Option.map_some]
    split <;> simp_all
  · rw [List.getElem?_eq_none (by simpa using h), List.getElem?_eq_none (by omega)]
    rfl

theorem context_eq {Result : Type} (codec : Codec.Bytes (MessageL LM))
    (evt : Event) (q : ReplicaImplementation.Query2 Result)
    (ctx : ReplicaAPI.Context) :
    ReplicaImplementation.context codec evt q ctx =
      { first :=
          { incoming := ctx.incoming, readRequest := ctx.readRequest,
            checkRequest := ctx.checkRequest,
            snapshot := fun _ => q.second.snapshotAfter none
              (if ReplicaAPI.logMessage codec evt then
                q.first.delivered ctx.checkRequest else []) },
        second :=
          { cmds := fun _ =>
              if ReplicaAPI.logMessage codec evt then
                q.first.delivered ctx.checkRequest else [],
            install := fun _ =>
              if ReplicaAPI.logMessage codec evt then
                q.first.install ctx.checkRequest else none } } :=
  rfl

theorem context_congr {Result : Type} (codec : Codec.Bytes (MessageL LM))
    (evt : Event) (q q' : ReplicaImplementation.Query2 Result)
    (ctx : ReplicaAPI.Context)
    (h1 : ∀ chk, q.first.delivered chk = q'.first.delivered chk)
    (h2 : ∀ chk, q.first.install chk = q'.first.install chk)
    (h3 : ∀ i c, q.second.snapshotAfter i c = q'.second.snapshotAfter i c) :
    ReplicaImplementation.context codec evt q ctx =
      ReplicaImplementation.context codec evt q' ctx := by
  rw [context_eq, context_eq, h1, h2]
  simp only [h3]

theorem restrict_eq_wire (wf : Runtime.Message → Bool) (pcall0 : ChildPC P1 LM)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : JState P1 P3 A.Machine A.Result) (tr : JTransition P1 P3 Nonce)
    (query : Option (ReplicaImplementation.Query2 A.Result))
    (hq : ProofBuilder.QueryValidity crypto codec
      ((jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A wf).Qyp
        crypto codec pcall0) st tr.base query) :
    ({ base := ProofBuilder.restrictTransition ReplicaImplementation.context
          crypto codec (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce)
            A wf).ctx0 query tr.base,
        abs := tr.abs } :
      (JSig P1 P3 LM A.Machine A.Result).Transition Nonce) =
      wire A wf (lsCall pcall0 codec) crypto codec st tr := by
  obtain ⟨hiff, hqv⟩ := hq
  rcases tr with ⟨base, abs⟩
  rcases base with g | ⟨dest, ctx, l⟩
  · rfl
  have hguard : ∀ q, query = some q → ∃ n, st.nodes[dest]? = some (some n) :=
    fun q hq => ⟨_, honestNode_of_guard (hiff.2 (by rw [hq]; rfl))⟩
  simp only [wire, ProofBuilder.restrictTransition]
  rcases hn : st.nodes[dest]? with _ | o
  · have hnone : query = none := by
      cases hq' : query with
      | none => rfl
      | some q =>
        obtain ⟨n, hn'⟩ := hguard q hq'
        rw [hn] at hn'; cases hn'
    rw [hnone]
  rcases o with _ | n
  · have hnone : query = none := by
      cases hq' : query with
      | none => rfl
      | some q =>
        obtain ⟨n, hn'⟩ := hguard q hq'
        rw [hn] at hn'; cases hn'
    rw [hnone]
  · have hh : HonestNode st.nodes dest n := hn
    obtain ⟨q, hqs⟩ : ∃ q, query = some q :=
      Option.isSome_iff_exists.1 (hiff.1 hh.guard)
    subst hqs
    obtain ⟨hl, hx⟩ := hqv q rfl
    obtain ⟨h1, h2⟩ := honest_parts hn
    simp only [AbstractReplicatedLogService.spec, AbstractExecutor.spec,
      AbstractReplicatedLogService.QueryValid, AbstractExecutor.QueryValid] at hl hx
    change ifHonest (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes) dest _
      True at hl
    change ifHonest (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes) dest _
      True at hx
    rw [ifHonest_of_honestNode h1] at hl
    rw [ifHonest_of_honestNode h2] at hx
    obtain ⟨hd, hi⟩ := hl
    obtain ⟨hs, -⟩ := hx
    congr 2
    exact context_congr codec _ q _ ctx hd hi hs

theorem lockstep1_local {C1 C2 : Type} (codec : Codec.Bytes (MessageL LM))
    (dest : NodeID) (ctx : JoinToExample.X2 C1 C2)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    AbstractProtocol2OptionalBroadcast.lockstep1 codec (.local_ dest ctx l) =
      .local_ dest ctx.first (lsLabel codec l) := by
  cases l with
  | message created src msg presigs =>
    simp only [AbstractProtocol2OptionalBroadcast.lockstep1, lsLabel]
    rcases codec.dec msg with _ | (_ | _) <;> rfl
  | interrupt => rfl
  | timeout t => rfl

theorem ltr_honest (wf : Runtime.Message → Bool) (pcall : AbstractReplicatedLogService.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : JState P1 P3 A.Machine A.Result) (dest : NodeID) (ctx : ReplicaAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : JWitness P1 P3)
    (n : JNode A.Machine A.Result) (hn : st.nodes[dest]? = some (some n)) :
    let evt := EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx l :
        EnumeratedNetwork.Transition ReplicaAPI.Context Nonce)
    AbstractProtocol2OptionalBroadcast.transition1 codec
        (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A wf).ctx0 st
        (wire A wf pcall crypto codec st ⟨.local_ dest ctx l, abs⟩) =
      ⟨.local_ dest (ReplicaImplementation.context codec evt
          (stepQuery A wf pcall st dest evt n) ctx).first (lsLabel codec l),
        abs.first⟩ := by
  intro evt
  have hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true :=
    (show HonestNode st.nodes dest n from hn).guard
  simp only [AbstractProtocol2OptionalBroadcast.transition1, wire, hn,
    AbstractProtocol2OptionalBroadcast.wrapTransition, hg,
    and_self, ↓reduceIte]
  rw [lockstep1_local]

theorem xtr_honest (wf : Runtime.Message → Bool) (pcall : AbstractReplicatedLogService.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : JState P1 P3 A.Machine A.Result) (dest : NodeID) (ctx : ReplicaAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : JWitness P1 P3)
    (n : JNode A.Machine A.Result) (hn : st.nodes[dest]? = some (some n)) :
    let evt := EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx l :
        EnumeratedNetwork.Transition ReplicaAPI.Context Nonce)
    ∃ l2, (match l2 with | .timeout _ => True | _ => False) =
        (match l with | .timeout _ => True | _ => False) ∧
      AbstractProtocol2OptionalBroadcast.transition2 codec
        (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A wf).ctx0 st
        (wire A wf pcall crypto codec st ⟨.local_ dest ctx l, abs⟩) =
      ⟨.local_ dest (ReplicaImplementation.context codec evt
          (stepQuery A wf pcall st dest evt n) ctx).second l2, abs.second⟩ := by
  intro evt
  have hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true :=
    (show HonestNode st.nodes dest n from hn).guard
  simp only [AbstractProtocol2OptionalBroadcast.transition2, wire, hn,
    AbstractProtocol2OptionalBroadcast.wrapTransition, hg,
    and_self, ↓reduceIte]
  cases l with
  | message created src msg presigs =>
    simp only [AbstractProtocol2OptionalBroadcast.lockstep2]
    rcases codec.dec msg with _ | (_ | _)
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
  | interrupt => exact ⟨_, rfl, rfl⟩
  | timeout t => exact ⟨_, rfl, rfl⟩

theorem ltr_dishonest (wf : Runtime.Message → Bool) (pcall : AbstractReplicatedLogService.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : JState P1 P3 A.Machine A.Result) (dest : NodeID) (ctx : ReplicaAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : JWitness P1 P3)
    (hn : ∀ n, st.nodes[dest]? ≠ some (some n)) :
    AbstractProtocol2OptionalBroadcast.transition1 codec
        (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A wf).ctx0 st
        (wire A wf pcall crypto codec st ⟨.local_ dest ctx l, abs⟩) =
      ⟨.local_ dest (LSSig P1 LM).ctx0 (lsLabel codec l), abs.first⟩ := by
  have hw : wire A wf pcall crypto codec st ⟨.local_ dest ctx l, abs⟩ =
      ⟨.local_ dest (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce)
        A wf).ctx0 l, abs⟩ := by
    rcases h : st.nodes[dest]? with _ | _ | m
    · simp only [wire, h]
    · simp only [wire, h]
    · exact absurd h (hn m)
  rw [hw]
  simp only [AbstractProtocol2OptionalBroadcast.transition1,
    AbstractProtocol2OptionalBroadcast.wrapTransition]
  split <;> rw [lockstep1_local] <;> rfl

theorem lsLabel_timeout (codec : Codec.Bytes (MessageL LM))
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    (match lsLabel codec l with | .timeout _ => True | _ => False) ↔
      (match l with | .timeout _ => True | _ => False) := by
  cases l with
  | message created src msg presigs =>
    simp only [lsLabel]
    rcases codec.dec msg with _ | (_ | _) <;> simp
  | interrupt => simp [lsLabel]
  | timeout t => simp [lsLabel]

def SameButSnap (c c' : ReplicatedLogServiceAPI.Context) : Prop :=
  c.incoming = c'.incoming ∧ c.readRequest = c'.readRequest ∧
    c.checkRequest = c'.checkRequest

theorem ctx_parts (wf : Runtime.Message → Bool) (pcall : AbstractReplicatedLogService.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : JState P1 P3 A.Machine A.Result) (dest : NodeID) (ctx : ReplicaAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (n : JNode A.Machine A.Result) :
    let evt := EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx l :
        EnumeratedNetwork.Transition ReplicaAPI.Context Nonce)
    let C := ReplicaImplementation.context codec evt
      (stepQuery A wf pcall st dest evt n) ctx
    let run := (match lsLabel codec l with | .message _ _ _ _ => true | _ => false)
    let lst := AbstractProtocol2OptionalBroadcast.state1 st
    let a := AbstractReplicatedLogService.advancedAt pcall lst dest evt ctx.checkRequest
      n.first
    let cmds : List ExecutorAPI.Command := if run then
      (match a with
       | some a => AbstractReplicatedLogService.cmdsOf wf lst.extra.log
           lst.extra.params.issuers n.first.exec a.stepped
       | none => []) else []
    let inst : ExecutorAPI.Install := if run then
      (match a with
       | some a => a.install
       | none => none) else none
    SameButSnap C.first (lsCtxOf ctx) ∧
    C.second.cmds () = cmds ∧ C.second.install () = inst ∧
    C.first.snapshot () = ExecutorAPI.snapshotAfter A
      (AbstractExecutor.concrete st.extra.second.params.dir st.nodes.length dest
        st.extra.second.params.allotment n.second) none cmds := by
  intro evt C run lst a cmds inst
  have hrun : ReplicaAPI.logMessage codec evt = run :=
    logMessage_lsLabel crypto codec dest ctx l
  have hcmds : C.second.cmds () = cmds := by
    show (if ReplicaAPI.logMessage codec evt then _ else []) = _
    rw [hrun]
    rfl
  have hinst : C.second.install () = inst := by
    show (if ReplicaAPI.logMessage codec evt then _ else none) = _
    rw [hrun]
    rfl
  refine ⟨⟨rfl, rfl, rfl⟩, hcmds, hinst, ?_⟩
  show (stepQuery A wf pcall st dest evt n).second.snapshotAfter none
      (if ReplicaAPI.logMessage codec evt then _ else []) = _
  have e1 := hcmds
  simp only [C, context_eq] at e1
  rw [e1]
  simp only [stepQuery, ExecutorImplementation.interfaceHelper,
    AbstractProtocol2OptionalBroadcast.state2,
    AbstractProtocol2OptionalBroadcast.nodes2_length]

theorem snapshotAfter_fold (dir : Runtime.Directory.Indexed) (sz id allot : Nat)
    (xn : AbstractExecutor.Node A.Machine A.Result) (cmds : List ExecutorAPI.Command)
    (lg : SeqNum → Option ViewValue) (I : Nat)
    (init : A.Machine) (e : Nat)
    (hx : XOk A dir.dir lg I init allot e
      (AbstractExecutor.next A dir id allot xn cmds none).mach
      (AbstractExecutor.next A dir id allot xn cmds none).recent)
    (hs : I = dir.size) :
    ExecutorAPI.snapshotAfter A (AbstractExecutor.concrete dir sz id allot xn)
        none cmds =
      ReplicationServiceRestriction.snapOf A.mcodec A.rcodec I allot
        (ReplicationServiceRestriction.fold A dir.dir lg I init e) := by
  rw [← snapOf_executor A _ _ _ _ _ _ _ _ hx]
  obtain ⟨-, hdir, hNA, -⟩ := next_any_size A dir sz id allot xn cmds none
  simp only [ExecutorAPI.snapshotAfter]
  rw [← hNA, hdir, ← hs]
  rfl

theorem lsnode_get {Machine Result : Type} {nodes : List (Option (JNode Machine Result))}
    {i : Nat} {n : JNode Machine Result} (hn : nodes[i]? = some (some n))
    (h : ((AbstractProtocol2OptionalBroadcast.nodes1 nodes)[i]!).isSome = true) :
    (AbstractProtocol2OptionalBroadcast.nodes1 nodes)[i]!.get h = n.first := by
  have e := honestNode_iff_getElem!.1 (honest_parts hn).1
  simp only [e, Option.get_some]

theorem ls_advancedAt_ok {Private : Type}
    (pcall : AbstractReplicatedLogService.PrivateCall Private)
    (st : AbstractReplicatedLogService.State Private) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) (n : AbstractReplicatedLogService.Node)
    (a : AbstractReplicatedLogService.Advance)
    (h : AbstractReplicatedLogService.advancedAt pcall st id evt chk n = some a) :
    AbstractReplicatedLogService.AdvanceOk st n a := by
  unfold AbstractReplicatedLogService.advancedAt at h
  rcases evt with _ | _ | ⟨m, s⟩
  · cases h
  · cases h
  · simp only at h
    rcases hp : pcall.advance st.extra.priv id (.message m s) chk with _ | b
    · rw [hp] at h; cases h
    · rw [hp] at h
      simp only at h
      split at h
      · next hok => cases h; exact hok
      · cases h

theorem ls_positions {Private : Type}
    (pcall : AbstractReplicatedLogService.PrivateCall Private)
    (st : AbstractReplicatedLogService.State Private) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) (n : AbstractReplicatedLogService.Node)
    (hlg : ∀ k : Nat, k < n.exec → Dafny.IMap.Mem st.extra.log k) :
    let a := AbstractReplicatedLogService.advancedAt pcall st id evt chk n
    let s := AbstractReplicatedLogService.steppedOf a n
    let inst := a.bind (·.install)
    n.exec ≤ s ∧ s ≤ AbstractReplicatedLogService.reachOf a n ∧
    (∀ k : Nat, k < s → Dafny.IMap.Mem st.extra.log k) ∧
    (∀ k : Nat, k < AbstractReplicatedLogService.reachOf a n →
      Dafny.IMap.Mem st.extra.log k) ∧
    (∀ c, inst = some c → s < c.1 ∧ c ∈ st.extra.checkpoints) ∧
    AbstractReplicatedLogService.reachOf a n = instReach s inst := by
  intro a s inst
  rcases ha : AbstractReplicatedLogService.advancedAt pcall st id evt chk n with _ | b
  · have e1 : s = n.exec := by simp only [s, a, ha, AbstractReplicatedLogService.steppedOf]
    have e2 : AbstractReplicatedLogService.reachOf a n = n.exec := by
      simp only [a, ha, AbstractReplicatedLogService.reachOf]
    have e3 : inst = none := by simp only [inst, a, ha, Option.bind_none]
    rw [e1, e2, e3]
    exact ⟨le_refl _, le_refl _, hlg, hlg, (fun c h => by cases h), rfl⟩
  · obtain ⟨h1, h2, h3⟩ := ls_advancedAt_ok pcall st id evt chk n b ha
    have e1 : s = b.stepped := by simp only [s, a, ha, AbstractReplicatedLogService.steppedOf]
    have e2 : AbstractReplicatedLogService.reachOf a n = b.reach := by
      simp only [a, ha, AbstractReplicatedLogService.reachOf]
    have e3 : inst = b.install := by simp only [inst, a, ha, Option.bind_some]
    rw [e1, e2, e3]
    refine ⟨h1, ?_, h2, ?_, fun c hc => ⟨(h3 c hc).1, (h3 c hc).2.1⟩, ?_⟩
    · unfold AbstractReplicatedLogService.Advance.reach
      rcases hi : b.install with _ | c
      · exact le_refl _
      · exact le_of_lt (h3 c hi).1
    · unfold AbstractReplicatedLogService.Advance.reach
      rcases hi : b.install with _ | c
      · exact h2
      · exact (h3 c hi).2.2
    · unfold AbstractReplicatedLogService.Advance.reach
      rcases b.install with _ | c <;> rfl

theorem ls_advancedAt_none {Private : Type}
    (pcall : AbstractReplicatedLogService.PrivateCall Private)
    (st : AbstractReplicatedLogService.State Private) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) (n : AbstractReplicatedLogService.Node)
    (h : ∀ m s, evt ≠ .message m s) :
    AbstractReplicatedLogService.advancedAt pcall st id evt chk n = none := by
  unfold AbstractReplicatedLogService.advancedAt
  rcases evt with _ | _ | ⟨m, s⟩
  · rfl
  · rfl
  · exact absurd rfl (h m s)

theorem ls_adv_label {C C' : Type} (pcall : AbstractReplicatedLogService.PrivateCall P1)
    (lst : AbstractReplicatedLogService.State P1) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (dest : NodeID) (c : C) (c' : C')
    (l : EnumeratedNetwork.LocalTransition Nonce) (chk : ReplicatedLogServiceAPI.CheckQ)
    (node : AbstractReplicatedLogService.Node) :
    AbstractReplicatedLogService.advancedAt pcall lst dest
        (EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ dest c (lsLabel codec l))) chk node =
      if (match lsLabel codec l with | .message _ _ _ _ => true | _ => false) then
        AbstractReplicatedLogService.advancedAt pcall lst dest
          (EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ dest c' l)) chk node
      else none := by
  cases hr : (match lsLabel codec l with | .message _ _ _ _ => true | _ => false)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply ls_advancedAt_none
    intro m s h
    have hl : lsLabel codec l = .interrupt ∨ ∃ t, lsLabel codec l = .timeout t := by
      cases l with
      | message created src msg presigs =>
        left
        revert hr
        simp only [lsLabel]
        rcases codec.dec msg with _ | (_ | _) <;> intro hr <;> first | rfl | cases hr
      | interrupt => left; rfl
      | timeout t => right; exact ⟨t, rfl⟩
    rcases hl with hl | ⟨t, hl⟩ <;> rw [hl] at h <;> cases h
  · simp only [↓reduceIte]
    rw [lsLabel_event crypto codec dest c c' l hr]

theorem step_honest (pcall : AbstractReplicatedLogService.PrivateCall P1) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result)
    (dest : NodeID) (ctx : ReplicaAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : JWitness P1 P3)
    (n : JNode A.Machine A.Result) (hn : st.nodes[dest]? = some (some n))
    (hI : Invar A st)
    (hcod : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    let evt := EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx l :
        EnumeratedNetwork.Transition ReplicaAPI.Context Nonce)
    let C := ReplicaImplementation.context codec evt
      (stepQuery A (wf A.opcodec) pcall st dest evt n) ctx
    let lst := AbstractProtocol2OptionalBroadcast.state1 st
    let ltr : AbstractReplicatedLogService.Transition P1 Nonce :=
      ⟨.local_ dest C.first (lsLabel codec l), abs.first⟩
    let lg' := AbstractReplicatedLogService.nextLog lst ltr
    let cps' := AbstractReplicatedLogService.nextCheckpoints (wf A.opcodec) pcall crypto
      lst ltr
    let xp := st.extra.second.params
    let I := st.extra.first.params.issuers
    let ln' := AbstractReplicatedLogService.nextNodeLocal (wf A.opcodec) pcall crypto
      lst ltr n.first
    let xn' : AbstractExecutor.Node A.Machine A.Result :=
      if (match l with | .timeout _ => True | _ => False) then n.second
      else AbstractExecutor.next A xp.dir dest xp.allotment n.second (C.second.cmds ())
        (C.second.install ())
    st.extra.first.checkpoints ⊆ cps' ∧
    CastsOk A xp.dir.dir lg' cps' I xp.init xp.allotment ∧
    CoreOk A xp.dir.dir lg' I xp.init xp.allotment dest ln' xn' := by
  intro evt C lst ltr lg' cps' xp I ln' xn'
  obtain ⟨hsz, hcasts, hcore, -, -⟩ := hI
  have hh : HonestNode st.nodes dest n := hn
  obtain ⟨hIs, -⟩ := hsz dest n hh
  have hc := hcore dest n hh
  obtain ⟨-, hcmds, hinst, hsnap⟩ :=
    ctx_parts A (wf A.opcodec) pcall crypto codec st dest ctx l n
  have hext : LogExtends st.extra.first.log lg' := (nextLog_facts lst ltr).1
  have hcasts' : CastsOk A xp.dir.dir lg' st.extra.first.checkpoints I xp.init
      xp.allotment := castsOk_extend A _ _ _ _ _ _ _ hcasts hext
  have hNC : cps' = (match AbstractReplicatedLogService.cast_ (wf A.opcodec) pcall
      crypto lst ltr with
       | some cv => st.extra.first.checkpoints ∪ {cv}
       | none => st.extra.first.checkpoints) := rfl
  have hcastsOf : (∀ cv, AbstractReplicatedLogService.cast_ (wf A.opcodec) pcall crypto
      lst ltr = some cv → CastOk A xp.dir.dir lg' I xp.init xp.allotment cv) →
      st.extra.first.checkpoints ⊆ cps' ∧
      CastsOk A xp.dir.dir lg' cps' I xp.init xp.allotment := by
    intro hnew
    rw [hNC]
    revert hnew
    cases AbstractReplicatedLogService.cast_ (wf A.opcodec) pcall crypto lst ltr with
    | none => intro _; exact ⟨subset_refl _, hcasts'⟩
    | some cv =>
      intro hnew
      refine ⟨Set.subset_union_left, ?_⟩
      intro c hc
      rcases hc with hc | hc
      · exact hcasts' c hc
      · rw [Set.mem_singleton_iff.mp hc]; exact hnew cv rfl
  have hget : ∀ h, lst.nodes[dest]!.get h = n.first := fun h => lsnode_get hn h
  have hlg : ∀ k : Nat, k < n.first.exec → Dafny.IMap.Mem lst.extra.log k :=
    hc.2.2.2.1
  by_cases hT : (match l with | .timeout _ => True | _ => False)
  ·
    have hlT : (match lsLabel codec l with | .timeout _ => True | _ => False) :=
      (lsLabel_timeout codec l).2 hT
    have hv' : ln' = n.first :=
      nextNodeLocal_timeout (wf A.opcodec) pcall crypto lst dest C.first _ abs.first
        n.first hlT
    have hx' : xn' = n.second := by simp only [xn', hT, ↓reduceIte]
    obtain ⟨hsub, hcs⟩ := hcastsOf (fun cv h =>
      ((cast_some _ _ _ _ _ _ _ _ cv h).1 hlT).elim)
    refine ⟨hsub, hcs, ?_⟩
    rw [hv', hx']
    exact coreOk_extend A _ _ _ _ _ _ _ _ _ hc hext
  · have hlT : ¬ (match lsLabel codec l with | .timeout _ => True | _ => False) :=
      fun h => hT ((lsLabel_timeout codec l).1 h)
    set evtL := EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ dest C.first (lsLabel codec l)) with hevtL
    obtain ⟨hp1, -, hp3, -, hp5, hp6⟩ :=
      ls_positions pcall lst dest evtL ctx.checkRequest n.first hlg
    have hrel := ls_adv_label pcall lst crypto codec dest C.first ctx l ctx.checkRequest
      n.first
    rw [← hevtL] at hrel
    set aL := AbstractReplicatedLogService.advancedAt pcall lst dest evtL
      ctx.checkRequest n.first with haL
    set s := AbstractReplicatedLogService.steppedOf aL n.first with hs
    set inst := aL.bind (·.install) with hinstL
    have hci : C.second.cmds () = AbstractReplicatedLogService.cmdsOf (wf A.opcodec)
        lst.extra.log I n.first.exec s ∧ C.second.install () = inst := by
      rw [hcmds, hinst]
      cases hr : (match lsLabel codec l with | .message _ _ _ _ => true | _ => false)
      · have haN : aL = none := by rw [hrel, hr]; rfl
        have hsN : s = n.first.exec := by rw [hs, haN]; rfl
        have hiN : inst = none := by rw [hinstL, haN]; rfl
        rw [hsN, hiN, AbstractReplicatedLogService.cmdsOf_nil _ _ _ _ _ (le_refl _)]
        exact ⟨rfl, rfl⟩
      · have haT : aL = AbstractReplicatedLogService.advancedAt pcall lst dest evt
            ctx.checkRequest n.first := by rw [hrel, hr]; rfl
        rw [hs, hinstL, haT]
        rcases AbstractReplicatedLogService.advancedAt pcall lst dest evt
            ctx.checkRequest n.first with _ | a
        · exact ⟨(AbstractReplicatedLogService.cmdsOf_nil _ _ _ _ _ (le_refl _)).symm, rfl⟩
        · exact ⟨rfl, rfl⟩
    have hxn : xn' = AbstractExecutor.next A xp.dir dest xp.allotment n.second
        (AbstractReplicatedLogService.cmdsOf (wf A.opcodec) lst.extra.log I
          n.first.exec s) inst := by
      simp only [xn', hT, ↓reduceIte]
      rw [hci.1, hci.2]
    obtain ⟨E1, E2, E3, -⟩ := exec_step A xp.dir st.extra.first.log
      st.extra.first.checkpoints I xp.init xp.allotment dest n.first n.second s inst
      hcod hcasts hc hp1 hp3 hp5
    have hln' : ln'.exec = instReach s inst := by
      rw [← hp6]
      exact nextNodeLocal_exec (wf A.opcodec) pcall crypto lst dest C.first
        (lsLabel codec l) abs.first n.first hlT
    have hnew : ∀ cv, AbstractReplicatedLogService.cast_ (wf A.opcodec) pcall crypto
        lst ltr = some cv → CastOk A xp.dir.dir lg' I xp.init xp.allotment cv := by
      intro cv h
      obtain ⟨-, hd', -, hcv⟩ := cast_some _ _ _ _ _ _ _ _ cv h
      rw [hget hd'.2] at hcv
      have hcv' : cv = (s, AbstractReplicatedLogService.counterList
          (AbstractReplicatedLogService.frontierAt (wf A.opcodec) lst s) I,
          C.first.snapshot ()) := hcv
      subst hcv'
      have hf : fold A xp.dir.dir lg' I xp.init s = fold A xp.dir.dir lst.extra.log I
          xp.init s := fold_extend A _ _ _ _ _ _ hext hp3
      refine ⟨fun k hk => (hext k (hp3 k hk)).1, ?_, ?_⟩
      · show AbstractReplicatedLogService.counterList _ I = countersOf I _
        rw [hf]
        unfold AbstractReplicatedLogService.counterList countersOf
        congr 1
        funext i
        rw [fold_size, ite_eq_left i.isLt]
        exact tally_counts A xp.dir.dir lst.extra.log I xp.init s i.val i.isLt
      · show C.first.snapshot () = _
        rw [hsnap, hf, ← hcmds, hci.1]
        exact snapshotAfter_fold A _ _ _ _ _ _ _ _ _ _ E3 hIs
    obtain ⟨hsub, hcs⟩ := hcastsOf hnew
    refine ⟨hsub, hcs, ?_⟩
    refine coreOk_extend A _ _ _ _ _ _ _ _ _ ⟨hc.1, ?_, ?_⟩ hext
    · rw [hln', hxn]; exact E2
    · rw [hln', hxn]; exact E1

theorem slotReqs_eq (lg : SeqNum → Option ViewValue) (a b : Nat) :
    slotReqs lg a b = if b ≤ a then [] else slotOf lg a ++ slotReqs lg (a + 1) b := by
  rw [slotReqs]

theorem fold_succ_slotOf (dir : Runtime.Directory) (lg : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (a : Nat) :
    fold A dir lg size init (a + 1) =
      (slotOf lg a).foldl (ReplicaAPI.applyCV A dir size) (fold A dir lg size init a) := by
  rw [fold_step]
  unfold slotOf
  by_cases h : Dafny.IMap.Mem lg a
  · rw [dite_of_pos h, dite_of_pos h]
    unfold applyValue
    generalize Dafny.IMap.get lg a h = v
    cases v <;> rfl
  · rw [dite_of_neg h, dite_of_neg h]; rfl

theorem fold_slotReqs (dir : Runtime.Directory) (lg : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) : ∀ (d a : Nat),
    fold A dir lg size init (a + d) =
      (slotReqs lg a (a + d)).foldl (ReplicaAPI.applyCV A dir size) (fold A dir lg size init a)
  | 0, a => by rw [slotReqs_eq, ite_of_pos (by omega)]; rfl
  | d + 1, a => by
    rw [slotReqs_eq, ite_of_neg (by omega), List.foldl_append, ← fold_succ_slotOf,
      show a + (d + 1) = (a + 1) + d by omega]
    exact fold_slotReqs dir lg size init d (a + 1)

theorem slotReqs_sub_d (lg : SeqNum → Option ViewValue) : ∀ (d a : Nat)
    (cv : ClientValueCodec.ClientValue), cv ∈ slotReqs lg a (a + d) →
    cv ∈ reqsOfLog lg
  | 0, a, cv, h => by rw [slotReqs_eq, ite_of_pos (by omega)] at h; cases h
  | d + 1, a, cv, h => by
    rw [slotReqs_eq, ite_of_neg (by omega), List.mem_append] at h
    rcases h with h | h
    · exact ⟨a, h⟩
    · rw [show a + (d + 1) = (a + 1) + d by omega] at h
      exact slotReqs_sub_d lg d (a + 1) cv h

theorem slotReqs_sub (lg : SeqNum → Option ViewValue) (a b : Nat)
    (cv : ClientValueCodec.ClientValue) (h : cv ∈ slotReqs lg a b) :
    cv ∈ reqsOfLog lg := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    exact slotReqs_sub_d lg d a cv h
  · rw [slotReqs_eq, ite_of_pos (by omega)] at h; cases h

theorem slotOf_extend (lg lg' : SeqNum → Option ViewValue) (h : LogExtends lg lg')
    (n : Nat) (hm : Dafny.IMap.Mem lg n) : slotOf lg' n = slotOf lg n := by
  obtain ⟨hm', he⟩ := h n hm
  unfold slotOf
  rw [dite_of_pos hm', dite_of_pos hm, he]

theorem slotOf_not_mem (lg : SeqNum → Option ViewValue) (n : Nat)
    (h : ¬ Dafny.IMap.Mem lg n) : slotOf lg n = [] := by
  unfold slotOf; rw [dite_of_neg h]

theorem reqsOfLog_mono (lg lg' : SeqNum → Option ViewValue) (h : LogExtends lg lg') :
    reqsOfLog lg ⊆ reqsOfLog lg' := by
  rintro cv ⟨n, hn⟩
  by_cases hm : Dafny.IMap.Mem lg n
  · exact ⟨n, by rw [slotOf_extend lg lg' h n hm]; exact hn⟩
  · rw [slotOf_not_mem lg n hm] at hn; cases hn

theorem reqsOfLog_step {P : Type} (st : AbstractReplicatedLogService.State P)
    (tr : AbstractReplicatedLogService.Transition P Nonce) :
    reqsOfLog (AbstractReplicatedLogService.nextLog st tr) ⊆
      reqsOfLog st.extra.log ∪
        reqsOf (AbstractReplicatedLogService.nextVouchedVals st tr) := by
  obtain ⟨hext, hauth, -⟩ := nextLog_facts st tr
  rintro cv ⟨n, hn⟩
  by_cases hm : Dafny.IMap.Mem st.extra.log n
  · left; exact ⟨n, by rw [← slotOf_extend _ _ hext n hm]; exact hn⟩
  · right
    unfold slotOf at hn
    split at hn
    · next hm' =>
      split at hn
      · next x hx =>
        have hs : (Dafny.IMap.get (AbstractReplicatedLogService.nextLog st tr) n
            hm').isSome = true := by rw [hx]; rfl
        have hg : (Dafny.IMap.get (AbstractReplicatedLogService.nextLog st tr) n
            hm').get hs = x := by simp only [hx, Option.get_some]
        exact hauth n hm' hm hs cv (by rw [hg]; exact hn)
      · cases hn
    · cases hn

theorem mapM_some_mem' {α β : Type} (u : α → Option β) :
    ∀ (ps : List α) (vs : List β), ps.mapM u = some vs →
      ∀ w ∈ vs, ∃ q ∈ ps, u q = some w := by
  intro ps
  induction ps with
  | nil => intro vs h; simp at h; subst h; simp
  | cons p ps ih =>
    intro vs h w hw
    simp only [List.mapM_cons] at h
    rcases hp : u p with _ | a
    · simp [hp] at h
    rcases hps : ps.mapM u with _ | bs
    · simp [hp, hps] at h
    have h' : a :: bs = vs := by simpa [hp, hps] using h
    subst h'
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨p, List.mem_cons_self .., hp⟩
    · obtain ⟨q, hq, hu⟩ := ih bs hps w hw
      exact ⟨q, List.mem_cons_of_mem _ hq, hu⟩

theorem mapM_exists {α β γ : Type} (u : α → Option β) (g : γ → β) :
    ∀ (cs : List γ), (∀ c ∈ cs, ∃ a, u a = some (g c)) →
      ∃ as : List α, as.mapM u = some (cs.map g) := by
  intro cs
  induction cs with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons c cs ih =>
    intro h
    obtain ⟨a, ha⟩ := h c List.mem_cons_self
    obtain ⟨as, has⟩ := ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    exact ⟨a :: as, by simp [List.mapM_cons, ha, has]⟩

theorem batchCheck_canon (chk : ReplicatedLogServiceAPI.CheckQ)
    (hc : CanonCheck chk) (P : ProtocolDefinitions.ViewProof)
    (x : ProtocolDefinitions.Value)
    (h : AbstractReplicatedLogService.batchCheck chk P = some x) :
    Canon x ∧ ∀ cv ∈ ClientValueCodec.decodeBatch x,
      ∃ p, chk p () = some (ClientValueCodec.encode cv) := by
  unfold AbstractReplicatedLogService.batchCheck at h
  by_cases hb : ClientValueCodec.isBatch P = true
  · rw [ite_eq_left hb] at h
    rcases hmu : (ClientValueCodec.unpackList P).mapM (fun q => chk q ()) with
      _ | vs
    · simp [hmu] at h
    rw [hmu] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have hvs := mapM_some_mem' _ _ _ hmu
    have hcan : vs.map (fun v => ClientValueCodec.encode (ClientValueCodec.decode v)) =
        vs := by
      conv_rhs => rw [← List.map_id vs]
      apply List.map_congr_left
      intro v hv
      obtain ⟨q, -, hq⟩ := hvs v hv
      exact hc q v hq
    refine ⟨?_, fun cv hcv => ?_⟩
    · unfold Canon
      have hb' : ClientValueCodec.isBatch (ClientValueCodec.encodeBatch vs) = true :=
        ClientValueCodec.isBatch_packList vs
      rw [ite_eq_left hb', ClientValueCodec.decodeBatch_encodeBatch, List.map_map]
      exact congrArg ClientValueCodec.encodeBatch hcan
    · rw [ClientValueCodec.decodeBatch_encodeBatch] at hcv
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hcv
      obtain ⟨q, -, hq⟩ := hvs v hv
      exact ⟨q, by rw [hc q v hq]; exact hq⟩
  · rw [ite_eq_right hb] at h
    have e := hc P x h
    have hnb : ClientValueCodec.isBatch x = false := by
      rw [← e]; exact ClientValueCodec.isBatch_encode _
    refine ⟨?_, fun cv hcv => ?_⟩
    · unfold Canon
      rw [ite_eq_right (by simp [hnb]), e]
    · rw [ClientValueCodec.decodeBatch_of_not _ hnb, List.mem_singleton] at hcv
      subst hcv
      exact ⟨P, by rw [e]; exact h⟩

theorem batchCheck_rebuild (chk : ReplicatedLogServiceAPI.CheckQ)
    (hnb : ∀ p v, chk p () = some v → ClientValueCodec.isBatch p = false)
    (x : ProtocolDefinitions.Value) (hx : Canon x)
    (hr : ∀ cv ∈ ClientValueCodec.decodeBatch x,
      ∃ p, chk p () = some (ClientValueCodec.encode cv)) :
    ∃ P, AbstractReplicatedLogService.batchCheck chk P = some x := by
  unfold Canon at hx
  by_cases hb : ClientValueCodec.isBatch x = true
  · rw [ite_eq_left hb] at hx
    obtain ⟨ps, hps⟩ := mapM_exists (fun q => chk q ()) ClientValueCodec.encode
      (ClientValueCodec.decodeBatch x) hr
    refine ⟨ClientValueCodec.packList ps, ?_⟩
    unfold AbstractReplicatedLogService.batchCheck
    rw [ite_eq_left (ClientValueCodec.isBatch_packList ps), ClientValueCodec.unpackList_packList,
      hps]
    exact congrArg some hx
  · rw [ite_eq_right hb] at hx
    have hnb' : ClientValueCodec.isBatch x = false := by simpa using hb
    obtain ⟨p, hp⟩ := hr (ClientValueCodec.decode x) (by
      rw [ClientValueCodec.decodeBatch_of_not _ hnb']; exact List.mem_singleton_self _)
    rw [hx] at hp
    refine ⟨p, ?_⟩
    unfold AbstractReplicatedLogService.batchCheck
    rw [ite_eq_right (by simp [hnb p x hp])]
    exact hp

theorem vouchedVals_step {P : Type} (st : AbstractReplicatedLogService.State P)
    (tr : AbstractReplicatedLogService.Transition P Nonce)
    (hI : ∀ x ∈ st.extra.vouchedVals, Canon x)
    (hc : ∀ d ctx l, tr.base = .local_ d ctx l →
      (∃ n, HonestNode st.nodes d n) → CanonCheck ctx.checkRequest) :
    (∀ x ∈ AbstractReplicatedLogService.nextVouchedVals st tr, Canon x) ∧
    reqsOf (AbstractReplicatedLogService.nextVouchedVals st tr) ⊆
      reqsOf st.extra.vouchedVals ∪ checkedReqsAt st tr := by
  have key : ∀ x ∈ AbstractReplicatedLogService.nextVouchedVals st tr,
      x ∈ st.extra.vouchedVals ∨
        (Canon x ∧ ∀ cv ∈ ClientValueCodec.decodeBatch x, cv ∈ checkedReqsAt st tr) := by
    intro x hx
    unfold AbstractReplicatedLogService.nextVouchedVals at hx
    split at hx
    · next hs =>
      rcases hs hx with h | h
      · exact Or.inl h
      · right
        rcases tr with ⟨base, abs⟩
        rcases base with g | ⟨d, ctx, l⟩
        · simp [AbstractReplicatedLogService.checkedValsAt] at h
        · simp only [AbstractReplicatedLogService.checkedValsAt] at h
          split_ifs at h with hh
          · obtain ⟨P', hP⟩ := h
            obtain ⟨c1, c2⟩ := batchCheck_canon _ (hc d ctx l rfl hh) P' x hP
            refine ⟨c1, fun cv hcv => ?_⟩
            simp only [checkedReqsAt, ite_eq_left hh]
            exact c2 cv hcv
          · exact absurd h (Set.notMem_empty x)
    · exact Or.inl hx
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases key x hx with h | h
    · exact hI x h
    · exact h.1
  · rintro cv ⟨x, hx, hcv⟩
    rcases key x hx with h | h
    · exact Or.inl ⟨x, h, hcv⟩
    · exact Or.inr (h.2 cv hcv)

theorem logBounded_step {P : Type} (st : AbstractReplicatedLogService.State P)
    (tr : AbstractReplicatedLogService.Transition P Nonce)
    (hb : LogBounded st.extra.log) :
    LogBounded (AbstractReplicatedLogService.nextLog st tr) := by
  obtain ⟨-, -, huniq⟩ := nextLog_facts st tr
  obtain ⟨b, hbb⟩ := hb
  by_cases hex : ∃ k, Dafny.IMap.Mem (AbstractReplicatedLogService.nextLog st tr) k ∧
      ¬ Dafny.IMap.Mem st.extra.log k
  · obtain ⟨k, hk1, hk2⟩ := hex
    refine ⟨max b (k + 1), fun n hn => ?_⟩
    by_cases ho : Dafny.IMap.Mem st.extra.log n
    · exact lt_max_of_lt_left (hbb n ho)
    · rw [huniq n k ⟨hn, ho, hk1, hk2⟩]
      exact lt_max_of_lt_right (Nat.lt_succ_self k)
  · refine ⟨b, fun n hn => ?_⟩
    by_cases ho : Dafny.IMap.Mem st.extra.log n
    · exact hbb n ho
    · exact absurd ⟨n, hn, ho⟩ hex

theorem contig_mono (lg lg' : SeqNum → Option ViewValue) (h1 : LogBounded lg)
    (h2 : LogBounded lg') (h3 : LogExtends lg lg') : contig lg ≤ contig lg' := by
  have hca := contig_is _ h1
  have hcb := contig_is _ h2
  by_contra hc
  exact hcb.1 (h3 _ (hca.2 _ (by omega))).1

theorem fold_contig_step (dir : Runtime.Directory) (lg lg' : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (h1 : LogBounded lg) (h2 : LogBounded lg')
    (h3 : LogExtends lg lg') :
    (slotReqs lg' (contig lg) (contig lg')).foldl (ReplicaAPI.applyCV A dir size)
        (fold A dir lg size init (contig lg)) =
      fold A dir lg' size init (contig lg') := by
  have hca := contig_is _ h1
  have hab := contig_mono lg lg' h1 h2 h3
  rw [← fold_extend A dir lg lg' size init (contig lg) h3 hca.2]
  obtain ⟨d, hd⟩ : ∃ d, contig lg' = contig lg + d := ⟨contig lg' - contig lg, by omega⟩
  rw [hd]
  exact (fold_slotReqs A dir lg' size init d (contig lg)).symm

theorem advanceOf_honest (wf : Runtime.Message → Bool)
    (pcall : AbstractReplicatedLogService.PrivateCall P1)
    (st : JState P1 P3 A.Machine A.Result) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) (n : JNode A.Machine A.Result)
    (hn : st.nodes[id]? = some (some n)) :
    let lst := AbstractProtocol2OptionalBroadcast.state1 st
    advanceOf wf pcall st id evt chk =
      (AbstractReplicatedLogService.advancedAt pcall lst id evt chk n.first).map
        (fun a => { stepped := AbstractReplicatedLogService.frontierAt wf lst a.stepped,
                    reach := AbstractReplicatedLogService.frontierAt wf lst a.reach }) := by
  simp only [advanceOf, hn]

theorem frontierAt_fold (st : JState P1 P3 A.Machine A.Result) (e : SeqNum) (i : Nat)
    (hi : i < st.extra.first.params.issuers) :
    AbstractReplicatedLogService.frontierAt (wf A.opcodec)
        (AbstractProtocol2OptionalBroadcast.state1 st) e i =
      ((fold A st.extra.second.params.dir.dir st.extra.first.log
        st.extra.first.params.issuers st.extra.second.params.init e).done[i]!).length :=
  tally_counts A _ _ _ _ e i hi

theorem advance_ok (pcall : AbstractReplicatedLogService.PrivateCall P1)
    (st : JState P1 P3 A.Machine A.Result) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) (n : JNode A.Machine A.Result)
    (hI : Invar A st) (a : AbstractReplicatedLogService.Advance)
    (ha : AbstractReplicatedLogService.advancedAt pcall
      (AbstractProtocol2OptionalBroadcast.state1 st) id evt chk n.first = some a) :
    let lst := AbstractProtocol2OptionalBroadcast.state1 st
    AdvanceOk (absSt A st) (ofLS A st n.first)
      { stepped := AbstractReplicatedLogService.frontierAt (wf A.opcodec) lst a.stepped,
        reach := AbstractReplicatedLogService.frontierAt (wf A.opcodec) lst a.reach } := by
  intro lst
  obtain ⟨h1, h2, h3⟩ := ls_advancedAt_ok pcall lst id evt chk n.first a ha
  obtain ⟨-, -, -, hlb, -⟩ := hI
  have hsr : a.stepped ≤ a.reach := by
    unfold AbstractReplicatedLogService.Advance.reach
    rcases hi : a.install with _ | c
    · exact le_refl _
    · exact le_of_lt (h3 c hi).1
  have hrd : ∀ k : Nat, k < a.reach → Dafny.IMap.Mem st.extra.first.log k := by
    unfold AbstractReplicatedLogService.Advance.reach
    rcases hi : a.install with _ | c
    · exact h2
    · exact (h3 c hi).2.2
  have hca := contig_is _ hlb
  have hrc : a.reach ≤ contig st.extra.first.log := by
    by_contra h
    exact hca.1 (hrd _ (Nat.lt_of_not_le h))
  intro i hi
  have hi' : i < st.extra.first.params.issuers := hi
  show AbstractReplicatedLogService.frontierAt (wf A.opcodec) lst n.first.exec i ≤
      AbstractReplicatedLogService.frontierAt (wf A.opcodec) lst a.stepped i ∧
    AbstractReplicatedLogService.frontierAt (wf A.opcodec) lst a.stepped i ≤
      AbstractReplicatedLogService.frontierAt (wf A.opcodec) lst a.reach i ∧
    AbstractReplicatedLogService.frontierAt (wf A.opcodec) lst a.reach i ≤
      ((fold A st.extra.second.params.dir.dir st.extra.first.log
        st.extra.first.params.issuers st.extra.second.params.init
        (contig st.extra.first.log)).done[i]!).length
  rw [frontierAt_fold A st _ i hi', frontierAt_fold A st _ i hi',
    frontierAt_fold A st _ i hi']
  exact ⟨((fold_monotone A _ _ _ _ _ _ h1).2.2 i hi').1,
    ((fold_monotone A _ _ _ _ _ _ hsr).2.2 i hi').1,
    ((fold_monotone A _ _ _ _ _ _ hrc).2.2 i hi').1⟩

theorem advancedAt_honest (pcall0 : ChildPC P1 LM) (codec : Codec.Bytes (MessageL LM))
    (st : JState P1 P3 A.Machine A.Result) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) (n : JNode A.Machine A.Result)
    (hn : st.nodes[id]? = some (some n)) (hI : Invar A st) :
    advancedAt codec (interpretPrivateCall A pcall0 codec) (absSt A st) id evt chk
        (ofLS A st n.first) =
      if ReplicaAPI.logMessage codec evt then
        advanceOf (wf A.opcodec) (lsCall pcall0 codec) st id evt chk
      else none := by
  unfold advancedAt
  split
  · show (match advanceOf (wf A.opcodec) (lsCall pcall0 codec) st id evt chk with
      | some a => if AdvanceOk (absSt A st) (ofLS A st n.first) a then some a else none
      | none => none) = _
    rw [advanceOf_honest A (wf A.opcodec) (lsCall pcall0 codec) st id evt chk n hn]
    rcases ha : AbstractReplicatedLogService.advancedAt (lsCall pcall0 codec)
        (AbstractProtocol2OptionalBroadcast.state1 st) id evt chk n.first with _ | a
    · rfl
    · simp only [Option.map_some]
      rw [ite_of_pos (advance_ok A (lsCall pcall0 codec) st id evt chk n hI a ha)]
  · rfl

theorem next_view {P P' : Type} (st1 : AbstractReplicatedLogService.State P)
    (st2 : AbstractReplicatedLogService.State P')
    (d : NodeID) (c1 c2 : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (a1 : AbstractReplicatedLogService.ExtraTransition P)
    (a2 : AbstractReplicatedLogService.ExtraTransition P')
    (hv : st1.extra.vouched = st2.extra.vouched)
    (hh : (∃ n, HonestNode st1.nodes d n) ↔ (∃ n, HonestNode st2.nodes d n))
    (hc : (∃ n, HonestNode st1.nodes d n) → c1.checkRequest = c2.checkRequest)
    (hav : a1.vouched = a2.vouched) :
    AbstractReplicatedLogService.nextVouched st1 ⟨.local_ d c1 l, a1⟩ =
      AbstractReplicatedLogService.nextVouched st2 ⟨.local_ d c2 l, a2⟩ ∧
    checkedReqsAt st1 ⟨.local_ d c1 l, a1⟩ = checkedReqsAt st2 ⟨.local_ d c2 l, a2⟩ := by
  have hCA : AbstractReplicatedLogService.checkedAt st1 ⟨.local_ d c1 l, a1⟩ =
      AbstractReplicatedLogService.checkedAt st2 ⟨.local_ d c2 l, a2⟩ := by
    simp only [AbstractReplicatedLogService.checkedAt]
    by_cases h : ∃ n, HonestNode st1.nodes d n
    · rw [ite_of_pos h, ite_of_pos (hh.1 h), hc h]
    · rw [ite_of_neg h, ite_of_neg (fun h' => h (hh.2 h'))]
  refine ⟨?_, ?_⟩
  · unfold AbstractReplicatedLogService.nextVouched
    rw [hCA]
    show (if a1.vouched ⊆ _ then _ else _) = (if a2.vouched ⊆ _ then _ else _)
    rw [hav, hv]
  · simp only [checkedReqsAt]
    by_cases h : ∃ n, HonestNode st1.nodes d n
    · rw [ite_of_pos h, ite_of_pos (hh.1 h), hc h]
    · rw [ite_of_neg h, ite_of_neg (fun h' => h (hh.2 h'))]

theorem lsState_absSt_honest (st : JState P1 P3 A.Machine A.Result)
    (d : NodeID) : (∃ n, HonestNode (AbstractProtocol2OptionalBroadcast.state1 st).nodes d n) ↔
      (∃ n, HonestNode (lsState (absSt A st)).nodes d n) := by
  have e1 : (∃ n, HonestNode (AbstractProtocol2OptionalBroadcast.state1 st).nodes d n) ↔
      ∃ n, HonestNode st.nodes d n := by
    constructor
    · rintro ⟨a, ha⟩
      have ha' : (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes)[d]? = _ := ha
      rw [nodes1_getElem?] at ha'
      rcases h : st.nodes[d]? with _ | _ | n
      · rw [h] at ha'; cases ha'
      · rw [h] at ha'; cases ha'
      · exact ⟨n, h⟩
    · rintro ⟨n, hn⟩
      exact ⟨_, (honest_parts hn).1⟩
  rw [e1, ← absSt_honest_iff A st d]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨toLS a, honestNode_map.2 ⟨a, ha, rfl⟩⟩
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb, -⟩ := honestNode_map.1 ha
    exact ⟨b, hb⟩

theorem nextNodeLocal_local {Private : Type} (wf : Runtime.Message → Bool)
    (pcall : AbstractReplicatedLogService.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (lst : AbstractReplicatedLogService.State Private)
    (d : NodeID) (c : ReplicatedLogServiceAPI.Context)
    (L : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractReplicatedLogService.ExtraTransition Private)
    (node : AbstractReplicatedLogService.Node)
    (h : ¬ (match L with | .timeout _ => True | _ => False)) :
    let tr : AbstractReplicatedLogService.Transition Private Nonce :=
      ⟨.local_ d c L, a⟩
    let adv := AbstractReplicatedLogService.advancedAt pcall lst d
      (EnumeratedNetwork.transitionEvent crypto (.local_ d c L)) c.checkRequest node
    let cs := AbstractReplicatedLogService.frontierAt wf lst
      (AbstractReplicatedLogService.steppedOf adv node)
    let e' := AbstractReplicatedLogService.reachOf adv node
    AbstractReplicatedLogService.nextNodeLocal wf pcall crypto lst tr node =
      { exec := e',
        held := (node.held ∪
          (match (generalizing := false) L, c.incoming () with
           | .interrupt, some c => if AbstractReplicatedLogService.AdmitOk wf lst node cs c
             then {c.key} else ∅
           | _, _ => ∅) ∪
          (match (generalizing := false) L, a.relayed with
           | .message _ _ _ _, some k =>
             if AbstractReplicatedLogService.RelayOk lst c node cs k then {k} else ∅
           | _, _ => ∅)).filter
          (fun k => k.2 ≥ AbstractReplicatedLogService.frontierAt wf lst e' k.1) } := by
  cases L with
  | timeout t => exact absurd trivial h
  | interrupt => rfl
  | message cr sm m p => rfl

theorem node_view (pcall0 : ChildPC P1 LM) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result)
    (dest : NodeID) (ctx : ReplicaAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : JWitness P1 P3)
    (w : ExtraTransition (JState P1 P3 A.Machine A.Result) P3)
    (hw : w.first.relayed = abs.first.relayed)
    (n : JNode A.Machine A.Result) (hn : st.nodes[dest]? = some (some n))
    (hI : Invar A st) :
    let pcall := lsCall pcall0 codec
    let evt := EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx l :
        EnumeratedNetwork.Transition ReplicaAPI.Context Nonce)
    let C := ReplicaImplementation.context codec evt
      (stepQuery A (wf A.opcodec) pcall st dest evt n) ctx
    ofLS A st (AbstractReplicatedLogService.nextNodeLocal (wf A.opcodec) pcall crypto
        (AbstractProtocol2OptionalBroadcast.state1 st)
        ⟨.local_ dest C.first (lsLabel codec l), abs.first⟩ n.first) =
      stepNode (wf A.opcodec) codec (interpretPrivateCall A pcall0 codec) crypto
        (absSt A st) ⟨.local_ dest ctx l, w⟩ (ofLS A st n.first) := by
  intro pcall evt C
  set lst := AbstractProtocol2OptionalBroadcast.state1 st with hlst
  by_cases hT : (match l with | .timeout _ => True | _ => False)
  · have hlT := (lsLabel_timeout codec l).2 hT
    rw [nextNodeLocal_timeout _ _ _ _ _ _ _ _ _ hlT]
    cases l with
    | timeout t => rfl
    | _ => exact hT.elim
  have hlT : ¬ (match lsLabel codec l with | .timeout _ => True | _ => False) :=
    fun h => hT ((lsLabel_timeout codec l).1 h)
  have hrel := ls_adv_label pcall lst crypto codec dest C.first ctx l ctx.checkRequest
    n.first
  set aL := AbstractReplicatedLogService.advancedAt pcall lst dest
    (EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest C.first (lsLabel codec l)))
    ctx.checkRequest n.first with haL
  have hK : advancedAt codec (interpretPrivateCall A pcall0 codec) (absSt A st) dest evt
      ctx.checkRequest (ofLS A st n.first) =
      aL.map (fun a => (⟨AbstractReplicatedLogService.frontierAt (wf A.opcodec) lst a.stepped,
        AbstractReplicatedLogService.frontierAt (wf A.opcodec) lst a.reach⟩ : Advance)) := by
    have hlm : ReplicaAPI.logMessage codec evt =
        (match lsLabel codec l with | .message _ _ _ _ => true | _ => false) :=
      logMessage_lsLabel crypto codec dest ctx l
    rw [advancedAt_honest A pcall0 codec st dest evt ctx.checkRequest n hn hI, hlm, hrel]
    cases (match lsLabel codec l with | .message _ _ _ _ => true | _ => false)
    · rfl
    · simp only [↓reduceIte]
      exact advanceOf_honest A (wf A.opcodec) pcall st dest evt ctx.checkRequest n hn
  have hS : steppedOf (advancedAt codec (interpretPrivateCall A pcall0 codec) (absSt A st)
      dest evt ctx.checkRequest (ofLS A st n.first)) (ofLS A st n.first) =
      AbstractReplicatedLogService.frontierAt (wf A.opcodec) lst
        (AbstractReplicatedLogService.steppedOf aL n.first) := by
    rw [hK]; rcases aL with _ | a <;> rfl
  have hR : reachOf (advancedAt codec (interpretPrivateCall A pcall0 codec) (absSt A st)
      dest evt ctx.checkRequest (ofLS A st n.first)) (ofLS A st n.first) =
      AbstractReplicatedLogService.frontierAt (wf A.opcodec) lst
        (AbstractReplicatedLogService.reachOf aL n.first) := by
    rw [hK]; rcases aL with _ | a <;> rfl
  rw [nextNodeLocal_local (wf A.opcodec) pcall crypto lst dest C.first (lsLabel codec l)
      abs.first n.first hlT,
    stepNode_local (wf A.opcodec) codec (interpretPrivateCall A pcall0 codec) crypto
      (absSt A st) dest ctx l w (ofLS A st n.first) hT]
  rw [hS, hR, hw]
  rfl

theorem next_local {E T N C : Type} (tick : ProofBuilder.AbstractState E N → Prop)
    (ex : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T → E)
    (nd : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T →
      NodeID → N → N)
    (st : ProofBuilder.AbstractState E N) (dest : NodeID) (ctx : C)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : T) :
    let st' := ProofBuilder.next tick ex nd st ⟨.local_ dest ctx l, abs⟩
    st'.extra = ex st ⟨.local_ dest ctx l, abs⟩ ∧
    st'.nodes = ProofBuilder.nextNodes nd st ⟨.local_ dest ctx l, abs⟩ := by
  simp [ProofBuilder.next]

theorem nextNodes_getElem? {E T N C : Type}
    (nd : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T →
      NodeID → N → N)
    (st : ProofBuilder.AbstractState E N) (tr : AbstractNetwork.Transition C Nonce T)
    (i : Nat) :
    (ProofBuilder.nextNodes nd st tr)[i]? = (st.nodes[i]?).map (Option.map (nd st tr i)) := by
  by_cases hi : i < st.nodes.length
  · rw [List.getElem?_eq_getElem (by simpa [ProofBuilder.nextNodes] using hi),
      List.getElem?_eq_getElem hi]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [List.getElem?_eq_none (by simpa [ProofBuilder.nextNodes] using hi),
      List.getElem?_eq_none (by omega : st.nodes.length ≤ i)]
    rfl

theorem jnode_eq (pcall0 : ChildPC P1 LM) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result)
    (dest : NodeID) (ctx : ReplicaAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : JWitness P1 P3)
    (n : JNode A.Machine A.Result) (hn : st.nodes[dest]? = some (some n))
    (i : NodeID) (m : JNode A.Machine A.Result) :
    let pcall := lsCall pcall0 codec
    let evt := EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx l :
        EnumeratedNetwork.Transition ReplicaAPI.Context Nonce)
    let C := ReplicaImplementation.context codec evt
      (stepQuery A (wf A.opcodec) pcall st dest evt n) ctx
    let ltr : AbstractReplicatedLogService.Transition P1 Nonce :=
      ⟨.local_ dest C.first (lsLabel codec l), abs.first⟩
    let xp := st.extra.second.params
    (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)).node'
        crypto codec pcall0 st
        (wire A (wf A.opcodec) pcall crypto codec st ⟨.local_ dest ctx l, abs⟩) i m =
      if i = dest then
        { first := AbstractReplicatedLogService.nextNodeLocal (wf A.opcodec) pcall
            crypto (AbstractProtocol2OptionalBroadcast.state1 st) ltr m.first,
          second := if (match l with | .timeout _ => True | _ => False) then m.second
            else AbstractExecutor.next A xp.dir dest xp.allotment m.second
              (C.second.cmds ()) (C.second.install ()) }
      else m := by
  intro pcall evt C ltr xp
  have e1 := ltr_honest A (wf A.opcodec) pcall crypto codec st dest ctx l abs n hn
  have hdef : (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
      (wf A.opcodec)).node' crypto codec pcall0 st
      (wire A (wf A.opcodec) pcall crypto codec st ⟨.local_ dest ctx l, abs⟩) i m =
    { first := AbstractReplicatedLogService.nextNode (wf A.opcodec) pcall crypto
        (AbstractProtocol2OptionalBroadcast.state1 st)
        (AbstractProtocol2OptionalBroadcast.transition1 codec
          (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
            (wf A.opcodec)).ctx0 st
          (wire A (wf A.opcodec) pcall crypto codec st ⟨.local_ dest ctx l, abs⟩))
        i m.first,
      second := AbstractExecutor.nextNode A pcall0.second
        (AbstractProtocol2OptionalBroadcast.state2 st)
        (AbstractProtocol2OptionalBroadcast.transition2 codec
          (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
            (wf A.opcodec)).ctx0 st
          (wire A (wf A.opcodec) pcall crypto codec st ⟨.local_ dest ctx l, abs⟩))
        i m.second } := rfl
  rw [hdef, e1]
  have hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true :=
    (show HonestNode st.nodes dest n from hn).guard
  by_cases hi : i = dest
  · subst hi
    simp only [AbstractReplicatedLogService.nextNode, AbstractExecutor.nextNode,
      AbstractProtocol2OptionalBroadcast.transition2, wire, hn,
      AbstractProtocol2OptionalBroadcast.wrapTransition, hg, and_self,
      ↓reduceIte]
    cases l with
    | timeout t => simp only [AbstractProtocol2OptionalBroadcast.lockstep2,
        not_true_eq_false, and_false, ↓reduceIte]; rfl
    | interrupt => simp only [AbstractProtocol2OptionalBroadcast.lockstep2,
        not_false_eq_true, ↓reduceIte]; rfl
    | message created src msg presigs =>
      simp only [AbstractProtocol2OptionalBroadcast.lockstep2]
      rcases codec.dec msg with _ | (_ | _) <;>
        simp only [not_false_eq_true, ↓reduceIte] <;> rfl
  · simp only [AbstractReplicatedLogService.nextNode, AbstractExecutor.nextNode,
      AbstractProtocol2OptionalBroadcast.transition2, wire, hn,
      AbstractProtocol2OptionalBroadcast.wrapTransition, hg,
      Ne.symm hi, hi, ↓reduceIte]
    obtain ⟨m1, m2⟩ := m
    cases l with
    | timeout t => simp [AbstractProtocol2OptionalBroadcast.lockstep2, Ne.symm hi]
    | interrupt => simp [AbstractProtocol2OptionalBroadcast.lockstep2, Ne.symm hi]
    | message created src msg presigs =>
      simp only [AbstractProtocol2OptionalBroadcast.lockstep2]
      rcases h : codec.dec msg with _ | (_ | _) <;> simp [h, Ne.symm hi]

theorem jnode_other (pcall0 : ChildPC P1 LM) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result)
    (dest : NodeID) (c : ReplicaImplementation.Context2)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : JWitness P1 P3)
    (i : NodeID) (m : JNode A.Machine A.Result) (hi : i ≠ dest) :
    (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)).node'
        crypto codec pcall0 st ⟨.local_ dest c l, abs⟩ i m = m := by
  obtain ⟨m1, m2⟩ := m
  have hdef : (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
      (wf A.opcodec)).node' crypto codec pcall0 st ⟨.local_ dest c l, abs⟩ i ⟨m1, m2⟩ =
    { first := AbstractReplicatedLogService.nextNode (wf A.opcodec)
        (lsCall pcall0 codec) crypto
        (AbstractProtocol2OptionalBroadcast.state1 st)
        (AbstractProtocol2OptionalBroadcast.transition1 codec
          (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
            (wf A.opcodec)).ctx0 st ⟨.local_ dest c l, abs⟩) i m1,
      second := AbstractExecutor.nextNode A pcall0.second
        (AbstractProtocol2OptionalBroadcast.state2 st)
        (AbstractProtocol2OptionalBroadcast.transition2 codec
          (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
            (wf A.opcodec)).ctx0 st ⟨.local_ dest c l, abs⟩) i m2 } := rfl
  rw [hdef]
  have h1 : ∃ c1 l1, AbstractProtocol2OptionalBroadcast.transition1 codec
      (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)).ctx0 st
      ⟨.local_ dest c l, abs⟩ = ⟨.local_ dest c1 l1, abs.first⟩ := by
    simp only [AbstractProtocol2OptionalBroadcast.transition1,
      AbstractProtocol2OptionalBroadcast.wrapTransition]
    split <;> rw [lockstep1_local] <;> exact ⟨_, _, rfl⟩
  have h2 : ∃ c2 l2, AbstractProtocol2OptionalBroadcast.transition2 codec
      (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)).ctx0 st
      ⟨.local_ dest c l, abs⟩ = ⟨.local_ dest c2 l2, abs.second⟩ := by
    simp only [AbstractProtocol2OptionalBroadcast.transition2,
      AbstractProtocol2OptionalBroadcast.wrapTransition]
    split <;> (cases l with
      | timeout t => exact ⟨_, _, rfl⟩
      | interrupt => exact ⟨_, _, rfl⟩
      | message created src msg presigs =>
        simp only [AbstractProtocol2OptionalBroadcast.lockstep2]
        split <;> exact ⟨_, _, rfl⟩)
  obtain ⟨c1, l1, e1⟩ := h1
  obtain ⟨c2, l2, e2⟩ := h2
  rw [e1, e2]
  simp [AbstractReplicatedLogService.nextNode, AbstractExecutor.nextNode, Ne.symm hi]

theorem ls_honest_inv {Machine Result : Type} (st : JState P1 P3 Machine Result)
    {h : Nat} {x : AbstractReplicatedLogService.Node}
    (hx : HonestNode (AbstractProtocol2OptionalBroadcast.state1 st).nodes h x) :
    ∃ n, HonestNode st.nodes h n ∧ x = n.first := by
  have hx' : (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes)[h]? = _ := hx
  rw [nodes1_getElem?] at hx'
  rcases hn : st.nodes[h]? with _ | _ | n
  · rw [hn] at hx'; cases hx'
  · rw [hn] at hx'; cases hx'
  · rw [hn] at hx'
    exact ⟨n, hn, (Option.some.inj (Option.some.inj hx')).symm⟩

theorem ltr_canon (pcall : AbstractReplicatedLogService.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : JState P1 P3 A.Machine A.Result) (dest : NodeID) (ctx : ReplicaAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : JWitness P1 P3)
    (hcan : (∃ n, HonestNode st.nodes dest n) → CanonCheck ctx.checkRequest) :
    ∀ d c l', (AbstractProtocol2OptionalBroadcast.transition1 codec
      (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)).ctx0
      st (wire A (wf A.opcodec) pcall crypto codec st ⟨.local_ dest ctx l, abs⟩)).base =
        .local_ d c l' →
      (∃ n, HonestNode (AbstractProtocol2OptionalBroadcast.state1 st).nodes d n) →
      CanonCheck c.checkRequest := by
  intro d c l' hb hh
  rcases hn : st.nodes[dest]? with _ | _ | n
  rotate_left 2
  · rw [ltr_honest A (wf A.opcodec) pcall crypto codec st dest ctx l abs n hn] at hb
    obtain ⟨hsame, -⟩ := ctx_parts A (wf A.opcodec) pcall crypto codec st dest ctx l n
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb
    obtain ⟨rfl, rfl, -⟩ := hb
    rw [hsame.2.2]
    exact hcan ⟨n, hn⟩
  all_goals
    have hno : ∀ n, st.nodes[dest]? ≠ some (some n) := by
      intro n h; rw [hn] at h; cases h
    rw [ltr_dishonest A (wf A.opcodec) pcall crypto codec st dest ctx l abs hno] at hb
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb
    obtain ⟨rfl, -, -⟩ := hb
    obtain ⟨m, hm⟩ := hh
    obtain ⟨n', hn', -⟩ := ls_honest_inv st hm
    exact absurd hn' (hno n')

theorem canon_of_ctx (codec : Codec.Bytes (MessageL LM))
    (st : JState P1 P3 A.Machine A.Result) (tr : JTransition P1 P3 Nonce)
    (W : ExtraTransition (JState P1 P3 A.Machine A.Result) P3)
    (hc : ReqsContext (lsState (absSt A st))
      (lsTr codec (⟨tr.base, W⟩ : Transition (JState P1 P3 A.Machine A.Result) P3 Nonce))
      (absSt A st).extra.first.vouchedReqs) :
    ∀ d ctx l, tr.base = .local_ d ctx l →
      (∃ n, HonestNode st.nodes d n) → CanonCheck ctx.checkRequest := by
  intro d ctx l hb ⟨n, hn⟩
  rcases tr with ⟨base, abs⟩
  simp only at hb
  subst hb
  have hh : ∃ a, HonestNode (lsState (absSt A st)).nodes d a := by
    obtain ⟨a, ha⟩ := (absSt_honest_iff A st d).2 ⟨n, hn⟩
    exact ⟨toLS a, honestNode_map.2 ⟨a, ha, rfl⟩⟩
  exact (hc hh).2

theorem invar_next (pcall0 : ChildPC P1 LM) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result)
    (tr : JTransition P1 P3 Nonce) (hI : Invar A st)
    (hcod : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec)
    (query : Option (ReplicaImplementation.Query2 A.Result))
    (hq : ProofBuilder.QueryValidity crypto codec
      ((jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)).Qyp
        crypto codec pcall0) st tr.base query)
    (hcan : ∀ d ctx l, tr.base = .local_ d ctx l →
      (∃ n, HonestNode st.nodes d n) → CanonCheck ctx.checkRequest) :
    let vx := jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)
    Invar A (ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall0)
      (vx.node' crypto codec pcall0) st
      (wire A (wf A.opcodec) (lsCall pcall0 codec) crypto codec st tr)) := by
  intro vx
  have key : ∀ st' : JState P1 P3 A.Machine A.Result,
      st'.extra.first.params = st.extra.first.params →
      st'.extra.second.params = st.extra.second.params →
      LogExtends st.extra.first.log st'.extra.first.log →
      st.extra.first.checkpoints ⊆ st'.extra.first.checkpoints →
      CastsOk A st.extra.second.params.dir.dir st'.extra.first.log
        st'.extra.first.checkpoints st.extra.first.params.issuers
        st.extra.second.params.init st.extra.second.params.allotment →
      (∀ i n', HonestNode st'.nodes i n' → ∃ n, HonestNode st.nodes i n ∧
        (n' = n ∨ CoreOk A st.extra.second.params.dir.dir st'.extra.first.log
          st.extra.first.params.issuers
          st.extra.second.params.init st.extra.second.params.allotment i n'.first
          n'.second)) →
      LogBounded st'.extra.first.log →
      (∀ x ∈ st'.extra.first.vouchedVals, Canon x) →
      Invar A st' := by
    intro st' hp1 hp2 hext hsub hcs hnodes hlb hcv
    obtain ⟨hsz, -, hcore, -, -⟩ := hI
    refine ⟨fun i n' h' => ?_, ?_, fun i n' h' => ?_, hlb, hcv⟩
    · obtain ⟨n, hn, -⟩ := hnodes i n' h'
      rw [hp1, hp2]; exact hsz i n hn
    · rw [hp1, hp2]; exact hcs
    · obtain ⟨n, hn, e | hc⟩ := hnodes i n' h'
      · subst e
        rw [hp1, hp2]
        exact coreOk_extend A _ _ _ _ _ _ _ _ _ (hcore i n' hn) hext
      · rw [hp1, hp2]; exact hc
  rcases tr with ⟨base, abs⟩
  rcases base with g | ⟨dest, ctx, l⟩
  ·
    have hst : ∀ st' : JState P1 P3 A.Machine A.Result,
        st'.nodes = st.nodes → st'.extra.first.log = st.extra.first.log →
        st'.extra.first.checkpoints = st.extra.first.checkpoints →
        st'.extra.first.params = st.extra.first.params →
        st'.extra.second.params = st.extra.second.params →
        st'.extra.first.vouchedVals = st.extra.first.vouchedVals → Invar A st' := by
      intro st' h1 h2 h3 h4 h5 h6
      refine key st' h4 h5 (by rw [h2]; exact fun n h => ⟨h, rfl⟩)
        (by rw [h3]) (by rw [h2, h3]; exact hI.2.1) (fun i n' h' => ⟨n', ?_, Or.inl rfl⟩)
        (by rw [h2]; exact hI.2.2.2.1) (by rw [h6]; exact hI.2.2.2.2)
      rw [← h1]; exact h'
    cases g with
    | noop =>
      simp only [ProofBuilder.next, wire]
      exact hst _ rfl rfl rfl rfl rfl rfl
    | tick =>
      simp only [ProofBuilder.next, wire]
      split_ifs <;> first
      | exact hI
      | exact ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1,
          (vouchedVals_step (AbstractProtocol2OptionalBroadcast.state1 st)
            (AbstractProtocol2OptionalBroadcast.transition1 codec vx.ctx0 st
              ⟨.global .tick, abs⟩) hI.2.2.2.2 (fun d c l h => by
                simp [AbstractProtocol2OptionalBroadcast.transition1,
                  AbstractProtocol2OptionalBroadcast.wrapTransition,
                  AbstractProtocol2OptionalBroadcast.lockstep1] at h)).1⟩
    | stabilize =>
      simp only [ProofBuilder.next, wire]
      split_ifs <;> first
      | exact hI
      | exact ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1,
          (vouchedVals_step (AbstractProtocol2OptionalBroadcast.state1 st)
            (AbstractProtocol2OptionalBroadcast.transition1 codec vx.ctx0 st
              ⟨.global .stabilize, abs⟩) hI.2.2.2.2 (fun d c l h => by
                simp [AbstractProtocol2OptionalBroadcast.transition1,
                  AbstractProtocol2OptionalBroadcast.wrapTransition,
                  AbstractProtocol2OptionalBroadcast.lockstep1] at h)).1⟩
  set pcall := lsCall pcall0 codec with hpcall
  have hnodes : ∀ (c : ReplicaImplementation.Context2) i n',
      HonestNode (ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall0)
        (vx.node' crypto codec pcall0) st ⟨.local_ dest c l, abs⟩).nodes i n' →
      ∃ n, HonestNode st.nodes i n ∧
        n' = vx.node' crypto codec pcall0 st ⟨.local_ dest c l, abs⟩ i n := by
    intro c i n' h'
    obtain ⟨-, hN⟩ := next_local vx.Tickp (vx.extra' crypto codec pcall0)
      (vx.node' crypto codec pcall0) st dest c l abs
    have h'' : (ProofBuilder.nextNodes (vx.node' crypto codec pcall0) st
        ⟨.local_ dest c l, abs⟩)[i]? = some (some n') := by rw [← hN]; exact h'
    rw [nextNodes_getElem?] at h''
    rcases hi : st.nodes[i]? with _ | _ | n
    · rw [hi] at h''; cases h''
    · rw [hi] at h''; cases h''
    · rw [hi] at h''
      simp only [Option.map_some, Option.some.injEq] at h''
      exact ⟨n, hi, h''.symm⟩
  rcases hn : st.nodes[dest]? with _ | _ | n
  rotate_left 2
  ·
    let evt := EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx l :
        EnumeratedNetwork.Transition ReplicaAPI.Context Nonce)
    let C := ReplicaImplementation.context codec evt
      (stepQuery A (wf A.opcodec) pcall st dest evt n) ctx
    have hw : wire A (wf A.opcodec) pcall crypto codec st ⟨.local_ dest ctx l, abs⟩ =
        ⟨.local_ dest C l, abs⟩ := by simp only [wire, hn]; rfl
    have e1 := ltr_honest A (wf A.opcodec) pcall crypto codec st dest ctx l abs n hn
    have hj : ∀ i m, vx.node' crypto codec pcall0 st ⟨.local_ dest C l, abs⟩ i m =
        if i = dest then
          { first := AbstractReplicatedLogService.nextNodeLocal (wf A.opcodec) pcall
              crypto (AbstractProtocol2OptionalBroadcast.state1 st)
              ⟨.local_ dest C.first (lsLabel codec l), abs.first⟩ m.first,
            second := if (match l with | .timeout _ => True | _ => False) then m.second
              else AbstractExecutor.next A st.extra.second.params.dir dest
                st.extra.second.params.allotment m.second
                (C.second.cmds ()) (C.second.install ()) }
        else m := by
      intro i m
      have := jnode_eq A pcall0 crypto codec st dest ctx l abs n hn i m
      simp only at this
      rw [hw] at this
      exact this
    have hcL := ltr_canon A pcall crypto codec st dest ctx l abs (hcan dest ctx l rfl)
    rw [e1] at hcL
    rw [hw] at e1 ⊢
    obtain ⟨hsub, hcs, hc⟩ := step_honest A pcall crypto codec st dest ctx l abs n hn hI
      hcod
    obtain ⟨hX, -⟩ := next_local vx.Tickp (vx.extra' crypto codec pcall0)
      (vx.node' crypto codec pcall0) st dest C l abs
    have hX1 : (ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall0)
        (vx.node' crypto codec pcall0) st ⟨.local_ dest C l, abs⟩).extra.first =
        AbstractReplicatedLogService.nextBase (wf A.opcodec) pcall crypto
          (AbstractProtocol2OptionalBroadcast.state1 st)
          ⟨.local_ dest C.first (lsLabel codec l), abs.first⟩ := by
      rw [hX, ← e1]; rfl
    refine key _ (by rw [hX]; rfl) (by rw [hX]; rfl) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hX1]
      exact (nextLog_facts (AbstractProtocol2OptionalBroadcast.state1 st)
        ⟨.local_ dest C.first (lsLabel codec l), abs.first⟩).1
    · rw [hX1]; exact hsub
    · rw [hX1]; exact hcs
    · intro i n' h'
      obtain ⟨m, hm, rfl⟩ := hnodes C i n' h'
      refine ⟨m, hm, ?_⟩
      rw [hj i m, hX1]
      by_cases hi : i = dest
      · subst hi
        have e : m = n := hm.unique hn
        subst e
        simp only [↓reduceIte]
        exact Or.inr hc
      · simp [hi]
    · rw [hX1]; exact logBounded_step _ _ hI.2.2.2.1
    · rw [hX1]; exact (vouchedVals_step _ _ hI.2.2.2.2 hcL).1
  all_goals
    have hno : ∀ n, st.nodes[dest]? ≠ some (some n) := by
      intro n h; rw [hn] at h; cases h
    have hw : wire A (wf A.opcodec) pcall crypto codec st ⟨.local_ dest ctx l, abs⟩ =
        ⟨.local_ dest (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
          (wf A.opcodec)).ctx0 l, abs⟩ := by simp only [wire, hn]
    have e1 := ltr_dishonest A (wf A.opcodec) pcall crypto codec st dest ctx l abs hno
    have hcL := ltr_canon A pcall crypto codec st dest ctx l abs (hcan dest ctx l rfl)
    rw [e1] at hcL
    rw [hw] at e1 ⊢
    obtain ⟨hX, -⟩ := next_local vx.Tickp (vx.extra' crypto codec pcall0)
      (vx.node' crypto codec pcall0) st dest _ l abs
    have hX1 : (ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall0)
        (vx.node' crypto codec pcall0) st ⟨.local_ dest
          (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
            (wf A.opcodec)).ctx0 l, abs⟩).extra.first =
        AbstractReplicatedLogService.nextBase (wf A.opcodec) pcall crypto
          (AbstractProtocol2OptionalBroadcast.state1 st)
          ⟨.local_ dest (LSSig P1 LM).ctx0 (lsLabel codec l), abs.first⟩ := by
      have hdefX : (vx.extra' crypto codec pcall0 st ⟨.local_ dest
          (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
            (wf A.opcodec)).ctx0 l, abs⟩).first =
          AbstractReplicatedLogService.nextBase (wf A.opcodec) pcall crypto
            (AbstractProtocol2OptionalBroadcast.state1 st)
            (AbstractProtocol2OptionalBroadcast.transition1 codec
              (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
                (wf A.opcodec)).ctx0 st ⟨.local_ dest
                  (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
                    (wf A.opcodec)).ctx0 l, abs⟩) := rfl
      rw [hX, hdefX, e1]
    have hcast : AbstractReplicatedLogService.cast_ (wf A.opcodec) pcall crypto
        (AbstractProtocol2OptionalBroadcast.state1 st)
        ⟨.local_ dest (LSSig P1 LM).ctx0 (lsLabel codec l), abs.first⟩ = none := by
      unfold AbstractReplicatedLogService.cast_
      dsimp only
      split_ifs
      · rfl
      · rw [ifHonest_of_not]
        rintro hg
        have hh := honestNode_of_guard hg
        change (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes)[dest]? = _ at hh
        rw [nodes1_getElem?, hn] at hh
        cases hh
    have hcp : AbstractReplicatedLogService.nextCheckpoints (wf A.opcodec) pcall crypto
        (AbstractProtocol2OptionalBroadcast.state1 st)
        ⟨.local_ dest (LSSig P1 LM).ctx0 (lsLabel codec l), abs.first⟩ =
        st.extra.first.checkpoints := by
      simp only [AbstractReplicatedLogService.nextCheckpoints, hcast]
      rfl
    have hext := (nextLog_facts (AbstractProtocol2OptionalBroadcast.state1 st)
      ⟨.local_ dest (LSSig P1 LM).ctx0 (lsLabel codec l), abs.first⟩).1
    refine key _ (by rw [hX]; rfl) (by rw [hX]; rfl) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hX1]; exact hext
    · rw [hX1, show (AbstractReplicatedLogService.nextBase (wf A.opcodec) pcall crypto
        (AbstractProtocol2OptionalBroadcast.state1 st)
        ⟨.local_ dest (LSSig P1 LM).ctx0 (lsLabel codec l), abs.first⟩).checkpoints =
        st.extra.first.checkpoints from hcp]
    · rw [hX1, show (AbstractReplicatedLogService.nextBase (wf A.opcodec) pcall crypto
        (AbstractProtocol2OptionalBroadcast.state1 st)
        ⟨.local_ dest (LSSig P1 LM).ctx0 (lsLabel codec l), abs.first⟩).checkpoints =
        st.extra.first.checkpoints from hcp]
      exact castsOk_extend A _ _ _ _ _ _ _ hI.2.1 hext
    · intro i n' h'
      obtain ⟨m, hm, rfl⟩ := hnodes _ i n' h'
      refine ⟨m, hm, Or.inl ?_⟩
      have hi : i ≠ dest := by
        intro e; subst e; exact hno m hm
      exact jnode_other A pcall0 crypto codec st dest _ l abs i m hi
    · rw [hX1]; exact logBounded_step _ _ hI.2.2.2.1
    · rw [hX1]; exact (vouchedVals_step _ _ hI.2.2.2.2 hcL).1

theorem log_eq (pcall : AbstractReplicatedLogService.PrivateCall P1)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result)
    (dest : NodeID) (ctx : ReplicaAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : JWitness P1 P3)
    (w : ExtraTransition (JState P1 P3 A.Machine A.Result) P3)
    (hv : w.first.vouched = abs.first.vouched) :
    let lst := AbstractProtocol2OptionalBroadcast.state1 st
    let ltr := AbstractProtocol2OptionalBroadcast.transition1 codec
      (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)).ctx0
      st (wire A (wf A.opcodec) pcall crypto codec st ⟨.local_ dest ctx l, abs⟩)
    let atr : Transition (JState P1 P3 A.Machine A.Result) P3 Nonce :=
      ⟨.local_ dest ctx l, w⟩
    AbstractReplicatedLogService.nextVouched lst ltr =
      AbstractReplicatedLogService.nextVouched (lsState (absSt A st)) (lsTr codec atr) ∧
    checkedReqsAt lst ltr = checkedReqsAt (lsState (absSt A st)) (lsTr codec atr) := by
  intro lst ltr atr
  have hh := lsState_absSt_honest A st dest
  rcases hn : st.nodes[dest]? with _ | _ | n
  rotate_left 2
  · have e : ltr = _ := ltr_honest A (wf A.opcodec) pcall crypto codec st dest ctx l abs
      n hn
    obtain ⟨hsame, -⟩ := ctx_parts A (wf A.opcodec) pcall crypto codec st dest ctx l n
    rw [e]
    exact next_view lst (lsState (absSt A st)) dest _ (lsCtxOf ctx) (lsLabel codec l)
      abs.first _ rfl hh (fun _ => hsame.2.2) hv.symm
  all_goals
    have hno : ∀ n, st.nodes[dest]? ≠ some (some n) := by
      intro n h; rw [hn] at h; cases h
    have e : ltr = _ := ltr_dishonest A (wf A.opcodec) pcall crypto codec st dest ctx l
      abs hno
    rw [e]
    refine next_view lst (lsState (absSt A st)) dest _ (lsCtxOf ctx) (lsLabel codec l)
      abs.first _ rfl hh (fun ⟨m, hm⟩ => ?_) hv.symm
    exfalso
    obtain ⟨n', hn'⟩ := (absSt_honest_iff A st dest).1
      ((lsState_absSt_honest A st dest).1 ⟨m, hm⟩ |>.elim fun a ha =>
        ⟨_, (honestNode_map.1 ha).choose_spec.1⟩)
    exact hno n' hn'

theorem nextJ_extra (pcall0 : ChildPC P1 LM) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result)
    (tr : JTransition P1 P3 Nonce) :
    (nextJ A pcall0 crypto codec st tr).extra =
      match tr.base with
      | .global .noop => st.extra
      | _ => (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
          (wf A.opcodec)).extra' crypto codec pcall0 st
          (wire A (wf A.opcodec) (lsCall pcall0 codec) crypto codec st tr) := by
  have ht : (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
      (wf A.opcodec)).Tickp st := ⟨trivial, trivial⟩
  rcases tr with ⟨base, abs⟩
  rcases base with g | ⟨dest, ctx, l⟩
  · cases g <;> simp only [nextJ, ProofBuilder.next, wire, ht, not_true_eq_false,
      and_false, ↓reduceIte]
  · rcases hn : st.nodes[dest]? with _ | _ | n <;>
      simp only [nextJ, ProofBuilder.next, wire, hn, ht, not_true_eq_false,
        and_false, ↓reduceIte]

theorem vouchedReqs_global (pcall0 : ChildPC P1 LM) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result)
    (g : EnumeratedNetwork.GlobalTransition) (abs : JWitness P1 P3) {Q : Type}
    (qy : Option Q) (hI : Invar A st) (hg : g ≠ .noop) :
    nextVouchedReqs codec (absSt A st)
        (⟨.global g, interpretTransition A pcall0 crypto codec st ⟨.global g, abs⟩ qy⟩ :
          Transition (JState P1 P3 A.Machine A.Result) P3 Nonce) =
      reqsOf (nextJ A pcall0 crypto codec st ⟨.global g, abs⟩).extra.first.vouchedVals := by
  have hW : (interpretTransition A pcall0 crypto codec st ⟨.global g, abs⟩ qy).first.vouchedReqs =
      reqsOf (nextJ A pcall0 crypto codec st ⟨.global g, abs⟩).extra.first.vouchedVals := by
    cases g <;> first | exact absurd rfl hg | rfl
  have hE := nextJ_extra A pcall0 crypto codec st ⟨.global g, abs⟩
  set ltr := AbstractProtocol2OptionalBroadcast.transition1 codec
    (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)).ctx0 st
    (wire A (wf A.opcodec) (lsCall pcall0 codec) crypto codec st ⟨.global g, abs⟩)
    with hltr
  have hb : ∀ d c l, ltr.base ≠ .local_ d c l := by
    intro d c l h
    cases g <;> simp [hltr, wire, AbstractProtocol2OptionalBroadcast.transition1,
      AbstractProtocol2OptionalBroadcast.wrapTransition,
      AbstractProtocol2OptionalBroadcast.lockstep1] at h
  have hv : (nextJ A pcall0 crypto codec st ⟨.global g, abs⟩).extra.first.vouchedVals =
      AbstractReplicatedLogService.nextVouchedVals
        (AbstractProtocol2OptionalBroadcast.state1 st) ltr := by
    cases g <;> first | exact absurd rfl hg | (simp only at hE; rw [hE]; rfl)
  obtain ⟨-, hsub⟩ := vouchedVals_step (AbstractProtocol2OptionalBroadcast.state1 st) ltr
    hI.2.2.2.2
    (fun d c l h => absurd h (hb d c l))
  have hck : checkedReqsAt (AbstractProtocol2OptionalBroadcast.state1 st) ltr = ∅ := by
    rcases hb' : ltr.base with g' | ⟨d, c, l⟩
    · simp only [checkedReqsAt, hb']
    · exact absurd hb' (hb d c l)
  unfold nextVouchedReqs
  rw [hW, ite_eq_left]
  rw [hv]
  intro cv hcv
  rcases hsub hcv with h | h
  · exact Or.inl h
  · rw [hck] at h; exact absurd h (Set.notMem_empty _)

theorem extra_eq (pcall0 : ChildPC P1 LM) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result)
    (tr : JTransition P1 P3 Nonce) {Q : Type} (qy : Option Q) (hI : Invar A st)
    (hcan : ∀ d ctx l, tr.base = .local_ d ctx l →
      (∃ n, HonestNode st.nodes d n) → CanonCheck ctx.checkRequest) :
    absExtra A (nextJ A pcall0 crypto codec st tr) =
      nextExtra A codec (absSt A st)
        ⟨tr.base, interpretTransition A pcall0 crypto codec st tr qy⟩ := by
  have hE := nextJ_extra A pcall0 crypto codec st tr
  rcases tr with ⟨base, abs⟩
  rcases base with g | ⟨dest, ctx, l⟩
  · cases g with
    | noop =>
      simp only at hE
      simp only [absExtra, nextExtra, interpretTransition, absSt, hE,
        AbstractReplica.nextVouched, nextVouchedReqs,
        checkedPairsOf, checkedReqsOf, Set.union_empty,
        subset_refl, ↓reduceIte, false_and, LogState.logged]
    | tick =>
      rw [nextExtra_global, vouchedReqs_global A pcall0 crypto codec st .tick abs qy hI
        (fun h => nomatch h)]
      simp only at hE
      simp only [absExtra, absSt, hE, lsTr, lsWitness, lsState]
      rfl
    | stabilize =>
      rw [nextExtra_global, vouchedReqs_global A pcall0 crypto codec st .stabilize abs qy hI
        (fun h => nomatch h)]
      simp only at hE
      simp only [absExtra, absSt, hE, lsTr, lsWitness, lsState]
      rfl
  · simp only at hE
    have hX1 : (nextJ A pcall0 crypto codec st ⟨.local_ dest ctx l, abs⟩).extra.first =
        AbstractReplicatedLogService.nextBase (wf A.opcodec) (lsCall pcall0 codec) crypto
          (AbstractProtocol2OptionalBroadcast.state1 st)
          (AbstractProtocol2OptionalBroadcast.transition1 codec
            (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)).ctx0
            st (wire A (wf A.opcodec) (lsCall pcall0 codec) crypto codec st
              ⟨.local_ dest ctx l, abs⟩)) := by rw [hE]; rfl
    have hX2 : (nextJ A pcall0 crypto codec st ⟨.local_ dest ctx l, abs⟩).extra.second =
        { st.extra.second with priv := abs.second.priv } := by rw [hE]; rfl
    obtain ⟨hv, hck⟩ := log_eq A (lsCall pcall0 codec) crypto codec st dest ctx l abs
      (interpretTransition A pcall0 crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) rfl
    obtain ⟨-, hrq⟩ := vouchedVals_step _ _ hI.2.2.2.2
      (ltr_canon A (lsCall pcall0 codec) crypto codec st dest ctx l abs
        (hcan dest ctx l rfl))
    set st' := nextJ A pcall0 crypto codec st ⟨.local_ dest ctx l, abs⟩ with hst'
    set W := interpretTransition A pcall0 crypto codec st ⟨.local_ dest ctx l, abs⟩ qy
      with hW
    have hP : st'.extra.first.params = st.extra.first.params := by rw [hX1]; rfl
    have hLog : st'.extra.first.log = AbstractReplicatedLogService.nextLog
        (AbstractProtocol2OptionalBroadcast.state1 st)
        (AbstractProtocol2OptionalBroadcast.transition1 codec
          (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)).ctx0
          st (wire A (wf A.opcodec) (lsCall pcall0 codec) crypto codec st
            ⟨.local_ dest ctx l, abs⟩)) := by rw [hX1]; rfl
    have hVv : st'.extra.first.vouched = AbstractReplicatedLogService.nextVouched
        (lsState (absSt A st)) (lsTr codec ⟨.local_ dest ctx l, W⟩) := by
      rw [hX1, ← hv]; rfl
    have hVvv : st'.extra.first.vouchedVals = AbstractReplicatedLogService.nextVouchedVals
        (AbstractProtocol2OptionalBroadcast.state1 st)
        (AbstractProtocol2OptionalBroadcast.transition1 codec
          (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)).ctx0
          st (wire A (wf A.opcodec) (lsCall pcall0 codec) crypto codec st
            ⟨.local_ dest ctx l, abs⟩)) := by rw [hX1]; rfl
    have hVr : reqsOf st'.extra.first.vouchedVals =
        nextVouchedReqs codec (absSt A st) ⟨.local_ dest ctx l, W⟩ := by
      unfold nextVouchedReqs
      rw [ite_eq_left]
      · rfl
      · show reqsOf st'.extra.first.vouchedVals ⊆ reqsOf st.extra.first.vouchedVals ∪
          checkedReqsOf (absSt A st) ⟨.local_ dest ctx l, W⟩
        rw [checkedReqsOf_eq codec, hVvv, ← hck]; exact hrq
    have hext : LogExtends st.extra.first.log st'.extra.first.log := by
      rw [hLog]; exact (nextLog_facts (AbstractProtocol2OptionalBroadcast.state1 st) _).1
    have hlb' : LogBounded st'.extra.first.log := by
      rw [hLog]; exact logBounded_step _ _ hI.2.2.2.1
    have hsub : reqsOfLog st'.extra.first.log ⊆ reqsOfLog st.extra.first.log ∪
        nextVouchedReqs codec (absSt A st) ⟨.local_ dest ctx l, W⟩ := by
      rw [← hVr, hVvv, hLog]; exact reqsOfLog_step _ _
    have hfold := fold_contig_step A st.extra.second.params.dir.dir st.extra.first.log
      st'.extra.first.log st.extra.first.params.issuers st.extra.second.params.init
      hI.2.2.2.1 hlb' hext
    rw [nextExtra_local A codec (absSt A st) dest ctx l W (reqsOfLog_mono _ _ hext) hsub
      (fun cv hcv => slotReqs_sub _ _ _ cv hcv)]
    simp only [absExtra]
    rw [hP, hVv, hVr]
    have hP2 : st'.extra.second.params = st.extra.second.params := by rw [hX2]
    rw [hP2, hX2]
    have hfold' : List.foldl (ReplicaAPI.applyCV A (absSt A st).extra.second.params.dir.dir
        (absSt A st).extra.first.params.issuers) (absSt A st).extra.first.logged
        W.first.ops =
        fold A st.extra.second.params.dir.dir st'.extra.first.log
          st.extra.first.params.issuers st.extra.second.params.init
          (contig st'.extra.first.log) := hfold
    rw [hfold']
    rfl

theorem side_conditions (pcall0 : ChildPC P1 LM) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) :
    let vx := jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)
    let avx := spec (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) (P1 := JState P1 P3 A.Machine A.Result) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)
    Equivalence_.Relation avx.Eqvqy ∧
    ProofBuilder.QueryContextCompatible codec ReplicaImplementation.context
      vx.Eqvqy vx.Eqvctx ∧
    ProofBuilder.QueryEquivalencePreserved codec vx.Eqvqy avx.Eqvqy
      ReplicaImplementation.interface ∧
    ProofBuilder.ContextEquivalencePreserved codec ReplicaImplementation.context
      vx.Eqvqy vx.Eqvctx avx.Eqvctx ∧
    ProofBuilder.QueryValidCompatible avx.Eqvqy
      (avx.Qyp crypto codec (interpretPrivateCall A pcall0)) := by
  have qeq : ∀ q q' : ReplicaImplementation.Query2 A.Result,
      q.first = q'.first ∧ q.second = q'.second → q = q' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    rfl
  refine ⟨ProofBuilder.relation_eq, ?_, ?_, ?_,
    ProofBuilder.queryValidCompatible_eq _⟩
  · intro evt ctx qy qy' h
    have e := qeq qy qy' h
    subst e
    exact ⟨rfl, rfl⟩
  · intro evt qy qy' h
    have e := qeq qy qy' h
    subst e
    rfl
  · rintro evt qy ctx ctx' ⟨-, h⟩
    have e : ctx = ctx' := h
    subst e
    exact ⟨rfl, rfl⟩

theorem param_refinement {Machine : Type}
    (params : List (Option (ReplicaImplementation.Parameters Machine)))
    (h : ChildParamsOk params) :
    ChildParamsOk (ProofBuilder.mapParams ReplicaImplementation.pp params) := by
  rw [mapParams_pp]
  exact h

theorem transition_condition_at (pcall0 : ChildPC P1 LM) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result)
    (tr : JTransition P1 P3 Nonce)
    (qy : Option (ReplicaImplementation.Query2 A.Result))
    (hcod : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    let vx := jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)
    let avx := spec (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) (P1 := JState P1 P3 A.Machine A.Result) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt crypto codec
      vx.ctx0 ReplicaImplementation.context
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).Invar
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).refst
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).refn
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).reftr
      (vx.extra' crypto codec pcall0)
      (avx.extra' crypto codec (interpretPrivateCall A pcall0))
      (vx.node' crypto codec pcall0) vx.Tickp (vx.Qyp crypto codec pcall0)
      (ProofBuilder.ContextStepAt (contextStep (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) (P1 := JState P1 P3 A.Machine A.Result) (P3 := P3) (LM := LM)
        (Nonce := Nonce) A) crypto codec (interpretPrivateCall A pcall0))
      st tr qy := by
  intro vx avx
  rintro ⟨hI, hq, hc⟩
  have hcan := canon_of_ctx A codec st tr _ (by
    simp only [refinement, interp_eq] at hc
    exact (reqsContextOf_iff codec _ _ _).1 hc.2)
  dsimp only
  rw [restrict_eq_wire A (wf A.opcodec) pcall0 crypto codec st tr qy hq]
  refine ⟨invar_next A pcall0 crypto codec st tr hI hcod qy hq hcan, ?_⟩
  simp only [refinement, interp_eq]
  exact extra_eq A pcall0 crypto codec st tr qy hI hcan

theorem logExtends_apply {lg lg' : SeqNum → Option ViewValue} (h : LogExtends lg lg')
    {k : SeqNum} (hk : Dafny.IMap.Mem lg k) : lg' k = lg k := by
  obtain ⟨hk', he⟩ := h k hk
  unfold Dafny.IMap.get at he
  rw [← Option.some_get hk', he]
  exact Option.some_get hk

theorem ofLS_extend (st st' : JState P1 P3 A.Machine A.Result)
    (x : AbstractReplicatedLogService.Node)
    (hp : st'.extra.first.params = st.extra.first.params)
    (hext : LogExtends st.extra.first.log st'.extra.first.log)
    (hlg : ∀ k : Nat, k < x.exec → Dafny.IMap.Mem st.extra.first.log k) :
    ofLS A st' x = ofLS A st x := by
  have e : AbstractReplicatedLogService.frontierAt (wf A.opcodec)
      (AbstractProtocol2OptionalBroadcast.state1 st') x.exec =
      AbstractReplicatedLogService.frontierAt (wf A.opcodec)
        (AbstractProtocol2OptionalBroadcast.state1 st) x.exec := by
    show AbstractReplicatedLogService.cntsAt (wf A.opcodec) st'.extra.first.log
        st'.extra.first.params.issuers x.exec =
      AbstractReplicatedLogService.cntsAt (wf A.opcodec) st.extra.first.log
        st.extra.first.params.issuers x.exec
    rw [hp]
    exact AbstractReplicatedLogService.cntsAt_congr _ _ _ _ _
      (fun k hk => logExtends_apply hext (hlg k hk))
  unfold ofLS
  rw [e]

theorem nextJ_log (pcall0 : ChildPC P1 LM) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result)
    (tr : JTransition P1 P3 Nonce) :
    (nextJ A pcall0 crypto codec st tr).extra.first.params = st.extra.first.params ∧
    LogExtends st.extra.first.log (nextJ A pcall0 crypto codec st tr).extra.first.log := by
  have hE := nextJ_extra A pcall0 crypto codec st tr
  rcases tr with ⟨base, abs⟩
  have hgen : ((jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
      (wf A.opcodec)).extra' crypto codec pcall0 st
      (wire A (wf A.opcodec) (lsCall pcall0 codec) crypto codec st ⟨base, abs⟩)).first =
      AbstractReplicatedLogService.nextBase (wf A.opcodec) (lsCall pcall0 codec)
        crypto (AbstractProtocol2OptionalBroadcast.state1 st)
        (AbstractProtocol2OptionalBroadcast.transition1 codec
          (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)).ctx0
          st (wire A (wf A.opcodec) (lsCall pcall0 codec) crypto codec st ⟨base, abs⟩)) :=
    rfl
  have hfacts := (nextLog_facts (AbstractProtocol2OptionalBroadcast.state1 st)
    (AbstractProtocol2OptionalBroadcast.transition1 codec
      (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)).ctx0
      st (wire A (wf A.opcodec) (lsCall pcall0 codec) crypto codec st ⟨base, abs⟩))).1
  rcases base with g | ⟨dest, ctx, l⟩
  · cases g with
    | noop =>
      simp only at hE
      rw [hE]
      exact ⟨rfl, fun n h => ⟨h, rfl⟩⟩
    | tick =>
      simp only at hE
      rw [hE, hgen]
      exact ⟨rfl, hfacts⟩
    | stabilize =>
      simp only at hE
      rw [hE, hgen]
      exact ⟨rfl, hfacts⟩
  · simp only at hE
    rw [hE, hgen]
    exact ⟨rfl, hfacts⟩

theorem ls_next_decided {Private : Type} (wf : Runtime.Message → Bool)
    (pcall : AbstractReplicatedLogService.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (lst : AbstractReplicatedLogService.State Private)
    (d : NodeID) (c : ReplicatedLogServiceAPI.Context)
    (L : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractReplicatedLogService.ExtraTransition Private)
    (node : AbstractReplicatedLogService.Node)
    (hlg : ∀ k : Nat, k < node.exec → Dafny.IMap.Mem lst.extra.log k) :
    ∀ k : Nat, k < (AbstractReplicatedLogService.nextNodeLocal wf pcall crypto lst
      ⟨.local_ d c L, a⟩ node).exec → Dafny.IMap.Mem lst.extra.log k := by
  by_cases hT : (match (generalizing := false) L with | .timeout _ => True | _ => False)
  · rw [nextNodeLocal_timeout wf pcall crypto lst d c L a node hT]; exact hlg
  · rw [nextNodeLocal_exec wf pcall crypto lst d c L a node hT]
    exact (ls_positions pcall lst d _ c.checkRequest node hlg).2.2.2.1

theorem node_eq (pcall0 : ChildPC P1 LM) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result)
    (dest : NodeID) (ctx : ReplicaAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : JWitness P1 P3)
    (qy : Option (ReplicaImplementation.Query2 A.Result))
    (hI : Invar A st) (id : NodeID) (m : JNode A.Machine A.Result)
    (hm : HonestNode st.nodes id m) :
    ofLS A (nextJ A pcall0 crypto codec st ⟨.local_ dest ctx l, abs⟩)
      ((jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
        (wf A.opcodec)).node' crypto codec pcall0 st
        (wire A (wf A.opcodec) (lsCall pcall0 codec) crypto codec st
          ⟨.local_ dest ctx l, abs⟩) id m).first =
      nextNode (wf A.opcodec) (interpretPrivateCall A pcall0 codec) crypto codec
        (absSt A st)
        ⟨.local_ dest ctx l,
          interpretTransition A pcall0 crypto codec st ⟨.local_ dest ctx l, abs⟩ qy⟩
        id (ofLS A st m.first) := by
  obtain ⟨hp, hext⟩ := nextJ_log A pcall0 crypto codec st ⟨.local_ dest ctx l, abs⟩
  have hlg : ∀ k : Nat, k < m.first.exec → Dafny.IMap.Mem st.extra.first.log k :=
    (hI.2.2.1 id m hm).2.2.2.1
  by_cases hi : id = dest
  · subst hi
    have hn : st.nodes[id]? = some (some m) := hm
    have hj := jnode_eq A pcall0 crypto codec st id ctx l abs m hn id m
    simp only [↓reduceIte] at hj
    rw [hj]
    simp only [nextNode, ↓reduceIte]
    rw [ofLS_extend A _ _ _ hp hext (ls_next_decided _ _ _ _ _ _ _ _ _ hlg)]
    exact node_view A pcall0 crypto codec st id ctx l abs _ rfl m hn hI
  · have hw : ∃ c, wire A (wf A.opcodec) (lsCall pcall0 codec) crypto
        codec st ⟨.local_ dest ctx l, abs⟩ = ⟨.local_ dest c l, abs⟩ := by
      simp only [wire]
      split <;> exact ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := hw
    have hj := jnode_other A pcall0 crypto codec st dest c l abs id m hi
    rw [hc, hj]
    simp only [nextNode, Ne.symm hi, ↓reduceIte]
    exact ofLS_extend A _ _ _ hp hext hlg

theorem transition_node_condition_at (pcall0 : ChildPC P1 LM)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : JState P1 P3 A.Machine A.Result) (tr : JTransition P1 P3 Nonce)
    (qy : Option (ReplicaImplementation.Query2 A.Result)) (id : NodeID) :
    let vx := jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)
    let avx := spec (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) (P1 := JState P1 P3 A.Machine A.Result) (P3 := P3) (LM := LM)
      (Nonce := Nonce) A (wf A.opcodec)
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt crypto codec
      vx.ctx0 ReplicaImplementation.context
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).Invar
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).refst
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).refn
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).reftr
      (vx.extra' crypto codec pcall0)
      (avx.extra' crypto codec (interpretPrivateCall A pcall0))
      (vx.node' crypto codec pcall0)
      (avx.node' crypto codec (interpretPrivateCall A pcall0)) vx.Tickp
      (vx.Qyp crypto codec pcall0)
      (ProofBuilder.ContextStepAt (contextStep (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) (P1 := JState P1 P3 A.Machine A.Result)
        (P3 := P3) (LM := LM) (Nonce := Nonce) A) crypto codec
        (interpretPrivateCall A pcall0))
      st tr qy id := by
  intro vx avx h
  obtain ⟨hI, hq, hlt, hid, -⟩ := h
  rcases tr with ⟨base, abs⟩
  rcases base with g | ⟨dest, ctx, l⟩
  · obtain ⟨hp, hext⟩ := nextJ_log A pcall0 crypto codec st ⟨.global g, abs⟩
    have hm := honestNode_of_guard ⟨hlt, hid⟩
    dsimp only
    rw [restrict_eq_wire A (wf A.opcodec) pcall0 crypto codec st ⟨.global g, abs⟩ qy hq]
    exact ofLS_extend A _ _ _ hp hext (hI.2.2.1 id _ hm).2.2.2.1
  · dsimp only
    rw [restrict_eq_wire A (wf A.opcodec) pcall0 crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy hq]
    simp only [refinement, interp_eq]
    exact node_eq A pcall0 crypto codec st dest ctx l abs qy hI id _
      (honestNode_of_guard ⟨hlt, hid⟩)

theorem state_condition_at (pcall0 : ChildPC P1 LM) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM))
    (params : List (Option (ReplicaImplementation.Parameters A.Machine)))
    (hS : SizesAgree params) (st : JState P1 P3 A.Machine A.Result) :
    let vx := jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)
    let avx := spec (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) (P1 := JState P1 P3 A.Machine A.Result) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)
    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto codec
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).refst
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).refn
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).Invar
      (ProofBuilder.InitAt
        (ProofBuilder.mapParams ReplicaImplementation.pp params)
        (vx.Init pcall0
          (ProofBuilder.mapParams ReplicaImplementation.pp params)))
      (ProofBuilder.PublicInit params
        (avx.Init (interpretPrivateCall A pcall0) params))
      vx.Tickp avx.Tickp st := by
  intro vx avx
  refine ⟨fun hinit => ?_, fun _ => trivial⟩
  obtain ⟨hpat, -, hL, hX⟩ := hinit
  rw [mapParams_pp] at hpat hL hX
  obtain ⟨hLpub, hLinit⟩ := hL
  obtain ⟨hXpub, hXinit⟩ := hX
  obtain ⟨hn1, hlog, hcp, hv, hvv⟩ := hLinit
  have hXn : ∀ i x, HonestNode (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes) i x →
      x = AbstractExecutor.initNode st.extra.second.params.init := hXinit
  have hnm : ∀ n, ¬ Dafny.IMap.Mem st.extra.first.log n := by
    intro n hm
    simp [Dafny.IMap.Mem, show st.extra.first.log = _ from hlog] at hm
  have hlb : LogBounded st.extra.first.log := ⟨0, fun n hn => absurd hn (hnm n)⟩
  have hc0 : contig st.extra.first.log = 0 :=
    contig_unique _ _ _ ⟨contig_is _ hlb, hnm 0, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  refine ⟨?_, ⟨fun _ _ _ => rfl, ?_, ?_⟩⟩
  ·
    have hrec : ∀ i n, HonestNode st.nodes i n → ∃ p, HonestNode params i p ∧
        p.1.toPublicParameters = st.extra.first.params ∧
        p.2.toPublicParameters = st.extra.second.params := by
      intro i n hn
      obtain ⟨p, hp⟩ := (ProofBuilder.Params.honestNode_iff_of_honestNodes_eq hpat i).1
        ⟨n, hn⟩
      refine ⟨p, hp, hLpub i p.1 ?_, hXpub i p.2 ?_⟩
      · rw [ProofBuilder.Params.computeParams0_map]
        exact honestNode_map.2 ⟨p, hp, rfl⟩
      · rw [ProofBuilder.Params.computeParams1_map]
        exact honestNode_map.2 ⟨p, hp, rfl⟩
    refine ⟨fun i n hn => ?_, fun c hc => ?_, fun i n hn => ?_, hlb, fun x hx => ?_⟩
    · obtain ⟨p, hp, e1, e2⟩ := hrec i n hn
      obtain ⟨h1, h2⟩ := hS i p hp
      rw [← e1, ← e2]
      exact ⟨h1, h2⟩
    · have : c ∈ st.extra.first.checkpoints := hc
      rw [show st.extra.first.checkpoints = _ from hcp] at this
      exact absurd this (Set.notMem_empty c)
    · obtain ⟨p, hp, e1, e2⟩ := hrec i n hn
      obtain ⟨-, hi⟩ := hS i p hp
      have hiI : i < st.extra.first.params.issuers := by rw [← e1]; exact hi
      obtain ⟨h1, h2⟩ := honest_parts hn
      have e3 := hn1 i n.first h1
      have e4 := hXn i n.second h2
      set I := st.extra.first.params.issuers
      have hf0len : (fold A st.extra.second.params.dir.dir st.extra.first.log I
          st.extra.second.params.init 0).done.length = I := fold_size _ _ _ _ _ _
      have hf0 : ∀ j, j < I → (fold A st.extra.second.params.dir.dir
          st.extra.first.log I st.extra.second.params.init 0).done[j]! = [] := by
        intro j hj
        simp only [fold, ReplicaAPI.initLogged]
        rw [getElem!_pos _ j (by simpa using hj)]
        simp
      rw [e3, e4]
      refine ⟨hiI, Nat.le_refl 0,
          ⟨hf0len, fun n hn => absurd hn (Nat.not_lt_zero n), rfl, ?_⟩⟩
      · intro j hj
        show _ = ExecutorAPI.last _ (fold A
          st.extra.second.params.dir.dir st.extra.first.log I
          st.extra.second.params.init 0).done[j]!
        rw [hf0 j hj]
        simp [AbstractExecutor.initNode, ExecutorAPI.recent,
          ExecutorAPI.last, NatMap.getD_eq]
    · have hx' : x ∈ st.extra.first.vouchedVals := hx
      rw [show st.extra.first.vouchedVals = _ from hvv] at hx'
      exact absurd hx' (Set.notMem_empty x)
  ·
    simp only [refinement, interp_eq]
    refine ⟨hLpub, fun i x hx => ?_, hv⟩
    obtain ⟨b, hb, rfl⟩ := honestNode_map.1 hx
    have := hn1 i b.first (honest_parts hb).1
    simp only [ofLS, this]
  ·
    simp only [refinement, interp_eq]
    refine ⟨hXpub, ?_, ?_, ?_, fun i a ha => ?_⟩
    · show ({ mach := _, done := _ } : ReplicationServiceAPI.Logged A.toServiceType) = _
      simp only [absSt, absExtra, hc0]
      rfl
    · ext cv
      simp only [absSt, absExtra, reqsOfLog, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_exists]
      intro n hn
      rw [slotOf_not_mem _ n (hnm n)] at hn
      cases hn
    · ext cv
      simp only [absSt, absExtra, reqsOf, show st.extra.first.vouchedVals = _ from hvv,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_and, exists_false]
    · obtain ⟨b, hb, rfl⟩ := honestNode_map.1 ha
      have := hn1 i b.first (honest_parts hb).1
      funext j
      simp only [ofLS, this, AbstractReplicatedLogService.frontierAt,
        AbstractReplicatedLogService.cntsAt, AbstractReplicatedLogService.fold,
        AbstractReplicatedLogService.initLogged]
      simp only [Dafny.Seq.gen, getElem!_def, List.ofFn_const, List.getElem?_replicate]
      split_ifs <;> rfl

theorem query_condition_at (pcall0 : ChildPC P1 LM) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result)
    (id : NodeID) (evt : Event) (qy : ReplicaImplementation.Query2 A.Result)
    (hcod : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    let vx := jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)
    let avx := spec (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) (P1 := JState P1 P3 A.Machine A.Result) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)
    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).Invar
      (vx.Qyp crypto codec pcall0)
      (avx.Qyp crypto codec (interpretPrivateCall A pcall0))
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).refst
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).refn
      ReplicaImplementation.interface st id evt qy := by
  intro vx avx
  rintro ⟨hI, hl, hx⟩
  simp only [refinement, interp_eq]
  simp only [avx, spec, ProofBuilder.Vertex.build, QueryValid]
  rcases hn : st.nodes[id]? with _ | _ | n
  · simp only [ifHonest, absSt_getElem?, hn, Option.map_none]
  · simp only [ifHonest, absSt_getElem?, hn, Option.map_some, Option.map_none]
  have hn' : (absSt A st).nodes[id]? = some (some (ofLS A st n.first)) := by
    rw [absSt_getElem?, hn]; rfl
  simp only [ifHonest, hn']
  obtain ⟨h1, h2⟩ := honest_parts hn
  simp only [AbstractReplicatedLogService.spec, AbstractExecutor.spec,
    AbstractReplicatedLogService.QueryValid, AbstractExecutor.QueryValid] at hl hx
  change ifHonest (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes) id _ True at hl
  change ifHonest (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes) id _ True at hx
  rw [ifHonest_of_honestNode h1] at hl
  rw [ifHonest_of_honestNode h2] at hx
  obtain ⟨hd, hi⟩ := hl
  obtain ⟨-, hr⟩ := hx
  have hI' := hI
  obtain ⟨-, hcasts, hcore, hlb, -⟩ := hI
  have hc := hcore id n hn
  intro chk
  rw [advancedAt_honest A pcall0 codec st id evt chk n hn hI']
  simp only [ReplicaImplementation.interface, ReplicaImplementation.results]
  by_cases hrun : ReplicaAPI.logMessage codec evt = true
  · simp only [hrun, ↓reduceIte]
    rw [advanceOf_honest A (wf A.opcodec) (lsCall pcall0 codec) st id evt chk n hn]
    rw [hr, hi, hd]
    simp only [lsCall]
    rcases ha : AbstractReplicatedLogService.advancedAt
        (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec))
        (AbstractProtocol2OptionalBroadcast.state1 st) id evt chk n.first with _ | a
    · simp only [Option.map_none]
      simp [ExecutorAPI.allResults, applied_nil,
        ExecutorAPI.recoveredAll]
    · simp only [Option.map_some]
      obtain ⟨h1', h2', h3'⟩ := ls_advancedAt_ok _ _ id evt chk n.first a ha
      set lg := st.extra.first.log
      set I := st.extra.first.params.issuers
      have h6 : ∀ c, a.install = some c → a.stepped < c.1 ∧
          c ∈ st.extra.first.checkpoints := fun c hc => ⟨(h3' c hc).1, (h3' c hc).2.1⟩
      have hK := allResults_keyed A st.extra.second.params.dir lg
        st.extra.first.checkpoints I st.extra.second.params.init
        st.extra.second.params.allotment id n.first n.second
        (AbstractProtocol2OptionalBroadcast.state2 st).nodes.length a.stepped a.install
        hcod hcasts hc h1' h2' h6
      have hC := allResults_covers A st.extra.second.params.dir lg
        st.extra.first.checkpoints I st.extra.second.params.init
        st.extra.second.params.allotment id n.first n.second
        (AbstractProtocol2OptionalBroadcast.state2 st).nodes.length a.stepped a.install
        hcod hcasts hc h1' h2' h6
      obtain ⟨hC1, hC2⟩ := hC
      have hreach : instReach a.stepped a.install = a.reach := by
        unfold AbstractReplicatedLogService.Advance.reach instReach
        rcases a.install <;> rfl
      have hrd : ∀ k : Nat, k < a.reach → Dafny.IMap.Mem lg k := by
        unfold AbstractReplicatedLogService.Advance.reach
        rcases hi : a.install with _ | c
        · exact h2'
        · exact (h3' c hi).2.2
      simp only [hreach] at hK hC2
      have hfc := fold_to_contig A st.extra.second.params.dir.dir lg lg I
        st.extra.second.params.init a.reach hrd hlb (fun n h => ⟨h, rfl⟩)
      refine ⟨fun kr hkr hlt => ?_, fun i hi' c hc1 hc2 hc3 => ?_⟩
      · simp only [ExecutorAPI.allResults, List.mem_map] at hkr
        obtain ⟨kr0, hkr0, rfl⟩ := hkr
        have hk := hK kr0 hkr0 hlt
        refine ⟨?_, kr0.2, done_some_extends _ _ _ _ _ _ hfc hlt hk, rfl⟩
        have := (List.getElem?_eq_some_iff.mp hk).1
        show kr0.1.2 < AbstractReplicatedLogService.frontierAt (wf A.opcodec)
          (AbstractProtocol2OptionalBroadcast.state1 st) a.reach kr0.1.1
        rw [frontierAt_fold A st _ _ hlt]
        exact this
      · have hc1' : ((fold A st.extra.second.params.dir.dir lg I
            st.extra.second.params.init n.first.exec).done[i]!).length ≤ c := by
          rw [← frontierAt_fold A st _ i hi']; exact hc1
        have hc2' : ((fold A st.extra.second.params.dir.dir lg I
            st.extra.second.params.init a.reach).done[i]!).length ≤
            c + st.extra.second.params.allotment := by
          rw [← frontierAt_fold A st _ i hi']; exact hc2
        have hc3' : c < ((fold A st.extra.second.params.dir.dir lg I
            st.extra.second.params.init a.reach).done[i]!).length := by
          rw [← frontierAt_fold A st _ i hi']; exact hc3
        have hr' : ∃ r, ((i, c), r) ∈
            ExecutorAPI.applied A st.extra.second.params.dir.dir n.second.mach
              (AbstractReplicatedLogService.cmdsOf (wf A.opcodec) lg I n.first.exec
                a.stepped) ++
            ExecutorAPI.recoveredAll A.mcodec A.rcodec
              (AbstractExecutor.concrete st.extra.second.params.dir
                (AbstractProtocol2OptionalBroadcast.state2 st).nodes.length id
                st.extra.second.params.allotment n.second) a.install := by
          rcases hio : a.install with _ | c0
          · have hra : a.reach = a.stepped := by
              unfold AbstractReplicatedLogService.Advance.reach; rw [hio]
            rw [hra] at hc3'
            have := hC1 i hi' c hc1' hc3'
            rw [hio] at this
            exact this
          · rw [← hio]
            exact hC2 (by rw [hio]; rfl) i hi' c (Nat.sub_le_iff_le_add.mpr hc2') hc3'
        obtain ⟨r, hr'⟩ := hr'
        exact ⟨A.rcodec.enc r, by
          simp only [ExecutorAPI.allResults, List.mem_map]
          exact ⟨_, hr', rfl⟩⟩
  · simp only [hrun]
    rfl

theorem castsAgree_of_invar (st : JState P1 P3 A.Machine A.Result) (hI : Invar A st) :
    AbstractReplicatedLogService.CastsAgree
      (AbstractProtocol2OptionalBroadcast.state1 st) :=
  fun c1 c2 h1 h2 he => castsAgree_ok A _ _ _ _ _ _ hI.2.1 c1 c2 ⟨h1, h2, he⟩

theorem abs_honest_inv (st : JState P1 P3 A.Machine A.Result)
    {h : Nat} {a : Node} (ha : HonestNode (absSt A st).nodes h a) :
    ∃ n, HonestNode st.nodes h n ∧ a = ofLS A st n.first := by
  have ha' : (absSt A st).nodes[h]? = _ := ha
  rw [absSt_getElem?] at ha'
  rcases hn : st.nodes[h]? with _ | _ | n
  · rw [hn] at ha'; cases ha'
  · rw [hn] at ha'; cases ha'
  · rw [hn] at ha'
    exact ⟨n, hn, (Option.some.inj (Option.some.inj ha')).symm⟩

theorem fair_core (pcall0 : ChildPC P1 LM)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : JState P1 P3 A.Machine A.Result)
    (atr : Transition (JState P1 P3 A.Machine A.Result) P3 Nonce)
    (t1 : AbstractReplicatedLogService.Transition P1 Nonce) (task : Task)
    (hca : AbstractReplicatedLogService.CastsAgree
      (AbstractProtocol2OptionalBroadcast.state1 st))
    (hb : (∃ g, t1.base = .global g ∧ lsBase codec atr = .global g) ∨
      ∃ d c1 c2 l1, t1.base = .local_ d c1 l1 ∧
        lsBase codec atr = .local_ d c2 l1 ∧
        ∀ n, HonestNode st.nodes d n →
          ofLS A st (AbstractReplicatedLogService.nextNodeLocal (wf A.opcodec)
            (lsCall pcall0 codec) crypto
            (AbstractProtocol2OptionalBroadcast.state1 st) t1 n.first) =
          stepNode (wf A.opcodec) codec (interpretPrivateCall A pcall0 codec) crypto
            (absSt A st) atr (ofLS A st n.first))
    (hf : AbstractReplicatedLogService.Fair (wf A.opcodec) (lsCall pcall0 codec) crypto
      task.toLS (AbstractProtocol2OptionalBroadcast.state1 st) t1) :
    Fair (wf A.opcodec) (interpretPrivateCall A pcall0 codec) crypto codec task
      (absSt A st) atr := by
  rcases task with ⟨h, src⟩
  intro node hn hen
  obtain ⟨m, hm, rfl⟩ := abs_honest_inv A st hn
  obtain ⟨⟨a, ha, hk, hcase⟩, hc, hs⟩ := hen
  obtain ⟨n1, hn1, rfl⟩ := abs_honest_inv A st ha
  have hcase' : (∃ m' x, HonestNode (AbstractProtocol2OptionalBroadcast.state1 st).nodes m' x ∧
        AbstractReplicatedLogService.frontierAt (wf A.opcodec)
          (AbstractProtocol2OptionalBroadcast.state1 st) n1.first.exec src <
        AbstractReplicatedLogService.frontierAt (wf A.opcodec)
          (AbstractProtocol2OptionalBroadcast.state1 st) x.exec src) ∨
      ∀ m' x, HonestNode (AbstractProtocol2OptionalBroadcast.state1 st).nodes m' x →
        AbstractReplicatedLogService.frontierAt (wf A.opcodec)
          (AbstractProtocol2OptionalBroadcast.state1 st) x.exec src =
        AbstractReplicatedLogService.frontierAt (wf A.opcodec)
          (AbstractProtocol2OptionalBroadcast.state1 st) n1.first.exec src ∧
        (src, AbstractReplicatedLogService.frontierAt (wf A.opcodec)
          (AbstractProtocol2OptionalBroadcast.state1 st) n1.first.exec src) ∈ x.held := by
    rcases hcase with ⟨m2, mnode, hm2, hlt⟩ | hall
    · obtain ⟨n2, hn2, rfl⟩ := abs_honest_inv A st hm2
      exact Or.inl ⟨m2, n2.first, (honest_parts hn2).1, hlt⟩
    · refine Or.inr fun m' x hx => ?_
      obtain ⟨n, hn', rfl⟩ := ls_honest_inv st hx
      exact hall m' _ (absSt_honest A st hn')
  have := hf m.first (honest_parts hm).1 ⟨⟨n1.first, (honest_parts hn1).1, hk, hcase'⟩,
    hc, hca, hs⟩
  rcases hb with ⟨g, h1, h2⟩ | ⟨d, c1, c2, l1, h1, h2, hnl⟩
  · rw [h1] at this; exact this.elim
  · rw [h1] at this; rw [h2]
    cases l1 with
    | message a b m' p =>
      obtain ⟨e, hlt⟩ := this
      subst e
      exact ⟨rfl, by rw [← hnl m hm]; exact hlt⟩
    | _ => exact this.elim

theorem transition_task_condition_at (pcall0 : ChildPC P1 LM)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (atask : Task) (st : JState P1 P3 A.Machine A.Result)
    (tr : JTransition P1 P3 Nonce)
    (qy : Option (ReplicaImplementation.Query2 A.Result)) :
    let vx := jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)
    let avx := spec (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) (P1 := JState P1 P3 A.Machine A.Result) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto codec
      vx.ctx0 ReplicaImplementation.context
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).Invar
      Orders.Nat_
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).refst
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).refn
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).reftr
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).measure
      (vx.extra' crypto codec pcall0) (vx.node' crypto codec pcall0) vx.Tickp
      (vx.Qyp crypto codec pcall0) (vx.Fair crypto codec pcall0)
      (avx.Fair crypto codec (interpretPrivateCall A pcall0))
      (ProofBuilder.ContextStepAt (contextStep (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) (P1 := JState P1 P3 A.Machine A.Result) (P3 := P3) (LM := LM)
        (Nonce := Nonce) A) crypto codec (interpretPrivateCall A pcall0))
      atask st tr qy := by
  intro vx avx
  rintro ⟨hI, hq, -⟩
  dsimp only
  rw [restrict_eq_wire A (wf A.opcodec) pcall0 crypto codec st tr qy hq]
  simp only [refinement, interp_eq]
  by_cases hf : (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A
      (wf A.opcodec)).Fair crypto codec pcall0 (.first atask.toLS) st
      (wire A (wf A.opcodec) (lsCall pcall0 codec) crypto codec st tr)
  · left
    have hca := castsAgree_of_invar A st hI
    apply fair_core A pcall0 crypto codec
      st _ (AbstractProtocol2OptionalBroadcast.transition1 codec
        (jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)).ctx0
        st (wire A (wf A.opcodec) (lsCall pcall0 codec) crypto codec st
          tr)) atask hca _ hf
    rcases tr with ⟨base, abs⟩
    rcases base with g | ⟨dest, ctx, l⟩
    · left
      refine ⟨g, rfl, ?_⟩
      cases g <;> rfl
    · right
      rcases hn : st.nodes[dest]? with _ | _ | n
      rotate_left 2
      · rw [ltr_honest A _ _ crypto codec st dest ctx l abs n hn]
        refine ⟨dest, _, _, lsLabel codec l, rfl, rfl, fun m hm => ?_⟩
        have e : m = n := hm.unique hn
        subst e
        exact node_view A pcall0 crypto codec st dest ctx l abs _ rfl m hn hI
      all_goals
        rw [ltr_dishonest A _ _ crypto codec st dest ctx l abs (fun n h => by
          rw [hn] at h; cases h)]
        refine ⟨dest, _, _, lsLabel codec l, rfl, rfl, fun m hm => ?_⟩
        have hm' : st.nodes[dest]? = some (some m) := hm
        rw [hn] at hm'; cases hm'
  · right; right
    refine ⟨hf, ?_, ?_⟩ <;> trivial

theorem context_condition_at (pcall0 : ChildPC P1 LM) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : JState P1 P3 A.Machine A.Result)
    (tr : JTransition P1 P3 Nonce)
    (qy : Option (ReplicaImplementation.Query2 A.Result)) :
    let vx := jspec (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A (wf A.opcodec)
    ProofBuilder.TransparentSemiReducedConditionsContextAt crypto codec
      vx.ctx0 ReplicaImplementation.context
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).Invar
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).refst
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).refn
      (refinement (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0).reftr
      (vx.Qyp crypto codec pcall0)
      (ProofBuilder.ContextStepAt (jcontextStep (P1 := P1) (P3 := P3) (LM := LM)
        (Nonce := Nonce) A (wf A.opcodec)) crypto codec pcall0)
      (ProofBuilder.ContextStepAt (contextStep (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) (P1 := JState P1 P3 A.Machine A.Result) (P3 := P3) (LM := LM)
        (Nonce := Nonce) A) crypto codec (interpretPrivateCall A pcall0))
      st tr qy := by
  intro vx
  rintro ⟨hI, hq, hc⟩
  dsimp only
  rw [restrict_eq_wire A (wf A.opcodec) pcall0 crypto codec st tr qy hq]
  simp only [refinement, interp_eq] at hc
  refine ⟨?_, trivial⟩
  show AbstractReplicatedLogService.ContextStep
    (AbstractProtocol2OptionalBroadcast.state1 st)
    (AbstractProtocol2OptionalBroadcast.transition1 codec vx.ctx0 st
      (wire A (wf A.opcodec) (lsCall pcall0 codec) crypto codec st tr))
  change LogContextStep codec (absSt A st)
      ⟨tr.base, interpretTransition A pcall0 crypto codec st tr qy⟩ ∧
    ReqsContextOf (absSt A st)
      ⟨tr.base, interpretTransition A pcall0 crypto codec st tr qy⟩
      (absSt A st).extra.first.vouchedReqs at hc
  rw [logContextStep_iff codec, reqsContextOf_iff codec] at hc
  rcases tr with ⟨base, abs⟩
  rcases base with g | ⟨dest, ctx, l⟩
  · trivial
  · rcases hn : st.nodes[dest]? with _ | _ | n
    rotate_left 2
    · rw [ltr_honest A _ _ crypto codec st dest ctx l abs n hn]
      intro hh
      have hh' := (lsState_absSt_honest A st dest).1 hh
      obtain ⟨⟨h1, -, h2, h3, h4, h5⟩, h6⟩ := hc.1 hh'
      obtain ⟨h7, -⟩ := hc.2 hh'
      refine ⟨⟨h1, fun x hx => ?_, h2, h3, h4, h5⟩, h6⟩
      exact batchCheck_rebuild _ (fun p v hpv => (h5 p v hpv).1) x (hI.2.2.2.2 x hx)
        (fun cv hcv => h7 cv ⟨x, hx, hcv⟩)
    all_goals
      rw [ltr_dishonest A _ _ crypto codec st dest ctx l abs (fun n h => by
        rw [hn] at h; cases h)]
      rintro ⟨m, hm⟩
      obtain ⟨n', hn', -⟩ := ls_honest_inv st hm
      have hn'' : st.nodes[dest]? = some (some n') := hn'
      rw [hn] at hn''; cases hn''

theorem traversal (init0 : A.Machine) (pcall0 : ChildPC P1 LM)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (params : List (Option (ReplicaImplementation.Parameters A.Machine)))
    (hS : SizesAgree params)
    (hcod : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    ProofBuilder.TransparentSemiReducedConditions crypto codec
      ((proof (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A init0).ref
        pcall0 params crypto)
      ReplicaImplementation.context ReplicaImplementation.interface
      (ProofBuilder.mapParams ReplicaImplementation.pp params) params
      (jspec A (wf A.opcodec)) pcall0 (spec (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) A (wf A.opcodec)) (interpretPrivateCall A pcall0)
      (jcontextStep A (wf A.opcodec)) (contextStep (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters) A) := by
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ :=
    side_conditions (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce) A pcall0
      crypto codec
  exact ⟨Orders.nat_spec, hs1, hs2, hs3, hs4, hs5,
    fun st => state_condition_at A pcall0 crypto codec params hS st,
    fun st id evt qy => query_condition_at A pcall0 crypto codec st id evt qy hcod,
    fun st tr qy => transition_condition_at A pcall0 crypto codec st tr qy hcod,
    fun st tr qy id =>
      transition_node_condition_at A pcall0 crypto codec st tr qy id,
    fun atask st tr qy =>
      transition_task_condition_at A pcall0 crypto codec atask st tr qy,
    fun st tr qy => context_condition_at A pcall0 crypto codec st tr qy⟩

theorem proof_ok (init0 : A.Machine) [DecidableEq LM]
    (hcod : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec) :
    ProofBuilder.EdgeOk (proof (P1 := P1) (P3 := P3) (LM := LM) (Nonce := Nonce)
      A init0) := by
  intro pcall crypto addr codec params hS
  exact ⟨param_refinement params, traversal A init0 pcall crypto codec params hS hcod⟩

end ReplicaRestriction
