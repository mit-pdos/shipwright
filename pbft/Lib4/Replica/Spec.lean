import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.ReplicaAPI
import Framework.Link.Spec

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open Classical

namespace AbstractReplica

variable {PrivParams P1 P3 LM Nonce : Type}

abbrev LSMessage (M : Type) := ReplicatedLogServiceAPI.Message3 M

abbrev Message (M : Type) := ReplicaAPI.Message M

abbrev MessageL (LM : Type) := ReplicaAPI.MessageL LM

structure LogState (P1 Machine Result : Type) where
  params : ReplicatedLogServiceAPI.PublicParameters
  priv : P1
  mach : Machine
  done : List (List Result)
  logReqs : Set ClientValueCodec.ClientValue
  vouched : Set (ProtocolDefinitions.ViewProof × ProtocolDefinitions.Value)
  vouchedReqs : Set ClientValueCodec.ClientValue

def LogState.logged {T : ReplicationServiceAPI.ServiceType}
    (e : LogState P1 T.Machine T.Result) : ReplicationServiceAPI.Logged T :=
  { mach := e.mach, done := e.done }

structure Node where
  frontier : NodeID → Counter
  held : Finset CoreAPI.Key
  deriving Inhabited

structure LogWitness (P1 : Type) where
  priv : P1
  ops : List ClientValueCodec.ClientValue
  logReqs : Set ClientValueCodec.ClientValue
  vouched : Set (ProtocolDefinitions.ViewProof × ProtocolDefinitions.Value)
  vouchedReqs : Set ClientValueCodec.ClientValue
  relayed : Option CoreAPI.Key

structure ExecState (P3 Machine : Type) where
  params : ExecutorAPI.PublicParameters Machine
  priv : P3

structure ExecWitness (P3 : Type) where
  priv : P3

abbrev ExtraState (P1 P3 Machine Result : Type) :=
  JoinToExample.X2 (LogState P1 Machine Result) (ExecState P3 Machine)

abbrev ExtraTransition (P1 P3 : Type) :=
  JoinToExample.X2 (LogWitness P1) (ExecWitness P3)

inductive Task where
  | advanceF (h : NodeID) (src : NodeID)

structure Advance where
  stepped : NodeID → Counter
  reach : NodeID → Counter

structure PrivateCall (P1 : Type) where
  advance : P1 → NodeID → Event → ReplicatedLogServiceAPI.CheckQ → Option Advance

abbrev State (P1 P3 Machine Result : Type) :=
  ProofBuilder.AbstractState (ExtraState P1 P3 Machine Result) Node

abbrev Transition (P1 P3 Nonce : Type) :=
  AbstractNetwork.Transition ReplicaAPI.Context Nonce (ExtraTransition P1 P3)

abbrev sig (PC P1 P3 Machine Result M : Type) :
    ProofBuilder.Sig (ReplicaAPI.Parameters PrivParams Machine) PC M :=
  .mk (ExtraState P1 P3 Machine Result) (ExtraTransition P1 P3) Node
    ReplicaAPI.Context ReplicaAPI.Query Task

def lsLabel (codec : Codec.Bytes (MessageL LM))
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    EnumeratedNetwork.LocalTransition Nonce :=
  match l with
  | .message created src msg presigs =>
    match codec.dec msg with
    | some (.first _) => .message created src msg presigs
    | _ => .interrupt
  | .interrupt => .interrupt
  | .timeout t => .timeout t

def lsCtxOf (ctx : ReplicaAPI.Context) : ReplicatedLogServiceAPI.Context :=
  { incoming := ctx.incoming, readRequest := ctx.readRequest,
    checkRequest := ctx.checkRequest, snapshot := fun _ => ByteArray.empty }

def lsBase (codec : Codec.Bytes (MessageL LM)) (tr : Transition P1 P3 Nonce) :
    EnumeratedNetwork.Transition ReplicatedLogServiceAPI.Context Nonce :=
  match tr.base with
  | .global g => .global g
  | .local_ dest ctx l => .local_ dest (lsCtxOf ctx) (lsLabel codec l)

def AdvanceOk {Machine Result : Type} (st : State P1 P3 Machine Result) (n : Node)
    (a : Advance) : Prop :=
  ∀ i, i < st.extra.first.params.issuers →
    n.frontier i ≤ a.stepped i ∧ a.stepped i ≤ a.reach i ∧
    a.reach i ≤ (st.extra.first.done[i]!).length

noncomputable def advancedAt {Machine Result : Type}
    (codec : Codec.Bytes (MessageL LM)) (pcall : PrivateCall P1)
    (st : State P1 P3 Machine Result) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) (n : Node) : Option Advance :=
  if ReplicaAPI.logMessage codec evt then
    match pcall.advance st.extra.first.priv id evt chk with
    | some a => if AdvanceOk st n a then some a else none
    | none => none
  else none

def steppedOf (a : Option Advance) (n : Node) : NodeID → Counter :=
  match a with
  | some a => a.stepped
  | none => n.frontier

def reachOf (a : Option Advance) (n : Node) : NodeID → Counter :=
  match a with
  | some a => a.reach
  | none => n.frontier

def checkedPairsOf {Machine Result : Type} (st : State P1 P3 Machine Result)
    (tr : Transition P1 P3 Nonce) :
    Set (ProtocolDefinitions.ViewProof × ProtocolDefinitions.Value) :=
  match tr.base with
  | .local_ dest ctx _ =>
    if ∃ node, HonestNode st.nodes dest node then
      {x | ctx.checkRequest x.1 () = some x.2}
    else ∅
  | .global _ => ∅

noncomputable def nextVouched {Machine Result : Type}
    (st : State P1 P3 Machine Result) (tr : Transition P1 P3 Nonce) :
    Set (ProtocolDefinitions.ViewProof × ProtocolDefinitions.Value) :=
  if tr.abs.first.vouched ⊆ st.extra.first.vouched ∪ checkedPairsOf st tr then
    tr.abs.first.vouched
  else st.extra.first.vouched

def checkedReqsOf {Machine Result : Type} (st : State P1 P3 Machine Result)
    (tr : Transition P1 P3 Nonce) : Set ClientValueCodec.ClientValue :=
  match tr.base with
  | .local_ dest ctx _ =>
    if ∃ node, HonestNode st.nodes dest node then
      {cv | ∃ p, ctx.checkRequest p () = some (ClientValueCodec.encode cv)}
    else ∅
  | .global _ => ∅

noncomputable def nextVouchedReqs {Machine Result : Type}
    (codec : Codec.Bytes (MessageL LM)) (st : State P1 P3 Machine Result)
    (tr : Transition P1 P3 Nonce) : Set ClientValueCodec.ClientValue :=
  if tr.abs.first.vouchedReqs ⊆ st.extra.first.vouchedReqs ∪
      checkedReqsOf st tr then tr.abs.first.vouchedReqs
  else st.extra.first.vouchedReqs

noncomputable def nextExtra (A : ReplicationServiceAPI.App)
    (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 A.Machine A.Result) (tr : Transition P1 P3 Nonce) :
    ExtraState P1 P3 A.Machine A.Result :=
  let e := st.extra.first
  let w := tr.abs.first
  let xp := st.extra.second.params
  let vr' := nextVouchedReqs codec st tr
  let isLocal : Prop := match tr.base with
    | .local_ _ _ _ => True
    | .global _ => False
  let reqs' := if isLocal ∧ e.logReqs ⊆ w.logReqs ∧
      w.logReqs ⊆ e.logReqs ∪ vr' then w.logReqs else e.logReqs
  let lg' := if isLocal ∧ ∀ cv ∈ w.ops, cv ∈ reqs' then
      w.ops.foldl (ReplicaAPI.applyCV A xp.dir.dir e.params.issuers)
        e.logged
    else e.logged
  { first :=
      { params := e.params, priv := w.priv, mach := lg'.mach, done := lg'.done,
        logReqs := reqs',
        vouched := nextVouched st tr,
        vouchedReqs := vr' },
    second := { st.extra.second with priv := tr.abs.second.priv } }

def RoomAt {Machine Result : Type} (st : State P1 P3 Machine Result) (n : Node)
    (cnt : NodeID → Counter) (k : CoreAPI.Key) : Prop :=
  let kept := n.held.filter (fun k => k.2 ≥ cnt k.1)
  k.1 < st.extra.first.params.issuers ∧
  k ∉ n.held ∧
  k.2 ≥ cnt k.1 ∧
  kept.card < st.extra.first.params.capacity ∧
  ReplicatedLogServiceAPI.heldOf kept k.1 < st.extra.first.params.allotment

def AdmitOk {Machine Result : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P3 Machine Result) (n : Node) (cnt : NodeID → Counter)
    (c : CoreAPI.Candidate) : Prop :=
  RoomAt st n cnt c.key ∧
  wf (ClientValueCodec.decode c.val).pay = true ∧
  c.ok () = true

def RelayOk {Machine Result : Type} (st : State P1 P3 Machine Result)
    (chk : ReplicatedLogServiceAPI.CheckQ) (n : Node) (cnt : NodeID → Counter)
    (k : CoreAPI.Key) : Prop :=
  RoomAt st n cnt k ∧
  ∃ p v, chk p () = some v ∧ ReplicatedLogServiceAPI.keyOfVal v = k

noncomputable def nodeAfter {Machine Result : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P3 Machine Result) (inc : Unit → Option CoreAPI.Candidate)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (ll : EnumeratedNetwork.LocalTransition Nonce) (relayed : Option CoreAPI.Key)
    (n : Node) (cm f' : NodeID → Counter) : Node :=
  let handoff : Finset CoreAPI.Key :=
    match ll, inc () with
    | .interrupt, some c => if AdmitOk wf st n cm c then {c.key} else ∅
    | _, _ => ∅
  let relay : Finset CoreAPI.Key :=
    match ll, relayed with
    | .message _ _ _ _, some k =>
      if RelayOk st chk n cm k then {k} else ∅
    | _, _ => ∅
  { frontier := f',
    held := (n.held ∪ handoff ∪ relay).filter (fun k => k.2 ≥ f' k.1) }

noncomputable def stepNode {Machine Result : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (MessageL LM)) (pcall : PrivateCall P1)
    (crypto : Cryptosystem Nonce) (st : State P1 P3 Machine Result)
    (tr : Transition P1 P3 Nonce) (n : Node) : Node :=
  match tr.base with
  | .local_ dest ctx l =>
    match lsLabel codec l with
    | .timeout _ => n
    | ll =>
      let a := advancedAt codec pcall st dest
        (EnumeratedNetwork.transitionEvent crypto tr.base) ctx.checkRequest n
      nodeAfter wf st ctx.incoming ctx.checkRequest ll tr.abs.first.relayed n
        (steppedOf a n) (reachOf a n)
  | .global _ => n

noncomputable def nextNode {Machine Result : Type} (wf : Runtime.Message → Bool)
    (pcall : PrivateCall P1) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (st : State P1 P3 Machine Result)
    (tr : Transition P1 P3 Nonce) (id : NodeID) (n : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest = id then stepNode wf codec pcall crypto st tr n else n
  | .global _ => n

noncomputable def QueryValidHelper (A : ReplicationServiceAPI.App)
    (pcall : PrivateCall P1) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 A.Machine A.Result) (id : NodeID) (evt : Event)
    (q : ReplicaAPI.Query) (n : Node) : Prop :=
  let I := st.extra.first.params.issuers
  let allot := st.extra.second.params.allotment
  ∀ chk, match advancedAt codec pcall st id evt chk n with
  | none => q.results chk = []
  | some a =>
    (∀ kr ∈ q.results chk, kr.1.1 < I →
      kr.1.2 < a.reach kr.1.1 ∧
      ∃ v, ((st.extra.first.done[kr.1.1]!)[kr.1.2]? = some v) ∧
        kr.2 = A.rcodec.enc v) ∧
    (∀ i, i < I → ∀ c, n.frontier i ≤ c → a.reach i ≤ c + allot →
      c < a.reach i → ∃ r, ((i, c), r) ∈ q.results chk)

noncomputable def QueryValid (A : ReplicationServiceAPI.App)
    (pcall : PrivateCall P1) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 A.Machine A.Result) (id : NodeID) (evt : Event)
    (q : ReplicaAPI.Query) : Prop :=
  ifHonest st.nodes id (QueryValidHelper A pcall codec st id evt q) True

def Configured {Machine Result : Type} (st : State P1 P3 Machine Result) : Prop :=
  ReplicatedLogServiceAPI.ServiceConfigured st.extra.first.params.issuers
    st.extra.first.params

def AdvanceEnabled {Machine Result : Type} (st : State P1 P3 Machine Result)
    (h src : NodeID) : Prop :=
  (∃ node, HonestNode st.nodes h node ∧
    (∃ k, (src, k) ∈ node.held) ∧
    ((∃ m mnode, HonestNode st.nodes m mnode ∧
        node.frontier src < mnode.frontier src) ∨
      ∀ m mnode, HonestNode st.nodes m mnode →
        mnode.frontier src = node.frontier src ∧
        (src, node.frontier src) ∈ mnode.held)) ∧
  Configured st ∧
  st.stable = true

noncomputable def Fair {Machine Result : Type} (wf : Runtime.Message → Bool)
    (pcall : PrivateCall P1) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (task : Task)
    (st : State P1 P3 Machine Result) (tr : Transition P1 P3 Nonce) : Prop :=
  match task with
  | .advanceF h src =>
    ∀ node, HonestNode st.nodes h node → AdvanceEnabled st h src →
      match lsBase codec tr with
      | .local_ dest _ (.message _ _ _ _) =>
        dest = h ∧ node.frontier src <
          (stepNode wf codec pcall crypto st tr node).frontier src
      | _ => False

def LSInit {Machine Result : Type}
    (params : List (Option (ReplicaAPI.Parameters PrivParams Machine)))
    (st : State P1 P3 Machine Result) : Prop :=
  ProofBuilder.Params.PublicAt
    ReplicatedLogServiceAPI.Parameters.toPublicParameters st.extra.first.params
    (JoinNetwork2.computeParams0 params) ∧
  (∀ i n, HonestNode st.nodes i n → n.held = ∅) ∧
  st.extra.first.vouched = ∅

def Init {T : ReplicationServiceAPI.ServiceType}
    (params : List (Option (ReplicaAPI.Parameters PrivParams T.Machine)))
    (st : State P1 P3 T.Machine T.Result) : Prop :=
  LSInit params st ∧
  ProofBuilder.Params.PublicAt
    (fun p : ExecutorAPI.Parameters T.Machine => p.toPublicParameters)
    st.extra.second.params (JoinNetwork2.computeParams1 params) ∧
  st.extra.first.logged = ReplicaAPI.initLogged
    st.extra.first.params.issuers st.extra.second.params.init ∧
  st.extra.first.logReqs = ∅ ∧
  st.extra.first.vouchedReqs = ∅ ∧
  ∀ i n, HonestNode st.nodes i n → n.frontier = fun _ => 0

noncomputable def spec (A : ReplicationServiceAPI.App) (wf : Runtime.Message → Bool) :
    ProofBuilder.Vertex
      (sig (PrivParams := PrivParams) (Codec.Bytes (MessageL LM) → PrivateCall P1) P1 P3
        A.Machine A.Result (MessageL LM))
      Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ params => Init (T := A.toServiceType) (P1 := P1) (P3 := P3)
        params,
      Qyp := fun _ codec pcall0 => QueryValid A (pcall0 codec) codec,
      extra' := fun _ codec _ => nextExtra A codec,
      node' := fun crypto codec pcall0 => nextNode wf (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair wf (pcall0 codec) crypto codec }

def LogContextStep {Machine Result : Type} (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 Machine Result) (tr : Transition P1 P3 Nonce) : Prop :=
  match lsBase codec tr with
  | .local_ dest ctx l =>
    (∃ node, HonestNode st.nodes dest node) →
      ((∀ p v, (p, v) ∈ st.extra.first.vouched → ctx.checkRequest p () = some v) ∧
      (∀ p c, ctx.readRequest p = some c →
        c.proof = p ∧ ReplicatedLogServiceAPI.keyOfVal c.val = c.key ∧
        (c.ok () = true ↔ ctx.checkRequest p () = some c.val)) ∧
      (∀ p v, ctx.checkRequest p () = some v →
        ∃ c, ctx.readRequest p = some c ∧ c.val = v) ∧
      (∀ c, ctx.incoming () = some c → c.ok () = true →
        ctx.checkRequest c.proof () = some c.val ∧
          ReplicatedLogServiceAPI.keyOfVal c.val = c.key) ∧
      (∀ p v, ctx.checkRequest p () = some v →
        ClientValueCodec.isBatch p = false ∧ ClientValueCodec.isBatch v = false)) ∧
      (match l with
       | .message _ _ _ _ => ctx.incoming () = none
       | _ => True)
  | .global _ => True

def ReqsContextOf {Machine Result : Type} (st : State P1 P3 Machine Result)
    (tr : Transition P1 P3 Nonce) (R : Set ClientValueCodec.ClientValue) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    (∃ node, HonestNode st.nodes dest node) →
      (∀ cv ∈ R, ∃ p, ctx.checkRequest p () = some (ClientValueCodec.encode cv)) ∧
      (∀ p v, ctx.checkRequest p () = some v →
        ClientValueCodec.encode (ClientValueCodec.decode v) = v)
  | .global _ => True

noncomputable def contextStep (A : ReplicationServiceAPI.App) :
    (sig (PrivParams := PrivParams) (Codec.Bytes (MessageL LM) → PrivateCall P1) P1 P3
      A.Machine A.Result (MessageL LM)).ContextStep Nonce :=
  some fun _ codec _ st tr =>
    LogContextStep codec st tr ∧ ReqsContextOf st tr st.extra.first.vouchedReqs

noncomputable def proofSpec (A : ReplicationServiceAPI.App)
    (wf : Runtime.Message → Bool) :
    ProofBuilder.Spec
      (sig (PrivParams := PrivParams) (Codec.Bytes (MessageL LM) → PrivateCall P1) P1 P3
        A.Machine A.Result (MessageL LM)) Nonce :=
  { ParamsOk := ProofBuilder.TreeFrom2ParamsOk
      (ProofBuilder.Params.Agree
        ReplicatedLogServiceAPI.Parameters.toPublicParameters)
      (ProofBuilder.Params.Agree
        (fun p : ExecutorAPI.Parameters A.Machine => p.toPublicParameters)),
    vx := spec (PrivParams := PrivParams) A wf }

end AbstractReplica
