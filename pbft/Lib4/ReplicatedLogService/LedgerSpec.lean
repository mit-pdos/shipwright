import Lib4.ReplicatedLogService.Spec
import Framework.HonestNodeProof

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical
open AbstractReplicatedLogService (Counter Parameters ExtraState
  ExtraTransition Transition nextLog nextVouched nextVouchedVals
  ContextStep CastsAgree)
open ReplicatedLogServiceAPI (keyOfVal heldOf ServiceConfigured)

namespace LedgerLogService

variable {Private Message Nonce : Type}
variable {PrivParams : Type}

structure Node where
  ledger : ExecutionLedger.Ledger
  held : Finset CoreAPI.Key
  deriving Inhabited

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure PrivateCall (Private : Type) where
  decision : Private → NodeID → Event → ReplicatedLogServiceAPI.CheckQ →
    ExecutionLedger.Decision
  stable : Private → NodeID → Event → ReplicatedLogServiceAPI.CheckQ →
    Option (SeqNum × List Counter × Runtime.Message)

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig (ReplicatedLogServiceAPI.Parameters PrivParams) PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := ReplicatedLogServiceAPI.Context
  Query := ReplicatedLogServiceAPI.Query
  Task := Empty
  Pub := Parameters
  toPublic := ReplicatedLogServiceAPI.Parameters.toPublicParameters
  paramsOf := (·.params)

abbrev Vertex (PC PrivParams Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig (PrivParams := PrivParams) PC Private Message) Nonce

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node =
      { ledger := ExecutionLedger.init, held := ∅ }

def Init (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  st.extra.log = (fun _ => none) ∧
  st.extra.checkpoints = ∅ ∧
  st.extra.vouched = ∅ ∧
  st.extra.vouchedVals = ∅

noncomputable def recorded (pcall : PrivateCall Private) (st : State Private)
    (id : NodeID) (evt : Event) (chk : ReplicatedLogServiceAPI.CheckQ) :
    ExecutionLedger.Decision :=
  let d := pcall.decision st.extra.priv id evt chk
  match d with
  | some dv =>
    if ∃ h : Dafny.IMap.Mem st.extra.log dv.1, Dafny.IMap.get st.extra.log
        dv.1 h = dv.2 then
      d
    else
      none
  | none => none

noncomputable def stepped (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) (node : Node) :
    ExecutionLedger.Ledger :=
  match tr.base with
  | .local_ dest ctx l =>
    let isMessage : Bool := match l with
      | .message _ _ _ _ => true
      | _ => false
    (ExecutionLedger.step wf st.extra.params.issuers st.extra.params.period node.ledger
      (recorded pcall st dest (EnumeratedNetwork.transitionEvent crypto tr.base)
        ctx.checkRequest)
        isMessage).1
  | .global _ => node.ledger

noncomputable def cast_ (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) :
    Option (SeqNum × List Counter × Runtime.Message) :=
  match tr.base with
  | .local_ dest ctx l =>
    if (match l with | .timeout _ => True | _ => False) then
      none
    else
      ifHonest st.nodes dest (fun node =>
        let ledger :=
            LedgerLogService.stepped wf pcall crypto st tr node
        if ExecutionLedger.reaches node.ledger ledger st.extra.params.period =
            true ∧ ledger.exec > ledger.low then
          some (ledger.exec, ExecutionLedger.counters ledger st.extra.params.issuers,
              ctx.snapshot ())
        else
          none) none
  | .global _ => none

noncomputable def nextCheckpoints (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) :
    Set (SeqNum × List Counter × Runtime.Message) :=
  match tr.base with
  | .local_ _ _ _ =>
    let c := cast_ wf pcall crypto st tr
    match c with
    | some cv => st.extra.checkpoints ∪ {cv}
    | none => st.extra.checkpoints
  | .global _ => st.extra.checkpoints

noncomputable def nextBase (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  { st.extra with priv := tr.abs.priv, log := nextLog st tr,
                  checkpoints := nextCheckpoints wf pcall crypto st tr,
                  vouched := nextVouched st tr,
                  vouchedVals := nextVouchedVals st tr }

noncomputable def installed (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (ledger : ExecutionLedger.Ledger) :
    ExecutionLedger.Ledger :=
  match tr.base with
  | .local_ dest ctx l =>
    match pcall.stable st.extra.priv dest
        (EnumeratedNetwork.transitionEvent crypto tr.base) ctx.checkRequest with
    | some sv =>
      if (match l with | .message _ _ _ _ => True | _ => False) ∧
          sv.1 > ledger.low then
        ExecutionLedger.install ledger sv.1 sv.2.1
      else ledger
    | none => ledger
  | .global _ => ledger

def RoomFor (st : State Private) (node : Node) (xl : ExecutionLedger.Ledger)
    (k : CoreAPI.Key) : Prop :=
  let kept := node.held.filter
    (fun k => k.2 ≥ ExecutionLedger.expected xl k.1)
  k.1 < st.extra.params.issuers ∧
  k ∉ node.held ∧
  k.2 ≥ ExecutionLedger.expected xl k.1 ∧
  kept.card < st.extra.params.capacity ∧
  ReplicatedLogServiceAPI.heldOf kept k.1 < st.extra.params.allotment

def AdmitOk (wf : Runtime.Message → Bool) (st : State Private) (node : Node)
    (xl : ExecutionLedger.Ledger) (c : CoreAPI.Candidate) : Prop :=
  RoomFor st node xl c.key ∧
  wf (ClientValueCodec.decode c.val).pay = true ∧
  c.ok () = true

def RelayOk (st : State Private) (ctx : ReplicatedLogServiceAPI.Context)
    (node : Node) (xl : ExecutionLedger.Ledger) (k : CoreAPI.Key) : Prop :=
  RoomFor st node xl k ∧
  ∃ p v, ctx.checkRequest p () = some v ∧ ReplicatedLogServiceAPI.keyOfVal v = k

noncomputable def nextNodeLocal (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) (node : Node) : Node :=
  match tr.base with
  | .local_ _ ctx l =>
    match l with
    | .timeout _ => node
    | _ =>
      let xl := stepped wf pcall crypto st tr node
      let l2 := installed pcall crypto st tr xl
      let handoff : Finset CoreAPI.Key :=
        match l, ctx.incoming () with
        | .interrupt, some c => if AdmitOk wf st node xl c then {c.key} else ∅
        | _, _ => ∅
      let relay : Finset CoreAPI.Key :=
        match l, tr.abs.relayed with
        | .message _ _ _ _, some k => if RelayOk st ctx node xl k then {k} else ∅
        | _, _ => ∅
      { ledger := l2,
        held := (node.held ∪ handoff ∪ relay).filter
          (fun k => k.2 ≥ ExecutionLedger.expected l2 k.1) }
  | .global _ => node

noncomputable def nextNode (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest = id then
      nextNodeLocal wf pcall crypto st tr node
    else
      node
  | .global _ => node

def run (wf : Runtime.Message → Bool) (size : Nat) (period : SeqNum)
    (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) :
    ExecutionLedger.Ledger × List ExecutionLedger.Command ×
      List ExecutionLedger.Key :=
  ExecutionLedger.step wf size period l d true

def DeliverEnabled (st : State Private) (src : NodeID) (cnt : Counter)
    (at_ : NodeID) : Prop :=
  (∃ node, HonestNode st.nodes at_ node) ∧
  (∀ h node, HonestNode st.nodes h node →
    ExecutionLedger.expected node.ledger src = cnt ∧ (src, cnt) ∈ node.held) ∧
  ReplicatedLogServiceAPI.ServiceConfigured st.extra.params.issuers st.extra.params ∧
  CastsAgree st ∧
  st.stable = true

noncomputable def FairDeliver (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce) (src : NodeID)
    (cnt : Counter) (at_ : NodeID) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  ∀ node, HonestNode st.nodes at_ node →
  DeliverEnabled st src cnt at_
  →
  match tr.base with
  | .local_ dest _ (.message _ _ _ _) =>
    dest = at_ ∧
    cnt < ExecutionLedger.expected
      (nextNodeLocal wf pcall crypto st tr node).ledger src
  | _ => False

def CatchEnabled (st : State Private) (h src : NodeID) : Prop :=
  (∃ node, HonestNode st.nodes h node ∧
    (∃ k, (src, k) ∈ node.held) ∧
    ∃ m mnode, HonestNode st.nodes m mnode ∧
      ExecutionLedger.expected node.ledger src <
        ExecutionLedger.expected mnode.ledger src) ∧
  ReplicatedLogServiceAPI.ServiceConfigured st.extra.params.issuers st.extra.params ∧
  CastsAgree st ∧
  st.stable = true

noncomputable def FairCatch (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce) (h src : NodeID)
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  ∀ node, HonestNode st.nodes h node →
  CatchEnabled st h src
  →
  match tr.base with
  | .local_ dest _ (.message _ _ _ _) =>
    dest = h ∧
    ExecutionLedger.expected node.ledger src < ExecutionLedger.expected
      (nextNodeLocal wf pcall crypto st tr node).ledger src
  | _ => False

noncomputable def installOf (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (st : State Private) (id : NodeID)
    (evt : Event) (node : Node) (chk : ReplicatedLogServiceAPI.CheckQ) :
    Option (SeqNum × List Counter × Runtime.Message) :=
  match evt with
  | .message _ _ =>
    match pcall.stable st.extra.priv id evt chk with
    | some sv =>
      let xl := (run wf st.extra.params.issuers st.extra.params.period
        node.ledger (recorded pcall st id evt chk)).1
      if sv.1 > xl.low ∧ sv.1 > xl.exec then some sv else none
    | none => none
  | _ => none

def StableCast (pcall : PrivateCall Private) (st : State Private) (id : NodeID)
    (evt : Event) (node : Node) : Prop :=
  ∀ chk sv, pcall.stable st.extra.priv id evt chk = some sv →
    sv.1 > node.ledger.low → sv ∈ st.extra.checkpoints

noncomputable def QueryValidHelper (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (st : State Private) (id : NodeID)
    (evt : Event) (query : ReplicatedLogServiceAPI.Query)
    (node : Node) : Prop :=
  (∀ chk, query.delivered chk =
    match evt with
    | .message _ _ =>
      (run wf st.extra.params.issuers st.extra.params.period node.ledger
          (recorded pcall st id evt chk)).2.1
    | _ => []) ∧
  (∀ chk, query.install chk = installOf wf pcall st id evt node chk) ∧
  StableCast pcall st id evt node

noncomputable def QueryValid (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (st : State Private) (id : NodeID)
    (evt : Event) (query : ReplicatedLogServiceAPI.Query) : Prop :=
  ifHonest st.nodes id (QueryValidHelper wf pcall st id evt query) True

noncomputable def spec (wf : Runtime.Message → Bool) :
    Vertex (Codec.Bytes Message → PrivateCall Private) PrivParams Private
      Message Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ _ => Init,
      Qyp := fun _ codec pcall0 => QueryValid wf (pcall0 codec),
      extra' := fun crypto codec pcall0 => nextBase wf (pcall0 codec) crypto,
      node' := fun crypto codec pcall0 => nextNode wf (pcall0 codec) crypto
    }

end LedgerLogService
