import Lib4.ReplicatedLogService.LedgerSpec

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical
open AbstractReplicatedLogService (Counter Parameters ExtraState
  ExtraTransition Transition nextLog nextVouched nextVouchedVals)

namespace HSLedgerLogService

variable {Private Message Nonce : Type}
variable {PrivParams : Type}

abbrev Node := LedgerLogService.Node

abbrev State (Private : Type) := LedgerLogService.State Private

structure PrivateCall (Private : Type) where
  decision : Private → NodeID → Event → ReplicatedLogServiceAPI.CheckQ →
    ExecutionLedger.Decision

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

def Init (st : State Private) : Prop := LedgerLogService.Init st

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
    (ExecutionLedger.step wf st.extra.params.issuers 0 node.ledger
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
        let ledger := stepped wf pcall crypto st tr node
        if ExecutionLedger.reaches node.ledger ledger st.extra.params.period =
            true then
          some (ledger.exec,
            ExecutionLedger.counters ledger st.extra.params.issuers,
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

noncomputable def nextNodeLocal (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) (node : Node) : Node :=
  match tr.base with
  | .local_ _ ctx l =>
    match l with
    | .timeout _ => node
    | _ =>
      let xl := stepped wf pcall crypto st tr node
      let handoff : Finset CoreAPI.Key :=
        match l, ctx.incoming () with
        | .interrupt, some c =>
          if LedgerLogService.AdmitOk wf st node xl c then {c.key} else ∅
        | _, _ => ∅
      let relay : Finset CoreAPI.Key :=
        match l, tr.abs.relayed with
        | .message _ _ _ _, some k =>
          if LedgerLogService.RelayOk st ctx node xl k then {k} else ∅
        | _, _ => ∅
      { ledger := xl,
        held := (node.held ∪ handoff ∪ relay).filter
          (fun k => k.2 ≥ ExecutionLedger.expected xl k.1) }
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

def run (wf : Runtime.Message → Bool) (size : Nat)
    (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) :
    ExecutionLedger.Ledger × List ExecutionLedger.Command ×
      List ExecutionLedger.Key :=
  ExecutionLedger.step wf size 0 l d true

noncomputable def FairDeliver (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce) (src : NodeID)
    (cnt : Counter) (at_ : NodeID) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  ∀ node, HonestNode st.nodes at_ node →
  LedgerLogService.DeliverEnabled st src cnt at_
  →
  match tr.base with
  | .local_ dest _ (.message _ _ _ _) =>
    dest = at_ ∧
    cnt < ExecutionLedger.expected
      (nextNodeLocal wf pcall crypto st tr node).ledger src
  | _ => False

noncomputable def FairCatch (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce) (h src : NodeID)
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  ∀ node, HonestNode st.nodes h node →
  LedgerLogService.CatchEnabled st h src
  →
  match tr.base with
  | .local_ dest _ (.message _ _ _ _) =>
    dest = h ∧
    ExecutionLedger.expected node.ledger src < ExecutionLedger.expected
      (nextNodeLocal wf pcall crypto st tr node).ledger src
  | _ => False

noncomputable def QueryValidHelper (wf : Runtime.Message → Bool)
    (pcall : PrivateCall Private) (st : State Private) (id : NodeID)
    (evt : Event) (query : ReplicatedLogServiceAPI.Query)
    (node : Node) : Prop :=
  (∀ chk, query.delivered chk =
    match evt with
    | .message _ _ =>
      (run wf st.extra.params.issuers node.ledger
          (recorded pcall st id evt chk)).2.1
    | _ => []) ∧
  (∀ chk, query.install chk = none)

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

end HSLedgerLogService
