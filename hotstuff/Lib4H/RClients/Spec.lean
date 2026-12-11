import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.ClientValueCodec
import Lib4.Pbft3.ExecutionLedger
import Lib4H.HotStuff.RClientsImplementation
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum View ViewValue ViewProof Value)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractRClients

variable {Nonce CNode Prefix : Type}

abbrev Key := RClientsAPI.Key

abbrev Parameters := RClientsAPI.PublicParameters

abbrev LMessage := RClientsImplementation.Message

structure Node where
  held : Dafny.Map Key (Value × ViewProof)
  arrivals : List Key
  inflight : Dafny.Map Key View
  load : Nat
  allocation : Dafny.Map NodeID Nat
  proposedIn : Option View
  decided : Dafny.Map Key SeqNum
  ledger : ExecutionLedger.Ledger
  casts : Set RClientsAPI.Cast
  deriving Inhabited

noncomputable instance : DecidableEq Node := Classical.decEq _

def initNode : Node :=
  { held := Dafny.Map.empty, arrivals := [], inflight := Dafny.Map.empty,
    load := 0, allocation := Dafny.Map.empty, proposedIn := none,
    decided := Dafny.Map.empty, ledger := ExecutionLedger.init, casts := ∅ }

structure ExtraState where
  params : Parameters

abbrev State := ProofBuilder.AbstractState ExtraState Node

abbrev ExtraTransition := Unit

abbrev Transition (Nonce : Type) :=
  AbstractNetwork.Transition RClientsAPI.Context Nonce ExtraTransition

abbrev Task := Empty

abbrev sig (PC M : Type) :
    ProofBuilder.Sig RClientsAPI.Parameters PC M where
  ExtraState := ExtraState
  ExtraTransition := ExtraTransition
  Node := Node
  Context := RClientsAPI.Context
  Query := RClientsAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := (·.toPublicParameters)
  paramsOf := (·.params)

abbrev Vertex (PC Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Message) Nonce

structure PrivateCall where
  relay : Runtime.Message → Option ViewProof

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → node = initNode

def Init (st : State) : Prop :=
  InitNodes st.nodes

def leaderOf (params : Parameters) (size : NodeID) (view : View) : NodeID :=
  ProtocolDefinitions.leader params.leader0 size view

def allocation (node : Node) (src : NodeID) : Nat :=
  if h : src ∈ node.allocation then node.allocation.get src h else 0

def stepped (params : Parameters) (node : Node) (ctx : RClientsAPI.Context) :
    ExecutionLedger.Ledger × List ExecutionLedger.Command × List Key :=
  ExecutionLedger.step ctx.wellformed params.issuers 0 node.ledger
    (ctx.record ()) (ctx.run ())

def releaseKey (node : Node) (key : Key) : Node :=
  if key ∈ node.held then
    { node with
      held := node.held.erase key,
      arrivals := RClientsImplementation.remove node.arrivals key,
      inflight := node.inflight.erase key,
      load := if node.load > 0 then node.load - 1 else 0,
      allocation := node.allocation.insert key.1
        (if allocation node key.1 > 0 then allocation node key.1 - 1
         else 0) }
  else
    node

def release (node : Node) (keys : List Key) : Node :=
  keys.foldl releaseKey node

def unflightDecided (node : Node) (d : Option (Nat × Option Key)) : Node :=
  match d with
  | some (_, some key) => { node with inflight := node.inflight.erase key }
  | _ => node

def mark (node : Node) (p : Option (View × Option Key)) : Node :=
  match p with
  | none => node
  | some (v, okey) =>
    let node1 := { node with proposedIn := some v }
    match okey with
    | some key =>
      if node1.held.contains key then
        { node1 with inflight := node1.inflight.insert key v }
      else
        node1
    | none => node1

def offered (pcall : PrivateCall) (ctx : RClientsAPI.Context) (evt : Event) :
    Option CoreAPI.Candidate :=
  match evt with
  | .interrupt => ctx.incoming ()
  | .message msg _ =>
    match pcall.relay msg with
    | some p => ctx.readRequest p
    | none => none
  | .timeout _ => none

def AdmitOk (params : Parameters) (node : Node)
    (expected : RClientsAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) : Prop :=
  match oc with
  | some c =>
    c.key.1 < params.issuers ∧
    c.key ∉ node.held ∧
    c.key.2 ≥ expected c.key.1 ∧
    wellformed (ClientValueCodec.decode c.val).pay = true ∧
    node.load < params.capacity ∧
    allocation node c.key.1 < params.allotment ∧
    c.ok () = true
  | none => False

noncomputable def admit_ (params : Parameters) (node : Node)
    (expected : RClientsAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) : Node :=
  if AdmitOk params node expected wellformed oc then
    match oc with
    | some c =>
      { node with
        held := node.held.insert c.key (c.val, c.proof),
        arrivals := node.arrivals ++ [c.key],
        load := node.load + 1,
        allocation := node.allocation.insert c.key.1
            (allocation node c.key.1 + 1) }
    | none => node
  else
    node

noncomputable def nextNodeLocal (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State) (tr : Transition Nonce)
    (node : Node) : Node :=
  match tr.base with
  | .local_ _ ctx l =>
    match l with
    | .timeout _ => node
    | _ =>
      let params := st.extra.params
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let xl := stepped params node ctx
      let expected := ExecutionLedger.expected xl.1
      let node1 := release node xl.2.2
      let node2 := unflightDecided node1 (ctx.decided ())
      let node3 := admit_ params node2 expected ctx.wellformed
        (offered pcall ctx evt)
      let node4 := mark node3 (ctx.proposed ())
      { node4 with
        ledger := xl.1,
        decided := RClientsImplementation.noteDecided node4.decided
          (ctx.decided ()) xl.1.exec,
        casts := RClientsImplementation.castsAfter params node.casts
          node.ledger xl.1 (ctx.snapshot ()) }
  | .global _ => node

noncomputable def nextNode (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State) (tr : Transition Nonce)
    (id : NodeID) (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if id = dest then nextNodeLocal pcall crypto st tr node else node
  | .global _ => node

def firstProposable (node : Node) (view : View)
    (expected : RClientsAPI.ExpectedQ) (i : Nat) :
    Option (Value × ViewProof × Key) :=
  if h : i ≥ node.arrivals.length then
    none
  else
    let key := node.arrivals[i]'(by omega)
    let flying := match node.inflight.get? key with
      | some v => decide (v ≥ view)
      | none => false
    if node.held.contains key && !flying && !node.decided.contains key &&
        key.2 == expected key.1 then
      some ((node.held.get! key).1, (node.held.get! key).2, key)
    else
      firstProposable node view expected (i+1)
termination_by node.arrivals.length - i
decreasing_by omega

def LedgerQueryValid (size : NodeID) (query : RClientsAPI.Query)
    (l : ExecutionLedger.Ledger) : Prop :=
  (∀ wf d, query.delivered wf d =
    (ExecutionLedger.step wf size 0 l d true).2.1) ∧
  (∀ wf d, query.executed wf d =
    (ExecutionLedger.step wf size 0 l d true).2.2) ∧
  (∀ src, query.expected src = ExecutionLedger.expected l src) ∧
  (∀ wf d src, query.expectedAfter wf d src =
    ExecutionLedger.expected (ExecutionLedger.step wf size 0 l d true).1 src) ∧
  (∀ wf d, query.progressAfter wf d =
    (ExecutionLedger.step wf size 0 l d true).1.exec) ∧
  query.progress () = l.exec ∧
  (∀ num, query.recorded num = l.log.contains num) ∧
  query.hi () = l.hi

def heldOf (node : Node) (s : NodeID) : Finset Key :=
  node.held.keys.filter (fun k => k.1 = s)

def AllocCnt (params : Parameters) (node : Node) : Prop :=
  (∀ k, k ∈ node.held → k.1 < params.issuers) ∧
  (∀ s : NodeID, allocation node s = (heldOf node s).card) ∧
  node.load = node.held.keys.card

def HeldAbove (node : Node) : Prop :=
  ∀ k, k ∈ node.held → k.2 ≥ ExecutionLedger.expected node.ledger k.1

def QueryValidHelper (st : State) (id : NodeID) (query : RClientsAPI.Query)
    (node : Node) : Prop :=
  let size := st.nodes.length
  let params := st.extra.params
  (∀ v expected, query.heldRequest v expected =
    firstProposable node v expected 0) ∧
  query.proposedIn () = node.proposedIn ∧
  (∀ q, query.requestValue q = RClientsImplementation.valueOfRequest q) ∧
  LedgerQueryValid params.issuers query node.ledger ∧
  query.self () = id ∧
  (∀ v, query.holds v =
    (firstProposable node v (ExecutionLedger.expected node.ledger) 0).isSome) ∧
  (∀ v, query.leads v = decide (leaderOf params size v = id)) ∧
  AllocCnt params node ∧
  HeldAbove node

def relayOf (codec : Codec.Bytes LMessage) (msg : Runtime.Message) :
    Option ViewProof :=
  match codec.dec msg with
  | some (.relay proof) => some proof
  | none => none

def QueryValid (pcall : PrivateCall) (codec : Codec.Bytes LMessage)
    (st : State) (id : NodeID) (query : RClientsAPI.Query) : Prop :=
  ifHonest st.nodes id (fun node =>
    QueryValidHelper st id query node ∧
    (∀ msg : Runtime.Message, pcall.relay msg = relayOf codec msg)) True

noncomputable def spec :
    Vertex (Codec.Bytes LMessage → PrivateCall) LMessage Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ _ => Init,
      Qyp := fun _ codec pcall0 st id _ query =>
        QueryValid (pcall0 codec) codec st id query,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto }

abbrev Route (Params CNode Message Nonce Prefix : Type) :=
  ProofBuilder.Route Params CNode ExtraState ExtraTransition Node Message
    RClientsAPI.Context Nonce Task Prefix

def Reachable (pcall : Codec.Bytes LMessage → PrivateCall)
    (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes LMessage)
    (params : List (Option RClientsAPI.Parameters))
    (rte : Route RClientsAPI.Parameters CNode LMessage Nonce Prefix)
    (prog : NetworkAbstraction.Program RClientsAPI.Parameters CNode LMessage
      RClientsAPI.Context)
    (iface : ProofBuilder.Interface CNode LMessage RClientsAPI.Query) :
    Prop :=
  ProofBuilder.ReducedConditions crypto addr codec params rte prog iface spec
    pcall none

noncomputable def proofSpec : ProofBuilder.Spec
    (sig (Codec.Bytes LMessage → PrivateCall) LMessage) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractRClients
