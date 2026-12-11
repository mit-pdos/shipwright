import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.ClientAPI
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractClient

variable {T Private CNode Message Nonce Prefix : Type}

variable {PrivParams : Type}

abbrev Parameters := ClientAPI.PublicParameters

structure Node where
  recvreq : Option (ProtocolDefinitions.Value × ViewProof)
  sendresp : Option ViewValue
  deriving DecidableEq, Repr, Inhabited

structure Timer where
  time : Time
  sent : Time
  deriving DecidableEq, Repr, Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  ctimer : Option Timer
  send : Option ProtocolDefinitions.Value
  recv : Option ViewValue
  sdeadline : Option Time

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure Summary where
  respvals : List (Option ViewValue)
  unanimous : Bool
  sdelivered : Bool
  deriving DecidableEq, Repr, Inhabited

structure ExtraTransition (Private : Type) where
  priv : Private
  stime : Time
  sdeadline : Option Time

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition ClientAPI.Context Nonce (ExtraTransition Private)

inductive Task where
  | requestF (dest : NodeID)
  | responseF
  deriving DecidableEq, Repr, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig (ClientAPI.Parameters PrivParams) PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := ClientAPI.Context
  Query := ClientAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := (·.toPublicParameters)
  paramsOf := (·.params)

abbrev Vertex (PC PrivParams Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig (PrivParams := PrivParams) PC Private Message) Nonce

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node →
    node.recvreq.isNone = true ∧ node.sendresp.isNone = true

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

def Init (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  st.extra.send.isNone = true ∧
  st.extra.recv.isNone = true ∧
  st.extra.sdeadline.isNone = true ∧
  ((∃ node, HonestNode st.nodes st.extra.params.client node) ↔
    st.extra.ctimer.isSome = true) ∧
  (st.extra.ctimer.isSome = true → st.extra.ctimer.get! =
      { time := 0, sent := 0 })

def TickOk (st : State Private) : Prop :=
  (st.extra.sdeadline.isSome = true → st.time < st.extra.sdeadline.get!) ∧
  (st.stable = true ∧ st.extra.ctimer.isSome = true ∧
    st.extra.send.isSome = true →
    st.time ≤ st.extra.ctimer.get!.time + st.delay)

structure StateProxy (Private : Type) where
  extra : ExtraState Private
  clientok : Bool
  delay : Time
  time : Time
  stable : Bool
  xz : Summary

def RequestSendOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx .interrupt =>
    st.clientok = true ∧
    dest = st.extra.params.client ∧
    st.extra.send.isNone = true ∧
    (match ctx.interrupt () with | .sendRequest _ => True | _ => False)
  | _ => False

structure PrivateCall (Private : Type) where
  request : Private → NodeID → Runtime.Message → List Signature →
    Option (ProtocolDefinitions.Value × ViewProof)
  response : Private → NodeID → Runtime.Message →
    List Signature → Option ViewValue
  unseal_ : Private → ViewProof → Option ProtocolDefinitions.Value

def RequestReceiveOk (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (st : StateProxy Private) (id : NodeID) (evt : Event)
    (node : Node) : Prop :=
  node.recvreq.isNone = true ∧

  match evt with
  | .message msg sigs =>
    (codec.dec msg).isSome = true ∧
    (let req := pcall.request st.extra.priv id msg sigs
     req.isSome = true ∧
     pcall.unseal_ st.extra.priv req.get!.2 = some req.get!.1 ∧
     (st.clientok = true → st.extra.send.isSome = true ∧
       st.extra.send.get! = req.get!.1))
  | _ => False

def MatchingResponse (st : StateProxy Private)
    (resp : Option ViewValue) : Prop :=
  ∃ sid : NodeID, sid < st.xz.respvals.length ∧ st.xz.respvals[sid]! = resp

def TerminateOk (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (st : StateProxy Private) (id : NodeID) (evt : Event) : Prop :=
  match evt with
  | .message msg sigs =>
    (codec.dec msg).isSome = true ∧
    id = st.extra.params.client ∧
    (let resp := pcall.response st.extra.priv id msg sigs
     resp.isSome = true ∧
     MatchingResponse st resp)
  | _ => False

def ResponseSendOk (st : StateProxy Private) (tr : Transition Private Nonce)
    (node : Node) : Prop :=
  match tr.base with
  | .local_ _ ctx .interrupt =>
    node.sendresp.isNone = true ∧
    (match ctx.interrupt () with | .sendResponse _ => True | _ => False)
  | _ => False

noncomputable def nextNodeLocal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (tr : Transition Private Nonce) (node : Node) :
    Node :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest ctx _ =>
    if RequestReceiveOk codec pcall st dest evt node then
      match evt with
      | .message msg sigs =>
          { node with recvreq := pcall.request st.extra.priv dest msg sigs }
      | _ => node
    else if ResponseSendOk st tr node then
      match ctx.interrupt () with
      | .sendResponse oval => { node with sendresp := some oval }
      | _ => node
    else
      node
  | .global _ =>
    node

def nodeResponseValues (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun id : Fin nodes.length =>
    if nodes[id].isSome then nodes[id].get!.sendresp else none)

def AllSendsDelivered (nodes : List (Option Node)) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode nodes id node →
    ¬ (node.recvreq.isNone = true)

def AllNodesResponseMatch (nodes : List (Option Node))
    (val : ViewValue) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode nodes id node →
    node.sendresp = some val

def NodesUnanimousResponse (nodes : List (Option Node)) : Prop :=
  ∃ (id0 : NodeID) (node : Node), HonestNode nodes id0 node ∧
    node.sendresp.isSome = true ∧
    AllNodesResponseMatch nodes node.sendresp.get!

noncomputable def summarize (nodes : List (Option Node)) : Summary :=
  { respvals := nodeResponseValues nodes,
    unanimous := decide (NodesUnanimousResponse nodes),
    sdelivered := decide (AllSendsDelivered nodes) }

noncomputable def proxy (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private) : StateProxy Private :=
  let client := st.extra.params.client
  let clientok := decide (∃ node, HonestNode st.nodes client node)
  { extra := st.extra, clientok := clientok, time := st.time,
      stable := st.stable,
    delay := st.delay, xz := summarize st.nodes }

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if id = dest then
      nextNodeLocal pcall crypto codec (proxy pcall crypto st) tr node
    else
      node
  | .global _ => node

def ValidNextDeadline (st : StateProxy Private) (deadline : Time) : Prop :=
  st.time ≤ deadline ∧
  deadline ≤ st.time + st.delay + 1

def TimeoutSendOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest _ (.timeout ltime) =>
    ltime ≤ st.time ∧
    st.clientok = true ∧
    dest = st.extra.params.client ∧
    st.extra.send.isSome = true ∧
    st.extra.ctimer.isSome = true ∧
    st.extra.recv.isNone = true ∧
    (let time :=
       if ltime > st.extra.ctimer.get!.time then ltime else st.extra.ctimer.get!.time
     st.extra.ctimer.get!.sent + st.extra.params.duration < time)
  | _ => False

noncomputable def nextDeadline (st : StateProxy Private)
    (tr : Transition Private Nonce) (xz' : Summary) : Option Time :=
  let newsend := RequestSendOk st tr
  let send :=
    if newsend then
      (match tr.base with
       | .local_ _ ctx _ =>
         (match ctx.interrupt () with
          | .sendRequest val => some val
          | _ => st.extra.send)
       | .global _ => st.extra.send)
    else st.extra.send

  if ¬ st.stable = true then
    none
  else if xz'.sdelivered = true then
    none

  else if st.extra.sdeadline.isSome = true then
    if tr.abs.sdeadline.isSome = true ∧
        ValidNextDeadline st tr.abs.sdeadline.get! ∧
        tr.abs.sdeadline.get! ≤ st.extra.sdeadline.get! then
      tr.abs.sdeadline
    else
      st.extra.sdeadline

  else if TimeoutSendOk st tr then
    if tr.abs.sdeadline.isSome = true ∧
        ValidNextDeadline st tr.abs.sdeadline.get! then
      tr.abs.sdeadline
    else
      some st.time

  else if send.isNone = true then
    none

  else if tr.abs.sdeadline.isSome = true then
    if ValidNextDeadline st tr.abs.sdeadline.get! then
      tr.abs.sdeadline
    else
      st.extra.sdeadline
  else
    tr.abs.sdeadline

noncomputable def nextTimer (st : StateProxy Private)
    (tr : Transition Private Nonce) : Option Timer :=
  if st.extra.ctimer.isSome = true then
    let ctimer := st.extra.ctimer.get!
    let other : Option Timer :=
      if RequestSendOk st tr then
        let time0 :=
          if tr.abs.stime > st.extra.ctimer.get!.time then tr.abs.stime
          else st.extra.ctimer.get!.time
        let time := if time0 > st.time then st.time else time0
        some { time := time, sent := time }
      else
        st.extra.ctimer
    match tr.base with
    | .local_ dest _ (.timeout ltime) =>
      if ltime ≤ st.time ∧ dest = st.extra.params.client then
        if st.extra.send.isNone = true then
          st.extra.ctimer
        else if st.extra.send.isSome = true ∧ st.extra.recv.isNone = true then
          let time := if ltime > ctimer.time then ltime else ctimer.time
          let sent :=
              if ctimer.sent + st.extra.params.duration <
              time then time else ctimer.sent
          some { time := time, sent := sent }
        else
          let time := if ltime > ctimer.time then ltime else ctimer.time
          some { time := time, sent := ctimer.sent }
      else
        other
    | _ => other
  else
    none

def UnsealMonotonicAt (pcall : PrivateCall Private) (priv priv' : Private)
    (vproof : ViewProof) : Prop :=
  (pcall.unseal_ priv vproof).isSome = true →
    pcall.unseal_ priv vproof = pcall.unseal_ priv' vproof

def UnsealMonotonic (pcall : PrivateCall Private) (priv priv' : Private) :
    Prop :=
  ∀ vproof, UnsealMonotonicAt pcall priv priv' vproof

noncomputable def nextExtra (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (tr : Transition Private Nonce) (xz' : Summary) :
    ExtraState Private :=
  match tr.base with
  | .local_ dest ctx _ =>
    let ctrl := ctx.interrupt ()
    let newsend := RequestSendOk st tr
    let send :=
      if newsend then
        (match ctrl with
         | .sendRequest val => some val
         | _ => st.extra.send)
      else st.extra.send
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let recv :=
      if st.extra.recv.isNone = true ∧ TerminateOk codec pcall st dest evt then
        (match evt with
         | .message msg sigs => pcall.response st.extra.priv dest msg sigs
         | _ => st.extra.recv)
      else st.extra.recv
    let sdeadline := nextDeadline st tr xz'
    let timer := nextTimer st tr
    let priv :=
      if UnsealMonotonic pcall st.extra.priv tr.abs.priv then tr.abs.priv
      else st.extra.priv
    { st.extra with send := send, recv := recv, priv := priv,
                     sdeadline := sdeadline,
                    ctimer := timer }
  | .global _ =>
    st.extra

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun node =>
      let node' :=
        nextNodeLocal pcall crypto codec (proxy pcall crypto st) tr node
      let nodes' := st.nodes.set dest (some node')
      nextExtra pcall crypto codec (proxy pcall crypto st) tr
          (summarize nodes')) st.extra

def FairHelper (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pcall : PrivateCall Private) (task : Task)
    (st : StateProxy Private) (tr : Transition Private Nonce)
    (cnode : Option Node) (dnode : Option Node) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match task with
  | .requestF tdest =>
    (st.extra.send.isSome = true ∧ st.extra.recv.isNone = true ∧
     cnode.isSome = true ∧
     dnode.isSome = true ∧
     dnode.get!.recvreq.isNone = true)
    →
    (match tr.base with
     | .local_ dest _ _ =>
       dest = tdest ∧
       RequestReceiveOk codec pcall st dest evt dnode.get!
     | .global _ => False)
  | .responseF =>
    (st.xz.unanimous = true ∧ st.extra.send.isSome = true ∧
     st.extra.recv.isNone = true ∧
     cnode.isSome = true)
    →
    (match tr.base with
     | .local_ dest _ _ => TerminateOk codec pcall st dest evt
     | .global _ => False)

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  let sp := proxy pcall crypto st
  let client := st.extra.params.client
  let cnode := ifHonest st.nodes client some none
  let dnode :=
    match task with
    | .requestF tdest => ifHonest st.nodes tdest some none
    | .responseF => none
  FairHelper crypto codec pcall task sp tr cnode dnode

def NowTerminateOk (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (id : NodeID) (evt : Event)
    (node : Node) (terminate : Option ViewValue) : Prop :=
  (terminate.isSome = true ↔ TerminateOk codec pcall st id evt) ∧
  (terminate.isSome = true →
    match evt with
    | .message msg sigs => terminate = pcall.response st.extra.priv id msg sigs
    | _ => False)

def NowSendOk (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (id : NodeID) (evt : Event)
    (node : Node) (send : Option
        (ProtocolDefinitions.Value × ViewProof)) : Prop :=
  (send.isSome = true ↔ RequestReceiveOk codec pcall st id evt node) ∧
  (send.isSome = true →
    match evt with
    | .message msg sigs =>
      let req := (pcall.request st.extra.priv id msg sigs).get!
      send.get! = req ∧
      pcall.unseal_ st.extra.priv req.2 = some req.1
    | _ => False)

def CheckReceivedMessageOkAt (pcall : PrivateCall Private)
    (st : StateProxy Private) (check : Option ProtocolDefinitions.Value)
    (proof : ViewProof) : Prop :=
  check = pcall.unseal_ st.extra.priv proof ∧
  (check.isSome = true → (st.clientok = true → st.extra.send.isSome = true ∧
      st.extra.send.get! = (pcall.unseal_ st.extra.priv proof).get!))

def CheckReceivedMessageOk (pcall : PrivateCall Private)
    (st : StateProxy Private) (checkReceivedMessage : ViewProof →
        RuntimeLibrary.FutureOption ProtocolDefinitions.Value) : Prop :=
  ∀ proof, CheckReceivedMessageOkAt pcall st
    (checkReceivedMessage proof ()) proof

def QueryValidHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (id : NodeID) (evt : Event)
    (query : ClientAPI.Query) (node : Node) : Prop :=
  NowSendOk pcall crypto codec st id evt node (query.nowSendableMessage ()) ∧
  NowTerminateOk pcall crypto codec st id evt node (query.nowTerminate ()) ∧
  CheckReceivedMessageOk pcall st query.checkReceivedMessage ∧
  query.outstandingRequest () = node.recvreq

def QueryValid (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : ClientAPI.Query) : Prop :=
  ifHonest st.nodes id
    (fun node => QueryValidHelper pcall crypto codec (proxy pcall crypto st)
        id evt query node)
    True

def CheckReceivedMessageEquivalence
    (check : ViewProof → RuntimeLibrary.FutureOption
        ProtocolDefinitions.Value) (check' : ViewProof →
      RuntimeLibrary.FutureOption ProtocolDefinitions.Value) : Prop :=
  ∀ proof, check proof () = check' proof ()

def QueryEquivalence (qy qy' : ClientAPI.Query) : Prop :=
  qy.nowSendableMessage () = qy'.nowSendableMessage () ∧
  qy.nowTerminate () = qy'.nowTerminate () ∧
  CheckReceivedMessageEquivalence qy.checkReceivedMessage
    qy'.checkReceivedMessage ∧
  qy.outstandingRequest () = qy'.outstandingRequest ()

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) PrivParams Private
      Message Nonce :=
  ProofBuilder.Vertex.build
    { Eqvqy := QueryEquivalence,
      Init := fun _ _ => Init,
      Tickp := TickOk,
      Qyp := fun crypto codec pcall0 => QueryValid (pcall0 codec) crypto codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

abbrev Route (Private Params CNode Message Nonce Prefix : Type) :=
  ProofBuilder.Route Params CNode (ExtraState Private)
    (ExtraTransition Private) Node Message ClientAPI.Context Nonce Task Prefix

def Reachable (pcall : Codec.Bytes Message → PrivateCall Private)
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option (ClientAPI.Parameters PrivParams)))
    (rte : Route Private (ClientAPI.Parameters PrivParams) CNode
        Message Nonce Prefix)
    (prog : NetworkAbstraction.Program (ClientAPI.Parameters PrivParams) CNode
      Message ClientAPI.Context)
    (iface : ProofBuilder.Interface CNode Message ClientAPI.Query) : Prop :=
  ProofBuilder.ReducedConditions crypto addr codec params rte prog iface spec pcall
    none

noncomputable def proofSpec : ProofBuilder.Spec (sig (PrivParams := PrivParams)
        (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractClient
