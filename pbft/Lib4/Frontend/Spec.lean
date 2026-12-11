import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.FrontendAPI
import Lib4.Pbft3.ClientValueCodec
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractFrontend

variable {T Private Message Nonce K : Type}

abbrev Key := FrontendAPI.Key

abbrev Counter := FrontendAPI.Counter

abbrev Parameters := FrontendAPI.PublicParameters

structure Node where
  issued : List Runtime.Message
  submitted : Counter
  time : Time
  sent : Time
  low : Counter
  notified : Counter
  replies : FrontendAPI.Replies
  kept : FrontendAPI.Kept
  deriving DecidableEq, Repr, Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  clocks : Dafny.Map NodeID Time
  reach : Key × NodeID → Option Time
  replied : Set (NodeID × NodeID × Counter × Runtime.Message)
  replyreach : NodeID × NodeID × Counter → Option Time

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure ExtraTransition (Private : Type) where
  priv : Private
  reach : Key × NodeID → Option Time
  replyreach : NodeID × NodeID × Counter → Option Time
  primary : NodeID

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition FrontendAPI.Context Nonce
    (ExtraTransition Private)

inductive Task where
  | requestF (src : NodeID) (cnt : Counter) (dest : NodeID)
  | replyF (replier issuer : NodeID) (cnt : Counter)
  deriving DecidableEq, Repr, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig FrontendAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := FrontendAPI.Context
  Query := FrontendAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := (·.toPublicParameters)
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

structure PrivateCall (Private : Type) where
  request : Private → NodeID → Runtime.Message → List Signature →
    Option (Key × ProtocolDefinitions.Value × ViewProof)
  unseal_ : Private → ViewProof → Option ProtocolDefinitions.Value
  reply : Private → Runtime.Message → List Signature →
    Option FrontendAPI.ReplyReading

def initNode : Node :=
  { issued := [], submitted := 0, time := 0, sent := 0, low := 0,
    notified := 0, replies := Dafny.Map.empty, kept := NatMap.empty }

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node = initNode

def Init (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  st.extra.clocks = Dafny.Map.empty ∧
  st.extra.reach = (fun _ => none) ∧
  st.extra.replied = ∅ ∧
  st.extra.replyreach = (fun _ => none)

def Clocked (node : Node) : Prop :=
  node.submitted > 0

def NodeTickOk (st : State Private) (id : NodeID) : Prop :=
  ∀ node, HonestNode st.nodes id node →
    node.submitted > 0 → st.time ≤ node.time + st.delay

def NodesTickOk (st : State Private) : Prop :=
  ∀ id : NodeID, NodeTickOk st id

def ClocksOk (st : State Private) : Prop :=
  ∀ id node, HonestNode st.nodes id node →
    ∃ h : id ∈ st.extra.clocks, st.time ≤ st.extra.clocks.get id h + st.delay

def DeadlinesOk (st : State Private) : Prop :=
  ∀ k, ∀ h : Dafny.IMap.Mem st.extra.reach k, st.time ≤ Dafny.IMap.get
      st.extra.reach k h

def ReplyDeadlinesOk (st : State Private) : Prop :=
  ∀ k, ∀ h : Dafny.IMap.Mem st.extra.replyreach k, st.time ≤ Dafny.IMap.get
      st.extra.replyreach k h

def TickOk (st : State Private) : Prop :=
  st.stable = true → NodesTickOk st ∧ ClocksOk st ∧ DeadlinesOk st ∧
    ReplyDeadlinesOk st

def clockAt (st : State Private) (id : NodeID) : Time :=
  if h : id ∈ st.extra.clocks then st.extra.clocks.get id h else 0

def issue (node : Node) (tr : Transition Private Nonce) : Node :=
  match tr.base with
  | .local_ _ ctx l =>
    match l, ctx.interrupt () with
    | .interrupt, .sendRequest pay =>
        { node with issued := node.issued ++ [pay] }
    | _, _ => node
  | .global _ => node

def submitted (node : Node) (params : Parameters) (expected : Counter) :
    Counter :=
  let cap := expected + params.allotment
  let top := if node.issued.length < cap then node.issued.length else cap
  if node.submitted < top then top else node.submitted

def lowAfter (low : Counter) (node : Node) (expected : Counter) : Counter :=
  FrontendAPI.pruneBound low node.submitted expected

noncomputable def nextNodeLocal (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) (node : Node)
    (expected : Counter) : Node :=
  match tr.base with
  | .local_ dest _ l =>
    let params := st.extra.params
    match l with
    | .timeout ltime =>
      if ¬ Clocked node ∨ ltime > st.time then
        node
      else
        let time := if ltime > node.time then ltime else node.time
        let due : Bool := decide (node.sent + params.duration < time)
        { node with time := time, sent := if due then time else node.sent }
    | _ =>
      let node1 :=
        match l with
        | .interrupt => issue node tr
        | _ => node
      let submitted := AbstractFrontend.submitted node1 params expected
      let node2 :=
        if submitted > node1.submitted then
          let c := clockAt st dest
          let t0 := if c > node1.time then c else node1.time
          let t := if t0 > st.time then st.time else t0
          { node1 with submitted := submitted, time := t,
                       sent := if expected = node1.submitted then t
                         else node1.sent }
        else
          node1
      { node2 with low := lowAfter node.low node2 expected }
  | .global _ => node

def Runs (_st : State Private) (tr : Transition Private Nonce) (_node : Node) :
    Prop :=
  match tr.base with
  | .local_ _ _ (.timeout _) => False
  | .local_ _ _ _ => True
  | .global _ => False

def readingOf (pcall : PrivateCall Private) (priv : Private) (evt : Event) :
    Option FrontendAPI.ReplyReading :=
  match evt with
  | .message msg sigs => pcall.reply priv msg sigs
  | _ => none

def rereplyOf (pcall : PrivateCall Private) (priv : Private) (dest : NodeID)
    (kept : FrontendAPI.Kept) (evt : Event) :
    Option (Key × Runtime.Message) :=
  match evt with
  | .message msg sigs =>
    match pcall.request priv dest msg sigs with
    | some (k, _, _) =>
      ((kept.getD k.1 Dafny.Map.empty).get? k.2).map (fun r => (k, r))
    | none => none
  | _ => none

noncomputable def replyAfter (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node node1 : Node) : Node :=
  match tr.base with
  | .local_ dest ctx _ =>
    if Runs st tr node then
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let col := FrontendAPI.collect st.extra.params.replicas dest
        node.notified node.submitted node.replies
        (readingOf pcall st.extra.priv evt)
      { node1 with
        kept := FrontendAPI.keepResults st.extra.params.allotment
          node.kept (ctx.results ()),
        notified := col.1, replies := col.2.1 }
    else node1
  | .global _ => node1

noncomputable def notifiedAfter (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node : Node) : Counter :=
  (replyAfter pcall crypto st tr node node).notified

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if id = dest then
      replyAfter pcall crypto st tr node (nextNodeLocal crypto st tr node
        (notifiedAfter pcall crypto st tr node))
    else
      node
  | .global _ => node

def UnsealMonotonic (pcall : PrivateCall Private) (priv : Private)
    (priv' : Private) : Prop :=
  ∀ vproof, (pcall.unseal_ priv vproof).isSome = true →
    pcall.unseal_ priv vproof = pcall.unseal_ priv' vproof

def nextClocks (st : State Private)
    (tr : Transition Private Nonce) : Dafny.Map NodeID Time :=
  match tr.base with
  | .local_ dest _ (.timeout ltime) =>
    if ltime ≤ st.time ∧ (dest ∉ st.extra.clocks ∨ ∃ h : dest ∈ st.extra.clocks,
            ltime > st.extra.clocks.get dest h)
    then
      st.extra.clocks.insert dest ltime
    else
      st.extra.clocks
  | _ => st.extra.clocks

def TicksDue (st : State Private) (tr : Transition Private Nonce)
    (node : Node) : Prop :=
  match tr.base with
  | .local_ _ _ (.timeout ltime) =>
    Clocked node ∧
    ltime ≤ st.time ∧
    node.sent + st.extra.params.duration <
        (if ltime > node.time then ltime else node.time)
  | _ => False

def SendsOwn (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) (k : Key)
    (d : NodeID) : Prop :=
  match tr.base with
  | .local_ dest _ l =>
    let id := dest
    let node := st.nodes[id]!.get!
    let node' := nextNodeLocal crypto st tr node
      (notifiedAfter pcall crypto st tr node)
    k.1 = id ∧
    ((¬ (match l with | .timeout _ => True | _ => False) ∧
        node.submitted ≤ k.2 ∧ node.low ≤ k.2 ∧ k.2 < node'.submitted ∧
        d = tr.abs.primary) ∨
      (TicksDue st tr node ∧ node.notified ≤ k.2 ∧ node.low ≤ k.2 ∧
        k.2 < node.submitted ∧ d ∈ st.extra.params.replicas))
  | .global _ => False

def DeliversAt (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (k : Key) (d : NodeID) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest _ _ =>
    dest = d ∧
    match evt with
    | .message msg sigs =>
      (pcall.request st.extra.priv d msg sigs).isSome = true ∧
      (pcall.request st.extra.priv d msg sigs).get!.1 = k
    | _ => False
  | .global _ => False

noncomputable def reachAt
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce)
    (kd : Key × NodeID) : Option Time :=
  let prev :=
    if h : Dafny.IMap.Mem st.extra.reach kd then some (Dafny.IMap.get
                                                  st.extra.reach kd h)
    else none
  if ¬ ∃ node, HonestNode st.nodes kd.2 node then
    none
  else if DeliversAt pcall crypto st tr kd.1 kd.2 then
    if h : Dafny.IMap.Mem tr.abs.reach kd then
      if st.time ≤ Dafny.IMap.get tr.abs.reach kd h + 1 ∧
          Dafny.IMap.get tr.abs.reach kd h ≤ st.time + st.delay
      then some (Dafny.IMap.get tr.abs.reach kd h) else none
    else
      none
  else if st.stable = true ∧ SendsOwn pcall crypto st tr kd.1 kd.2 then
    let t := st.time + st.delay
    some (if prev.isSome = true ∧ prev.get! < t then prev.get! else t)
  else
    prev

noncomputable def nextReach
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) :
    Key × NodeID → Option Time :=
  Dafny.IMap.ofPred
    (fun kd => (reachAt pcall crypto st tr kd).isSome = true)
    (fun kd => (reachAt pcall crypto st tr kd).get!)

def SendsReply (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce)
    (k : NodeID × NodeID × Counter) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    let node := st.nodes[dest]!.get!
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    k.1 = dest ∧ k.2.1 < st.nodes.length ∧ Runs st tr node ∧
      ((∃ r, ((k.2.1, k.2.2), r) ∈ ctx.results ()) ∨
        ∃ r, rereplyOf pcall st.extra.priv dest node.kept evt =
          some ((k.2.1, k.2.2), r))
  | .global _ => False

def DeliversReplyAt (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (k : NodeID × NodeID × Counter) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest _ _ =>
    dest = k.2.1 ∧
    match evt with
    | .message msg sigs =>
      ∃ r, pcall.reply st.extra.priv msg sigs = some (k.1, k.2.1, k.2.2, r)
    | _ => False
  | .global _ => False

noncomputable def replyReachAt
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce)
    (k : NodeID × NodeID × Counter) : Option Time :=
  let prev :=
    if h : Dafny.IMap.Mem st.extra.replyreach k then
      some (Dafny.IMap.get st.extra.replyreach k h)
    else none
  if ¬ ∃ node, HonestNode st.nodes k.2.1 node then
    none
  else if DeliversReplyAt pcall crypto st tr k then
    if h : Dafny.IMap.Mem tr.abs.replyreach k then
      if st.time ≤ Dafny.IMap.get tr.abs.replyreach k h + 1 ∧
          Dafny.IMap.get tr.abs.replyreach k h ≤ st.time + st.delay
      then some (Dafny.IMap.get tr.abs.replyreach k h) else none
    else
      none
  else if st.stable = true ∧ SendsReply pcall crypto st tr k then
    let t := st.time + st.delay
    some (if prev.isSome = true ∧ prev.get! < t then prev.get! else t)
  else
    prev

noncomputable def nextReplyReach
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) :
    NodeID × NodeID × Counter → Option Time :=
  Dafny.IMap.ofPred
    (fun k => (replyReachAt pcall crypto st tr k).isSome = true)
    (fun k => (replyReachAt pcall crypto st tr k).get!)

def nextReplied (st : State Private) (tr : Transition Private Nonce) :
    Set (NodeID × NodeID × Counter × Runtime.Message) :=
  match tr.base with
  | .local_ dest ctx _ =>
    if Runs st tr st.nodes[dest]!.get! then
      st.extra.replied ∪ {x | x.1 = dest ∧ x.2.1 < st.nodes.length ∧
        ((x.2.1, x.2.2.1), x.2.2.2) ∈ ctx.results ()}
    else st.extra.replied
  | .global _ => st.extra.replied

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest _ _ =>
    if ¬ ∃ node, HonestNode st.nodes dest node then
      st.extra
    else
      let priv :=
        if UnsealMonotonic pcall st.extra.priv tr.abs.priv
        then tr.abs.priv else st.extra.priv
      { st.extra with
        priv := priv,
        clocks := nextClocks st tr,
        reach := nextReach pcall crypto st tr,
        replied := nextReplied st tr,
        replyreach := nextReplyReach pcall crypto st tr }

def RequestEnabled (st : State Private) (_tr : Transition Private Nonce)
    (src : NodeID) (cnt : Counter) (dest : NodeID) : Prop :=
  ∃ snode dnode, HonestNode st.nodes src snode ∧
    HonestNode st.nodes dest dnode ∧
  cnt < snode.submitted ∧
  cnt ≥ snode.notified ∧
  cnt ≥ snode.low ∧
  st.stable = true ∧
  dest ∈ st.extra.params.replicas

def ReplyEnabled (st : State Private) (replier issuer : NodeID)
    (cnt : Counter) : Prop :=
  (∃ node, HonestNode st.nodes replier node) ∧
  (∃ node, HonestNode st.nodes issuer node) ∧
  Dafny.IMap.Mem st.extra.replyreach (replier, issuer, cnt) ∧
  st.stable = true

def FairHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match task with
  | .requestF src cnt dest =>
    RequestEnabled st tr src cnt dest
    →
    match tr.base with
    | .local_ d _ (.message _ _ _ _) =>
      d = dest ∧
      match evt with
      | .message msg sigs =>
        ∃ proof, pcall.request st.extra.priv dest msg sigs =
          some ((src, cnt), ClientValueCodec.encode
            { src := src, cnt := cnt,
              pay := (st.nodes[src]!.get!).issued[cnt]! }, proof)
      | _ => False
    | _ => False
  | .replyF replier issuer cnt =>
    ReplyEnabled st replier issuer cnt
    →
    match tr.base with
    | .local_ d _ (.message _ _ _ _) =>
      d = issuer ∧
      match evt with
      | .message msg sigs =>
        ∃ r, pcall.reply st.extra.priv msg sigs = some (replier, issuer, cnt, r)
      | _ => False
    | _ => False

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  FairHelper pcall crypto task st tr

def UnsealAuthentic (pcall : PrivateCall Private) (st : State Private) : Prop :=
  ∀ (proof : ViewProof) (v : ProtocolDefinitions.Value),
    pcall.unseal_ st.extra.priv proof = some v →
    (ClientValueCodec.isBatch proof = false ∧
      ClientValueCodec.isBatch v = false) ∧
    ClientValueCodec.encode (ClientValueCodec.decode v) = v ∧
    let cv := ClientValueCodec.decode v
    ∀ node, HonestNode st.nodes cv.src node → cv.cnt < node.issued.length ∧
      cv.cnt < node.submitted ∧
      cv.pay = node.issued[cv.cnt]!

def RequestKeyed (pcall : PrivateCall Private) (st : State Private) : Prop :=
  ∀ (id : NodeID) (msg : Runtime.Message) (sigs : List Signature),
    (pcall.request st.extra.priv id msg sigs).isSome = true →
    let r := (pcall.request st.extra.priv id msg sigs).get!
    ClientValueCodec.keyOf (ClientValueCodec.decode r.2.1) = r.1 ∧
    (∀ node, HonestNode st.nodes r.1.1 node → r.1.2 < node.submitted) ∧
    pcall.unseal_ st.extra.priv r.2.2 = some r.2.1

def IngressValid (codec : Codec.Bytes FrontendAPI.Message)
    (pcall : PrivateCall Private) (st : State Private)
    (id : NodeID) (evt : Event) (query : FrontendAPI.Query) : Prop :=
  match evt with
  | .message msg sigs =>
    (∀ c, query.ingress () = some c → (codec.dec msg).isSome = true) ∧
    (∀ c, query.ingress () = some c → c.ok () = true →
      pcall.request st.extra.priv id msg sigs = some (c.key, c.val, c.proof)) ∧
    (∀ k v p, pcall.request st.extra.priv id msg sigs = some (k, v, p) →
      ∃ c, query.ingress () = some c ∧ c.key = k ∧ c.val = v ∧ c.proof = p ∧
        c.ok () = true)
  | _ => query.ingress () = none

def ReadValid (pcall : PrivateCall Private) (st : State Private)
    (query : FrontendAPI.Query) : Prop :=
  (∀ p c, query.readRequest p = some c →
    c.proof = p ∧
    ClientValueCodec.keyOf (ClientValueCodec.decode c.val) = c.key ∧
    (c.ok () = true ↔ pcall.unseal_ st.extra.priv p = some c.val)) ∧
  (∀ p v, pcall.unseal_ st.extra.priv p = some v →
    ∃ c, query.readRequest p = some c ∧ c.val = v)

def ReplyAuthentic (pcall : PrivateCall Private) (st : State Private) : Prop :=
  ∀ (msg : Runtime.Message) (sigs : List Signature) (h i : NodeID)
    (c : Counter) (r : Runtime.Message),
    pcall.reply st.extra.priv msg sigs = some (h, i, c, r) →
    (∃ node, HonestNode st.nodes h node) →
    (h, i, c, r) ∈ st.extra.replied

def RepliesSound (st : State Private) (id : NodeID) (node : Node) : Prop :=
  ∀ (c : Counter) (h : NodeID) (r : Runtime.Message),
    (node.replies.getD c Dafny.Map.empty).get? h = some r →
    (∃ n, HonestNode st.nodes h n) →
    (h, id, c, r) ∈ st.extra.replied

def AcceptedValid (pcall : PrivateCall Private) (st : State Private)
    (id : NodeID) (evt : Event) (query : FrontendAPI.Query) (node : Node) :
    Prop :=
  query.accepted () =
    (FrontendAPI.collect st.extra.params.replicas id node.notified
      node.submitted node.replies (readingOf pcall st.extra.priv evt)).2.2

def QueryValidHelper (codec : Codec.Bytes FrontendAPI.Message)
    (pcall : PrivateCall Private)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : FrontendAPI.Query) (node : Node) : Prop :=
  query.freshCounter () = node.issued.length ∧
  IngressValid codec pcall st id evt query ∧
  (∀ proof : ViewProof,
    query.checkRequest proof () = pcall.unseal_ st.extra.priv proof) ∧
  ReadValid pcall st query ∧
  UnsealAuthentic pcall st ∧
  RequestKeyed pcall st ∧
  AcceptedValid pcall st id evt query node ∧
  ReplyAuthentic pcall st ∧
  RepliesSound st id node

def QueryValid (codec : Codec.Bytes FrontendAPI.Message)
    (pcall : PrivateCall Private)
    (st : State Private)
    (id : NodeID) (evt : Event) (query : FrontendAPI.Query) : Prop :=
  ifHonest st.nodes id (fun node =>
    QueryValidHelper codec pcall st id evt query node) True

noncomputable def spec :
    Vertex (Codec.Bytes FrontendAPI.Message → PrivateCall Private)
      Private FrontendAPI.Message Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ _ => Init,
      Tickp := TickOk,
      Qyp := fun _ codec pcall0 => QueryValid codec (pcall0 codec),
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto }

noncomputable def proofSpec :
    ProofBuilder.Spec (sig (Codec.Bytes FrontendAPI.Message →
      PrivateCall Private) Private FrontendAPI.Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractFrontend
