import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.EpochVoteAPI
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature Future)
open ProtocolDefinitions (ViewProof)
open EnumeratedNetwork (Cryptosystem)

open Classical

namespace AbstractEpochVote

variable {Private T Message Nonce : Type}

abbrev Parameters := EpochVoteAPI.PublicParameters

structure Node where
  voted : Option Runtime.Message
  time : Time
  votes : Dafny.Map NodeID Runtime.Message
  deriving DecidableEq, Inhabited

def Node.cert (node : Node) (size : NodeID) : Bool :=
  Quorum.supermajority size node.votes.size

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private

noncomputable def castOf (nodes : List (Option Node)) :
    Dafny.Map NodeID Runtime.Message :=
  Dafny.Map.ofFinset ((Finset.range nodes.length).filter (fun id =>
      nodes[id]!.isSome = true ∧ nodes[id]!.get!.voted.isSome = true))
    (fun id => nodes[id]!.get!.voted.get!)

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure ExtraTransition (Private : Type) where
  priv : Private
  stime : Time

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition EpochVoteAPI.Context Nonce
    (ExtraTransition Private)

inductive Task where
  | certifyF
  deriving DecidableEq, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig EpochVoteAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := EpochVoteAPI.Context
  Query := EpochVoteAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := (·.toPublicParameters)
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

structure PrivateCall (Private : Type) where
  vote : Private → Runtime.Message → List Signature →
    Option (NodeID × Runtime.Message)
  records : Private → ViewProof → Option (List (NodeID × Runtime.Message))
  Check : Private → EpochVoteAPI.CheckPayloadQ → ViewProof → Prop
  certificate : Private → EpochVoteAPI.CheckPayloadQ → NodeID →
    Runtime.Message →
    List Signature → Option ViewProof

def ContextStep (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    (∃ node : Node, HonestNode st.nodes dest node) →
      ∀ id, id ∈ castOf st.nodes →
        ctx.checkPayload ((castOf st.nodes).get! id) () = true
  | .global _ => True

def contextStep : (sig (Codec.Bytes Message → PrivateCall Private) Private
      Message).ContextStep Nonce :=
  some fun _ _ _ => ContextStep

def initNode : Node :=
  { voted := none, time := 0, votes := Dafny.Map.empty }

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → node = initNode

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

def Init (st : State Private) : Prop :=
  InitNodes st.nodes

def NodeTickOk (st : State Private) (id : NodeID) : Prop :=
  ∀ node : Node, HonestNode st.nodes id node → node.voted.isSome = true →
    st.time ≤ node.time + st.delay

def NodesTickOk (st : State Private) : Prop :=
  ∀ id : NodeID, NodeTickOk st id

def TickOk (st : State Private) : Prop :=
  st.stable = true → NodesTickOk st

def InterruptWakeOk (node : Node) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx .interrupt =>
    (match ctx.interrupt () with | .wake _ => True | .noop => False) ∧
    node.voted.isNone = true
  | _ => False

def countedVote (pcall : PrivateCall Private) (priv : Private) (node : Node)
    (tr : Transition Private Nonce) (evt : Event) :
    Option (NodeID × Runtime.Message) :=
  match evt with
  | .message msg sigs =>
    let v := pcall.vote priv msg sigs
    match tr.base with
    | .local_ _ ctx _ =>
      if v.isSome = true ∧ v.get!.1 ∉ node.votes ∧
          ctx.checkPayload v.get!.2 () = true then v
      else none
    | .global _ => none
  | _ => none

noncomputable def nextNodeLocal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (size : NodeID) (st : State Private) (tr : Transition Private Nonce)
    (node : Node) : Node :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let time := if tr.abs.stime > node.time then tr.abs.stime else node.time
  match tr.base with
  | .local_ _ ctx l =>
    match l with
    | .interrupt =>
      if InterruptWakeOk node tr then
        { node with
          voted := some (match ctx.interrupt
              () with | .wake pay => pay | .noop => default),
          time := time }
      else
        node
    | .timeout ltime =>
      if node.voted.isSome = true ∧ ltime ≤ st.time then
        let t := if ltime > node.time then ltime else node.time
        { node with time := t }
      else
        node
    | .message _ _ _ _ =>
      let v := countedVote pcall st.extra.priv node tr evt
      if v.isSome = true then
        let node1 := { node with votes := node.votes.insert v.get!.1 v.get!.2 }
        if Quorum.superminority size node1.votes.size = true ∧
            node.voted.isNone = true then
          { node1 with voted := some (ctx.payload ()), time :=
                        time }
        else
          node1
      else
        node
  | .global _ => node

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if id = dest then
      nextNodeLocal pcall crypto codec st.nodes.length st tr node
    else
      node
  | .global _ => node

def CheckMonotonic (pcall : PrivateCall Private) (priv priv' : Private) :
    Prop :=
  (∀ (cp : EpochVoteAPI.CheckPayloadQ) (pf : ViewProof),
    pcall.Check priv cp pf → pcall.Check priv' cp pf) ∧
  (∀ pf : ViewProof,
    (pcall.records priv pf).isSome = true → pcall.records priv' pf =
      pcall.records priv pf)

noncomputable def nextExtra (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  { st.extra with
    priv :=
        if CheckMonotonic pcall st.extra.priv
        tr.abs.priv then tr.abs.priv else st.extra.priv }

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun _ => nextExtra pcall crypto codec st tr)
        st.extra

def AllVoted (nodes : List (Option Node)) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode nodes id node →
    node.voted.isSome = true

def SomeCertificate (nodes : List (Option Node)) : Prop :=
  ∃ (id : NodeID) (node : Node), HonestNode nodes id node ∧ node.cert nodes.length = true

def CertifyEnabled (st : State Private) : Prop :=
  AllVoted st.nodes ∧
  ¬ SomeCertificate st.nodes ∧
  st.stable = true

def FairHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  CertifyEnabled st →
  match tr.base with
  | .local_ dest _ (.message _ _ _ _) =>
    ∃ node : Node, HonestNode st.nodes dest node ∧
      (nextNodeLocal pcall crypto codec st.nodes.length st tr node).cert st.nodes.length = true
  | _ => False

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  FairHelper pcall crypto codec task st tr

def voters (recs : List (NodeID × Runtime.Message)) : Finset NodeID :=
  Dafny.Set.ofFn recs.length (fun i => recs[i]!.1)

def RecordsAuthentic (st : State Private)
    (recs : List (NodeID × Runtime.Message)) : Prop :=
  ∀ i : Nat, i < recs.length →
    ∀ node : Node, HonestNode st.nodes recs[i]!.1 node →
    recs[i]!.1 ∈ castOf st.nodes ∧ (castOf st.nodes).get! recs[i]!.1 = recs[i]!.2

def VoteAuthentic (pcall : PrivateCall Private) (st : State Private) : Prop :=
  ∀ (msg : Runtime.Message) (sigs : List Signature),
    (pcall.vote st.extra.priv msg sigs).isSome = true →
    let v := (pcall.vote st.extra.priv msg sigs).get!
    ∀ node : Node, HonestNode st.nodes v.1 node →
      v.1 ∈ castOf st.nodes ∧ (castOf st.nodes).get! v.1 = v.2

def VotesAuthentic (st : State Private) (node : Node) : Prop :=
  ∀ v, v ∈ node.votes → ∀ n : Node, HonestNode st.nodes v n →
    v ∈ castOf st.nodes ∧ (castOf st.nodes).get! v = node.votes.get! v

def CheckSecureAt (pcall : PrivateCall Private) (st : State Private)
    (checkPayload : EpochVoteAPI.CheckPayloadQ) (pf : ViewProof) : Prop :=
  let recs := pcall.records st.extra.priv pf
  recs.isSome = true ∧
  Quorum.supermajority st.nodes.length
    (AbstractEpochVote.voters recs.get!).card = true ∧
  (∀ i : Nat, i < recs.get!.length → recs.get![i]!.1 < st.nodes.length ∧
      checkPayload recs.get![i]!.2 () = true) ∧
  RecordsAuthentic st recs.get!

def CheckMonotonicInPayload (pcall : PrivateCall Private) (priv : Private) :
    Prop :=
  ∀ (cp cp' : EpochVoteAPI.CheckPayloadQ) (pf : ViewProof),
    pcall.Check priv cp pf ∧ (∀ pay, cp pay () = true → cp' pay () = true) →
    pcall.Check priv cp' pf

def CheckSecure (pcall : PrivateCall Private) (st : State Private)
    (check : EpochVoteAPI.CheckPayloadQ → ViewProof → Future) : Prop :=
  ∀ (checkPayload : EpochVoteAPI.CheckPayloadQ) (pf : ViewProof),
    check checkPayload pf () = true → CheckSecureAt pcall st checkPayload pf

def NowVoteOkAt (pcall : PrivateCall Private) (st : State Private)
    (evt : Event) (node : Node)
    (checkPayload : EpochVoteAPI.CheckPayloadQ) (nowVote : Bool) : Prop :=
  (nowVote = true ↔
    match evt with
    | .message msg sigs =>
      node.voted.isNone = true ∧
      (let v := pcall.vote st.extra.priv msg sigs
       v.isSome = true ∧
       v.get!.1 ∉ node.votes ∧
       checkPayload v.get!.2 () = true ∧
       Quorum.superminority st.nodes.length (node.votes.size + 1) = true)
    | _ => False)

def NowCertificateOkAt (codec : Codec.Bytes Message)
    (pcall : PrivateCall Private) (st : State Private) (id : NodeID)
    (evt : Event) (node : Node) (checkPayload : EpochVoteAPI.CheckPayloadQ)
    (nowCertificate : Option ViewProof) : Prop :=
  nowCertificate =
    (match evt with
     | .message msg sigs => pcall.certificate st.extra.priv
         checkPayload id msg sigs
     | _ => none) ∧
  (nowCertificate.isSome = true ↔
    match evt with
    | .message msg sigs =>
      ¬ node.cert st.nodes.length = true ∧
      (let v := pcall.vote st.extra.priv msg sigs
       v.isSome = true ∧
       v.get!.1 ∉ node.votes ∧
       checkPayload v.get!.2 () = true ∧
       Quorum.supermajority st.nodes.length (node.votes.size + 1) = true)
    | _ => False) ∧
  (nowCertificate.isSome = true ∧
      (∀ src, src ∈ node.votes → checkPayload (node.votes.get! src) () = true) →
    pcall.Check st.extra.priv checkPayload nowCertificate.get!)

def QueryValid (pcall : PrivateCall Private) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : EpochVoteAPI.Query) : Prop :=
  ifHonest st.nodes id (fun node =>
    query.voted () = node.voted.isSome ∧
    query.hasCertificate () = node.cert st.nodes.length ∧
    (∀ pf : ViewProof, query.payloads pf =
        (let r := pcall.records st.extra.priv pf
         if r.isNone = true then none
         else some (Dafny.Seq.gen r.get!.length (fun i : Fin r.get!.length =>
                                  r.get![i].2)))) ∧
    (∀ (cp : EpochVoteAPI.CheckPayloadQ) (pf : ViewProof),
      (query.checkReceivedMessage cp pf () = true ↔
          pcall.Check st.extra.priv cp pf)) ∧
    CheckMonotonicInPayload pcall st.extra.priv ∧
    (∀ checkPayload : EpochVoteAPI.CheckPayloadQ,
      NowVoteOkAt pcall st evt node checkPayload
        (query.nowVote checkPayload ())) ∧
    VoteAuthentic pcall st ∧
    VotesAuthentic st node ∧
    (∀ v, v ∈ node.votes → v < st.nodes.length) ∧
    (∀ (msg : Runtime.Message) (sigs : List Signature),
      (pcall.vote st.extra.priv msg sigs).isSome = true →
      (pcall.vote st.extra.priv msg sigs).get!.1 < st.nodes.length) ∧
    CheckSecure pcall st query.checkReceivedMessage ∧
    ∀ checkPayload : EpochVoteAPI.CheckPayloadQ,
      NowCertificateOkAt codec pcall st id evt node checkPayload
        (query.nowCertificate checkPayload ())) True

def CheckPayloadEquivalent (cp cp' : EpochVoteAPI.CheckPayloadQ) : Prop :=
  ∀ pay, cp pay () = cp' pay ()

def QueryEquivalence (qy qy' : EpochVoteAPI.Query) : Prop :=
  qy.voted () = qy'.voted () ∧
  qy.hasCertificate () = qy'.hasCertificate () ∧
  (∀ cp cp' : EpochVoteAPI.CheckPayloadQ, CheckPayloadEquivalent cp cp' →
    qy.nowCertificate cp () = qy'.nowCertificate cp' ()) ∧
  (∀ (cp cp' : EpochVoteAPI.CheckPayloadQ) pf, CheckPayloadEquivalent cp cp' →
    qy.checkReceivedMessage cp pf () = qy'.checkReceivedMessage cp' pf ()) ∧
  (∀ pf, qy.payloads pf = qy'.payloads pf) ∧
  (∀ cp cp' : EpochVoteAPI.CheckPayloadQ, CheckPayloadEquivalent cp cp' →
    qy.nowVote cp () = qy'.nowVote cp' ())

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Eqvqy := QueryEquivalence,
      Init := fun _ _ => Init,
      Tickp := TickOk,
      Qyp := fun _ codec pcall0 => QueryValid (pcall0 codec) codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

noncomputable def proofSpec : ProofBuilder.Spec
      (sig (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractEpochVote
