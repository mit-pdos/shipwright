import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.LogMultiviewAPI
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum View ViewValue ViewProof)
open EnumeratedNetwork (Cryptosystem)

open Classical

namespace AbstractLogMultiview

variable {T Private Message Nonce : Type}

abbrev Parameters := LogMultiviewAPI.PublicParameters

structure Node where
  time : Time
  vproof : Option ViewProof
  vcproof : Option ViewProof
  committed : Bool
  deriving DecidableEq, Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  reqs : Set (ViewValue × ViewProof)
  proofs : Set ViewProof

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure ExtraTransition (Private : Type) where
  priv : Private
  vproof : Option ViewProof
  vcproof : Option ViewProof
  reqs : Set (ViewValue × ViewProof)
  proofs : Set ViewProof

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition LogMultiviewAPI.Context Nonce
    (ExtraTransition Private)

structure Task where
  terminationF ::
  dest : NodeID
  deriving DecidableEq, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig LogMultiviewAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := LogMultiviewAPI.Context
  Query := LogMultiviewAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := LogMultiviewAPI.Parameters.toPublicParameters
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

structure PrivateCall (Private : Type) where
  commit : LogMultiviewAPI.UnsealQ → Private → NodeID → Runtime.Message →
    List Signature → Option ViewValue
  vproof : LogMultiviewAPI.UnsealQ → Private → NodeID → Runtime.Message →
    List Signature → Option ViewProof
  viewx : Runtime.Message → Option View

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

def initNode : Node :=
  { time := 0, vproof := none, vcproof := none,
    committed := false }

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node = initNode

def Init (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  st.extra.reqs = ∅ ∧
  st.extra.proofs = ∅

def NodeTickOk (st : State Private) (id : NodeID) : Prop :=
  ∀ node, HonestNode st.nodes id node →
  st.time ≤ node.time + st.delay

def NodesTickOk (st : State Private) : Prop :=
  ∀ id : NodeID, NodeTickOk st id

def TickOk (st : State Private) : Prop :=
  st.stable = true → NodesTickOk st

def AllNodesStarted (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node.vcproof.isSome = true

def TerminationEnabled (st : State Private) (task : Task) : Prop :=
  (∃ node : Node, HonestNode st.nodes task.dest node ∧
    ¬ node.committed = true) ∧
  AllNodesStarted st.nodes ∧
  st.stable = true

def CommitReceiveTransitionOk
    (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (extra : ExtraState Private) (id : NodeID) (evt : Event)
    (unseal_ : LogMultiviewAPI.UnsealQ) : Prop :=
  match evt with
  | .message msg sigs =>
    let res := pcall.commit unseal_ extra.priv id msg sigs
    res.isSome = true ∧
    res.get!.isSome = true ∧
    (∃ r, r ∈ extra.reqs ∧ r.1 = res.get!)
  | _ => False

def FairHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base

  let validLocal : Prop :=
    match tr.base with
    | .local_ dest ctx _ =>
      (∃ node : Node, HonestNode st.nodes dest node)
      →
        (ctx.request ()).isSome = true
    | .global _ => True

  TerminationEnabled st task ∧ validLocal
  →
  match tr.base with
  | .local_ dest ctx (.message _ _ _ _) =>
    dest = task.dest ∧
    (match evt with | .message _ _ => True | _ => False) ∧
    CommitReceiveTransitionOk codec pcall st.extra dest evt ctx.unseal_
  | _ => False

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  FairHelper pcall crypto codec task st tr

def ValidContextReqsAt (r : ViewValue × ViewProof)
    (unseal_ : LogMultiviewAPI.UnsealQ) : Prop :=
  unseal_ r.2 () = some r.1 ∧ r.1.isSome = true

def ValidContextReqs (extra : ExtraState Private)
    (unseal_ : LogMultiviewAPI.UnsealQ) : Prop :=
  ∀ r, r ∈ extra.reqs → ValidContextReqsAt r unseal_

def ValidContextProofAt (q : ViewProof)
    (unseal_ : LogMultiviewAPI.UnsealQ) : Prop :=
  (unseal_ q ()).isSome = true ∧ (unseal_ q ()).get!.isSome = true

def ValidContextProofs (extra : ExtraState Private)
    (unseal_ : LogMultiviewAPI.UnsealQ) : Prop :=
  ∀ q, q ∈ extra.proofs → ValidContextProofAt q unseal_

def ValidContextExtra (extra : ExtraState Private)
    (unseal_ : LogMultiviewAPI.UnsealQ) : Prop :=
  ValidContextReqs extra unseal_ ∧
  ValidContextProofs extra unseal_

def ValidContextRequest (ctx : LogMultiviewAPI.Context) : Prop :=
  let req := ctx.request ()
  req.isSome = true
  →
  ctx.unseal_ req.get!.2 () = some (some req.get!.1)

def ValidContextNodeAt (node : Node) (unseal_ : LogMultiviewAPI.UnsealQ) :
    Prop :=
  node.vproof.isSome = true → (unseal_ node.vproof.get! ()).isSome = true ∧
      (unseal_ node.vproof.get! ()).get!.isSome = true

def ValidContextNodes (nodes : List (Option Node))
    (unseal_ : LogMultiviewAPI.UnsealQ) : Prop :=
  ∀ id node, HonestNode nodes id node → ValidContextNodeAt node unseal_

def ValidContextInterrupt (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx .interrupt =>
    let ctrl := ctx.interrupt ()
    match ctrl with
    | .send val pay =>
      val.isSome = true
      → ctx.unseal_ pay () = some val
    | .noop => True
  | _ => True

def ContextStep (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx _ =>
    ValidContextNodes st.nodes ctx.unseal_ ∧
    ValidContextExtra st.extra ctx.unseal_ ∧
    ValidContextInterrupt tr ∧
    ValidContextRequest ctx
  | .global _ => True

def HonestContextStep (st : State Private) (tr : Transition Private Nonce) :
    Prop :=
  match tr.base with
  | .local_ dest _ _ =>
    (∃ node : Node, HonestNode st.nodes dest node) → ContextStep st tr
  | .global _ => True

noncomputable def nextExtra (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  let reqs :=
    match tr.base with
    | .local_ _ ctx _ =>
      st.extra.reqs ∪ {r | r ∈ tr.abs.reqs ∧ ValidContextReqsAt r ctx.unseal_}
    | .global _ => st.extra.reqs
  let proofs :=
    match tr.base with
    | .local_ _ ctx _ =>
      st.extra.proofs ∪
          {q | q ∈ tr.abs.proofs ∧ ValidContextProofAt q ctx.unseal_}
    | .global _ => st.extra.proofs

  { st.extra with
    priv := tr.abs.priv,
    reqs := reqs,
    proofs := proofs }

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun _ => nextExtra pcall crypto codec st tr)
        st.extra
  | .global _ => nextExtra pcall crypto codec st tr

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest ctx l =>
    if id = dest then
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      { node with
        time :=
          match l with
          | .timeout ltime =>
            if node.time < ltime ∧ ltime ≤ st.time then ltime else node.time
          | _ => node.time,
        vproof :=
          if node.vproof.isSome = true then node.vproof
          else if tr.abs.vproof.isSome = true ∧ ValidContextNodeAt
                ({ time := node.time,
                    vproof := tr.abs.vproof,
                   vcproof := node.vcproof, committed :=
                     node.committed } : Node)
                ctx.unseal_ then tr.abs.vproof
          else node.vproof,
        vcproof :=
          if node.vcproof.isSome = true then node.vcproof
          else if (match l with | .interrupt => True | _ => False) ∧
              (match ctx.interrupt () with
               | .send val _ => val.isSome = true
               | .noop => False) then
            some (match ctx.interrupt
                () with | .send _ pay => pay | .noop => default)
          else if tr.abs.vcproof.isSome = true then tr.abs.vcproof
          else node.vcproof,
        committed := node.committed ||
          decide (CommitReceiveTransitionOk codec pcall st.extra id evt
            ctx.unseal_) }
    else
      node
  | .global _ => node

def NowCommitOkAt (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (st : State Private) (id : NodeID) (evt : Event)
    (nowCommit : Option (SeqNum × ViewValue))
    (unseal_ : LogMultiviewAPI.UnsealQ) : Prop :=
  (nowCommit.isSome = true →
    match evt with
    | .message msg sigs =>
      pcall.commit unseal_ st.extra.priv id msg sigs = some nowCommit.get!.2
    | _ => False) ∧
  (nowCommit.isSome = true ∧ nowCommit.get!.2.isSome = true →
    ∃ r, r ∈ st.extra.reqs ∧ r.1 = nowCommit.get!.2) ∧
  (∀ node, HonestNode st.nodes id node → ¬ node.committed = true ∧
   CommitReceiveTransitionOk codec pcall st.extra id evt unseal_
   →
   nowCommit.isSome = true ∧ nowCommit.get!.2.isSome = true)

def QueryValid (pcall : PrivateCall Private) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : LogMultiviewAPI.Query) : Prop :=
  if (∃ node : Node, HonestNode st.nodes id node) then
    ∀ unseal_ : LogMultiviewAPI.UnsealQ,
      NowCommitOkAt codec pcall st id evt (query.nowCommit unseal_) unseal_
  else
    True

def UnsealEquivalentAt (check check' : LogMultiviewAPI.UnsealQ)
    (pf : ViewProof) : Prop :=
  check pf () = check' pf ()

def UnsealEquivalent (check check' : LogMultiviewAPI.UnsealQ) : Prop :=
  ∀ pf, UnsealEquivalentAt check check' pf

def QueryEquivalence (qy qy' : LogMultiviewAPI.Query) : Prop :=
  ∀ check check', UnsealEquivalent check check' →
    qy.nowCommit check = qy'.nowCommit check' ∧
    ∀ view, qy.nowCommitView view check = qy'.nowCommitView view check'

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

def contextStep : (sig (Codec.Bytes Message → PrivateCall Private) Private
      Message).ContextStep Nonce :=
  some fun _ _ _ => HonestContextStep

noncomputable def proofSpec : ProofBuilder.Spec
      (sig (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractLogMultiview
