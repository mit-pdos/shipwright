import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.MultiviewAPI
import Lib4.Pbft3.ViewChangeVoteAPI
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractMultiview

variable {Private T CNode Message Nonce Prefix : Type}

abbrev Parameters := MultiviewAPI.PublicParameters

def leader (params : Parameters) (size : NodeID) : NodeID :=
  ProtocolDefinitions.leader (leader0 := params.leader0)
    (size := size) (view := 0)

structure Node where
  start : Time
  time : Time
  vproof : Option ViewProof
  ccert : Option ViewValue
  deriving DecidableEq, Repr, Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  send : Option (ProtocolDefinitions.Value × Option ViewProof)
  committed0 : Bool
  committable : Option Bool
  committing : Bool
  pstable : Bool

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure PrivateCall (Private : Type) where
  commit : MultiviewAPI.UnsealQ → Private → NodeID → Runtime.Message →
    List Signature → Option ViewValue
  vproof : MultiviewAPI.UnsealQ → Private → NodeID → Runtime.Message →
    List Signature → Option ViewProof

def CheckViewProof (pcall : PrivateCall Private)
    (unseal_ : MultiviewAPI.UnsealQ)
    (priv : Private) (node : Node) (id : NodeID) (evt : Event) : Prop :=
  match evt with
  | .message msg sigs =>
    (let vproof := pcall.vproof unseal_ priv id msg sigs
     vproof.isSome = true → (unseal_ vproof.get! ()).isSome = true ∧
       (unseal_ vproof.get! ()).get!.isSome = true)
  | _ => False

def NodeTimedOut (time : Time) (extra : ExtraState Private)
    (nodes : List (Option Node)) (id : NodeID) : Prop :=
  let duration := ProtocolDefinitions.duration
    (duration0 := extra.params.duration0)
    (size := nodes.length)
    (view := 0)

  ∃ node : Node, HonestNode nodes id node ∧
  node.vproof.isSome = true ∧
  node.start + duration < time

def NoNodesTimedOut (time : Time) (extra : ExtraState Private)
    (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, ¬ NodeTimedOut time extra nodes id

structure Summary where
  sync : Bool
  csync : Bool
  started : Bool
  active : Bool
  committed : Bool
  deriving DecidableEq, Repr, Inhabited

structure StateProxy (Private : Type) where
  extra : ExtraState Private
  stable : Bool
  delay : Time
  time : Time
  size : NodeID
  node : Node
  leaderok : Bool
  xz : Summary

def ValidContextNodeAt (node : Node) (unseal_ : MultiviewAPI.UnsealQ) : Prop :=
  node.vproof.isSome = true → (unseal_ node.vproof.get! ()).isSome = true ∧
    (unseal_ node.vproof.get! ()).get!.isSome = true

def ValidContextNodes (nodes : List (Option Node))
    (unseal_ : MultiviewAPI.UnsealQ) : Prop :=
  ∀ id node, HonestNode nodes id node → ValidContextNodeAt node unseal_

def synchronizationTolerance (delay : Time) : Time :=
  delay + delay + delay + delay + 1 + 1 + 1 + 1

def NodeSynchronizedAt (time delay : Time) (nodes : List (Option Node))
    (id : NodeID) : Prop :=
  ∀ node, HonestNode nodes id node →
  if node.vproof.isSome = true then
    time ≤ node.start + synchronizationTolerance delay
  else
    time ≤ node.time + synchronizationTolerance delay

def NodesSynchronized (time delay : Time) (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, NodeSynchronizedAt time delay nodes id

def NodeCommitted (nodes : List (Option Node)) (id : NodeID) : Prop :=
  ∀ node, HonestNode nodes id node →
  node.ccert.isSome = true

def AllNodesCommitted (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, NodeCommitted nodes id

def ClockSyncAt (time delay : Time) (nodes : List (Option Node))
    (id : NodeID) : Prop :=
  ∀ node, HonestNode nodes id node →
  time ≤ node.time + delay + 1

def ClockSync (time delay : Time) (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, ClockSyncAt time delay nodes id

def SomeNodeStarted (nodes : List (Option Node)) : Prop :=
  ∃ id node, HonestNode nodes id node ∧ node.vproof.isSome = true

noncomputable def summarize (time delay : Time) (extra : ExtraState Private)
    (nodes : List (Option Node)) (unseal_ : MultiviewAPI.UnsealQ) : Summary :=
  { sync := decide (NodesSynchronized time delay nodes),
    csync := decide (ClockSync time delay nodes),
    started := decide (SomeNodeStarted nodes),
    active := decide (NoNodesTimedOut time extra nodes),
    committed := decide (AllNodesCommitted nodes) }

noncomputable def proxy (unseal_ : MultiviewAPI.UnsealQ)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (node : Node) : StateProxy Private :=
  let leader := AbstractMultiview.leader st.extra.params st.nodes.length
  let leaderok := decide (∃ node : Node, HonestNode st.nodes leader node)
  { extra := st.extra, stable := st.stable, delay := st.delay, time := st.time,
    size := st.nodes.length, node := node, leaderok := leaderok,
    xz := summarize st.time st.delay st.extra st.nodes unseal_ }

def NodeTickOk (st : State Private) (id : NodeID) : Prop :=
  ∀ node, HonestNode st.nodes id node →
  st.time ≤ node.time + st.delay

def NodesTickOk (st : State Private) : Prop :=
  ∀ id : NodeID, NodeTickOk st id

def TickOk (st : State Private) : Prop :=
  st.stable = true → NodesTickOk st

def initNode : Node :=
  { vproof := none, ccert := none, start := 0, time := 0 }

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node = initNode

def ExistsHonest (nodes : List (Option Node)) : Prop :=
  ∃ id node, HonestNode nodes id node

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

def duration (st : State Private) : NodeID :=
  ProtocolDefinitions.duration (duration0 := st.extra.params.duration0)
    (size := st.nodes.length) (view := 0)

def InitHelper (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  0 < Partition.count (seqHonest st.nodes) ∧

  st.extra.send.isNone = true ∧
  st.extra.committable.isNone = true ∧
  ¬ st.extra.committed0 = true ∧

  st.extra.pstable = true ∧
  ¬ st.extra.committing = true

def Init (st : State Private) : Prop :=
  InitHelper st

structure ExtraTransition (Private : Type) where
  priv : Private
  pstable : Bool
  msend : Option ViewProof
  committed0 : Bool
  committable : Option Bool
  committing : Bool
  vproof : Option ViewProof

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition MultiviewAPI.Context Nonce
    (ExtraTransition Private)

def InterruptWakeTransitionOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    (match l with | .interrupt => True | _ => False) ∧

    dest < st.size ∧
    st.node.vproof.isNone = true ∧

    (match ctx.interrupt () with | .send .. => True | .noop => False) ∧
    (match ctx.interrupt
        () with | .send val _ => val.isSome = true | .noop => False)
  | .global _ => False

noncomputable def nextNodeViewProof (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (tr : Transition Private Nonce) :
    Option ViewProof :=
  if st.node.vproof.isSome = true then
    st.node.vproof
  else
    match tr.base with
    | .local_ _ ctx l =>
      let unseal_ := ctx.unseal_
      if (match l with | .timeout _ => true | _ => false) = true then
        st.node.vproof
      else if InterruptWakeTransitionOk st tr then
        match ctx.interrupt () with
        | .send _ pay => some pay
        | .noop => st.node.vproof
      else if tr.abs.vproof.isSome = true ∧
            (unseal_ tr.abs.vproof.get! ()).isSome = true ∧
          (unseal_ tr.abs.vproof.get! ()).get!.isSome = true then
        tr.abs.vproof
      else
        st.node.vproof
    | .global _ => st.node.vproof

def TimeoutOk (node : Node) (time : Time)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ _ (.timeout ltime) =>
    node.time < ltime ∧
    ltime ≤ time
  | _ => False

def ValidContextExtra (extra : ExtraState Private)
    (unseal_ : MultiviewAPI.UnsealQ) : Prop :=
  extra.send.isSome = true ∧ extra.send.get!.2.isSome = true →
    (unseal_ extra.send.get!.2.get! ()).isSome = true ∧
    (unseal_ extra.send.get!.2.get! ()).get!.isSome = true ∧
    extra.send.get!.1 = (unseal_ extra.send.get!.2.get! ()).get!.get!

def ContextStep (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    (∃ node : Node, HonestNode st.nodes dest node) →
      ValidContextNodes st.nodes ctx.unseal_ ∧
      ValidContextExtra st.extra ctx.unseal_
  | .global _ => True

def CommitReceiveTransitionOk (codec : Codec.Bytes Message)
    (pcall : PrivateCall Private) (st : StateProxy Private)
    (id : NodeID) (evt : Event) (unseal_ : MultiviewAPI.UnsealQ) : Prop :=
  match evt with
  | .message msg sigs =>
    (codec.dec msg).isSome = true ∧
    st.extra.committable.isSome = true ∧
    (st.extra.committable.get! = true → st.extra.send.isSome = true) ∧
    (pcall.commit unseal_ st.extra.priv id msg sigs).isSome = true ∧
    (let commitv : ViewValue :=
       if st.extra.committable.get! then some st.extra.send.get!.1 else none
     pcall.commit unseal_ st.extra.priv id msg sigs = some commitv) ∧
    CheckViewProof pcall unseal_ st.extra.priv st.node id evt
  | _ => False

noncomputable def nextNodeLocal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (tr : Transition Private Nonce) : Node :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let vproof := nextNodeViewProof pcall crypto codec st tr

  if (match tr.base with
      | .local_ dest ctx _ => CommitReceiveTransitionOk codec pcall st dest
          evt ctx.unseal_
      | .global _ => False) ∧ st.node.ccert.isNone = true then
    match tr.base, evt with
    | .local_ dest ctx _, .message msg sigs =>
      let ccert := pcall.commit ctx.unseal_ st.extra.priv dest msg sigs
      let start :=
        if st.node.vproof.isNone = true ∧ vproof.isSome = true then st.node.time
        else st.node.start
      { st.node with start := start, vproof := vproof, ccert :=
                      some ccert.get! }
    | _, _ =>
      st.node
  else if TimeoutOk st.node st.time tr then
    match tr.base with
    | .local_ _ _ (.timeout ltime) =>
      let time := if ltime > st.node.time then ltime else st.node.time
      { st.node with time := time, vproof := vproof }
    | _ =>
      st.node
  else
    match tr.base with
    | .local_ _ _ _ =>
      let start :=
        if st.node.vproof.isNone = true ∧ vproof.isSome = true then st.node.time
        else st.node.start
      { st.node with start := start, vproof := vproof }
    | .global _ => st.node

inductive Task where
  | terminationF (dest : NodeID)
  deriving DecidableEq, Repr, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig MultiviewAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := MultiviewAPI.Context
  Query := MultiviewAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := MultiviewAPI.Parameters.toPublicParameters
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest ctx _ =>
    if id = dest then
      nextNodeLocal pcall crypto codec
        (proxy ctx.unseal_ pcall crypto st node) tr
    else
      node
  | .global _ => node

def HonestSendTransitionOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  let leader := AbstractMultiview.leader st.extra.params st.size
  match tr.base with
  | .local_ dest ctx l =>
    (match l with | .interrupt => True | _ => False) ∧
    dest = leader ∧
    st.leaderok = true ∧
    st.extra.send.isNone = true ∧
    (match ctx.interrupt () with | .send .. => True | .noop => False) ∧
    (match ctx.interrupt
        () with | .send val _ => val.isSome = true | .noop => False)
  | .global _ => False

def MaliciousSendTransitionOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    (match l with | .message .. => True | _ => False) ∧
    ¬ st.leaderok = true ∧
    st.extra.send.isNone = true ∧
    tr.abs.msend.isSome = true ∧
    (ctx.unseal_ tr.abs.msend.get! ()).isSome = true ∧
    (ctx.unseal_ tr.abs.msend.get! ()).get!.isSome = true
  | .global _ => False

noncomputable def nextSend (st : StateProxy Private)
    (tr : Transition Private Nonce) :
    Option (ProtocolDefinitions.Value × Option ViewProof) :=
  if st.extra.send.isSome = true then
    st.extra.send
  else if HonestSendTransitionOk st tr then
    match tr.base with
    | .local_ _ ctx _ =>
      let ctrl := ctx.interrupt ()
      match ctrl with
      | .send val pay => some (val.get!, some pay)
      | .noop => st.extra.send
    | .global _ => st.extra.send
  else if MaliciousSendTransitionOk st tr then
    match tr.base with
    | .local_ _ ctx _ =>
      let mval := (ctx.unseal_ tr.abs.msend.get! ()).get!.get!
      some (mval, none)
    | .global _ => st.extra.send
  else
    st.extra.send

def DelayOk (delay duration : Time) : Prop :=
  (delay + delay + delay + delay + delay + 6) + synchronizationTolerance delay +
    1 < duration

def PerturbProtocolStable (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    ¬ st.leaderok = true ∨
    ((match l with | .message .. => True | _ => False) ∧
      st.extra.send.isSome = true) ∨
    ((match l with | .interrupt => True | _ => False) ∧
      (match ctx.interrupt () with | .send .. => True | .noop => False) ∧
      (match ctx.interrupt
          () with | .send val _ => val.isSome = true | .noop => False))
  | .global _ => False

def NextProtocolStable (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ _ _ =>
    let committed0 := st.xz.committed && st.extra.committed0
    let active := st.xz.active || (!committed0 && st.extra.committing)

    if st.extra.pstable = true ∧ active = true then
      st.stable = true ∨
      ¬ PerturbProtocolStable st tr ∨
      tr.abs.pstable = true
    else
      tr.abs.pstable = true
  | .global _ =>
    st.extra.pstable = true

noncomputable def nextExtra (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (tr : Transition Private Nonce) :
    ExtraState Private :=
  let delay := st.delay
  let duration := ProtocolDefinitions.duration
    (duration0 := st.extra.params.duration0)
    (size := st.size)
    (view := 0)
  let vproof := nextNodeViewProof pcall crypto codec st tr

  match tr.base with
  | .global _ =>
    st.extra
  | .local_ _ _ _ =>
    let vproofok : Prop := st.node.vproof.isNone = true → vproof.isSome = true
    let send := if vproofok then nextSend st tr else st.extra.send
    let newsend : Prop := st.extra.send.isNone = true ∧ send.isSome = true ∧
        send.get!.2.isSome = true

    let pstable : Prop := NextProtocolStable st tr

    let ncommitting : Prop :=
      st.stable = true ∧ st.extra.pstable = true ∧ pstable ∧ newsend ∧
      DelayOk delay duration ∧ st.xz.sync = true ∧ st.xz.csync = true ∧
        st.xz.active = true
    let scommitting : Prop := st.stable = true ∧ st.extra.committing = true

    let committing : Prop := ncommitting ∨ scommitting ∨
      tr.abs.committing = true

    let committable : Option Bool :=
      if st.extra.committable.isSome = true then
        st.extra.committable
      else if tr.abs.committable.isSome = true then
        let val : Bool := send.isSome &&
            (tr.abs.committable.get! || (st.stable && decide committing))
        if ¬ st.xz.started = true then
          st.extra.committable
        else if send.isNone = true ∧ st.xz.active = true then
          st.extra.committable
        else
          some val
      else
        tr.abs.committable

    let committed0 : Bool :=
      st.extra.committed0 || (committable.isSome && tr.abs.committed0)

    { st.extra with priv := tr.abs.priv, send := send, committed0 := committed0,
                    committable := committable, committing := decide committing,
                    pstable := decide pstable }

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global g =>
    match g with
    | .noop => st.extra
    | _ =>
      let committing := (st.stable && st.extra.committing) || tr.abs.committing
      { st.extra with committing := committing }
  | .local_ dest ctx _ =>
    ifHonest st.nodes dest (fun node =>
      let sp := proxy ctx.unseal_ pcall crypto st node
      nextExtra pcall crypto codec sp tr) st.extra

def Task.dest : Task → NodeID
  | .terminationF dest => dest

def AllNodesStarted (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node.vproof.isSome = true

def TerminationEnabled (st : State Private)
    (tr : Transition Private Nonce) (task : Task) : Prop :=
  (∃ node : Node, HonestNode st.nodes task.dest node ∧
      node.ccert.isNone = true) ∧
  AllNodesStarted st.nodes

def FairHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  ∀ node, HonestNode st.nodes task.dest node →
  TerminationEnabled st tr task
  →
  match tr.base with
  | .local_ dest ctx (.message ..) =>
    dest = task.dest ∧
    (let sp := proxy ctx.unseal_ pcall crypto st node
     CommitReceiveTransitionOk codec pcall sp dest evt ctx.unseal_)
  | _ => False

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  FairHelper pcall crypto codec task st tr

def NowCommitOkAt (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (st : StateProxy Private) (id : NodeID) (evt : Event)
    (nowCommit : Option ViewValue) (unseal_ : MultiviewAPI.UnsealQ) : Prop :=
  st.node.ccert.isNone = true → ( ((nowCommit.isSome = true) ↔
      CommitReceiveTransitionOk codec pcall st id evt unseal_) ∧

    (nowCommit.isSome = true →
      if st.extra.committable.get! = true then
        st.extra.send.isSome = true ∧
        nowCommit.get! = some st.extra.send.get!.1
      else
        nowCommit.get! = none))

def NowCommitOk (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event) (node : Node)
    (check : MultiviewAPI.UnsealQ → Option ViewValue) : Prop :=
  ∀ unseal_ : MultiviewAPI.UnsealQ,
    let sp := proxy unseal_ pcall crypto st node
    NowCommitOkAt codec pcall sp id evt (check unseal_) unseal_

def QueryValidHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : MultiviewAPI.Query) : Prop :=
  ∀ node, HonestNode st.nodes id node →
    NowCommitOk pcall crypto codec st id evt node query.nowCommit

def QueryValid (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : MultiviewAPI.Query) : Prop :=
  QueryValidHelper pcall crypto codec st id evt query

def CheckPrepareCertificateEquivalenceAt
    (check check' : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pcert : ValueCertificate) : Prop :=
  check pcert () = check' pcert ()

def CheckPrepareCertificateEquivalence
    (check check' : ViewChangeVoteAPI.CheckPrepareCertificateQ) : Prop :=
  ∀ pcert, CheckPrepareCertificateEquivalenceAt check check' pcert

def UnsealEquivalentAt (check check' : MultiviewAPI.UnsealQ)
    (pf : ViewProof) : Prop :=
  check pf () = check' pf ()

def UnsealEquivalent (check check' : MultiviewAPI.UnsealQ) : Prop :=
  ∀ pf, UnsealEquivalentAt check check' pf

def QueryEquivalence (qy qy' : MultiviewAPI.Query) : Prop :=
  ∀ check check', UnsealEquivalent check check' →
    qy.nowCommit check = qy'.nowCommit check' ∧
    ∀ view, qy.nowCommitView view check = qy'.nowCommitView view check'

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Eqvqy := QueryEquivalence,
      Init := fun _ _ => Init,
      Tickp := TickOk,
      Qyp := fun crypto codec pcall0 => QueryValid (pcall0 codec) crypto codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

def contextStep : (sig (Codec.Bytes Message → PrivateCall Private) Private
      Message).ContextStep Nonce :=
  some fun _ _ _ => ContextStep

abbrev Route (Private Params CNode Message Nonce Prefix : Type) :=
  ProofBuilder.Route Params CNode (ExtraState Private)
    (ExtraTransition Private) Node Message
    MultiviewAPI.Context Nonce Task Prefix

def Reachable (pcall : Codec.Bytes Message → PrivateCall Private)
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option MultiviewAPI.Parameters))
    (rte : Route Private MultiviewAPI.Parameters CNode Message Nonce Prefix)
    (prog : NetworkAbstraction.Program MultiviewAPI.Parameters CNode Message
        MultiviewAPI.Context)
    (iface : ProofBuilder.Interface CNode Message MultiviewAPI.Query) : Prop :=
  ProofBuilder.ReducedConditions crypto addr codec params rte prog iface spec pcall
    none

noncomputable def proofSpec : ProofBuilder.Spec
      (sig (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractMultiview
