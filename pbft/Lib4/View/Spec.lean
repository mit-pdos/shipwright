import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.ViewAPI
import Framework.Pbftaux.Spec.SpecLibrary
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractView

variable {Private T CNode Message Nonce Prefix : Type}

abbrev Parameters := ViewAPI.PublicParameters

def leader (params : Parameters) (size : NodeID) : NodeID :=
  ProtocolDefinitions.leader (leader0 := params.leader0) (size := size)
    (view := params.view)

structure Node where
  start : Time
  time : Time
  vproof : Option (ViewProof × ViewValue × Option ValueCertificate)
  pcert : Option (ValueCertificate × ViewValue)
  pcommit : Bool
  ccert : Option ViewValue
  vcsent : Bool
  nvrecv : Bool
  deriving DecidableEq, Repr, Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  send : Option (ViewValue × Option ViewProof)
  pcerts : Finset (ValueCertificate × ViewValue)
  committing : Bool
  cstable : Bool
  vstable : Bool
  vdeadline : Option Time

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

def NodeCommitted (nodes : List (Option Node)) (id : NodeID) : Prop :=
  ∀ node, HonestNode nodes id node →
  node.ccert.isSome = true

def AllNodesCommitted (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, NodeCommitted nodes id

def NodeTickOk (st : State Private) (id : NodeID) : Prop :=
  let duration := ProtocolDefinitions.duration
    (duration0 := st.extra.params.duration0)
    (size := st.nodes.length)
    (view := st.extra.params.view)
  ∀ node, HonestNode st.nodes id node →
  st.time ≤ node.time + st.delay ∧
  (st.extra.committing = true ∧ node.vproof.isSome = true ∧
      node.start + duration = st.time →
    AllNodesCommitted st.nodes)

def NodesTickOk (st : State Private) : Prop :=
  ∀ id : NodeID, NodeTickOk st id

def TickOk (st : State Private) : Prop :=
  (st.extra.vdeadline.isSome = true → st.time ≤ st.extra.vdeadline.get!) ∧
  (st.stable = true → NodesTickOk st)

def initNode : Node :=
  { vproof := none, pcert := none, pcommit := false, ccert := none,
      vcsent := false,
    nvrecv := false, start := 0, time := 0 }

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node = initNode

def ExistsHonest (nodes : List (Option Node)) : Prop :=
  ∃ id node, HonestNode nodes id node

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

structure PrivateCall (Private : Type) where
  commit : ViewAPI.CheckViewProofQ → Private → NodeID →
    Runtime.Message → List Signature → Option (ValueCertificate × ViewValue)
  nvrecv : ViewAPI.CheckViewProofQ → ViewAPI.CheckPrepareCertificateQ →
    Private → NodeID → Runtime.Message → List Signature → Option ViewValue
  vproof : PreprepareAPI.UnsealQ → Private → NodeID → Runtime.Message →
    List Signature → Option ViewProof

  pcertx : Private → ValueCertificate → Option ViewValue
  vcertx : Private → (ValueCertificate → Option ViewValue) → ViewProof →
      Option (Option ValueCertificate)

  pcert' : Private → NodeID → Runtime.Message → List Signature →
    ViewAPI.CheckPrepareCertificateQ → ViewAPI.CheckViewProofQ →
      Option ValueCertificate

def InitPrivateCall
    (pcall : Codec.Bytes Message → PrivateCall Private) (st : State Private) :
      Prop :=
  ∀ (codec : Codec.Bytes Message) (epcertx : ValueCertificate →
        Option ViewValue)
    (vproof : ViewProof),
    ((pcall codec).vcertx st.extra.priv epcertx vproof).isNone = true

def Init (pcall : Codec.Bytes Message → PrivateCall Private)
    (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  0 < Partition.count (seqHonest st.nodes) ∧

  st.extra.send.isNone = true ∧
  st.extra.pcerts = ∅ ∧

  st.extra.cstable = true ∧
  st.extra.vstable = true ∧
  ¬ st.extra.committing = true ∧
  st.extra.vdeadline.isNone = true ∧

  InitPrivateCall pcall st

def duration (st : State Private) : NodeID :=
  ProtocolDefinitions.duration (duration0 := st.extra.params.duration0)
    (size := st.nodes.length) (view := st.extra.params.view)

structure ExtraTransition (Private : Type) where
  priv : Private
  cstable : Bool
  vstable : Bool
  msend : Option ViewProof
  prepare : Option (ValueCertificate × ViewValue)
  committing : Bool
  earlysend : Bool
  vproof : Option ViewProof
  vdeadline : Option Time

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition ViewAPI.Context Nonce (ExtraTransition Private)

def CheckViewProof (pcall : PrivateCall Private)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : Private)
    (node : Node) (id : NodeID) (evt : Event) : Prop :=
  match evt with
  | .message msg sigs =>
    (node.vproof.isNone = true →
      let vproof := pcall.vproof unseal_ priv id msg sigs
      vproof.isSome = true ∧
      (unseal_ vproof.get! ()).isSome = true)
  | _ => False

def NodeTimedOut (time : Time) (params : Parameters)
    (nodes : List (Option Node)) (id : NodeID) : Prop :=
  let duration := ProtocolDefinitions.duration (duration0 := params.duration0)
    (size := nodes.length)
    (view := params.view)
  ∃ node : Node, HonestNode nodes id node ∧
  node.vproof.isSome = true ∧
  node.start + duration < time

def NoNodesTimedOut (time : Time) (params : Parameters)
    (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, ¬ NodeTimedOut time params nodes id

def nodesCommitSends (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    if nodes[i].isSome = true ∧ nodes[i].get!.pcert.isSome = true ∧
        nodes[i].get!.pcommit = true
    then some nodes[i].get!.pcert.get!.2
    else none)

def ComputeCommittable (nodes : List (Option Node)) : Prop :=
  let honest := Partition.count (seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesCommitSends nodes))
  ∃ node : Node, HonestNode nodes id node ∧
  node.pcert.isSome = true ∧
  node.pcommit = true

structure Summary where
  sync : Bool
  active : Bool
  esent : Bool
  msent : Bool
  committable : Bool
  committed : Bool
  nvdelivered : Bool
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

def checkCertificate (pcertx : Private → ValueCertificate → Option ViewValue)
    (checkEarlierPrepareCertificate : ViewAPI.CheckPrepareCertificateQ)
    (view : View) (priv : Private) (pcert : ValueCertificate) :
    Option ViewValue :=
  if pcert.view = view then
    pcertx priv pcert
  else
    checkEarlierPrepareCertificate pcert ()

def ValidContextNodeAt (pcall : PrivateCall Private) (priv : Private)
    (node : Node) (unseal_ : PreprepareAPI.UnsealQ)
    (eccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (view : View) : Prop :=
  (node.vproof.isSome = true → (unseal_ node.vproof.get!.1 ()).isSome = true) ∧

  (node.pcert.isSome = true →
    checkCertificate pcall.pcertx eccheck view priv node.pcert.get!.1 =
      some node.pcert.get!.2)

def ValidContextNodes (pcall : PrivateCall Private) (priv : Private)
    (nodes : List (Option Node)) (unseal_ : PreprepareAPI.UnsealQ)
    (eccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (view : View) : Prop :=
  ∀ id node, HonestNode nodes id node →
    ValidContextNodeAt pcall priv node unseal_ eccheck view

def synchronizationTolerance (delay : Time) : Time :=
  delay + delay + delay + delay + 1 + 1 + 1 + 1

def NodeSynchronizedAt (time : Time) (delay : Time)
    (nodes : List (Option Node)) (id : NodeID) : Prop :=
  ∀ node, HonestNode nodes id node →
  if node.vproof.isSome = true then
    time ≤ node.start + synchronizationTolerance delay
  else
    time ≤ node.time + synchronizationTolerance delay

def NodesSynchronized (time : Time) (delay : Time)
    (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, NodeSynchronizedAt time delay nodes id

def nodesSent (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length
    (fun i : Fin nodes.length => nodes[i].isSome && nodes[i].get!.vcsent)

def ExistsSent (nodes : List (Option Node)) : Prop :=
  Partition.count (nodesSent nodes) > 0

def MajoritySent (nodes : List (Option Node)) : Prop :=
  Quorum.majority (Partition.count (seqHonest nodes))
    (Partition.count (nodesSent nodes)) = true

def AllNewViewDelivered (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node.nvrecv = true

noncomputable def summarize (time : Time) (delay : Time)
    (params : Parameters) (nodes : List (Option Node)) : Summary :=
  { sync := decide (NodesSynchronized time delay nodes),
    active := decide (NoNodesTimedOut time params nodes),
    esent := decide (ExistsSent nodes),
    msent := decide (MajoritySent nodes),
    committable := decide (ComputeCommittable nodes),
    committed := decide (AllNodesCommitted nodes),
    nvdelivered := decide (AllNewViewDelivered nodes) }

noncomputable def proxy (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private) (node : Node) :
    StateProxy Private :=
  let leader := AbstractView.leader st.extra.params st.nodes.length
  let leaderok := decide (∃ node : Node, HonestNode st.nodes leader node)
  { extra := st.extra, stable := st.stable, delay := st.delay, time := st.time,
    size := st.nodes.length, node := node, leaderok := leaderok,
    xz := summarize st.time st.delay st.extra.params st.nodes }

def CommitReceiveTransitionOk (codec : Codec.Bytes Message)
    (pcall : PrivateCall Private) (st : StateProxy Private)
    (id : NodeID) (evt : Event) (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  match evt with
  | .message msg sigs =>
    (codec.dec msg).isSome = true ∧
    st.extra.send.isSome = true ∧
    st.xz.committable = true ∧

    (pcall.commit (ViewAPI.checkViewProof unseal_) st.extra.priv id msg
        sigs).isSome = true ∧
    (pcall.commit (ViewAPI.checkViewProof unseal_) st.extra.priv id
      msg sigs).get!.2 = st.extra.send.get!.1 ∧

    st.node.ccert.isNone = true ∧
    CheckViewProof pcall unseal_ st.extra.priv st.node id evt
  | _ => False

def NewViewReceiveTransitionOk (codec : Codec.Bytes Message)
    (pcall : PrivateCall Private) (st : StateProxy Private)
    (id : NodeID) (evt : Event) (unseal_ : PreprepareAPI.UnsealQ)
    (eccheck : ViewAPI.CheckPrepareCertificateQ) : Prop :=
  match evt with
  | .message msg sigs =>
    (codec.dec msg).isSome = true ∧

    (pcall.nvrecv (ViewAPI.checkViewProof unseal_) eccheck st.extra.priv id
      msg sigs).isSome = true ∧

    ¬ st.node.nvrecv = true ∧
    st.xz.msent = true ∧
    CheckViewProof pcall unseal_ st.extra.priv st.node id evt ∧

    ¬ CommitReceiveTransitionOk codec pcall st id evt unseal_
  | _ => False

def InterruptWakeTransitionOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx .interrupt =>
    dest < st.size ∧
    st.node.vproof.isNone = true ∧

    (match ctx.pp.interrupt () with | .send .. => True | .noop => False)
  | _ => False

noncomputable def nextNodeViewProof (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (tr : Transition Private Nonce) :
    Option (ViewProof × ViewValue × Option ValueCertificate) :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  if st.node.vproof.isSome = true then
    st.node.vproof
  else
    match tr.base with
    | .local_ dest ctx l =>
      let unseal_ := ctx.pp.unseal_
      if (match l with | .timeout _ => True | _ => False) then
        st.node.vproof
      else if InterruptWakeTransitionOk st tr then
        match ctx.pp.interrupt () with
        | .send val pay ocert => some (pay, val, ocert)
        | .noop => st.node.vproof
      else if CheckViewProof pcall unseal_ st.extra.priv st.node dest evt then
        match evt with
        | .message msg sigs =>
          let vproof := (pcall.vproof unseal_ st.extra.priv dest msg sigs).get!
          some (vproof, (unseal_ vproof ()).get!.1, (unseal_ vproof ()).get!.2)
        | _ => st.node.vproof
      else if (match l with | .message .. => True | _ => False) ∧
          tr.abs.vproof.isSome = true ∧
            (unseal_ tr.abs.vproof.get! ()).isSome = true then
        if tr.abs.vproof.isSome = true then
          some (tr.abs.vproof.get!, (unseal_ tr.abs.vproof.get! ()).get!.1,
            (unseal_ tr.abs.vproof.get! ()).get!.2)
        else
          none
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

def NodeEarlySendOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ _ (.message ..) =>
    ¬ st.node.vcsent = true ∧
    st.xz.esent = true ∧
    tr.abs.earlysend = true
  | _ => False

def NodeFirstSendOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  let duration := ProtocolDefinitions.duration
    (duration0 := st.extra.params.duration0)
    (size := st.size)
    (view := st.extra.params.view)
  TimeoutOk st.node st.time tr ∧
  (match tr.base with
   | .local_ _ _ (.timeout ltime) =>
     let time := if ltime > st.node.time then ltime else st.node.time
     let start := if st.node.vproof.isNone = true then time else st.node.start
     ¬ st.node.vcsent = true ∧
     start + duration < time ∧
     st.node.vproof.isSome = true
   | _ => False)

def setCertificateView (pcert : Option (ValueCertificate × ViewValue))
    (view : View) : Option (ValueCertificate × ViewValue) :=
  if pcert.isSome = true then
    let cert := { pcert.get!.1 with view := view }
    some (cert, pcert.get!.2)
  else
    none

def CheckEarlierPrepareCertificateMonotonicAt (epcertx : ValueCertificate →
        Option ViewValue) (epcertx' : ValueCertificate → Option ViewValue)
    (pcert : ValueCertificate) : Prop :=
  (epcertx pcert).isSome = true → epcertx' pcert = epcertx pcert

def CheckEarlierPrepareCertificateMonotonic (epcertx : ValueCertificate →
        Option ViewValue) (epcertx' : ValueCertificate →
        Option ViewValue) : Prop :=
  ∀ pcert, CheckEarlierPrepareCertificateMonotonicAt epcertx epcertx' pcert

def CheckViewChangeCertificateMonotonicAt (vcertx : Private →
      (ValueCertificate → Option ViewValue) → ViewProof →
        Option (Option ValueCertificate)) (priv : Private) (priv' : Private)
    (epcertx : ValueCertificate → Option ViewValue)
    (epcertx' : ValueCertificate → Option ViewValue)
    (vproof : ViewProof) : Prop :=
  CheckEarlierPrepareCertificateMonotonic epcertx epcertx' ∧
  (vcertx priv epcertx vproof).isSome = true
  →
  vcertx priv epcertx vproof = vcertx priv' epcertx' vproof

def CheckViewChangeCertificateMonotonic (vcertx : Private → (ValueCertificate →
          Option ViewValue) → ViewProof → Option (Option ValueCertificate))
    (priv : Private) (priv' : Private) : Prop :=
  ∀ epcertx epcertx' vproof,
    CheckViewChangeCertificateMonotonicAt vcertx priv priv' epcertx
      epcertx' vproof

def CheckPrepareCertificateMonotonicAt (pcertx : Private → ValueCertificate →
      Option ViewValue) (priv : Private) (priv' : Private)
    (cert : ValueCertificate) : Prop :=
  (pcertx priv cert).isSome = true → pcertx priv cert = pcertx priv' cert

def CheckPrepareCertificateMonotonic (pcertx : Private → ValueCertificate →
      Option ViewValue) (priv : Private) (priv' : Private) : Prop :=
  ∀ cert, CheckPrepareCertificateMonotonicAt pcertx priv priv' cert

def CheckCertificateMonotonic (pcall : PrivateCall Private) (priv : Private)
    (priv' : Private) : Prop :=
  CheckPrepareCertificateMonotonic pcall.pcertx priv priv' ∧
  CheckViewChangeCertificateMonotonic pcall.vcertx priv priv'

def NextCheckCertificateValid (pcall : PrivateCall Private) (priv : Private)
    (priv' : Private) : Prop :=
  CheckCertificateMonotonic pcall priv priv'

def ValidContextExtra (extra : ExtraState Private)
    (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  extra.send.isSome = true ∧ extra.send.get!.2.isSome = true →
    (unseal_ extra.send.get!.2.get! ()).isSome = true ∧
    extra.send.get!.1 = (unseal_ extra.send.get!.2.get! ()).get!.1

def ContextStep (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    (∃ node : Node, HonestNode st.nodes dest node) →
      ValidContextNodes pcall st.extra.priv st.nodes ctx.pp.unseal_
        ctx.checkEarlierPrepareCertificate st.extra.params.view ∧
      ValidContextExtra st.extra ctx.pp.unseal_
  | .global _ => True

noncomputable def nextNodeLocal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (tr : Transition Private Nonce) : Node :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let vproof := nextNodeViewProof pcall crypto codec st tr
  let priv := if NextCheckCertificateValid pcall st.extra.priv tr.abs.priv then tr.abs.priv
    else st.extra.priv

  if (match tr.base with
      | .local_ dest ctx _ => CommitReceiveTransitionOk codec pcall st dest
          evt ctx.pp.unseal_
      | .global _ => False) then
    match tr.base, evt with
    | .local_ dest ctx _, .message msg sigs =>
      let ccert := pcall.commit (ViewAPI.checkViewProof ctx.pp.unseal_)
        st.extra.priv dest msg sigs
      let ccert' := some ccert.get!.2
      let start := if st.node.vproof.isNone = true ∧ vproof.isSome = true then st.node.time
        else st.node.start
      { st.node with start := start, vproof := vproof, ccert := ccert' }
    | _, _ => st.node

  else if
        (match tr.base with | .local_ _ _ (.message ..) => True | _ => False) ∧
      vproof.isSome = true then
    match tr.base with
    | .local_ dest ctx _ =>
      if tr.abs.prepare.isSome = true ∧
          ¬ NewViewReceiveTransitionOk codec pcall st dest evt ctx.pp.unseal_
            ctx.checkEarlierPrepareCertificate then
        let start := if st.node.vproof.isNone = true ∧ vproof.isSome = true then st.node.time
          else st.node.start
        let pcert0 :=
            if st.extra.send.isSome = true then
            some (tr.abs.prepare.get!.1, st.extra.send.get!.1)
          else tr.abs.prepare
        let pcert1 := setCertificateView pcert0 st.extra.params.view
        let pcert := pcert1

        if st.node.pcert.isNone = true ∧ ¬ st.node.vcsent = true ∧
            st.extra.send.isSome = true ∧
            pcall.pcertx priv pcert.get!.1 = some pcert.get!.2 ∧
            pcall.pcertx st.extra.priv pcert.get!.1 =
              some st.extra.send.get!.1 then
          { st.node with start := start, vproof := vproof, pcert := pcert,
                         pcommit := true }
        else
          { st.node with start := start, vproof := vproof }
      else
        let nvrecv := st.node.nvrecv ||
          decide (NewViewReceiveTransitionOk codec pcall st dest evt
          ctx.pp.unseal_ ctx.checkEarlierPrepareCertificate)
        let start := if st.node.vproof.isNone = true ∧ vproof.isSome = true then st.node.time
          else st.node.start

        let vpcert := if vproof.get!.2.2.isSome = true then
            some (vproof.get!.2.2.get!, vproof.get!.2.1)
          else none
        let pcert := if st.node.pcert.isNone = true ∧ NodeEarlySendOk st tr then vpcert
          else st.node.pcert

        { st.node with start := start, vproof := vproof, pcert := pcert,
                       vcsent :=
                         st.node.vcsent || decide (NodeEarlySendOk st tr ∧
                         vproof.isSome = true),
                       nvrecv := nvrecv }
    | .global _ => st.node

  else if TimeoutOk st.node st.time tr then
    match tr.base with
    | .local_ _ _ (.timeout ltime) =>
      let time := if ltime > st.node.time then ltime else st.node.time

      if st.node.vproof.isSome = true then

        let vpcert := if st.node.vproof.get!.2.2.isSome = true then
            some (st.node.vproof.get!.2.2.get!, st.node.vproof.get!.2.1)
          else none
        let pcert := if st.node.pcert.isNone = true ∧ NodeFirstSendOk st tr then vpcert
          else st.node.pcert

        { st.node with time := time, pcert := pcert,
                       vcsent :=
                         st.node.vcsent || decide (NodeFirstSendOk st tr) }

      else
        { st.node with time := time }
    | _ => st.node
  else
    let start := if st.node.vproof.isNone = true ∧ vproof.isSome = true then st.node.time
      else st.node.start
    { st.node with start := start, vproof := vproof }

inductive Task where
  | commitF (dest : NodeID)
  | terminateF (dest : NodeID)
  deriving DecidableEq, Repr, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig ViewAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := ViewAPI.Context
  Query := ViewAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := ViewAPI.Parameters.toPublicParameters
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ctx _ =>
    if id = dest ∧ id < st.nodes.length then
      nextNodeLocal pcall crypto codec (proxy pcall crypto st node) tr
    else
      node
  | .global _ => node

def HonestSendTransitionOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  let leader := AbstractView.leader st.extra.params st.size
  match tr.base with
  | .local_ dest ctx .interrupt =>
    dest = leader ∧
    st.leaderok = true ∧
    st.extra.send.isNone = true ∧
    (match ctx.pp.interrupt () with | .send .. => True | .noop => False)
  | _ => False

def MaliciousSendTransitionOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx (.message ..) =>
    ¬ st.leaderok = true ∧
    st.extra.send.isNone = true ∧
    tr.abs.msend.isSome = true ∧
    (ctx.pp.unseal_ tr.abs.msend.get! ()).isSome = true
  | _ => False

noncomputable def nextSend (st : StateProxy Private)
    (tr : Transition Private Nonce) : Option (ViewValue × Option ViewProof) :=
  if st.extra.send.isSome = true then
    st.extra.send
  else if HonestSendTransitionOk st tr then
    match tr.base with
    | .local_ _ ctx _ =>
      let ctrl := ctx.pp.interrupt ()
      match ctrl with
      | .send val pay _ => some (val, some pay)
      | .noop => st.extra.send
    | .global _ => st.extra.send
  else if MaliciousSendTransitionOk st tr then
    match tr.base with
    | .local_ _ ctx _ =>
      let mval := (ctx.pp.unseal_ tr.abs.msend.get! ()).get!
      some (mval.1, none)
    | .global _ => st.extra.send
  else
    st.extra.send

def delayLowerBound (delay : Time) : Time :=
  (delay + delay + delay + delay + delay + 6) + synchronizationTolerance delay +
    1

def DelayOk (delay : Time) (duration : Time) : Prop :=
  delayLowerBound delay < duration

def PerturbCommitProtocolStable (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    (¬ st.leaderok = true ∨ ((match l with | .message .. => True | _ => False) ∧
        st.extra.send.isSome = true) ∨
      ((match l with | .interrupt => True | _ => False) ∧
        (match ctx.pp.interrupt () with | .send .. => True | .noop => False)))
  | .global _ => False

def NextCommitProtocolStable (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ _ _ =>
    let active := st.xz.active || (!st.xz.committed && st.extra.committing)

    if st.extra.cstable = true ∧ active = true then
      st.stable = true ∨
      ¬ PerturbCommitProtocolStable st tr ∨
      tr.abs.cstable = true
    else
      tr.abs.cstable = true
  | .global _ =>
    st.extra.cstable = true

noncomputable def nextPrepareCertificates (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : StateProxy Private)
    (tr : Transition Private Nonce) : Finset (ValueCertificate × ViewValue) :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest ctx (.message ..) =>
    let pcertx :=
      checkCertificate pcall.pcertx ctx.checkEarlierPrepareCertificate
      st.extra.params.view
    match evt with
    | .message msg sigs =>
      let pcert' := pcall.pcert' st.extra.priv dest msg sigs
        ctx.checkEarlierPrepareCertificate
        (ViewAPI.checkViewProof ctx.pp.unseal_)
      if pcert'.isSome = true ∧
          (pcertx st.extra.priv pcert'.get!).isSome = true then
        st.extra.pcerts ∪
            {(pcert'.get!, (pcertx st.extra.priv pcert'.get!).get!)}
      else
        st.extra.pcerts
    | _ => st.extra.pcerts
  | _ => st.extra.pcerts

def ValidAcquireDeadline (time : Time) (delay : Time)
    (tr : ExtraTransition Private) : Prop :=
  let msgT := delay + 1
  tr.vdeadline.isSome = true ∧
  time ≤ tr.vdeadline.get! ∧
  tr.vdeadline.get! ≤ time + msgT + msgT

def PerturbViewProtocolStable (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  NodeFirstSendOk st tr ∨
  ((match tr.base with | .local_ _ _ (.message ..) => True | _ => False) ∧
    NodeEarlySendOk st tr)

def NextViewProtocolStable (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  let perturb := PerturbViewProtocolStable st tr
  (st.extra.vstable = true ∧ (st.stable = true ∨ ¬ perturb)) ∨
    tr.abs.vstable = true

noncomputable def nextViewDeadline (st : StateProxy Private) (xz' : Summary)
    (tr : Transition Private Nonce) (pstable' : Bool) : Option Time :=
  if xz'.nvdelivered = true then
    none
  else if st.stable = true ∧ pstable' = true ∧ st.xz.msent = true ∧
      st.extra.vdeadline.isSome = true then
    let deadline' := if tr.abs.vdeadline.isSome = true ∧
        st.time ≤ tr.abs.vdeadline.get! ∧
        tr.abs.vdeadline.get! ≤ st.extra.vdeadline.get! then tr.abs.vdeadline.get!
      else st.extra.vdeadline.get!
    some deadline'
  else if st.stable = true ∧ pstable' = true ∧ ¬ st.xz.msent = true ∧
      xz'.msent = true then
    let time' := if ValidAcquireDeadline st.time st.delay tr.abs then tr.abs.vdeadline.get!
      else st.time
    some time'
  else if ¬ xz'.msent = true then
    none
  else if tr.abs.vdeadline.isSome = true then
    let time' := if ValidAcquireDeadline st.time st.delay tr.abs then tr.abs.vdeadline.get!
      else if st.extra.vdeadline.isSome = true then
                                                                       st.extra.vdeadline.get! else st.time
    let deadline' := if st.extra.vdeadline.isSome = true ∧
        st.extra.vdeadline.get! < time' then st.extra.vdeadline else some time'
    deadline'
  else
    tr.abs.vdeadline

noncomputable def nextExtra (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (tr : Transition Private Nonce) (xz' : Summary) :
    ExtraState Private :=
  let delay := st.delay
  let duration := ProtocolDefinitions.duration
    (duration0 := st.extra.params.duration0)
    (size := st.size)
    (view := st.extra.params.view)
  let vproof := nextNodeViewProof pcall crypto codec st tr
  let vproofok := st.node.vproof.isNone = true → vproof.isSome = true
  let send := if vproofok then nextSend st tr else st.extra.send

  match tr.base with
  | .global _ => st.extra
  | .local_ _ _ctx _ =>
    let newsend := st.extra.send.isNone = true ∧ send.isSome = true ∧
        send.get!.2.isSome = true

    let cstable := NextCommitProtocolStable st tr

    let _vperturb := PerturbViewProtocolStable st tr
    let vstable := NextViewProtocolStable st tr
    let vdeadline := nextViewDeadline st xz' tr (decide vstable)

    let committing1 := (st.stable = true ∧ st.extra.cstable = true ∧
        cstable ∧ newsend ∧
        DelayOk delay duration ∧ st.xz.sync = true ∧ st.xz.active = true) ∨
      (st.stable = true ∧ st.extra.committing = true) ∨
      tr.abs.committing = true

    let committing := committing1

    let pcerts := nextPrepareCertificates pcall crypto st tr
    let priv := if NextCheckCertificateValid pcall st.extra.priv tr.abs.priv then tr.abs.priv
      else st.extra.priv

    { st.extra with priv := priv, send := send, pcerts := pcerts,
                    committing := decide committing,
                    cstable := decide cstable, vstable := decide vstable,
                    vdeadline := vdeadline }

noncomputable def nextNodes (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (nodes : List (Option Node))
    (tr : Transition Private Nonce) : List (Option Node) :=
  let _evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest _ _ =>
    ifHonest nodes dest (fun _ =>
      nodes.set dest (some (nextNodeLocal pcall crypto codec st tr))) nodes
  | .global _ => nodes

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ =>
    st.extra
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun node =>
      let sp := proxy pcall crypto st node
      let nodes := nextNodes pcall crypto codec sp st.nodes tr

      nextExtra pcall crypto codec sp tr
        (summarize st.time st.delay st.extra.params nodes)) st.extra

def SomeNodeStarted (nodes : List (Option Node)) : Prop :=
  ∃ id node, HonestNode nodes id node ∧ node.vproof.isSome = true

def FairHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match task with
  | .commitF tdest =>
    ∀ node, HonestNode st.nodes tdest node →
    node.ccert.isNone = true ∧
    st.extra.send.isSome = true ∧
    st.extra.send.get!.2.isSome = true ∧
    st.extra.committing = true ∧
    st.extra.cstable = true ∧
    st.stable = true
    →
    match tr.base with
    | .local_ dest ctx (.message ..) =>
      dest = tdest ∧
      (let sp := proxy pcall crypto st node
       CommitReceiveTransitionOk codec pcall sp dest evt ctx.pp.unseal_)
    | _ => False
  | .terminateF tdest =>
    ∀ node, HonestNode st.nodes tdest node →
    ¬ node.nvrecv = true ∧
    SomeNodeStarted st.nodes ∧
    st.stable = true
    →
    match tr.base with
    | .local_ dest ctx (.message ..) =>
      dest = tdest ∧
      (let sp := proxy pcall crypto st node
       NewViewReceiveTransitionOk codec pcall sp dest evt ctx.pp.unseal_
         ctx.checkEarlierPrepareCertificate)
    | _ => False

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  FairHelper pcall crypto codec task st tr

def NowCommitOkAt (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (st : StateProxy Private) (id : NodeID) (evt : Event)
    (nowCommit : Option ViewValue) (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  (nowCommit.isSome = true ↔
    CommitReceiveTransitionOk codec pcall st id evt unseal_) ∧

  (nowCommit.isSome = true → nowCommit.get! = st.extra.send.get!.1)

def NowCommitOk (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event) (node : Node)
    (check : PreprepareAPI.UnsealQ → Option ViewValue) : Prop :=
  ∀ unseal_ : PreprepareAPI.UnsealQ,
    let sp := proxy pcall crypto st node
    NowCommitOkAt codec pcall sp id evt (check unseal_) unseal_

def CheckPrepareCertificateLocalizes (check : ViewAPI.CheckPrepareCertificateQ)
    (certx : ValueCertificate → Option ViewValue) : Prop :=
  ∀ cert, check cert () = certx cert

def CheckPrepareCertificateConsistent (pcertx : ValueCertificate →
        Option ViewValue) (pcerts : Finset (ValueCertificate ×
        ViewValue)) : Prop :=
  ∀ pcert, pcert ∈ pcerts → pcertx pcert.1 = some pcert.2

def privateCertificateValueHelper (pcertx : Private → ValueCertificate →
      Option ViewValue) (epcertx : ValueCertificate → Option ViewValue)
    (priv : Private) (view : View) (pcert : ValueCertificate) :
    Option ViewValue :=
  if pcert.view = view then
    pcertx priv pcert
  else
    epcertx pcert

def privateCertificateValue (pcertx : Private → ValueCertificate →
      Option ViewValue) (epcertx : ValueCertificate → Option ViewValue)
    (priv : Private) (view : View) (pcert : ValueCertificate) :
    Option ViewValue :=
  privateCertificateValueHelper pcertx epcertx priv view pcert

def SendFresh (send : Option (ValueCertificate × ViewValue))
    (pcert : Option ValueCertificate) : Prop :=
  if send.isNone = true then
    True
  else if pcert.isNone = true then
    False
  else
    let cview := pcert.get!.view
    let sview := send.get!.1.view
    cview ≥ sview

noncomputable def sendFreshPartition (nodes : List (Option Node))
    (pcert : Option ValueCertificate) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun id : Fin nodes.length =>
    nodes[id].isSome && nodes[id].get!.vcsent &&
        decide (SendFresh nodes[id].get!.pcert pcert))

def NodesSendsFresh (nodes : List (Option Node))
    (pcert : Option ValueCertificate) : Prop :=
  Quorum.majority (Partition.count (seqHonest nodes))
    (Partition.count (sendFreshPartition nodes pcert)) = true

def CheckSendableNewViewMessageOkAt (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (node : Node) (nowSendableMessage : Option (ViewValue ×
      Option ValueCertificate × ViewProof))
    (eccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (unseal_ : PreprepareAPI.UnsealQ) (epcertx : ValueCertificate →
        Option ViewValue) : Prop :=
  let vccheck := ViewAPI.checkViewProof unseal_
  let pcertx := privateCertificateValue pcall.pcertx epcertx st.extra.priv
    st.extra.params.view
  let sp := proxy pcall crypto st node

  (nowSendableMessage.isSome = true ↔
    NewViewReceiveTransitionOk codec pcall sp id evt unseal_ eccheck) ∧
  (nowSendableMessage.isSome = true →
    match evt with
    | .message msg sigs =>
      nowSendableMessage.get!.1 =
        (pcall.nvrecv vccheck eccheck st.extra.priv id msg sigs).get! ∧
      NodesSendsFresh st.nodes nowSendableMessage.get!.2.1 ∧
      ProtocolDefinitions.NewViewProofShape nowSendableMessage.get!.2.2 ∧

      (CheckPrepareCertificateLocalizes eccheck epcertx ∧
          CheckPrepareCertificateConsistent pcertx st.extra.pcerts →
        let pcert' := pcall.pcert' st.extra.priv id msg sigs eccheck vccheck
        let pcerts := if pcert'.isSome = true ∧
          (pcertx pcert'.get!).isSome = true then
            st.extra.pcerts ∪ {(pcert'.get!, (pcertx pcert'.get!).get!)}
          else st.extra.pcerts

        let pcert :=
            pcall.vcertx st.extra.priv pcertx nowSendableMessage.get!.2.2
        pcert.isSome = true ∧
        (nowSendableMessage.get!.2.1.isSome = true ↔ pcert.get!.isSome = true) ∧
        (nowSendableMessage.get!.2.1.isSome = true →
          pcert.get!.get! = nowSendableMessage.get!.2.1.get!) ∧
        (pcert.get!.isNone = true → nowSendableMessage.get!.1.isNone = true) ∧
        (pcert.get!.isSome = true →
          (pcert.get!.get!, nowSendableMessage.get!.1) ∈ pcerts ∧
          some nowSendableMessage.get!.1 = pcertx pcert.get!.get!))
    | _ => False)

def CheckSendableNewViewMessageOk (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (node : Node) (check : ViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewChangeVoteAPI.CheckViewProofQ →
      RuntimeLibrary.FutureOption (ViewValue × Option ValueCertificate ×
          ViewProof)) : Prop :=
  ∀ eccheck unseal_ epcertx,
    CheckSendableNewViewMessageOkAt pcall crypto codec st id evt node
      (check eccheck (ViewAPI.checkViewProof unseal_) ()) eccheck
        unseal_ epcertx

def CheckViewProofLocalizesAt (priv : Private)

    (pcertx : ValueCertificate → Option ViewValue)
    (epcertx : ValueCertificate → Option ViewValue)

    (ccheck : ViewAPI.CheckPrepareCertificateQ)

    (view : View)
    (vproof : ViewProof)
    (vres : Option (Option (ViewValue × ValueCertificate)))
    (pcert : Option (Option ValueCertificate)) : Prop :=
  CheckPrepareCertificateLocalizes ccheck pcertx
  →
  (pcert.isSome = true ↔ vres.isSome = true) ∧
  (pcert.isSome = true → (pcert.get!.isNone = true → vres.get!.isNone = true) ∧
    (pcert.get!.isSome = true → vres.get!.isSome = true ∧
      vres.get!.get!.2 = pcert.get!.get! ∧
      (let ovres := if vres.get!.isNone = true then none else some
                                                               vres.get!.get!.1
       ovres = pcertx pcert.get!.get!)))

def CheckViewProofLocalizes (pcall : PrivateCall Private) (priv : Private)
    (vcertx : Private → (ValueCertificate → Option ViewValue) → ViewProof →
        Option (Option ValueCertificate)) (pcertx : Private → ValueCertificate →
      Option ViewValue) (check : ViewAPI.CheckPrepareCertificateQ → ViewProof →
      RuntimeLibrary.FutureOption (Option (ViewValue × ValueCertificate)))
    (view : View) : Prop :=
  ∀ epcertx ccheck vproof,
    let pcertx := privateCertificateValue pcall.pcertx epcertx priv view
    let vres := check ccheck vproof ()
    let pcert := vcertx priv pcertx vproof
    CheckViewProofLocalizesAt priv pcertx epcertx ccheck view vproof vres pcert

def CheckViewProofSecure (st : State Private) (vcertx : Private →
      (ValueCertificate → Option ViewValue) → ViewProof →
        Option (Option ValueCertificate)) : Prop :=
  ∀ vproof pcertx,
    let pcert := vcertx st.extra.priv pcertx vproof
    pcert.isSome = true
    →
    NodesSendsFresh st.nodes pcert.get!

def CheckReceivedNewViewMessageOk (pcall : PrivateCall Private)
    (st : State Private) (vcertx : Private → (ValueCertificate →
          Option ViewValue) → ViewProof → Option (Option ValueCertificate))
    (pcertx : Private → ValueCertificate → Option ViewValue)
    (check : ViewAPI.CheckPrepareCertificateQ → ViewProof →
      RuntimeLibrary.FutureOption (Option (ViewValue ×
            ValueCertificate))) : Prop :=
  CheckViewProofLocalizes pcall st.extra.priv vcertx pcertx check
    st.extra.params.view ∧
  CheckViewProofSecure st vcertx

def CheckCurrentPrepareCertificateSecure (ex : ExtraState Private)
    (check : ViewAPI.CheckPrepareCertificateQ)
    (send : Option ViewValue) : Prop :=
  ∀ cert, (check cert ()).isSome = true → cert.view = ex.params.view ∧
    check cert () = send

def CheckCurrentPrepareCertificateLocalizes (priv : Private)
    (check : ViewAPI.CheckPrepareCertificateQ)
    (certx : Private → ValueCertificate → Option ViewValue) : Prop :=
  ∀ cert, check cert () = certx priv cert

def PrivateViewProofCheckMonotonicAt (vcertx : Private → (ValueCertificate →
          Option ViewValue) → ViewProof → Option (Option ValueCertificate))
    (epcertx : ValueCertificate → Option ViewValue)
    (epcertx' : ValueCertificate → Option ViewValue)
    (priv : Private) (vproof : ViewProof) : Prop :=
  (vcertx priv epcertx vproof).isSome = true →
    vcertx priv epcertx' vproof = vcertx priv epcertx vproof

def UnsealEquivalent (lunseal : PreprepareAPI.UnsealQ)
    (runseal : PreprepareAPI.UnsealQ) : Prop :=
  ∀ vproof : ViewProof, lunseal vproof () = runseal vproof ()

def PrivateCallViewProofEquivalence
    (vproof : PreprepareAPI.UnsealQ → Private → NodeID → Runtime.Message →
      List Signature → Option ViewProof) : Prop :=
  ∀ unseal_ unseal' priv id msg sigs, UnsealEquivalent unseal_ unseal' →
    vproof unseal_ priv id msg sigs = vproof unseal' priv id msg sigs

def CheckViewProofEquivalent (lcheck : ViewProof → Future)
    (rcheck : ViewProof → Future) : Prop :=
  ∀ vproof : ViewProof, lcheck vproof () = rcheck vproof ()

def PrivateCallCommitEquivalence
    (commit : ViewAPI.CheckViewProofQ → Private → NodeID →
      Runtime.Message → List Signature → Option (ValueCertificate ×
            ViewValue)) : Prop :=
  ∀ check check' priv id msg sigs, CheckViewProofEquivalent check check' →
    commit check priv id msg sigs = commit check' priv id msg sigs

def PrivateViewProofCheckMonotonic (vcertx : Private → (ValueCertificate →
          Option ViewValue) → ViewProof →
        Option (Option ValueCertificate)) : Prop :=
  ∀ epcertx epcertx' priv vproof,
    CheckEarlierPrepareCertificateMonotonic epcertx epcertx' →
    PrivateViewProofCheckMonotonicAt vcertx epcertx epcertx' priv vproof

def QueryValidHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : ViewAPI.Query) : Prop :=
  let send := if st.extra.send.isSome =
    true then some st.extra.send.get!.1 else none

  (∀ node, HonestNode st.nodes id node →
    let _sp := proxy pcall crypto st node
    let vcert := query.getCurrentPrepareCertificate ()
    NowCommitOk pcall crypto codec st id evt node query.nowCommit ∧

    (vcert = (if node.vcsent = true then some node.pcert
      else none)) ∧

    (query.checkCurrent () = node.vproof.isSome) ∧

    CheckSendableNewViewMessageOk pcall crypto codec st id evt node
      query.checkSendableNewViewMessage) ∧
  CheckReceivedNewViewMessageOk pcall st pcall.vcertx pcall.pcertx
    query.checkReceivedNewViewMessage ∧

  CheckCurrentPrepareCertificateSecure st.extra
      query.checkCurrentPrepareCertificate send ∧

  CheckCurrentPrepareCertificateLocalizes st.extra.priv
    query.checkCurrentPrepareCertificate pcall.pcertx ∧

  PrivateViewProofCheckMonotonic pcall.vcertx ∧
  PrivateCallViewProofEquivalence pcall.vproof ∧
  PrivateCallCommitEquivalence pcall.commit

def QueryValid (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : ViewAPI.Query) : Prop :=
  QueryValidHelper pcall crypto codec st id evt query

def CheckPrepareCertificateEquivalenceAt
    (check : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (check' : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pcert : ValueCertificate) : Prop :=
  check pcert () = check' pcert ()

def CheckPrepareCertificateEquivalence
    (check : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (check' : ViewChangeVoteAPI.CheckPrepareCertificateQ) : Prop :=
  ∀ pcert, CheckPrepareCertificateEquivalenceAt check check' pcert

def ContextEquivalence (ctx : ViewAPI.Context) (ctx' : ViewAPI.Context) :
    Prop :=
  ctx.pp.interrupt () = ctx'.pp.interrupt () ∧
  (∀ pay, ctx.pp.unseal_ pay () = ctx'.pp.unseal_ pay ()) ∧
  CheckPrepareCertificateEquivalence ctx.checkEarlierPrepareCertificate
    ctx'.checkEarlierPrepareCertificate

def CheckViewProofEquivalenceAt (check : ViewAPI.CheckViewProofQ)
    (check' : ViewAPI.CheckViewProofQ) (pf : ViewProof) : Prop :=
  check pf () = check' pf ()

def CheckViewProofEquivalence (check : ViewAPI.CheckViewProofQ)
    (check' : ViewAPI.CheckViewProofQ) : Prop :=
  ∀ pf, CheckViewProofEquivalenceAt check check' pf

def CheckSendableNewViewMessageEquivalenceAt
    (qy : ViewAPI.Query) (qy' : ViewAPI.Query)
    (ccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (ccheck' : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (vcheck : ViewAPI.CheckViewProofQ) (vcheck' : ViewAPI.CheckViewProofQ) :
      Prop :=
  CheckPrepareCertificateEquivalence ccheck ccheck' ∧
  CheckViewProofEquivalence vcheck vcheck'
  →
  qy.checkSendableNewViewMessage ccheck vcheck () =
    qy'.checkSendableNewViewMessage ccheck' vcheck' ()

def CheckSendableNewViewMessageEquivalence (qy : ViewAPI.Query)
    (qy' : ViewAPI.Query) : Prop :=
  ∀ ccheck ccheck' vcheck vcheck',
    CheckSendableNewViewMessageEquivalenceAt qy qy' ccheck
      ccheck' vcheck vcheck'

def CheckReceivedNewViewMessageEquivalenceAt
    (qy : ViewAPI.Query) (qy' : ViewAPI.Query)
    (ccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (ccheck' : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pf : ViewProof) : Prop :=
  qy.checkReceivedNewViewMessage ccheck pf () =
    qy'.checkReceivedNewViewMessage ccheck' pf ()

def CheckReceivedNewViewMessageEquivalence (qy : ViewAPI.Query)
    (qy' : ViewAPI.Query) : Prop :=
  ∀ ccheck ccheck', (CheckPrepareCertificateEquivalence ccheck ccheck' →
    ∀ pf, CheckReceivedNewViewMessageEquivalenceAt qy qy' ccheck ccheck' pf)

def QueryEquivalence (qy : ViewAPI.Query) (qy' : ViewAPI.Query) : Prop :=
  (∀ check check', UnsealEquivalent check check' → qy.nowCommit check =
      qy'.nowCommit check') ∧

  qy.getCurrentPrepareCertificate () = qy'.getCurrentPrepareCertificate () ∧
  qy.checkCurrent () = qy'.checkCurrent () ∧
  CheckPrepareCertificateEquivalence qy.checkCurrentPrepareCertificate
    qy'.checkCurrentPrepareCertificate ∧
  CheckSendableNewViewMessageEquivalence qy qy' ∧
  CheckReceivedNewViewMessageEquivalence qy qy'

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Eqvctx := ContextEquivalence,
      Eqvqy := QueryEquivalence,
      Init := fun pcall0 _ => Init pcall0,
      Tickp := TickOk,
      Qyp := fun crypto codec pcall0 => QueryValid (pcall0 codec) crypto codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

def contextStep : (sig (Codec.Bytes Message → PrivateCall Private) Private
      Message).ContextStep Nonce :=
  some fun _ codec pcall0 => ContextStep (pcall0 codec)

abbrev Route (Private Params CNode Message Nonce Prefix : Type) :=
  ProofBuilder.Route Params CNode (ExtraState Private)
    (ExtraTransition Private) Node Message ViewAPI.Context Nonce Task Prefix

def Reachable (pcall : Codec.Bytes Message → PrivateCall Private)
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option ViewAPI.Parameters))
    (rte : Route Private ViewAPI.Parameters CNode Message Nonce Prefix)
    (prog : NetworkAbstraction.Program ViewAPI.Parameters CNode Message
        ViewAPI.Context)
    (iface : ProofBuilder.Interface CNode Message ViewAPI.Query) : Prop :=
  ProofBuilder.ReducedConditions crypto addr codec params rte prog iface spec pcall
    none

noncomputable def proofSpec : ProofBuilder.Spec
      (sig (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractView
