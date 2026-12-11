import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.LogViewAPI
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractLogView

variable {T Private Message Nonce : Type}

structure Parameters extends LogViewAPI.PublicParameters where
  entry : SeqNum
  deriving DecidableEq, Repr, Inhabited

def leader (params : Parameters) (size : NodeID) : NodeID :=
  ProtocolDefinitions.leader params.leader0 size params.view

structure Node where
  start : Time
  time : Time
  vproof : Option (ViewProof × ViewValue × Option ValueCertificate)
  vcproof : Option (ViewProof × ViewValue × Option ValueCertificate)
  pcert : Option (ValueCertificate × ViewValue)
  ccert : Option ViewValue
  vcommit : Option ViewValue
  ventry : Option SeqNum
  vcsent : Bool
  vccert : Option (ValueCertificate × ViewValue)
  nvrecv : Bool
  deriving DecidableEq, Repr, Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  send : Option (ViewValue × Option ViewProof)
  sentry : Option SeqNum
  pcerts : Set (ValueCertificate × ViewValue)
  evalues : Set (ViewValue × ViewProof)
  committing : Bool
  cstable : Bool
  vstable : Bool
  vdeadline : Option Time
  cdeadline : Option Time

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure ExtraTransition (Private : Type) where
  priv : Private
  cstable : Bool
  vstable : Bool
  evalues : Set (ViewValue × ViewProof)
  msend : Option ViewProof
  nprepare : Option (ValueCertificate × ViewValue)
  committing : Bool
  earlysend : Bool
  vproof : Option ViewProof
  vcproof : Option (ViewProof × ViewValue × Option ValueCertificate)
  vdeadline : Option Time
  cdeadline : Option Time

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition LogViewAPI.Context Nonce (ExtraTransition Private)

inductive Task where
  | commitF (dest : NodeID)
  | terminateF (dest : NodeID)
  deriving DecidableEq, Repr, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig LogViewAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := LogViewAPI.Context
  Query := LogViewAPI.Query
  Task := Task
  Pub := LogViewAPI.PublicParameters
  toPublic := LogViewAPI.Parameters.toPublicParameters
  paramsOf := (·.params.toPublicParameters)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

structure PrivateCall (Private : Type) where
  commit : PreprepareAPI.UnsealQ → Private → NodeID → Runtime.Message →
    List Signature →
    Option (SeqNum × ValueCertificate × ViewValue)
  nvrecv : LogViewAPI.CheckViewProofQ → LogViewAPI.CheckPrepareCertificateQ →
    Private → NodeID → Runtime.Message → List Signature →
    Option ViewValue
  vproof : PreprepareAPI.UnsealQ → Private → NodeID → Runtime.Message →
    List Signature → Option ViewProof
  pcertx : Private → ValueCertificate → Option ViewValue
  entryx : Private → ValueCertificate → Option SeqNum
  vcertx : Private → (ValueCertificate → Option ViewValue) → ViewProof →
    Option (Option ValueCertificate)
  pcert' : Private → NodeID → Runtime.Message → List Signature →
    LogViewAPI.CheckPrepareCertificateQ → LogViewAPI.CheckViewProofQ →
    Option ValueCertificate
  StepsEntry : Runtime.Message → SeqNum → Prop

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

def initNode : Node :=
  { start := 0, time := 0, vproof := none, vcproof := none,
    pcert := none,
    ccert := none, vcommit := none, ventry := none,
    vcsent := false, vccert := none, nvrecv := false }

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node = initNode

def CheckValueMonotonicAt (pcertx : ValueCertificate → Option ViewValue)
    (pcertx' : ValueCertificate → Option ViewValue)
    (pcert : ValueCertificate) : Prop :=
  (pcertx pcert).isSome → pcertx' pcert = pcertx pcert

def CheckValueMonotonic (pcertx : ValueCertificate → Option ViewValue)
    (pcertx' : ValueCertificate → Option ViewValue) : Prop :=
  ∀ pcert, CheckValueMonotonicAt pcertx pcertx' pcert

def PrivateViewProofCheckMonotonicAt (vcertx : Private → (ValueCertificate →
      Option ViewValue) → ViewProof → Option (Option ValueCertificate))
    (epcertx : ValueCertificate → Option ViewValue)
    (epcertx' : ValueCertificate → Option ViewValue)
    (priv : Private) (vproof : ViewProof) : Prop :=
  (vcertx priv epcertx vproof).isSome →
    vcertx priv epcertx' vproof = vcertx priv epcertx vproof

def PrivateViewProofCheckMonotonic (vcertx : Private → (ValueCertificate →
      Option ViewValue) → ViewProof →
      Option (Option ValueCertificate)) : Prop :=
  ∀ epcertx epcertx' priv vproof, CheckValueMonotonic epcertx epcertx' →
    PrivateViewProofCheckMonotonicAt vcertx epcertx epcertx' priv vproof

def InitCheckMonotonic
    (pcall : Codec.Bytes Message → PrivateCall Private) : Prop :=
  ∀ codec, PrivateViewProofCheckMonotonic (pcall codec).vcertx

def Init (pcall : Codec.Bytes Message → PrivateCall Private)
    (st : State Private) : Prop :=
  InitCheckMonotonic pcall ∧
  InitNodes st.nodes ∧
  0 < Partition.count (seqHonest st.nodes) ∧
  st.extra.send.isNone ∧
  st.extra.sentry.isNone ∧
  st.extra.pcerts = ∅ ∧
  st.extra.evalues = ∅ ∧
  ¬ st.extra.committing ∧
  st.extra.cstable ∧
  st.extra.vstable ∧
  st.extra.vdeadline.isNone ∧
  st.extra.cdeadline.isNone

def NodeCommittedAt (nodes : List (Option Node)) (id : NodeID) : Prop :=
  ∀ node, HonestNode nodes id node → node.ccert.isSome

def AllNodesCommitted (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, NodeCommittedAt nodes id

def NodeTickOk (st : State Private) (id : NodeID) : Prop :=
  let duration := ProtocolDefinitions.duration st.extra.params.duration0
    st.nodes.length st.extra.params.view
  ∀ node, HonestNode st.nodes id node →
  st.time ≤ node.time + st.delay ∧
  (st.extra.committing ∧ st.extra.cstable ∧ node.vcproof.isSome ∧
      node.start + duration = st.time
    → AllNodesCommitted st.nodes)

def NodesTickOk (st : State Private) : Prop :=
  ∀ id : NodeID, NodeTickOk st id

def TickOk (st : State Private) : Prop :=
  (st.extra.vdeadline.isSome → st.time ≤ st.extra.vdeadline.get!) ∧
  (st.extra.cdeadline.isSome → st.time ≤ st.extra.cdeadline.get!) ∧
  (st.stable → NodesTickOk st)

def nodesViewChangeSent (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && nodes[i].get!.vcsent)

def ExistsViewChangeSent (nodes : List (Option Node)) : Prop :=
  Partition.count (nodesViewChangeSent nodes) > 0

def MajorityViewChangeSent (nodes : List (Option Node)) : Prop :=
  Quorum.majority (Partition.count (seqHonest nodes))
    (Partition.count (nodesViewChangeSent nodes))

def AllNewViewDelivered (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node.nvrecv

def synchronizationTolerance (delay : Time) : Time :=
  delay + delay + delay + delay + 1 + 1 + 1 + 1

def NodeSynchronizedAt (time : Time) (delay : Time)
    (nodes : List (Option Node)) (id : NodeID) : Prop :=
  ∀ node, HonestNode nodes id node →
  if node.vcproof.isSome then
    time ≤ node.start + synchronizationTolerance delay
  else
    time ≤ node.time + synchronizationTolerance delay

def NodesSynchronized (time : Time) (delay : Time)
    (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, NodeSynchronizedAt time delay nodes id

def NodeTimedOut (time : Time) (params : Parameters)
    (nodes : List (Option Node)) (id : NodeID) : Prop :=
  let duration :=
    ProtocolDefinitions.duration params.duration0 nodes.length params.view
  ∃ node : Node, HonestNode nodes id node ∧
  node.vcproof.isSome ∧
  node.start + duration < time

def NoNodesTimedOut (time : Time) (params : Parameters)
    (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, ¬ NodeTimedOut time params nodes id

def NodeFirstSendOk (st : State Private) (tr : Transition Private Nonce) :
    Prop :=
  let duration := ProtocolDefinitions.duration st.extra.params.duration0
    st.nodes.length st.extra.params.view
  match tr.base with
  | .local_ dest _ (.timeout ltime) =>
    ∃ node : Node, HonestNode st.nodes dest node ∧
    (¬ node.vcsent ∧
     node.vcproof.isSome ∧
     node.start + duration < ltime ∧
     node.time < ltime ∧
     ltime ≤ st.time)
  | _ => False

def NodeEarlySendOk (st : State Private) (tr : Transition Private Nonce) :
    Prop :=
  match tr.base with
  | .local_ dest _ (.message _ _ _ _) =>
    (∃ node : Node, HonestNode st.nodes dest node ∧ ¬ node.vcsent) ∧
    ExistsViewChangeSent st.nodes ∧
    tr.abs.earlysend
  | _ => False

def SomeNodeStarted (nodes : List (Option Node)) : Prop :=
  ∃ id node, HonestNode nodes id node ∧ node.vcproof.isSome

def CommitReceiveTransitionOk
    (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (extra : ExtraState Private) (id : NodeID) (evt : Event)
    (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  match evt with
  | .message msg sigs =>
    let res := pcall.commit unseal_ extra.priv id msg sigs
    res.isSome ∧
    extra.sentry.isSome ∧
    res.get!.1 = extra.sentry.get! ∧
    extra.send.isSome ∧
    res.get!.2.2 = extra.send.get!.1
  | _ => False

def NewViewReceiveTransitionOk
    (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (extra : ExtraState Private) (id : NodeID) (evt : Event)
    (pfcheck : LogViewAPI.CheckViewProofQ)
    (eccheck : LogViewAPI.CheckPrepareCertificateQ) : Prop :=
  match evt with
  | .message msg sigs =>
    (pcall.nvrecv pfcheck eccheck extra.priv id msg sigs).isSome
  | _ => False

def ValidContextValueAt (p : ViewValue × ViewProof)
    (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  (unseal_ p.2 ()).isSome ∧ (unseal_ p.2 ()).get!.1 = p.1

def ValidContextValues (extra : ExtraState Private)
    (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  ∀ p ∈ extra.evalues, ValidContextValueAt p unseal_

def ValidContextExtra (extra : ExtraState Private)
    (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  (extra.send.isSome ∧ extra.send.get!.2.isSome →
    (unseal_ extra.send.get!.2.get! ()).isSome ∧
    (unseal_ extra.send.get!.2.get! ()).get!.1 = extra.send.get!.1) ∧
  ValidContextValues extra unseal_

def checkCertificate (pcertx : Private → ValueCertificate → Option ViewValue)
    (eccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (view : View) (priv : Private) (cert : ValueCertificate) :
    Option ViewValue :=
  if cert.view = view then pcertx priv cert else eccheck cert ()

def ValidContextNodeAt
    (pcall : PrivateCall Private) (priv : Private) (node : Node)
    (unseal_ : PreprepareAPI.UnsealQ)
    (eccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (view : View) : Prop :=
  (node.vproof.isSome → (unseal_ node.vproof.get!.1 ()).isSome ∧
    (unseal_ node.vproof.get!.1 ()).get!.1 = node.vproof.get!.2.1) ∧
  (node.vcproof.isSome → (unseal_ node.vcproof.get!.1 ()).isSome) ∧
  (node.vccert.isSome →
    checkCertificate pcall.pcertx eccheck view priv node.vccert.get!.1
      = some node.vccert.get!.2)

def ValidContextNodes
    (pcall : PrivateCall Private) (priv : Private) (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ)
    (eccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (view : View) : Prop :=
  ∀ id node, HonestNode nodes id node →
    ValidContextNodeAt pcall priv node unseal_ eccheck view

def ValidContextInterrupt (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    (match l with | .interrupt => True | _ => False)
    → (let ctrl := ctx.interrupt ()
       (match ctrl with
        | .send _ val pay ocert => ctx.unseal_ pay () = some (val, ocert)
        | _ => True) ∧
       (match ctrl with
        | .wake pay _ _ => (ctx.unseal_ pay ()).isSome
        | _ => True))
  | _ => True

def ValidContextNodesBase (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  ∀ id node, HonestNode nodes id node → node.vproof.isSome →
      (unseal_ node.vproof.get!.1 ()).isSome ∧
      (unseal_ node.vproof.get!.1 ()).get!.1 = node.vproof.get!.2.1

def ContextStep (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx _ =>
    ValidContextNodes pcall st.extra.priv st.nodes ctx.unseal_
      ctx.checkEarlierPrepareCertificate st.extra.params.view ∧
    ValidContextExtra st.extra ctx.unseal_ ∧
    ValidContextInterrupt tr
  | .global _ => True

def HonestContextStep (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest _ _ =>
    (∃ node : Node, HonestNode st.nodes dest node) → ContextStep pcall st tr
  | .global _ => True

def FairHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base

  let notVoted :=
    match tr.base with
    | .local_ dest _ _ =>
      ∀ node, HonestNode st.nodes dest node
      → ¬ node.vcsent
    | _ => True

  match task with
  | .commitF tdest =>
    (notVoted ∧
     (∃ node : Node, HonestNode st.nodes tdest node ∧ node.ccert.isNone) ∧
     st.extra.send.isSome ∧
     st.extra.send.get!.2.isSome ∧
     st.extra.sentry.isSome ∧
     st.extra.committing ∧
     st.extra.cstable ∧
     st.stable)
    →
    (match tr.base with
     | .local_ dest ctx l =>
       (match l with | .message _ _ _ _ => True | _ => False) ∧
       dest = tdest ∧
       CommitReceiveTransitionOk codec pcall st.extra dest evt ctx.unseal_
     | _ => False)
  | .terminateF tdest =>
    ((∃ node : Node, HonestNode st.nodes tdest node ∧ ¬ node.nvrecv) ∧
     SomeNodeStarted st.nodes ∧
     st.stable)
    →
    (match tr.base with
     | .local_ dest ctx l =>
       (match l with | .message _ _ _ _ => True | _ => False) ∧
       dest = tdest ∧
       NewViewReceiveTransitionOk codec pcall st.extra dest evt
         (LogViewAPI.checkViewProof ctx.unseal_)
           ctx.checkEarlierPrepareCertificate
     | _ => False)

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  FairHelper pcall crypto codec task st tr

def LeaderOk (st : State Private) : Prop :=
  let leader := AbstractLogView.leader st.extra.params st.nodes.length
  ∃ node : Node, HonestNode st.nodes leader node

def delayLowerBound (delay : Time) : Time :=
  (delay + delay + delay + delay + delay + 6) + synchronizationTolerance delay +
    1

def DelayOk (delay : Time) (duration : Time) : Prop :=
  delayLowerBound delay < duration

def PerturbCommitProtocolStable
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    (¬ LeaderOk st ∨ st.extra.send.isSome ∨
     ((match l with | .interrupt => True | _ => False) ∧
      (match ctx.interrupt () with | .send _ _ _ _ => True | _ => False)))
  | _ => False

def PerturbViewProtocolStable
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  NodeFirstSendOk st tr ∨
  ((match tr.base with | .local_ _ _ (.message _ _ _ _) => True | _ => False) ∧
   NodeEarlySendOk st tr)

def HonestSendTransitionOk
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    (match l with | .interrupt => True | _ => False) ∧
    (∃ node : Node, HonestNode st.nodes dest node) ∧
    dest = AbstractLogView.leader st.extra.params st.nodes.length ∧
    LeaderOk st ∧
    st.extra.send.isNone ∧
    (match ctx.interrupt () with | .send _ _ _ _ => True | _ => False) ∧
    (match ctx.interrupt () with
     | .send num _ _ _ => num = st.extra.params.entry
     | _ => False)
  | _ => False

def MaliciousSendTransitionOk
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    (match l with | .message _ _ _ _ => True | _ => False) ∧
    ¬ LeaderOk st ∧
    (∃ node : Node, HonestNode st.nodes dest node ∧ ¬ node.vcsent) ∧
    st.extra.send.isNone ∧
    tr.abs.msend.isSome ∧
    (ctx.unseal_ tr.abs.msend.get! ()).isSome
  | _ => False

noncomputable def nextSend
    (st : State Private) (tr : Transition Private Nonce) : Option
      (ViewValue × Option ViewProof) :=
  if st.extra.send.isSome then
    st.extra.send
  else if HonestSendTransitionOk st tr then
    match tr.base with
    | .local_ _ ctx _ =>
      let ctrl := ctx.interrupt ()
      match ctrl with
      | .send _ val pay _ => some (val, some pay)
      | _ => st.extra.send
    | _ => st.extra.send
  else if MaliciousSendTransitionOk st tr then
    match tr.base with
    | .local_ _ ctx _ => some ((ctx.unseal_ tr.abs.msend.get! ()).get!.1, none)
    | _ => st.extra.send
  else
    st.extra.send

def CheckPrepareCertificateMonotonicAt (pcertx : Private → ValueCertificate →
      Option ViewValue) (priv : Private) (priv' : Private)
    (cert : ValueCertificate) : Prop :=
  (pcertx priv cert).isSome → pcertx priv cert = pcertx priv' cert

def CheckPrepareCertificateMonotonic (pcertx : Private → ValueCertificate →
      Option ViewValue) (priv : Private) (priv' : Private) : Prop :=
  ∀ cert, CheckPrepareCertificateMonotonicAt pcertx priv priv' cert

def ViewCertificateMonotonicAt (vcertx : Private → (ValueCertificate →
      Option ViewValue) → ViewProof → Option (Option ValueCertificate))
    (priv : Private) (priv' : Private) (pcertx : ValueCertificate →
        Option ViewValue) (vproof : ViewProof) : Prop :=
  (vcertx priv pcertx vproof).isSome → vcertx priv pcertx vproof =
    vcertx priv' pcertx vproof

def ViewCertificateMonotonic (vcertx : Private → (ValueCertificate →
      Option ViewValue) → ViewProof → Option (Option ValueCertificate))
    (priv : Private) (priv' : Private) : Prop :=
  ∀ pcertx vproof, ViewCertificateMonotonicAt vcertx priv priv' pcertx vproof

def EntryStepped (pcall : PrivateCall Private) (extra : ExtraState Private)
    (tr : EnumeratedNetwork.Transition LogViewAPI.Context Nonce) : Prop :=
  match tr with
  | .local_ _ _ l =>
    (match l with | .interrupt => True | _ => False) ∨
    (match l with | .timeout _ => True | _ => False) ∨
    (match l with
     | .message _ _ msg _ => pcall.StepsEntry msg extra.params.entry
     | _ => False)
  | .global _ => False

def ValidAcquireCommitDeadline (deadline' : Option Time)
    (time : Time) (delay : Time) : Prop :=
  deadline'.isSome ∧
  time ≤ deadline'.get! + 1 ∧
  deadline'.get! ≤ time + delay + delay + delay + delay + delay + 6

noncomputable def nextDeadline (deadline : Option Time)
    (deadline' : Option Time) (stable : Bool) (time : Time)
    (delay : Time) (delivered' : Bool) (pstable' : Bool)
    (dsend : Option ViewValue) (newsend : Bool) : Option Time :=
  if delivered' then
    none
  else if dsend.isSome && deadline.isSome && pstable' then
    let time' :=
      if deadline'.isSome ∧ time ≤ deadline'.get! ∧
        deadline'.get! ≤ deadline.get! then
        deadline'.get!
      else deadline.get!
    some time'
  else if stable && pstable' && newsend then
    let time' :=
        if ValidAcquireCommitDeadline deadline' time
        delay then deadline'.get! else time
    some time'
  else if dsend.isNone && !newsend then
    none
  else if deadline'.isSome then
    let time0 :=
        if ValidAcquireCommitDeadline deadline' time
        delay then deadline'.get! else time
    if deadline.isSome ∧ deadline.get! < time0 then deadline else some time0
  else
    deadline'

def UnsealsTo (unseal_ : PreprepareAPI.UnsealQ)
    (q : ViewProof) (val : ViewValue)
    (ocert : Option ValueCertificate) : Prop :=
  unseal_ q () = some (val, ocert)

noncomputable def voteProofWake (node : Node) (tr : Transition Private Nonce) :
    Option (ViewProof × ViewValue × Option ValueCertificate) :=
  match tr.base with
  | .local_ _ ctx l =>
    if node.vcproof.isSome then node.vcproof
    else if (match l with | .interrupt => True | _ => False) ∧
        ((match ctx.interrupt () with | .send _ _ _ _ => True | _ => False) ∨
         (match ctx.interrupt () with | .wake _ _ _ => True | _ => False)) then
      let ctrl := ctx.interrupt ()
      match ctrl with
      | .send _ val pay ocert => some (pay, val, ocert)
      | .wake pay val ocert => some (pay, val, ocert)
      | .noop => none
    else none
  | .global _ => none

noncomputable def voteProofNext (node : Node) (tr : Transition Private Nonce) :
    Option (ViewProof × ViewValue × Option ValueCertificate) :=
  match tr.base with
  | .local_ _ ctx _ =>
    let wake := voteProofWake node tr
    if wake.isSome then wake
    else if tr.abs.vcproof.isSome ∧
        (ctx.unseal_ tr.abs.vcproof.get!.1 ()).isSome ∧
        (tr.abs.vcproof.get!.2.2.isSome →
          ∃ q : ViewProof, UnsealsTo ctx.unseal_ q tr.abs.vcproof.get!.2.1
              tr.abs.vcproof.get!.2.2) then
      tr.abs.vcproof
    else node.vcproof
  | .global _ => node.vcproof

noncomputable def commitFields (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (node : Node) :
    Option ViewValue × Option ViewValue × Option SeqNum :=
  match tr.base with
  | .local_ dest ctx _ =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let ccert :=
      if node.ccert.isSome then node.ccert
      else match evt with
        | .message msg sigs =>
          if (pcall.commit ctx.unseal_ st.extra.priv dest msg sigs).isSome ∧
              st.extra.sentry.isSome ∧
              (pcall.commit ctx.unseal_ st.extra.priv dest msg sigs).get!.1
                = st.extra.sentry.get! ∧
              st.extra.send.isSome ∧
              (pcall.commit ctx.unseal_ st.extra.priv dest msg sigs).get!.2.2
                = st.extra.send.get!.1
          then some st.extra.send.get!.1
          else none
        | _ => none
    let vcommit :=
      match evt with
      | .message msg sigs =>
        let res := pcall.commit ctx.unseal_ st.extra.priv dest msg sigs
        if res.isSome ∧ res.get!.2.2.isSome ∧
            (node.vcommit.isNone ∨ res.get!.1 < node.ventry.get!)
        then (some res.get!.2.2, some res.get!.1)
        else (node.vcommit, node.ventry)
      | _ => (node.vcommit, node.ventry)
    (ccert, vcommit)
  | .global _ => (node.ccert, node.vcommit, node.ventry)

noncomputable def nextNodeLocal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest ctx l =>
    let time := match l with
      | .timeout ltime => if node.time < ltime ∧
          ltime ≤ st.time then ltime else node.time
      | _ => node.time
    let vproof' :=
      if node.vproof.isSome then node.vproof
      else if tr.abs.vproof.isSome ∧
          (ctx.unseal_ tr.abs.vproof.get! ()).isSome then
        some (tr.abs.vproof.get!, (ctx.unseal_ tr.abs.vproof.get! ()).get!.1,
          (ctx.unseal_ tr.abs.vproof.get! ()).get!.2)
      else node.vproof
    let vcproof' := voteProofNext node tr
    { node with
      vproof := vproof',
      vcproof := vcproof',
      start :=
          if node.vcproof.isNone ∧ vcproof'.isSome then time else node.start,
      time := time,
      pcert :=
        if tr.abs.nprepare.isSome ∧
            pcall.pcertx st.extra.priv tr.abs.nprepare.get!.1
              = some tr.abs.nprepare.get!.2
        then tr.abs.nprepare
        else node.pcert,
      ccert := (commitFields pcall crypto codec st tr node).1,
      vcommit := (commitFields pcall crypto codec st tr node).2.1,
      ventry := (commitFields pcall crypto codec st tr node).2.2,
      vcsent := decide (node.vcsent ∨ NodeFirstSendOk st tr ∨
        (NodeEarlySendOk st tr ∧ vcproof'.isSome)),
      vccert :=
        if node.vcsent then node.vccert
        else if NodeFirstSendOk st tr ∨
                             (NodeEarlySendOk st tr ∧ vcproof'.isSome) then
          (if node.pcert.isSome then node.pcert
           else if vcproof'.isSome ∧ vcproof'.get!.2.2.isSome then
             some (vcproof'.get!.2.2.get!, vcproof'.get!.2.1)
           else none)
        else node.vccert,
      nvrecv := decide (node.nvrecv ∨
        NewViewReceiveTransitionOk codec pcall st.extra dest
          (EnumeratedNetwork.transitionEvent crypto tr.base)
          (LogViewAPI.checkViewProof ctx.unseal_)
          ctx.checkEarlierPrepareCertificate) }
  | .global _ => node

noncomputable def DeliveredAfter (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest _ _ =>
    let nodes' := ifHonest st.nodes dest (fun node => st.nodes.set dest
            (some (nextNodeLocal pcall crypto codec st tr dest node)))
        st.nodes
    AllNodesCommitted nodes'
  | .global _ => False

noncomputable def deliverySend (st : State Private) : Option ViewValue :=
  let send := if st.extra.send.isSome ∧ st.extra.send.get!.2.isSome then
    some st.extra.send.get!.1 else none
  if LeaderOk st then send else none

noncomputable def nextCommitDeadline (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (cstable' : Bool) :
    Option Time :=
  nextDeadline st.extra.cdeadline tr.abs.cdeadline st.stable st.time st.delay
    (decide (DeliveredAfter pcall crypto codec st tr)) cstable'
      (deliverySend st)
    (decide (HonestSendTransitionOk st tr))

def ValidAcquireDeadline (time : Time) (delay : Time)
    (tr : ExtraTransition Private) : Prop :=
  let msgT := (delay + 1)
  tr.vdeadline.isSome ∧
  time ≤ tr.vdeadline.get! ∧
  tr.vdeadline.get! ≤ time + msgT + msgT

noncomputable def nextViewDeadline (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (vstable' : Bool) : Option Time :=
  match tr.base with
  | .local_ dest _ _ =>
    let nodes' := ifHonest st.nodes dest (fun node => st.nodes.set dest
            (some (nextNodeLocal pcall crypto codec st tr dest node)))
        st.nodes
    let msent := MajorityViewChangeSent st.nodes
    let msent' := MajorityViewChangeSent nodes'
    let nvdelivered' := AllNewViewDelivered nodes'
    if nvdelivered' then
      none
    else if st.stable ∧ vstable' ∧ msent ∧ st.extra.vdeadline.isSome then
      let deadline' :=
        if tr.abs.vdeadline.isSome ∧ st.time ≤ tr.abs.vdeadline.get! ∧
            tr.abs.vdeadline.get! ≤ st.extra.vdeadline.get! then
          tr.abs.vdeadline.get!
        else st.extra.vdeadline.get!
      some deadline'
    else if st.stable ∧ vstable' ∧ ¬ msent ∧ msent' then
      let time' := if ValidAcquireDeadline st.time st.delay tr.abs then tr.abs.vdeadline.get!
        else st.time
      some time'
    else if ¬ msent' then
      none
    else if tr.abs.vdeadline.isSome then
      let time' :=
        if ValidAcquireDeadline st.time st.delay tr.abs then tr.abs.vdeadline.get!
        else if st.extra.vdeadline.isSome then st.extra.vdeadline.get! else
                                                              st.time
      let deadline' :=
        if st.extra.vdeadline.isSome ∧ st.extra.vdeadline.get! < time' then
          st.extra.vdeadline
        else some time'
      deadline'
    else
      tr.abs.vdeadline
  | .global _ => st.extra.vdeadline

noncomputable def nextExtra (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  let duration := ProtocolDefinitions.duration st.extra.params.duration0
    st.nodes.length st.extra.params.view

  let send := nextSend st tr
  let newsend := st.extra.send.isNone ∧ send.isSome ∧ send.get!.2.isSome

  let sentry := if send.isSome then some st.extra.params.entry else none

  let cstable : Bool :=
    match tr.base with
    | .local_ dest _ _ =>
      if st.extra.cstable ∧
          (∀ node, HonestNode st.nodes dest node → ¬ node.vcsent) then
        decide (st.stable ∨ ¬ PerturbCommitProtocolStable st tr ∨
            tr.abs.cstable)
      else tr.abs.cstable
    | .global _ => st.extra.cstable

  let vstable := (st.extra.vstable ∧
        (st.stable ∨ ¬ PerturbViewProtocolStable st tr)) ∨
    tr.abs.vstable

  let committing := (st.stable ∧ st.extra.cstable ∧ cstable ∧ newsend ∧
      DelayOk st.delay duration ∧
      NodesSynchronized st.time st.delay st.nodes) ∨
    (st.stable ∧ st.extra.committing) ∨
    tr.abs.committing

  let pcerts :=
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    match tr.base, evt with
    | .local_ dest ctx (.message _ _ _ _), .message msg sigs =>
      let qcertx :=
        checkCertificate pcall.pcertx ctx.checkEarlierPrepareCertificate
        st.extra.params.view
      let pcert' := pcall.pcert' st.extra.priv dest msg sigs
        ctx.checkEarlierPrepareCertificate
          (LogViewAPI.checkViewProof ctx.unseal_)
      if pcert'.isSome ∧ (qcertx st.extra.priv pcert'.get!).isSome then
        st.extra.pcerts ∪
            {(pcert'.get!, (qcertx st.extra.priv pcert'.get!).get!)}
      else
        st.extra.pcerts
    | _, _ => st.extra.pcerts

  { st.extra with
    priv :=
      if CheckPrepareCertificateMonotonic pcall.pcertx
          st.extra.priv tr.abs.priv ∧
          ViewCertificateMonotonic pcall.vcertx st.extra.priv tr.abs.priv
      then tr.abs.priv else st.extra.priv,
    send := send,
    sentry := sentry,
    pcerts := pcerts,
    evalues :=
      match tr.base with
      | .local_ _ ctx _ =>
        st.extra.evalues ∪
            {p | p ∈ tr.abs.evalues ∧ ValidContextValueAt p ctx.unseal_}
      | .global _ => st.extra.evalues,
    committing := decide committing,
    cstable := cstable,
    vstable := decide vstable,
    vdeadline :=
      match tr.base with
      | .local_ _ _ _ =>
        nextViewDeadline pcall crypto codec st tr (decide vstable)
      | .global _ => st.extra.vdeadline,
    cdeadline :=
      if ¬ (match tr.base with | .local_ _ _ _ => True | .global _ => False) ∨
          ¬ EntryStepped pcall st.extra tr.base then st.extra.cdeadline
      else nextCommitDeadline pcall crypto codec st tr cstable }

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
  if
      (match tr.base with | .local_ dest _ _ => id =
                           dest | .global _ => False) then
    nextNodeLocal pcall crypto codec st tr id node
  else
    node

def NowCommitOk (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (extra : ExtraState Private) (id : NodeID) (evt : Event)
    (nowCommit : PreprepareAPI.UnsealQ → Option (SeqNum × ViewValue)) : Prop :=
  ∀ unseal_,
    ((nowCommit unseal_).isSome →
      match evt with
      | .message msg sigs =>
        let res := pcall.commit unseal_ extra.priv id msg sigs
        res.isSome ∧
        res.get!.2.2 = (nowCommit unseal_).get!.2 ∧
        (∃ pf : ViewProof, ((nowCommit unseal_).get!.2, pf) ∈ extra.evalues)
      | _ => False) ∧
    (match evt with
     | .message msg sigs =>
       (pcall.commit unseal_ extra.priv id msg sigs).isSome →
         (nowCommit unseal_).isSome ∧
         (nowCommit unseal_).get!.2 =
           (pcall.commit unseal_ extra.priv id msg sigs).get!.2.2
     | _ => True)

def CheckPrepareCertificateLocalizes
    (check : LogViewAPI.CheckPrepareCertificateQ) (certx : ValueCertificate →
        Option ViewValue) : Prop :=
  ∀ cert, check cert () = certx cert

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

def CheckViewProofLocalizesAt (priv : Private) (pcertx : ValueCertificate →
        Option ViewValue) (epcertx : ValueCertificate → Option ViewValue)
    (ccheck : LogViewAPI.CheckPrepareCertificateQ)
    (view : View) (vproof : ViewProof) (vres : Option (Option
        (ViewValue × ValueCertificate)))
    (pcert : Option (Option ValueCertificate)) : Prop :=
  CheckPrepareCertificateLocalizes ccheck pcertx
  →
  pcert.isSome = vres.isSome ∧
  (pcert.isSome → (pcert.get!.isNone → vres.get!.isNone) ∧ (pcert.get!.isSome →
      vres.get!.isSome ∧
      vres.get!.get!.2 = pcert.get!.get! ∧
      (let ovres := if vres.get!.isNone then none else some vres.get!.get!.1
       ovres = pcertx pcert.get!.get!)))

def CheckViewProofLocalizes (pcall : PrivateCall Private) (priv : Private)
    (vcertx : Private → (ValueCertificate → Option ViewValue) → ViewProof →
      Option (Option ValueCertificate)) (pcertx : Private → ValueCertificate →
      Option ViewValue) (check : LogViewAPI.CheckPrepareCertificateQ →
      ViewProof → RuntimeLibrary.FutureOption (Option (ViewValue ×
            ValueCertificate))) (view : View) : Prop :=
  ∀ epcertx ccheck vproof,
    let qcertx := privateCertificateValue pcall.pcertx epcertx priv view
    let vres := check ccheck vproof ()
    let pcert := vcertx priv qcertx vproof
    CheckViewProofLocalizesAt priv qcertx epcertx ccheck view vproof vres pcert

def SendFresh (send : Option (ValueCertificate × ViewValue))
    (pcert : Option ValueCertificate) : Prop :=
  if send.isNone then
    True
  else if pcert.isNone then
    False
  else
    let cview := pcert.get!.view
    let sview := send.get!.1.view
    cview ≥ sview

noncomputable def sendFreshPartition (nodes : List (Option Node))
    (pcert : Option ValueCertificate) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun id : Fin nodes.length =>
    nodes[id].isSome && nodes[id].get!.vcsent &&
        decide (SendFresh nodes[id].get!.vccert pcert))

def NodesSendsFresh (nodes : List (Option Node))
    (pcert : Option ValueCertificate) : Prop :=
  Quorum.majority (Partition.count (seqHonest nodes))
    (Partition.count (sendFreshPartition nodes pcert))

def CheckViewProofSecure (st : State Private)
    (vcertx : Private → (ValueCertificate → Option ViewValue) → ViewProof →
      Option (Option ValueCertificate)) : Prop :=
  ∀ vproof pcertx,
    let pcert := vcertx st.extra.priv pcertx vproof
    pcert.isSome
    →
    NodesSendsFresh st.nodes pcert.get!

def CheckReceivedNewViewMessageOk (pcall : PrivateCall Private)
    (st : State Private) (vcertx : Private → (ValueCertificate →
      Option ViewValue) → ViewProof → Option (Option ValueCertificate))
    (pcertx : Private → ValueCertificate → Option ViewValue)
    (check : LogViewAPI.CheckPrepareCertificateQ →
      ViewProof → RuntimeLibrary.FutureOption (Option (ViewValue ×
            ValueCertificate))) : Prop :=
  CheckViewProofLocalizes pcall st.extra.priv vcertx pcertx check
    st.extra.params.view ∧
  CheckViewProofSecure st vcertx

def CheckCurrentPrepareCertificateLocalizes
    (pcertx : Private → ValueCertificate → Option ViewValue) (priv : Private)
    (check : LogViewAPI.CheckPrepareCertificateQ) : Prop :=
  ∀ cert, check cert () = pcertx priv cert

def CheckCurrentPrepareCertificateCurrentView
    (pcertx : Private → ValueCertificate → Option ViewValue) (priv : Private)
    (view : View) : Prop :=
  ∀ cert, (pcertx priv cert).isSome → cert.view = view

def CheckCurrentPrepareCertificateSecureAtEntry
    (pcertx : Private → ValueCertificate → Option ViewValue)
    (entryx : Private → ValueCertificate →
      Option SeqNum) (extra : ExtraState Private) : Prop :=
  ∀ cert, (pcertx extra.priv cert).isSome ∧ extra.sentry.isSome ∧
    entryx extra.priv cert = some extra.sentry.get!
    → extra.send.isSome ∧ pcertx extra.priv cert = some extra.send.get!.1

def CheckCurrentPrepareCertificateSecureInValues
    (pcertx : Private → ValueCertificate → Option ViewValue)
    (extra : ExtraState Private) : Prop :=
  ∀ cert, (pcertx extra.priv cert).isSome
    → ∃ pf : ViewProof, ((pcertx extra.priv cert).get!, pf) ∈ extra.evalues

def SendValueInValues (extra : ExtraState Private) : Prop :=
  (extra.send.isSome
    → ∃ pf : ViewProof, (extra.send.get!.1, pf) ∈ extra.evalues) ∧
  (extra.send.isSome ∧ extra.send.get!.2.isSome
    → (extra.send.get!.1, extra.send.get!.2.get!) ∈ extra.evalues)

def UnsealEquivalenceAt (unseal_ : PreprepareAPI.UnsealQ)
    (unseal' : PreprepareAPI.UnsealQ) (pay : ViewProof) : Prop :=
  unseal_ pay () = unseal' pay ()

def UnsealEquivalence (unseal_ : PreprepareAPI.UnsealQ)
    (unseal' : PreprepareAPI.UnsealQ) : Prop :=
  ∀ pay, UnsealEquivalenceAt unseal_ unseal' pay

def PrivateCallCommitEquivalence
    (commit : PreprepareAPI.UnsealQ → Private → NodeID →
      Runtime.Message → List Signature → Option (SeqNum × ValueCertificate ×
        ViewValue)) : Prop :=
  ∀ unseal_ unseal' priv id msg sigs, UnsealEquivalence unseal_ unseal'
    → commit unseal_ priv id msg sigs = commit unseal' priv id msg sigs

def CheckPrepareCertificateConsistent (pcertx : ValueCertificate →
        Option ViewValue) (pcerts : Set (ValueCertificate ×
        ViewValue)) : Prop :=
  ∀ pcert ∈ pcerts, pcertx pcert.1 = some pcert.2

def CheckSendableNewViewMessageOkAt (pcall : PrivateCall Private)
    (st : State Private) (nsm : Option (ViewValue × Option
      ValueCertificate × ViewProof)) (epcertx : ValueCertificate →
        Option ViewValue) : Prop :=
  let pcertx := privateCertificateValue pcall.pcertx epcertx st.extra.priv
    st.extra.params.view
  (nsm.isSome → ProtocolDefinitions.NewViewProofShape nsm.get!.2.2) ∧
  (nsm.isSome ∧ CheckPrepareCertificateConsistent pcertx st.extra.pcerts →
  (let pcert := pcall.vcertx st.extra.priv pcertx nsm.get!.2.2
   pcert.isSome ∧
   (nsm.get!.2.1.isSome = pcert.get!.isSome) ∧
   (nsm.get!.2.1.isSome → pcert.get!.get! = nsm.get!.2.1.get!) ∧
   (pcert.get!.isNone → nsm.get!.1.isNone) ∧
   (nsm.get!.2.1.isSome → pcertx nsm.get!.2.1.get! = some nsm.get!.1)))

def CheckSendableNewViewMessageOk (pcall : PrivateCall Private)
    (st : State Private) (check : LogViewAPI.CheckPrepareCertificateQ →
      ViewChangeVoteAPI.CheckViewProofQ →
      RuntimeLibrary.FutureOption (ViewValue × Option ValueCertificate ×
          ViewProof)) : Prop :=
  ∀ eccheck vccheck epcertx, CheckPrepareCertificateLocalizes eccheck epcertx →
    CheckSendableNewViewMessageOkAt pcall st (check eccheck vccheck ()) epcertx

def HeldCommitInValues (extra : ExtraState Private) (node : Node) : Prop :=
  node.vcommit.isSome → node.vcommit.get!.isSome ∧
    ∃ pf : ViewProof, (node.vcommit.get!, pf) ∈ extra.evalues

def QueryValid (pcall : PrivateCall Private) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : LogViewAPI.Query) : Prop :=
  ((∃ node : Node, HonestNode st.nodes id node) →
    NowCommitOk codec pcall st.extra id evt query.nowCommit) ∧
  (∀ node, HonestNode st.nodes id node → HeldCommitInValues st.extra node) ∧
  CheckReceivedNewViewMessageOk pcall st pcall.vcertx
    pcall.pcertx query.checkReceivedNewViewMessage ∧
  ((∃ node : Node, HonestNode st.nodes id node) →
    CheckSendableNewViewMessageOk pcall st query.checkSendableNewViewMessage) ∧
  CheckCurrentPrepareCertificateCurrentView pcall.pcertx st.extra.priv
    st.extra.params.view ∧
  CheckCurrentPrepareCertificateLocalizes pcall.pcertx st.extra.priv
    query.checkCurrentPrepareCertificate ∧
  CheckCurrentPrepareCertificateSecureAtEntry pcall.pcertx
    pcall.entryx st.extra ∧
  CheckCurrentPrepareCertificateSecureInValues pcall.pcertx st.extra ∧
  SendValueInValues st.extra ∧
  PrivateCallCommitEquivalence pcall.commit ∧
  (∀ node, HonestNode st.nodes id node → node.ccert.isNone →
    query.nextUnused () = st.extra.params.entry) ∧
  ((∃ node : Node, HonestNode st.nodes id node) →
    ∀ (vccheck : LogViewAPI.CheckViewProofQ)
      (eccheck : LogViewAPI.CheckPrepareCertificateQ),
      NewViewReceiveTransitionOk codec pcall st.extra id evt vccheck eccheck
      → (query.checkSendableNewViewMessage eccheck vccheck ()).isSome) ∧
  ((∃ node : Node, HonestNode st.nodes id node) →
    ∀ (vccheck : LogViewAPI.CheckViewProofQ)
      (eccheck : LogViewAPI.CheckPrepareCertificateQ),
      (query.checkSendableNewViewMessage eccheck vccheck ()).isSome
      → MajorityViewChangeSent st.nodes)

def CheckPrepareCertificateEquivalenceAt
    (check : LogViewAPI.CheckPrepareCertificateQ)
    (check' : LogViewAPI.CheckPrepareCertificateQ)
    (pcert : ValueCertificate) : Prop :=
  check pcert () = check' pcert ()

def CheckPrepareCertificateEquivalence
    (check : LogViewAPI.CheckPrepareCertificateQ)
    (check' : LogViewAPI.CheckPrepareCertificateQ) : Prop :=
  ∀ pcert, CheckPrepareCertificateEquivalenceAt check check' pcert

def CheckViewProofEquivalenceAt (check : LogViewAPI.CheckViewProofQ)
    (check' : LogViewAPI.CheckViewProofQ) (pf : ViewProof) : Prop :=
  check pf () = check' pf ()

def CheckViewProofEquivalence (check : LogViewAPI.CheckViewProofQ)
    (check' : LogViewAPI.CheckViewProofQ) : Prop :=
  ∀ pf, CheckViewProofEquivalenceAt check check' pf

def UnsealEquivalentAt (check : PreprepareAPI.UnsealQ)
    (check' : PreprepareAPI.UnsealQ) (pf : ViewProof) : Prop :=
  check pf () = check' pf ()

def UnsealEquivalent (check : PreprepareAPI.UnsealQ)
    (check' : PreprepareAPI.UnsealQ) : Prop :=
  ∀ pf, UnsealEquivalentAt check check' pf

def CheckSendableNewViewMessageEquivalenceAt
    (qy : LogViewAPI.Query) (qy' : LogViewAPI.Query)
    (ccheck : LogViewAPI.CheckPrepareCertificateQ)
    (ccheck' : LogViewAPI.CheckPrepareCertificateQ)
    (vcheck : ViewChangeVoteAPI.CheckViewProofQ)
    (vcheck' : ViewChangeVoteAPI.CheckViewProofQ) : Prop :=
  CheckPrepareCertificateEquivalence ccheck ccheck' ∧
  CheckViewProofEquivalence vcheck vcheck'
  →
  qy.checkSendableNewViewMessage ccheck vcheck () =
    qy'.checkSendableNewViewMessage ccheck' vcheck' ()

def CheckSendableNewViewMessageEquivalence (qy : LogViewAPI.Query)
    (qy' : LogViewAPI.Query) : Prop :=
  ∀ ccheck ccheck' vcheck vcheck',
    CheckSendableNewViewMessageEquivalenceAt qy qy' ccheck
      ccheck' vcheck vcheck'

def CheckReceivedNewViewMessageEquivalenceAt
    (qy : LogViewAPI.Query) (qy' : LogViewAPI.Query)
    (ccheck : LogViewAPI.CheckPrepareCertificateQ)
    (ccheck' : LogViewAPI.CheckPrepareCertificateQ) (pf : ViewProof) : Prop :=
  qy.checkReceivedNewViewMessage ccheck pf () =
    qy'.checkReceivedNewViewMessage ccheck' pf ()

def CheckReceivedNewViewMessageEquivalence (qy : LogViewAPI.Query)
    (qy' : LogViewAPI.Query) : Prop :=
  ∀ ccheck ccheck', CheckPrepareCertificateEquivalence ccheck ccheck' →
    ∀ pf, CheckReceivedNewViewMessageEquivalenceAt qy qy' ccheck ccheck' pf

def QueryEquivalence (qy : LogViewAPI.Query) (qy' : LogViewAPI.Query) : Prop :=
  (∀ check check', UnsealEquivalent check check' → qy.nowCommit check =
      qy'.nowCommit check') ∧
  (qy.nextUnused () = qy'.nextUnused ()) ∧
  (qy.getCurrentPrepareCertificate () = qy'.getCurrentPrepareCertificate ()) ∧
  CheckPrepareCertificateEquivalence qy.checkCurrentPrepareCertificate
    qy'.checkCurrentPrepareCertificate ∧
  CheckSendableNewViewMessageEquivalence qy qy' ∧
  CheckReceivedNewViewMessageEquivalence qy qy'

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Eqvqy := QueryEquivalence,
      Init := fun pcall0 _ => Init pcall0,
      Tickp := TickOk,
      Qyp := fun _ codec pcall0 => QueryValid (pcall0 codec) codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

def contextStep : (sig (Codec.Bytes Message → PrivateCall Private) Private
      Message).ContextStep Nonce :=
  some fun _ codec pcall0 => HonestContextStep (pcall0 codec)

noncomputable def proofSpec : ProofBuilder.Spec
      (sig (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractLogView
