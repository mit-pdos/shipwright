import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.EphemeralLogAPI
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature Future)
open ProtocolDefinitions (SeqNum View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractEphemeralLog

variable {T Private Message Nonce : Type}

structure Parameters extends EphemeralBroadcastAPI.PublicParameters where
  entry : SeqNum
  deriving DecidableEq, Repr, Inhabited

def leader (params : Parameters) (size : NodeID) : NodeID :=
  ProtocolDefinitions.leader params.leader0 size params.view

structure Node where
  vproof : Option (ViewProof × ViewValue × Option ValueCertificate)
  pcert : Option (ValueCertificate × ViewValue)
  ccert : Option ViewValue
  vcommit : Option ViewValue
  ventry : Option SeqNum
  deriving DecidableEq, Repr, Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private

  send : Option (ViewValue × Option ViewProof)
  sentry : Option SeqNum

  evalues : Set (ViewValue × ViewProof)

  pstable : Bool
  deadline : Option Time

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure ExtraTransition (Private : Type) where
  priv : Private
  msend : Bool
  vproof : Option ViewProof
  evalues : Set (ViewValue × ViewProof)
  nprepare : Option (ValueCertificate × ViewValue)
  deadline : Option Time
  pstable : Bool

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition EphemeralLogAPI.Context Nonce
    (ExtraTransition Private)

structure Task where
  dest : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig EphemeralLogAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := EphemeralLogAPI.Context
  Query := EphemeralLogAPI.Query
  Task := Task
  Pub := EphemeralBroadcastAPI.PublicParameters
  toPublic := EphemeralBroadcastAPI.Parameters.toPublicParameters
  paramsOf := (·.params.toPublicParameters)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

structure PrivateCall (Private : Type) where
  commit : EphemeralLogAPI.UnsealQ → Private → NodeID →
    Runtime.Message → List Signature → Option (SeqNum × ValueCertificate ×
        ViewValue)
  vproof : EphemeralLogAPI.UnsealQ → Private → NodeID → Runtime.Message →
    List Signature → Option ViewProof
  pproof : EphemeralLogAPI.UnsealQ → Private → NodeID → Runtime.Message →
    List Signature → Option ViewProof
  certx : Private → ValueCertificate → Option ViewValue
  entryx : Private → ValueCertificate → Option SeqNum
  msgentry : Runtime.Message → Option SeqNum

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node.vproof.isNone ∧ node.pcert.isNone ∧
    node.ccert.isNone ∧
    node.vcommit.isNone ∧ node.ventry.isNone

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

def Init (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  st.extra.send.isNone ∧
  st.extra.sentry.isNone ∧
  st.extra.evalues = ∅ ∧
  st.extra.pstable ∧
  st.extra.deadline.isNone

def TickOkHelper (deadline : Option Time) (time : Time) : Prop :=
  deadline.isSome → time ≤ deadline.get!

def TickOk (st : State Private) : Prop :=
  TickOkHelper st.extra.deadline st.time

def CommitReceiveTransitionOk (codec : Codec.Bytes Message)
    (pcall : PrivateCall Private) (unseal_ : EphemeralLogAPI.UnsealQ)
    (extra : ExtraState Private) (node : Node) (id : NodeID)
    (evt : Event) : Prop :=
  match evt with
  | .message msg sigs =>
    let res := pcall.commit unseal_ extra.priv id msg sigs
    res.isSome ∧
    extra.sentry.isSome ∧
    res.get!.1 = extra.sentry.get! ∧
    extra.send.isSome ∧
    res.get!.2.2 = extra.send.get!.1
  | _ => False

def ValidContextValueAt (p : ViewValue × ViewProof)
    (unseal_ : EphemeralLogAPI.UnsealQ) : Prop :=
  (unseal_ p.2 ()).isSome ∧ (unseal_ p.2 ()).get!.1 = p.1

def ValidContextValues (extra : ExtraState Private)
    (unseal_ : EphemeralLogAPI.UnsealQ) : Prop :=
  ∀ p ∈ extra.evalues, ValidContextValueAt p unseal_

def ValidContextExtra (extra : ExtraState Private)
    (unseal_ : EphemeralLogAPI.UnsealQ) : Prop :=
  (extra.send.isSome ∧ extra.send.get!.2.isSome →
    (unseal_ extra.send.get!.2.get! ()).isSome ∧
    (unseal_ extra.send.get!.2.get! ()).get!.1 = extra.send.get!.1) ∧
  ValidContextValues extra unseal_

def ValidContextNodeAt (node : Node) (unseal_ : EphemeralLogAPI.UnsealQ) :
    Prop :=
  node.vproof.isSome → (unseal_ node.vproof.get!.1 ()).isSome ∧
    (unseal_ node.vproof.get!.1 ()).get!.1 = node.vproof.get!.2.1

def ValidContextNodes (nodes : List (Option Node))
    (unseal_ : EphemeralLogAPI.UnsealQ) : Prop :=
  ∀ id node, HonestNode nodes id node → ValidContextNodeAt node unseal_

def ValidContextInterrupt (ctx : EphemeralLogAPI.Context) : Prop :=
  let ctrl := ctx.interrupt ()
  (match ctrl with
    | .wake _ proof => (ctx.unseal_ proof ()).isSome
    | _ => True) ∧
  (match ctrl with
    | .send _ val proof ocert => ctx.unseal_ proof () = some (val, ocert)
    | _ => True)

def ContextStep (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx _ =>
    ValidContextNodes st.nodes ctx.unseal_ ∧
    ValidContextExtra st.extra ctx.unseal_ ∧
    ValidContextInterrupt ctx
  | .global _ => True

def HonestContextStep (st : State Private) (tr : Transition Private Nonce) :
    Prop :=
  match tr.base with
  | .local_ dest _ _ =>
    (∃ node : Node, HonestNode st.nodes dest node) → ContextStep st tr
  | .global _ => True

def FairHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base

  let validLocal :=
    (match tr.base with
      | .local_ dest ctx _ =>
        (∃ node : Node, HonestNode st.nodes dest node)
        → ¬ ctx.checkTimedOut ()
      | .global _ => True)

  ifHonest st.nodes task.dest (fun node =>
    node.ccert.isNone ∧
    validLocal ∧
    st.extra.send.isSome ∧
    st.extra.send.get!.2.isSome ∧
    st.extra.sentry.isSome ∧
    st.extra.deadline.isSome ∧
    st.extra.pstable ∧
    st.stable
    →
    match tr.base with
    | .local_ dest ctx l =>
      (match l with | .message _ _ _ _ => True | _ => False) ∧
      dest = task.dest ∧
      CommitReceiveTransitionOk codec pcall ctx.unseal_ st.extra node dest evt
    | .global _ => False) True

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  FairHelper pcall crypto codec task st tr

def LeaderOk (st : State Private) : Prop :=
  let leader := AbstractEphemeralLog.leader st.extra.params st.nodes.length
  ∃ node : Node, HonestNode st.nodes leader node

def HonestSendTransitionOk
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    (match l with | .interrupt => True | _ => False) ∧
    (∃ node : Node, HonestNode st.nodes dest node) ∧
    dest = AbstractEphemeralLog.leader st.extra.params st.nodes.length ∧
    LeaderOk st ∧
    st.extra.send.isNone ∧
    (match ctx.interrupt () with | .send _ _ _ _ => True | _ => False) ∧
    (match ctx.interrupt () with
      | .send num _ _ _ => num = st.extra.params.entry
      | _ => False)
  | .global _ => False

def MaliciousSendTransitionOk (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest ctx l =>
    (match l with | .message _ _ _ _ => True | _ => False) ∧
    (∃ node : Node, HonestNode st.nodes dest node) ∧
    ¬ LeaderOk st ∧
    ¬ ctx.checkTimedOut () ∧
    st.extra.send.isNone ∧
    tr.abs.msend ∧
    (match evt with
      | .message msg sigs =>
        let pproof := pcall.pproof ctx.unseal_ st.extra.priv dest msg sigs
        pproof.isSome ∧
        (ctx.unseal_ pproof.get! ()).isSome
      | _ => False)
  | .global _ => False

noncomputable def nextSend (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) : Option
      (ViewValue × Option ViewProof) :=
  if st.extra.send.isSome then
    st.extra.send
  else if HonestSendTransitionOk st tr then
    match tr.base with
    | .local_ _ ctx _ =>
      let ctrl := ctx.interrupt ()
      match ctrl with
      | .send _ val proof _ => some (val, some proof)
      | _ =>
        st.extra.send
    | .global _ =>
      st.extra.send
  else if MaliciousSendTransitionOk pcall crypto st tr then
    match tr.base, EnumeratedNetwork.transitionEvent crypto tr.base with
    | .local_ dest ctx _, .message msg sigs =>
      let pproof := pcall.pproof ctx.unseal_ st.extra.priv dest msg sigs
      some ((ctx.unseal_ pproof.get! ()).get!.1, none)
    | _, _ =>
      st.extra.send
  else
    st.extra.send

def PerturbProtocolStable
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx _ =>
    (¬ LeaderOk st ∨ st.extra.send.isSome ∨
      (match ctx.interrupt () with | .send _ _ _ _ => True | _ => False))
  | .global _ => False

def CheckPrepareCertificateMonotonicAt (certx : Private → ValueCertificate →
        Option ViewValue) (priv : Private) (priv' : Private)
    (cert : ValueCertificate) : Prop :=
  (certx priv cert).isSome → certx priv cert = certx priv' cert

def CheckPrepareCertificateMonotonic (certx : Private → ValueCertificate →
        Option ViewValue) (priv : Private) (priv' : Private) : Prop :=
  ∀ cert, CheckPrepareCertificateMonotonicAt certx priv priv' cert

def EntryStepped (pcall : PrivateCall Private) (extra : ExtraState Private)
    (tr : EnumeratedNetwork.Transition EphemeralLogAPI.Context Nonce) : Prop :=
  match tr with
  | .local_ _ _ l =>
    (match l with | .interrupt => True | _ => False) ∨
    (match l with | .timeout _ => True | _ => False) ∨
    (match l with
      | .message _ _ msg _ => pcall.msgentry msg = some extra.params.entry
      | _ => False)
  | .global _ => False

def NodeCommittedAt (nodes : List (Option Node)) (id : NodeID) : Prop :=
  ∀ node, HonestNode nodes id node → node.ccert.isSome

def AllNodesCommitted (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, NodeCommittedAt nodes id

def ValidAcquireDeadline (deadline' : Option Time) (time : Time)
    (delay : Time) : Prop :=
  deadline'.isSome ∧
  time ≤ deadline'.get! + 1 ∧
  deadline'.get! ≤ time + delay + delay + delay + delay + delay + 6

noncomputable def nextDeadline (deadline : Option Time)
    (deadline' : Option Time) (stable : Bool) (time : Time)
    (delay : Time) (delivered' : Bool) (pstable' : Bool)
    (dsend : Option ViewValue) (newsend : Bool) : Option Time :=
  if delivered' then
    none
  else if dsend.isSome ∧ deadline.isSome ∧ pstable' then
    let time' :=
      if deadline'.isSome ∧ time ≤ deadline'.get! ∧
        deadline'.get! ≤ deadline.get! then
        deadline'.get!
      else deadline.get!
    some time'
  else if stable ∧ pstable' ∧ newsend then
    let time' :=
        if ValidAcquireDeadline deadline' time
        delay then deadline'.get! else time
    some time'
  else if dsend.isNone ∧ ¬ newsend then
    none
  else if deadline'.isSome then
    let time0 :=
        if ValidAcquireDeadline deadline' time
        delay then deadline'.get! else time
    if deadline.isSome ∧ deadline.get! < time0 then deadline else some time0
  else
    deadline'

def nextValueCommit (pcall : PrivateCall Private)
    (unseal_ : EphemeralLogAPI.UnsealQ) (priv : Private) (dest : NodeID)
    (evt : Event) (node : Node) : Option ViewValue × Option SeqNum :=
  match evt with
  | .message msg sigs =>
    let res := pcall.commit unseal_ priv dest msg sigs
    if res.isSome ∧ res.get!.2.2.isSome ∧
        (node.vcommit.isNone ∨ res.get!.1 < node.ventry.get!)
    then (some res.get!.2.2, some res.get!.1)
    else (node.vcommit, node.ventry)
  | _ => (node.vcommit, node.ventry)

noncomputable def nextNodeLocal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest ctx _ =>
        { node with
          vproof :=
            if node.vproof.isSome then node.vproof
            else if tr.abs.vproof.isSome ∧
                (ctx.unseal_ tr.abs.vproof.get! ()).isSome then
              some (tr.abs.vproof.get!,
                (ctx.unseal_ tr.abs.vproof.get! ()).get!.1,
                (ctx.unseal_ tr.abs.vproof.get! ()).get!.2)
            else node.vproof,
          pcert := if tr.abs.nprepare.isSome ∧
                      pcall.certx st.extra.priv tr.abs.nprepare.get!.1 =
                        some tr.abs.nprepare.get!.2
                   then tr.abs.nprepare else node.pcert,
          ccert :=
            let evt := EnumeratedNetwork.transitionEvent crypto tr.base
            if node.ccert.isSome then node.ccert
            else if CommitReceiveTransitionOk codec pcall
                ctx.unseal_ st.extra node dest evt
            then some st.extra.send.get!.1
            else none,
          vcommit := (nextValueCommit pcall ctx.unseal_ st.extra.priv dest
            (EnumeratedNetwork.transitionEvent crypto tr.base) node).1,
          ventry := (nextValueCommit pcall ctx.unseal_ st.extra.priv dest
            (EnumeratedNetwork.transitionEvent crypto tr.base) node).2 }
  | .global _ =>
    node

def DeliveredAfter (pcall : PrivateCall Private)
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
  let send :=
    if st.extra.send.isSome ∧ st.extra.send.get!.2.isSome then some
                                                                st.extra.send.get!.1
    else none
  if LeaderOk st then send else none

noncomputable def nextCommitDeadline (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (pstable' : Bool) :
    Option Time :=
  nextDeadline st.extra.deadline tr.abs.deadline st.stable st.time st.delay
    (decide (DeliveredAfter pcall crypto codec st tr)) pstable'
      (deliverySend st)
    (decide (HonestSendTransitionOk st tr))

noncomputable def nextExtra (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  let send := nextSend pcall crypto st tr

  let sentry :=
    if send.isSome then some st.extra.params.entry else none

  let pstable : Bool :=
    match tr.base with
    | .local_ _ ctx _ =>
      if st.extra.pstable ∧ ¬ ctx.checkTimedOut () then
        st.stable || !decide (PerturbProtocolStable st tr) || tr.abs.pstable
      else
        tr.abs.pstable
    | .global _ => st.extra.pstable

  let evalues :=
    match tr.base with
    | .local_ _ ctx _ =>
      st.extra.evalues ∪
        {p : ViewValue × ViewProof |
          p ∈ tr.abs.evalues ∧ ValidContextValueAt p ctx.unseal_}
    | .global _ => st.extra.evalues

  { st.extra with
    priv := if CheckPrepareCertificateMonotonic pcall.certx
            st.extra.priv tr.abs.priv
            then tr.abs.priv else st.extra.priv,
    send := send,
    sentry := sentry,
    evalues := evalues,
    pstable := pstable,
    deadline :=
      match tr.base with
      | .global _ => st.extra.deadline
      | .local_ _ _ _ =>
        if ¬ EntryStepped pcall st.extra tr.base then st.extra.deadline
        else nextCommitDeadline pcall crypto codec st tr pstable }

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
  | .local_ dest _ _ =>
    if id = dest then
      nextNodeLocal pcall crypto codec st tr id node
    else
      node
  | .global _ => node

def CheckPrepareCertificateLocalizes (priv : Private)
    (check : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (certx : Private → ValueCertificate → Option ViewValue) : Prop :=
  ∀ cert, check cert () = certx priv cert

def CheckPrepareCertificateCurrentView (certx : Private → ValueCertificate →
        Option ViewValue) (priv : Private) (view : View) : Prop :=
  ∀ cert, (certx priv cert).isSome → cert.view = view

def CheckPrepareCertificateSecureAtEntry (certx : Private → ValueCertificate →
        Option ViewValue) (entryx : Private → ValueCertificate →
      Option SeqNum) (extra : ExtraState Private) : Prop :=
  ∀ cert, (certx extra.priv cert).isSome ∧ extra.sentry.isSome ∧
    entryx extra.priv cert = some extra.sentry.get!
    → extra.send.isSome ∧ certx extra.priv cert = some extra.send.get!.1

def CheckPrepareCertificateSecureInValues (certx : Private → ValueCertificate →
        Option ViewValue) (extra : ExtraState Private) : Prop :=
  ∀ cert, (certx extra.priv cert).isSome
    → ∃ pf : ViewProof, ((certx extra.priv cert).get!, pf) ∈ extra.evalues

def SendValueInValues (extra : ExtraState Private) : Prop :=
  (extra.send.isSome
    → ∃ pf : ViewProof, (extra.send.get!.1, pf) ∈ extra.evalues) ∧
  (extra.send.isSome ∧ extra.send.get!.2.isSome
    → (extra.send.get!.1, extra.send.get!.2.get!) ∈ extra.evalues)

def CheckPrepareCertificateCorrectAtEntry (certx : Private → ValueCertificate →
        Option ViewValue) (entryx : Private → ValueCertificate →
      Option SeqNum) (st : State Private) : Prop :=
  ∀ id node, HonestNode st.nodes id node → node.pcert.isSome →
      st.extra.sentry.isSome ∧
      entryx st.extra.priv node.pcert.get!.1 = st.extra.sentry
      → certx st.extra.priv node.pcert.get!.1 = some node.pcert.get!.2

def NowCommitOk (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (extra : ExtraState Private) (id : NodeID) (evt : Event)
    (nowCommit : EphemeralLogAPI.UnsealQ → Option (SeqNum × ViewValue)) :
        Prop :=
  ∀ unseal_ : EphemeralLogAPI.UnsealQ,
    ((nowCommit unseal_).isSome
      → match evt with
        | .message msg sigs =>
          let res := pcall.commit unseal_ extra.priv id msg sigs
          res.isSome ∧
          res.get!.1 = (nowCommit unseal_).get!.1 ∧
          res.get!.2.2 = (nowCommit unseal_).get!.2 ∧
          (∃ pf : ViewProof, ((nowCommit unseal_).get!.2, pf) ∈ extra.evalues)
        | _ => False) ∧
    (match evt with
      | .message msg sigs =>
        (pcall.commit unseal_ extra.priv id msg sigs).isSome
        → let res := pcall.commit unseal_ extra.priv id msg sigs
          nowCommit unseal_ = some (res.get!.1, res.get!.2.2)
      | _ => True)

def UnsealEquivalenceAt (unseal_ : EphemeralLogAPI.UnsealQ)
    (unseal' : EphemeralLogAPI.UnsealQ) (pay : ViewProof) : Prop :=
  unseal_ pay () = unseal' pay ()

def UnsealEquivalence (unseal_ : EphemeralLogAPI.UnsealQ)
    (unseal' : EphemeralLogAPI.UnsealQ) : Prop :=
  ∀ pay, UnsealEquivalenceAt unseal_ unseal' pay

def PrivateCallCommitDecodes
    (commit : EphemeralLogAPI.UnsealQ → Private → NodeID →
      Runtime.Message → List Signature → Option (SeqNum × ValueCertificate ×
          ViewValue)) (codec : Codec.Bytes Message) : Prop :=
  ∀ unseal_ priv id msg sigs,
    (commit unseal_ priv id msg sigs).isSome → (codec.dec msg).isSome

def PrivateCallCommitEquivalence
    (commit : EphemeralLogAPI.UnsealQ → Private → NodeID →
      Runtime.Message → List Signature → Option (SeqNum × ValueCertificate ×
          ViewValue)) : Prop :=
  ∀ unseal_ unseal' priv id msg sigs, UnsealEquivalence unseal_ unseal'
    → commit unseal_ priv id msg sigs = commit unseal' priv id msg sigs

def PrivateCallViewProofEquivalence
    (vproof : EphemeralLogAPI.UnsealQ → Private → NodeID → Runtime.Message →
      List Signature → Option ViewProof) : Prop :=
  ∀ unseal_ unseal' priv id msg sigs, UnsealEquivalence unseal_ unseal'
    → vproof unseal_ priv id msg sigs = vproof unseal' priv id msg sigs

def NowEnterViewOk (codec : Codec.Bytes Message) (evt : Event)
    (nowEnterView : EphemeralLogAPI.UnsealQ → Future →
      Option (SeqNum × ViewProof × ViewValue ×
          Option ValueCertificate)) : Prop :=
  ∀ unseal_ ok, (nowEnterView unseal_ ok).isSome
    → match evt with
      | .message msg _ =>
        (codec.dec msg).isSome ∧
        (let res := (nowEnterView unseal_ ok).get!
         unseal_ res.2.1 () = some (res.2.2.1, res.2.2.2))
      | _ => False

def GetPrepareCertificateIsNodes (st : State Private) (id : NodeID)
    (getPrepareCertificate : ViewChangeVoteAPI.GetPrepareCertificateQ) : Prop :=
  ∀ node, HonestNode st.nodes id node → getPrepareCertificate ()
      = node.pcert

def HeldCommitInValues (extra : ExtraState Private) (node : Node) : Prop :=
  node.vcommit.isSome → node.vcommit.get!.isSome ∧
    ∃ pf : ViewProof, (node.vcommit.get!, pf) ∈ extra.evalues

def QueryValid (pcall : PrivateCall Private) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : EphemeralLogAPI.Query) : Prop :=
  CheckPrepareCertificateLocalizes st.extra.priv query.checkPrepareCertificate
    pcall.certx ∧
  CheckPrepareCertificateCurrentView pcall.certx st.extra.priv
    st.extra.params.view ∧
  CheckPrepareCertificateSecureAtEntry pcall.certx pcall.entryx st.extra ∧
  CheckPrepareCertificateSecureInValues pcall.certx st.extra ∧
  SendValueInValues st.extra ∧
  CheckPrepareCertificateCorrectAtEntry pcall.certx pcall.entryx st ∧
  GetPrepareCertificateIsNodes st id query.getPrepareCertificate ∧
  PrivateCallCommitEquivalence pcall.commit ∧
  PrivateCallCommitDecodes pcall.commit codec ∧
  PrivateCallViewProofEquivalence pcall.vproof ∧
  ((∃ node : Node, HonestNode st.nodes id node) →
    NowEnterViewOk codec evt query.nowEnterView) ∧
  ((∃ node : Node, HonestNode st.nodes id node) →
    NowCommitOk codec pcall st.extra id evt query.nowCommit) ∧
  (∀ node, HonestNode st.nodes id node → HeldCommitInValues st.extra node) ∧
  (∀ node, HonestNode st.nodes id node → node.ccert.isNone →
    query.nextUnused () = st.extra.params.entry)

def CheckViewProofEquivalenceAt (check : ViewChangeVoteAPI.CheckViewProofQ)
    (check' : ViewChangeVoteAPI.CheckViewProofQ) (pf : ViewProof) : Prop :=
  check pf () = check' pf ()

def CheckViewProofEquivalence (check : ViewChangeVoteAPI.CheckViewProofQ)
    (check' : ViewChangeVoteAPI.CheckViewProofQ) : Prop :=
  ∀ pf, CheckViewProofEquivalenceAt check check' pf

def FutureEquivalence (ok : Future) (ok' : Future) : Prop :=
  ok () = ok' ()

def NowCommitEquivalence (qy : EphemeralLogAPI.Query)
    (qy' : EphemeralLogAPI.Query) : Prop :=
  ∀ unseal_ unseal', UnsealEquivalence unseal_ unseal' →
      qy.nowCommit unseal_ = qy'.nowCommit unseal'

def NowEnterViewEquivalence (qy : EphemeralLogAPI.Query)
    (qy' : EphemeralLogAPI.Query) : Prop :=
  ∀ unseal_ unseal' ok ok',
    UnsealEquivalence unseal_ unseal' ∧ FutureEquivalence ok ok'
    → qy.nowEnterView unseal_ ok = qy'.nowEnterView unseal' ok'

def QueryEquivalence (qy : EphemeralLogAPI.Query)
    (qy' : EphemeralLogAPI.Query) : Prop :=
  (qy.nextUnused () = qy'.nextUnused ()) ∧
  (qy.getPrepareCertificate () = qy'.getPrepareCertificate ()) ∧
  (∀ cert, qy.checkPrepareCertificate cert () =
      qy'.checkPrepareCertificate cert ()) ∧
  NowCommitEquivalence qy qy' ∧
  NowEnterViewEquivalence qy qy'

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

end AbstractEphemeralLog
