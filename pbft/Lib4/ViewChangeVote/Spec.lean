import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.ViewChangeVoteAPI
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractViewChangeVote

variable {Private T CNode Message Nonce Prefix : Type}

abbrev Parameters := ViewChangeVoteAPI.PublicParameters

structure Node where
  vproof : Option (ViewProof × ViewValue × Option ValueCertificate)
  send : Option (Option (ValueCertificate × ViewValue))
  recv : Bool
  start : Time
  time : Time
  deriving DecidableEq, Repr, Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  pcerts : Finset (ValueCertificate × ViewValue)
  pstable : Bool
  deadline : Option Time

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

def NodeTickOk (nodes : List (Option Node)) (time : Time)
    (delay : Time) (id : NodeID) : Prop :=
  ∀ node, HonestNode nodes id node → time ≤ node.time + delay

def NodesTickOk (nodes : List (Option Node)) (time : Time)
    (delay : Time) : Prop :=
  ∀ id : NodeID, NodeTickOk nodes time delay id

def TickOkHelper (nodes : List (Option Node)) (deadline : Option Time)
    (time : Time) (delay : Time) (stable : Bool) : Prop :=
  (deadline.isSome → time ≤ deadline.get!) ∧
  (stable → NodesTickOk nodes time delay)

def TickOk (st : State Private) : Prop :=
  TickOkHelper st.nodes st.extra.deadline st.time st.delay st.stable

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → ¬ node.recv ∧
    node.send.isNone ∧
    node.vproof.isNone ∧
    node.start = 0 ∧
    node.time = 0

def ExistsHonest (nodes : List (Option Node)) : Prop :=
  ∃ (id : Nat) (node : Node), HonestNode nodes id node

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

def nodesSent (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && nodes[i].get!.send.isSome)

def ExistsSent (nodes : List (Option Node)) : Prop :=
  Partition.count (nodesSent nodes) > 0

def MajoritySent (nodes : List (Option Node)) : Prop :=
  Quorum.majority (Partition.count (seqHonest nodes))
    (Partition.count (nodesSent nodes))

structure Vote where
  src : NodeID
  pcert : Option ValueCertificate
  raw : Runtime.Message
  proof : ViewProof
  deriving DecidableEq, Repr, Inhabited

structure PrivateCall (Private : Type) where
  Authentic : Runtime.Message → Option ValueCertificate → Prop

  vote : Runtime.Message → List Signature → Option Vote

  voteNewCertificate : ViewChangeVoteAPI.CheckPrepareCertificateQ → Private →
    NodeID → NodeID → Runtime.Message → List Signature →
    Option ViewValue

  vcertx : Private → (ValueCertificate → Option ViewValue) → ViewProof →
    Option (Option ValueCertificate)

  Pcert' : Private → NodeID → Runtime.Message → List Signature →
    ViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewChangeVoteAPI.CheckViewProofQ → Prop

def InitPrivateCall
    (pcall : Codec.Bytes Message → PrivateCall Private) (st : State Private) :
      Prop :=
  ∀ codec pcertx vproof,
    ((pcall codec).vcertx st.extra.priv pcertx vproof).isNone

def CheckEarlierPrepareCertificateMonotonicAt (pcertx : ValueCertificate →
        Option ViewValue) (pcertx' : ValueCertificate → Option ViewValue)
    (pcert : ValueCertificate) : Prop :=
  (pcertx pcert).isSome → pcertx' pcert = pcertx pcert

def CheckEarlierPrepareCertificateMonotonic (pcertx : ValueCertificate →
        Option ViewValue) (pcertx' : ValueCertificate →
        Option ViewValue) : Prop :=
  ∀ pcert, CheckEarlierPrepareCertificateMonotonicAt pcertx pcertx' pcert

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
  ∀ epcertx epcertx' priv vproof,
    CheckEarlierPrepareCertificateMonotonic epcertx epcertx' →
    PrivateViewProofCheckMonotonicAt vcertx epcertx epcertx' priv vproof

def InitCheckMonotonic
    (pcall : Codec.Bytes Message → PrivateCall Private) : Prop :=
  ∀ codec, PrivateViewProofCheckMonotonic (pcall codec).vcertx

def Init (pcall : Codec.Bytes Message → PrivateCall Private)
    (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  ExistsHonest st.nodes ∧
  (st.extra.pcerts = ∅) ∧
  st.extra.pstable ∧
  st.extra.deadline.isNone ∧
  InitPrivateCall pcall st ∧
  InitCheckMonotonic pcall

def duration (st : State Private) : NodeID :=
  ProtocolDefinitions.duration st.extra.params.duration0 st.nodes.length
    st.extra.params.view

structure ExtraTransition (Private : Type) where
  priv : Private
  nsuperminority : Bool
  pstable : Bool
  deadline : Option Time

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition ViewChangeVoteAPI.Context Nonce
    (ExtraTransition Private)

def ValidContextAt (node : Node)
    (ccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : ViewChangeVoteAPI.CheckViewProofQ) : Prop :=
  (node.vproof.isSome → pfcheck node.vproof.get!.1 ()) ∧
  (node.send.isSome ∧ node.send.get!.isSome →
    ccheck node.send.get!.get!.1 () = some node.send.get!.get!.2)

def ValidContext (nodes : List (Option Node))
    (ccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : ViewChangeVoteAPI.CheckViewProofQ) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode nodes id node →
    ValidContextAt node ccheck pfcheck

def ValidAcquireDeadline (time : Time) (delay : Time)
    (tr : ExtraTransition Private) : Prop :=
  let msgT := (delay + 1)
  tr.deadline.isSome ∧
  time ≤ tr.deadline.get! ∧
  tr.deadline.get! ≤ time + msgT + msgT

noncomputable def nextDeadline (stable : Bool) (pstable' : Bool)
    (time : Time) (delay : Time)
    (duration : Time) (deadline : Option Time) (maj : Bool)
    (maj' : Bool) (delivered' : Bool) (tr : ExtraTransition Private) :
    Option Time :=
  let newmaj := !maj && maj'
  if delivered' then
    none
  else if stable && pstable' && maj && deadline.isSome then
    let deadline' :=
      if tr.deadline.isSome ∧ time ≤ tr.deadline.get! ∧
        tr.deadline.get! ≤ deadline.get! then
        tr.deadline.get!
      else deadline.get!
    some deadline'
  else if stable && pstable' && newmaj then
    let time' :=
        if ValidAcquireDeadline time delay tr then tr.deadline.get! else time
    some time'
  else if !maj' then
    none
  else if tr.deadline.isSome then
    let time' :=
      if ValidAcquireDeadline time delay tr then tr.deadline.get!
      else if deadline.isSome then deadline.get! else time
    let deadline' :=
      if deadline.isSome ∧ deadline.get! < time' then deadline
      else some time'
    deadline'
  else
    tr.deadline

def AllDelivered (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → node.recv

structure Summary where
  esent : Bool
  msent : Bool
  delivered : Bool
  deriving DecidableEq, Repr, Inhabited

structure StateProxy (Private : Type) where
  extra : ExtraState Private
  node : Node
  snode : Option Node
  stable : Bool
  delay : Time
  time : Time
  size : NodeID
  xz : Summary

noncomputable def updatePrepareCertificates (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : StateProxy Private)
    (tr : Transition Private Nonce) : Finset (ValueCertificate × ViewValue) :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let pcerts := st.extra.pcerts
  match tr.base, evt with
  | .local_ dest ctx _, .message msg sigs =>
    let ovote := pcall.vote msg sigs
    if ovote.isSome ∧ ovote.get!.pcert.isSome ∧
        pcall.Pcert' st.extra.priv dest msg sigs ctx.checkPrepareCertificate
          ctx.checkViewProof then
      let pcert := ovote.get!.pcert.get!
      let oval := ctx.checkPrepareCertificate pcert ()
      if oval.isSome then
        pcerts ∪ {(pcert, oval.get!)}
      else
        pcerts
    else
      pcerts
  | _, _ => pcerts

def CheckCertificateMonotonicAt (vcertx : Private → (ValueCertificate →
      Option ViewValue) → ViewProof → Option (Option ValueCertificate))
    (priv : Private) (priv' : Private) (pcertx : ValueCertificate →
        Option ViewValue) (vproof : ViewProof) : Prop :=
  (vcertx priv pcertx vproof).isSome → vcertx priv pcertx vproof =
    vcertx priv' pcertx vproof

def CheckCertificateMonotonic (vcertx : Private → (ValueCertificate →
      Option ViewValue) → ViewProof → Option (Option ValueCertificate))
    (priv : Private) (priv' : Private) : Prop :=
  ∀ pcertx vproof, CheckCertificateMonotonicAt vcertx priv priv' pcertx vproof

def TimeoutOk (node : Node) (time : Time)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ _ (.timeout ltime) =>
    node.time < ltime ∧
    ltime ≤ time
  | _ => False

def NodeFirstSendOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  let duration := ProtocolDefinitions.duration st.extra.params.duration0 st.size
    st.extra.params.view
  TimeoutOk st.node st.time tr ∧
  match tr.base with
  | .local_ _ _ (.timeout ltime) =>
    let time := if ltime > st.node.time then ltime else st.node.time
    let start := if st.node.vproof.isNone then time else st.node.start
    st.node.send.isNone ∧
    start + duration < time ∧
    st.node.vproof.isSome
  | _ => False

def MessageEnterOk (vv : PrivateCall Private) (node : Node)
    (snode : Option Node) (vote : Vote)
    (checkViewProof : ViewChangeVoteAPI.CheckViewProofQ) : Prop :=
  (node.vproof.isNone → checkViewProof vote.proof ()) ∧
  (snode.isSome → snode.get!.send.isSome ∧ vv.Authentic vote.raw vote.pcert ∧
    vote.pcert.isSome = snode.get!.send.get!.isSome ∧
    (vote.pcert.isSome → vote.pcert.get! = snode.get!.send.get!.get!.1))

def MessageOk (vv : PrivateCall Private) (node : Node) (snode : Option Node)
    (vote : Vote)
    (checkPrepareCertificate : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (checkViewProof : ViewChangeVoteAPI.CheckViewProofQ) : Prop :=
  MessageEnterOk vv node snode vote checkViewProof ∧
  (vote.pcert.isSome → (checkPrepareCertificate vote.pcert.get! ()).isSome)

def NodeEarlySendOk (vv : PrivateCall Private)
    (vote : Vote)
    (st : StateProxy Private) (tr : Transition Private Nonce) : Prop :=
  let _duration :=
    ProtocolDefinitions.duration st.extra.params.duration0 st.size
    st.extra.params.view
  match tr.base with
  | .local_ _ ctx _ =>
    MessageOk vv st.node st.snode vote ctx.checkPrepareCertificate
        ctx.checkViewProof ∧
    (let _pcert0 := ctx.getPrepareCertificate ()
     st.node.send.isNone ∧
     st.xz.esent ∧
     tr.abs.nsuperminority)
  | _ => False

def PerturbProtocolStable (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (tr : Transition Private Nonce) : Prop :=
  (NodeFirstSendOk st tr) ∨
  (let evt := EnumeratedNetwork.transitionEvent crypto tr.base
   match tr.base, evt with
   | .local_ _ _ (.message _ _ lmsg _), .message emsg sigs =>
     (vv.vote lmsg sigs).isSome ∧
     (codec.dec emsg).isSome ∧
     (let vote := vv.vote lmsg sigs
      vote.get!.src < st.size ∧
      NodeEarlySendOk vv vote.get! st tr)
   | _, _ => False)

noncomputable def nextExtra (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (xz' : Summary) (tr : Transition Private Nonce) :
    ExtraState Private :=
  let duration := ProtocolDefinitions.duration st.extra.params.duration0 st.size
    st.extra.params.view

  let maj := st.xz.msent
  let maj' := xz'.msent
  let perturb := decide (PerturbProtocolStable pcall crypto codec st tr)
  let pstable := (st.extra.pstable && (st.stable || !perturb)) || tr.abs.pstable
  let deadline := nextDeadline st.stable pstable st.time st.delay duration
    st.extra.deadline maj maj' xz'.delivered tr.abs
  let priv :=
      if CheckCertificateMonotonic pcall.vcertx st.extra.priv tr.abs.priv then
    tr.abs.priv else st.extra.priv

  { st.extra with
    priv := priv,
    pcerts := updatePrepareCertificates pcall crypto st tr,
    deadline := deadline,
    pstable := pstable }

def InterruptWakeOk (node : Node) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    (match l with | .interrupt => True | _ => False) ∧
    node.vproof.isNone ∧
    (match ctx.interrupt () with | .wake _ _ _ => True | _ => False)
  | _ => False

def MessageReceiveOk (vv : PrivateCall Private) (codec : Codec.Bytes Message)
    (size : NodeID) (msent : Bool) (priv : Private)
    (node : Node) (snode : Option Node) (id : NodeID)
    (evt : Event) (ccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : ViewChangeVoteAPI.CheckViewProofQ) : Prop :=
  match evt with
  | .message msg sigs =>
    (codec.dec msg).isSome ∧
    (vv.vote msg sigs).isSome ∧
    (vv.vote msg sigs).get!.src < size ∧
    (let vote := (vv.vote msg sigs).get!
     msent ∧
     MessageOk vv node snode vote ccheck pfcheck ∧
     ¬ node.recv ∧
     (vv.voteNewCertificate ccheck priv id vote.src vote.raw sigs).isSome)
  | _ => False

noncomputable def summarize (nodes : List (Option Node)) : Summary :=
  { esent := decide (ExistsSent nodes), msent := decide (MajoritySent nodes),
    delivered := decide (AllDelivered nodes) }

noncomputable def proxy (pcall : PrivateCall Private) (st : State Private)
    (evt : Event) (node : Node) : StateProxy Private :=
  let src := match evt with
    | .message msg sigs =>
      if (pcall.vote msg sigs).isSome then (pcall.vote msg sigs).get!.src else 0
    | _ => 0
  let snode := if src < st.nodes.length then st.nodes[src]! else none
  { extra := st.extra, node := node, snode := snode,
    stable := st.stable, delay := st.delay, time := st.time, size :=
      st.nodes.length,
    xz := summarize st.nodes }

noncomputable def nextNodeLocal (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (tr : Transition Private Nonce) : Node :=
  let node := st.node
  if InterruptWakeOk node tr then
    match tr.base with
    | .local_ _ ctx _ =>
      let ctrl := ctx.interrupt ()
      match ctrl with
      | .wake proof val ocert =>
        { node with start := node.time, vproof := some (proof, val, ocert) }
      | _ => node
    | _ => node
  else if TimeoutOk node st.time tr then
    match tr.base with
    | .local_ _ ctx (.timeout ltime) =>
      let time := if ltime > node.time then ltime else node.time

      if NodeFirstSendOk st tr then
        let pcert0 := ctx.getPrepareCertificate ()
        let vpcert := if node.vproof.get!.2.2.isSome then
          some (node.vproof.get!.2.2.get!, node.vproof.get!.2.1) else none
        let pcert := some (if pcert0.isSome then pcert0 else vpcert)
        { node with time := time, send := pcert }
      else
        { node with time := time }
    | _ => node

  else
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    match tr.base, evt with
    | .local_ dest ctx (.message _ _ lmsg _), .message emsg sigs =>
      let vote := vv.vote lmsg sigs
      if vote.isSome ∧ vote.get!.src < st.size ∧ (codec.dec emsg).isSome ∧
          MessageEnterOk vv node st.snode vote.get! ctx.checkViewProof then
        let ctrl := ctx.interrupt ()
        let vseal : ViewValue × Option ValueCertificate :=
          match ctrl with
          | .wake _ val ocert => (val, ocert)
          | _ => (none, none)
        let vproof := if node.vproof.isSome then node.vproof else
          some (vote.get!.proof, vseal.1, vseal.2)

        let start := if node.vproof.isNone then node.time else node.start

        if MessageOk vv node st.snode vote.get! ctx.checkPrepareCertificate
            ctx.checkViewProof then
          let pcert0' := ctx.getPrepareCertificate ()
          let vpcert := if vproof.get!.2.2.isSome then
            some (vproof.get!.2.2.get!, vproof.get!.2.1) else none
          let pcert0 := if pcert0'.isSome then pcert0' else vpcert
          let pcert :=
              if NodeEarlySendOk vv vote.get! st
              tr then some pcert0 else node.send

          let recv :=
            node.recv || decide (MessageReceiveOk vv codec st.size st.xz.msent
            st.extra.priv node st.snode dest evt ctx.checkPrepareCertificate
              ctx.checkViewProof)
          { node with start := start, vproof := vproof, send :=
                       pcert, recv := recv }
        else
          { node with start := start, vproof := vproof }
      else
        node
    | _, _ =>
      node

noncomputable def nextNodes (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : List (Option Node) :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun node =>
      st.nodes.set dest (some (nextNodeLocal pcall crypto codec
        (proxy pcall st evt node)
        tr))) st.nodes
  | _ => st.nodes

noncomputable def nextBaseHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun node =>
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let nodes := nextNodes pcall crypto codec st tr
      nextExtra pcall crypto codec (proxy pcall st evt node)
        (summarize nodes) tr) st.extra

inductive Task where
  | sendF (dest : NodeID)
  | receiveF (dest : NodeID)
  deriving DecidableEq, Repr, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig ViewChangeVoteAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := ViewChangeVoteAPI.Context
  Query := ViewChangeVoteAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := (·.toPublicParameters)
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  nextBaseHelper pcall crypto codec st tr

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if id = dest then
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      nextNodeLocal pcall crypto codec (proxy pcall st evt node) tr
    else
      node
  | _ => node

def ExistsStarted (nodes : List (Option Node)) : Prop :=
  ∃ (id : NodeID) (node : Node), HonestNode nodes id node ∧ node.vproof.isSome

noncomputable def FairHelper (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let vote := match tr.base, evt with
    | .local_ _ _ (.message _ _ lmsg _), .message _ sigs => vv.vote lmsg sigs
    | _, _ => none
  match task with
  | .sendF tdest =>
    ((∃ node, HonestNode st.nodes tdest node ∧ node.send.isNone) ∧
     ExistsStarted st.nodes ∧
     st.stable)
    →

    (match tr.base with
     | .local_ dest _ _ =>
       dest = tdest ∧
       ∀ node, HonestNode st.nodes dest node →
        (let sp := proxy vv st evt node
         NodeFirstSendOk sp tr ∨
         (vote.isSome ∧ vote.get!.src < st.nodes.length ∧
             NodeEarlySendOk vv vote.get! sp tr))
     | _ => False)

  | .receiveF tdest =>
    ((∃ node, HonestNode st.nodes tdest node ∧ ¬ node.recv) ∧
     MajoritySent st.nodes ∧
     st.stable)
    →

    (match tr.base with
     | .local_ dest ctx l =>
       (match l with | .message _ _ _ presigs => presigs.length =
                      1 | _ => False) ∧
       dest = tdest ∧
       vote.isSome ∧
       vote.get!.src < st.nodes.length ∧
       ∀ node, HonestNode st.nodes dest node →
         MessageReceiveOk vv codec st.nodes.length
           (decide (MajoritySent st.nodes)) st.extra.priv
           node st.nodes[vote.get!.src]! dest evt ctx.checkPrepareCertificate
           ctx.checkViewProof
     | _ => False)

noncomputable def Fair (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  FairHelper pcall crypto codec task st tr

def AcceptVote (ccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : ViewChangeVoteAPI.CheckViewProofQ) (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message) (st : StateProxy Private)
    (msg : Runtime.Message) (sigs : List Signature) : Prop :=
  let ovote := pcall.vote msg sigs
  (codec.dec msg).isSome ∧
  ovote.isSome ∧
  ovote.get!.src < st.size ∧
  MessageEnterOk pcall st.node st.snode ovote.get! pfcheck

def NowEnterViewOkAt (pcall : PrivateCall Private) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (evt : Event) (nowEnterView : Option ViewProof)
    (ccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : ViewChangeVoteAPI.CheckViewProofQ) : Prop :=
  (nowEnterView.isSome = true ↔ (st.node.vproof.isNone ∧
     (match evt with
      | .message msg sigs => AcceptVote ccheck pfcheck pcall codec st msg sigs
      | _ => False))) ∧
  (nowEnterView.isSome →
    match evt with
    | .message msg sigs => nowEnterView.get! = (pcall.vote msg sigs).get!.proof
    | _ => False)

def NowEnterViewOk (pcall : PrivateCall Private) (codec : Codec.Bytes Message)
    (st : State Private) (evt : Event) (node : Node)
    (check : ViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewChangeVoteAPI.CheckViewProofQ →
      RuntimeLibrary.FutureOption ViewProof) : Prop :=
  ∀ ccheck pfcheck,
    let sp := proxy pcall st evt node
    NowEnterViewOkAt pcall codec sp evt (check ccheck pfcheck ()) ccheck pfcheck

def CheckPrepareCertificateConsistent (pcertx : ValueCertificate →
        Option ViewValue) (pcerts : Finset (ValueCertificate ×
        ViewValue)) : Prop :=
  ∀ pcert ∈ pcerts, pcertx pcert.1 = some pcert.2

def CheckPrepareCertificateLocalizes
    (check : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (certx : ValueCertificate → Option ViewValue) : Prop :=
  ∀ cert, check cert () = certx cert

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
    nodes[id].isSome && nodes[id].get!.send.isSome &&
      decide (SendFresh nodes[id].get!.send.get! pcert))

def PrepareCertificateFresh (nodes : List (Option Node))
    (pcert : Option ValueCertificate) : Prop :=
  Quorum.majority (Partition.count (seqHonest nodes))
    (Partition.count (sendFreshPartition nodes pcert))

def NowSendableMessageOkAt (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message) (nodes : List (Option Node))
    (st : StateProxy Private) (id : NodeID) (evt : Event)
    (nowSendableMessage : Option (ViewValue × Option ValueCertificate ×
        ViewProof)) (ccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : ViewChangeVoteAPI.CheckViewProofQ) (pcertx : ValueCertificate →
        Option ViewValue) : Prop :=
  (nowSendableMessage.isSome = true ↔
    MessageReceiveOk pcall codec st.size st.xz.msent st.extra.priv st.node
      st.snode id evt ccheck pfcheck) ∧
  (nowSendableMessage.isSome →
    match evt with
    | .message msg sigs =>
      let vote := (pcall.vote msg sigs).get!
      (nowSendableMessage.get!.1 =
        (pcall.voteNewCertificate ccheck st.extra.priv id vote.src
            vote.raw sigs).get!) ∧
      PrepareCertificateFresh nodes nowSendableMessage.get!.2.1 ∧
      ProtocolDefinitions.NewViewProofShape nowSendableMessage.get!.2.2 ∧
      (CheckPrepareCertificateLocalizes ccheck pcertx ∧
          CheckPrepareCertificateConsistent pcertx st.extra.pcerts →
        let pcerts :=
          if vote.pcert.isSome ∧
              pcall.Pcert' st.extra.priv id msg sigs ccheck pfcheck ∧
              (pcertx vote.pcert.get!).isSome then
            st.extra.pcerts ∪ {(vote.pcert.get!, (pcertx vote.pcert.get!).get!)}
          else st.extra.pcerts
        let pcert :=
            pcall.vcertx st.extra.priv pcertx nowSendableMessage.get!.2.2
        pcert.isSome ∧
        (nowSendableMessage.get!.2.1.isSome = pcert.get!.isSome) ∧
        (nowSendableMessage.get!.2.1.isSome →
          pcert.get!.get! = nowSendableMessage.get!.2.1.get!) ∧
        (pcert.get!.isNone → nowSendableMessage.get!.1.isNone) ∧
        (pcert.get!.isSome →
            (pcert.get!.get!, nowSendableMessage.get!.1) ∈ pcerts))
    | _ => False)

def NowSendableMessageOk (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message) (st : State Private) (id : NodeID)
    (evt : Event) (node : Node)
    (check : ViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewChangeVoteAPI.CheckViewProofQ →
      RuntimeLibrary.FutureOption (ViewValue × Option ValueCertificate ×
          ViewProof)) : Prop :=
  ∀ ccheck pfcheck pcertx,
    let sp := proxy pcall st evt node
    NowSendableMessageOkAt pcall codec st.nodes sp id evt
      (check ccheck pfcheck ()) ccheck pfcheck pcertx

def CheckViewProofLocalizes (priv : Private)
    (vcertx : Private → (ValueCertificate → Option ViewValue) → ViewProof →
      Option (Option ValueCertificate))
    (check : ViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewProof → RuntimeLibrary.FutureOption (Option (ViewValue ×
            ValueCertificate))) : Prop :=
  ∀ pcertx ccheck vproof, CheckPrepareCertificateLocalizes ccheck pcertx →
    let res := check ccheck vproof ()
    let pcert := vcertx priv pcertx vproof
    pcert.isSome = res.isSome ∧
    (pcert.isSome → (pcert.get!.isNone → res.get!.isNone) ∧ (pcert.get!.isSome →
        res.get!.isSome ∧
        res.get!.get!.2 = pcert.get!.get! ∧
        some res.get!.get!.1 = pcertx pcert.get!.get! ∧
        (pcertx pcert.get!.get!).isSome))

def CheckViewProofSecure (st : State Private)
    (vcertx : Private → (ValueCertificate → Option ViewValue) → ViewProof →
      Option (Option ValueCertificate)) : Prop :=
  ∀ vproof pcertx,
    let pcert := vcertx st.extra.priv pcertx vproof
    pcert.isSome →
    PrepareCertificateFresh st.nodes pcert.get!

def CheckReceivedMessageOk (st : State Private)
    (vcertx : Private → (ValueCertificate → Option ViewValue) → ViewProof →
      Option (Option ValueCertificate))
    (check : ViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewProof → RuntimeLibrary.FutureOption (Option (ViewValue ×
            ValueCertificate))) : Prop :=
  CheckViewProofLocalizes st.extra.priv vcertx check ∧
  CheckViewProofSecure st vcertx

def CheckViewProofEquivalenceAt (check : ViewChangeVoteAPI.CheckViewProofQ)
    (check' : ViewChangeVoteAPI.CheckViewProofQ) (pf : ViewProof) : Prop :=
  check pf () = check' pf ()

def CheckViewProofEquivalence (check : ViewChangeVoteAPI.CheckViewProofQ)
    (check' : ViewChangeVoteAPI.CheckViewProofQ) : Prop :=
  ∀ pf, CheckViewProofEquivalenceAt check check' pf

def CheckPrepareCertificateEquivalenceAt
    (check : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (check' : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pcert : ValueCertificate) : Prop :=
  check pcert () = check' pcert ()

def CheckPrepareCertificateEquivalence
    (check : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (check' : ViewChangeVoteAPI.CheckPrepareCertificateQ) : Prop :=
  ∀ pcert, CheckPrepareCertificateEquivalenceAt check check' pcert

def VoteNewCertificateEquivalent
    (voteNewCertificate : ViewChangeVoteAPI.CheckPrepareCertificateQ → Private →
      NodeID → NodeID → Runtime.Message →
        List Signature → Option ViewValue) : Prop :=
  ∀ check check' priv id src msg sigs,
    CheckPrepareCertificateEquivalence check check' →
    voteNewCertificate check priv id src msg sigs =
      voteNewCertificate check' priv id src msg sigs

def AddPrepareCertificateEquivalent
    (pcert' : Private → NodeID → Runtime.Message →
      List Signature → ViewChangeVoteAPI.CheckPrepareCertificateQ →
        ViewChangeVoteAPI.CheckViewProofQ → Prop) : Prop :=
  ∀ priv id msg sigs checkp checkp' checkv checkv',
    CheckPrepareCertificateEquivalence checkp checkp' ∧
      CheckViewProofEquivalence checkv checkv' →
    (pcert' priv id msg sigs checkp checkv ↔ pcert' priv id msg sigs
        checkp' checkv')

def QueryValidHelper (pcall : PrivateCall Private) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (qy : ViewChangeVoteAPI.Query) : Prop :=
  (qy.getView () = st.extra.params.view) ∧

  (∀ node, HonestNode st.nodes id node →
    NowEnterViewOk pcall codec st evt node qy.nowEnterView ∧
    NowSendableMessageOk pcall codec st id evt node qy.nowSendableMessage ∧
    (qy.getCertificate () = node.send) ∧
    (qy.checkTimedOut () = node.send.isSome) ∧
    (qy.checkCurrent () = node.vproof.isSome)) ∧

  CheckReceivedMessageOk st pcall.vcertx qy.checkReceivedMessage ∧
  PrivateViewProofCheckMonotonic pcall.vcertx ∧

  VoteNewCertificateEquivalent pcall.voteNewCertificate ∧
  AddPrepareCertificateEquivalent pcall.Pcert'

def QueryValid (pcall : PrivateCall Private) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : ViewChangeVoteAPI.Query) : Prop :=
  QueryValidHelper pcall codec st id evt query

def CheckEnterViewEquivalence
    (check : ViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewChangeVoteAPI.CheckViewProofQ → RuntimeLibrary.FutureOption ViewProof)
    (check' : ViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewChangeVoteAPI.CheckViewProofQ →
      RuntimeLibrary.FutureOption ViewProof) : Prop :=
  ∀ checkp checkp' checkv checkv',
    CheckPrepareCertificateEquivalence checkp checkp' ∧
      CheckViewProofEquivalence checkv checkv' →
    check checkp checkv () = check' checkp' checkv' ()

def NowSendableMessageEquivalence
    (check : ViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewChangeVoteAPI.CheckViewProofQ →
      RuntimeLibrary.FutureOption (ViewValue × Option ValueCertificate ×
          ViewProof)) (check' : ViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewChangeVoteAPI.CheckViewProofQ →
      RuntimeLibrary.FutureOption (ViewValue × Option ValueCertificate ×
          ViewProof)) : Prop :=
  ∀ checkp checkp' checkv checkv',
    CheckPrepareCertificateEquivalence checkp checkp' ∧
      CheckViewProofEquivalence checkv checkv' →
    check checkp checkv () = check' checkp' checkv' ()

def CheckReceivedMessageEquivalence
    (check : ViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewProof → RuntimeLibrary.FutureOption (Option (ViewValue ×
            ValueCertificate)))
    (check' : ViewChangeVoteAPI.CheckPrepareCertificateQ →
      ViewProof → RuntimeLibrary.FutureOption (Option (ViewValue ×
            ValueCertificate))) : Prop :=
  ∀ checkp checkp', CheckPrepareCertificateEquivalence checkp checkp' →
    ∀ pf, check checkp pf () = check' checkp' pf ()

def QueryEquivalence (qy : ViewChangeVoteAPI.Query)
    (qy' : ViewChangeVoteAPI.Query) : Prop :=
  qy.getView () = qy'.getView () ∧
  qy.checkTimedOut () = qy'.checkTimedOut () ∧
  qy.checkCurrent () = qy'.checkCurrent () ∧
  CheckEnterViewEquivalence qy.nowEnterView qy'.nowEnterView ∧
  NowSendableMessageEquivalence qy.nowSendableMessage qy'.nowSendableMessage ∧
  (qy.getCertificate () = qy'.getCertificate ()) ∧
  CheckReceivedMessageEquivalence qy.checkReceivedMessage
    qy'.checkReceivedMessage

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

abbrev Route (Private Params CNode Message Nonce Prefix : Type) :=
  ProofBuilder.Route Params CNode (ExtraState Private)
    (ExtraTransition Private) Node Message
    ViewChangeVoteAPI.Context Nonce Task Prefix

def ContextStep (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    (∃ n, HonestNode st.nodes dest n) →
      ValidContext st.nodes ctx.checkPrepareCertificate ctx.checkViewProof
  | .global _ => True

def contextStep : (sig (Codec.Bytes Message → PrivateCall Private) Private
      Message).ContextStep Nonce :=
  some fun _ _ _ => ContextStep

def Reachable (vv : Codec.Bytes Message → PrivateCall Private)
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option ViewChangeVoteAPI.Parameters))
    (rte : Route Private ViewChangeVoteAPI.Parameters CNode
        Message Nonce Prefix)
    (prog : NetworkAbstraction.Program ViewChangeVoteAPI.Parameters CNode
      Message ViewChangeVoteAPI.Context)
    (iface : ProofBuilder.Interface CNode Message ViewChangeVoteAPI.Query) :
      Prop :=
  ProofBuilder.ReducedConditions crypto addr codec params rte prog iface spec vv
    contextStep

noncomputable def proofSpec : ProofBuilder.Spec
      (sig (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractViewChangeVote
