import Lib4.Pbft3.ParamsQuorum
import Lib4H.HotStuff.HotStuffViewAPI
import Framework.Pbftaux.Spec.SpecLibrary
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractHotStuffView

variable {Private T CNode Message Nonce Prefix : Type}

abbrev Parameters := HotStuffViewAPI.PublicParameters

def leader (params : Parameters) (size : NodeID) : NodeID :=
  ProtocolDefinitions.leader (leader0 := params.leader0) (size := size)
    (view := params.view)

structure Node where
  start : Time
  time : Time
  eproof : Option ViewProof
  vproof : Option (ViewProof × ViewValue × Option ValueCertificate)
  pvote : Option (ViewValue × ViewProof)
  pcert : Option (ValueCertificate × ViewValue)
  pcommit : Bool
  lock : Option (ValueCertificate × ViewValue)
  cvote : Bool
  ccert : Option (ValueCertificate × ViewValue)
  vcsent : Bool
  payload : Option (ValueCertificate × ViewValue)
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
  entryreach : NodeID → Option Time

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

def NodeCommitted (nodes : List (Option Node)) (id : NodeID) : Prop :=
  ∀ node, HonestNode nodes id node →
  node.ccert.isSome = true

def AllNodesCommitted (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, NodeCommitted nodes id

def synchronizationTolerance (delay : Time) : Time :=
  delay + delay + delay + delay + 1 + 1 + 1 + 1

def delayLowerBound (delay : Time) : Time :=
  (delay + 3 * (3 * delay + 4)) + synchronizationTolerance delay + 1

def DelayOk (delay : Time) (duration : Time) : Prop :=
  delayLowerBound delay < duration

def committingTimer (delay : Time) : Time :=
  delayLowerBound delay

def NodeTickOk (st : State Private) (id : NodeID) : Prop :=
  ∀ node, HonestNode st.nodes id node →
  st.time ≤ node.time + st.delay ∧
  (st.extra.committing = true ∧ node.eproof.isSome = true ∧
      node.start + committingTimer st.delay = st.time →
    AllNodesCommitted st.nodes)

def NodesTickOk (st : State Private) : Prop :=
  ∀ id : NodeID, NodeTickOk st id

def TickOk (st : State Private) : Prop :=
  (st.extra.vdeadline.isSome = true → st.time ≤ st.extra.vdeadline.get!) ∧
  (st.stable = true → NodesTickOk st) ∧
  (∀ d t, st.extra.entryreach d = some t → st.time ≤ t)

def initNode : Node :=
  { start := 0, time := 0, eproof := none, vproof := none, pvote := none,
    pcert := none, pcommit := false, lock := none, cvote := false,
    ccert := none, vcsent := false, payload := none, nvrecv := false }

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node = initNode

def ExistsHonest (nodes : List (Option Node)) : Prop :=
  ∃ id node, HonestNode nodes id node

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

structure PrivateCall (Private : Type) where
  commit : HotStuffRoundAPI.CheckViewProofQ → Private → NodeID →
    Runtime.Message → List Signature → Option (ValueCertificate × ViewValue)
  precommit : HotStuffRoundAPI.CheckViewProofQ → Private → NodeID →
    Runtime.Message → List Signature → Option (ValueCertificate × ViewValue)
  prepare : HotStuffRoundAPI.CheckViewProofQ → Private → NodeID →
    Runtime.Message → List Signature → Option (ValueCertificate × ViewValue)
  nvrecv : HSViewChangeVoteAPI.CheckViewProofQ →
    HSViewChangeVoteAPI.CheckPrepareCertificateQ → Private → NodeID →
    Runtime.Message → List Signature → Option ViewValue
  vproof : PreprepareAPI.UnsealQ → Private → NodeID → Runtime.Message →
    List Signature → Option ViewProof
  pproof : PreprepareAPI.UnsealQ → Private → NodeID → Runtime.Message →
    List Signature → Option ViewProof
  eproof : Private → NodeID → Runtime.Message → List Signature →
    Option ViewProof
  pcertx : Private → ValueCertificate → Option ViewValue
  pccertx : Private → ValueCertificate → Option ViewValue
  ccertx : Private → ValueCertificate → Option ViewValue
  vcertx : Private → (ValueCertificate → Option ViewValue) → ViewProof →
      Option (Option ValueCertificate)
  pcert' : Private → NodeID → Runtime.Message → List Signature →
    HSViewChangeVoteAPI.CheckPrepareCertificateQ →
      HSViewChangeVoteAPI.CheckViewProofQ → Option ValueCertificate

def InitPrivateCall
    (pcall : Codec.Bytes Message → PrivateCall Private) (st : State Private) :
      Prop :=
  ∀ (codec : Codec.Bytes Message) (epcertx : ValueCertificate →
        Option ViewValue) (vproof : ViewProof),
    ((pcall codec).vcertx st.extra.priv epcertx vproof).isNone = true

def InitVcertxRefl
    (pcall : Codec.Bytes Message → PrivateCall Private) : Prop :=
  ∀ codec priv (epcertx epcertx' : ValueCertificate → Option ViewValue)
    (vproof : ViewProof),
    (∀ pcert, (epcertx pcert).isSome = true →
        epcertx' pcert = epcertx pcert) ∧
      ((pcall codec).vcertx priv epcertx vproof).isSome = true →
    (pcall codec).vcertx priv epcertx vproof =
      (pcall codec).vcertx priv epcertx' vproof

def InitPhasesAgree
    (pcall : Codec.Bytes Message → PrivateCall Private) : Prop :=
  ∀ codec priv c (v v' : ViewValue),
    (((pcall codec).pcertx priv c = some v ∧
      (pcall codec).pccertx priv c = some v') ∨
     ((pcall codec).pcertx priv c = some v ∧
      (pcall codec).ccertx priv c = some v') ∨
     ((pcall codec).pccertx priv c = some v ∧
      (pcall codec).ccertx priv c = some v')) → v = v'

def InitVcertxAnswers
    (pcall : Codec.Bytes Message → PrivateCall Private) : Prop :=
  ∀ codec priv (earlier : ValueCertificate → Option ViewValue) vproof c,
    (pcall codec).vcertx priv earlier vproof = some (some c) →
      (earlier c).isSome = true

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
  InitPrivateCall pcall st ∧
  InitVcertxRefl pcall ∧
  InitPhasesAgree pcall ∧
  InitVcertxAnswers pcall

def firstSome (a b c : Option ViewValue) : Option ViewValue :=
  match a with
  | some v => some v
  | none =>
    match b with
    | some v => some v
    | none => c

def anyCertx (pcall : PrivateCall Private) (priv : Private)
    (cert : ValueCertificate) : Option ViewValue :=
  firstSome (pcall.pcertx priv cert) (pcall.pccertx priv cert)
    (pcall.ccertx priv cert)

structure ExtraTransition (Private : Type) where
  priv : Private
  cstable : Bool
  vstable : Bool
  msend : Option ViewProof
  prepare : Option (ValueCertificate × ViewValue)
  precommit : Option (ValueCertificate × ViewValue)
  committing : Bool
  earlysend : Bool
  vproof : Option ViewProof
  eproof : Option ViewProof
  pvote : Option ViewProof
  vdeadline : Option Time
  entryreach : NodeID → Option Time

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
    (ExtraTransition Private)

def stepFailures (tr : Transition Private Nonce) : Nat :=
  match tr.base with
  | .local_ _ ctx _ => ctx.failures ()
  | .global _ => 0

def proposalEntry (pay : ViewProof) : Option ViewProof :=
  (HotStuffBlock.decodeProposal pay).map (·.entry)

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

def NotStopped (node : Node) (ctx : HotStuffViewAPI.Context) : Prop :=
  ¬ node.vcsent = true ∧ ¬ ctx.left () = true

def messageViewProof (pcall : PrivateCall Private)
    (unseal_ : PreprepareAPI.UnsealQ) (stopped : Bool) (priv : Private)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    Option ViewProof :=
  let pp : Option ViewProof :=
    match pcall.pproof unseal_ priv id msg sigs with
    | some p =>
      if (unseal_ p ()).isSome = true ∧ stopped = false then some p else none
    | none => none
  match pcall.vproof unseal_ priv id msg sigs with
  | some p => if (unseal_ p ()).isSome = true then some p else pp
  | none => pp

def CheckEntryProof (pcall : PrivateCall Private)
    (checkEntry : HSViewChangeVoteAPI.CheckViewProofQ) (priv : Private)
    (node : Node) (id : NodeID) (evt : Event) : Prop :=
  match evt with
  | .message msg sigs =>
    (node.eproof.isNone = true →
      let eproof := pcall.eproof priv id msg sigs
      eproof.isSome = true ∧ checkEntry eproof.get! () = true)
  | _ => False

def NodeTimedOut (time : Time) (delay : Time)
    (nodes : List (Option Node)) (id : NodeID) : Prop :=
  ∃ node : Node, HonestNode nodes id node ∧
  node.eproof.isSome = true ∧
  node.start + committingTimer delay < time

def NoNodesTimedOut (time : Time) (delay : Time)
    (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, ¬ NodeTimedOut time delay nodes id

def nodesCommitSends (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    if nodes[i].isSome = true ∧ nodes[i].get!.lock.isSome = true ∧
        nodes[i].get!.cvote = true
    then some nodes[i].get!.lock.get!.2
    else none)

def ComputeCommittable (nodes : List (Option Node)) : Prop :=
  let honest := Partition.count (seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesCommitSends nodes))
  ∃ node : Node, HonestNode nodes id node ∧
  node.lock.isSome = true ∧
  node.cvote = true

noncomputable def computeCommitSend (nodes : List (Option Node)) :
    Option ViewValue :=
  let honest := Partition.count (seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesCommitSends nodes))
  ifHonest nodes id
    (fun n => if n.cvote = true then n.lock.map (·.2) else none) none

def nodesPrepareSends (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    if nodes[i].isSome = true ∧ nodes[i].get!.pvote.isSome = true
    then some nodes[i].get!.pvote.get!.1
    else none)

noncomputable def computePrepareSend (nodes : List (Option Node)) :
    Option ViewValue :=
  let honest := Partition.count (seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesPrepareSends nodes))
  ifHonest nodes id (fun n => n.pvote.map (·.1)) none

def nodesPrecommitSends (nodes : List (Option Node)) :
    List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    if nodes[i].isSome = true ∧ nodes[i].get!.pcert.isSome = true ∧
        nodes[i].get!.pcommit = true
    then some nodes[i].get!.pcert.get!.2
    else none)

noncomputable def computePrecommitSend (nodes : List (Option Node)) :
    Option ViewValue :=
  let honest := Partition.count (seqHonest nodes)
  let id := SeqUtil.find
    (SpecLibrary.honestMajorities honest (nodesPrecommitSends nodes))
  ifHonest nodes id
    (fun n => if n.pcommit = true then n.pcert.map (·.2) else none) none

structure Summary where
  sync : Bool
  active : Bool
  esent : Bool
  msent : Bool
  committable : Bool
  committed : Bool
  nvdelivered : Bool
  pcsend : Option ViewValue
  psend : Option ViewValue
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
  nodes : List (Option Node)

def checkCertificate (certx : Private → ValueCertificate → Option ViewValue)
    (checkEarlierCertificate : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (view : View) (priv : Private) (pcert : ValueCertificate) :
    Option ViewValue :=
  if pcert.view = view then
    certx priv pcert
  else
    checkEarlierCertificate pcert ()

def ValidContextNodeAt (pcall : PrivateCall Private) (priv : Private)
    (node : Node) (ctx : HotStuffViewAPI.Reads) (view : View) : Prop :=
  (node.vproof.isSome = true →
    (ctx.unseal_ node.vproof.get!.1 ()).isSome = true) ∧
  (node.eproof.isSome = true → ctx.checkEntry node.eproof.get! () = true) ∧
  (node.vcsent = true ∧ node.payload.isSome = true →
    checkCertificate (anyCertx pcall) ctx.checkEarlierCertificate view priv
      node.payload.get!.1 = some node.payload.get!.2)

def ValidContextNodes (pcall : PrivateCall Private) (priv : Private)
    (nodes : List (Option Node)) (ctx : HotStuffViewAPI.Reads)
    (view : View) : Prop :=
  ∀ id node, HonestNode nodes id node →
    ValidContextNodeAt pcall priv node ctx view

def NodeSynchronizedAt (time : Time) (delay : Time)
    (nodes : List (Option Node)) (id : NodeID) : Prop :=
  ∀ node, HonestNode nodes id node →
  if node.eproof.isSome = true then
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
    (nodes : List (Option Node)) : Summary :=
  { sync := decide (NodesSynchronized time delay nodes),
    active := decide (NoNodesTimedOut time delay nodes),
    esent := decide (ExistsSent nodes),
    msent := decide (MajoritySent nodes),
    committable := decide (ComputeCommittable nodes),
    committed := decide (AllNodesCommitted nodes),
    nvdelivered := decide (AllNewViewDelivered nodes),
    pcsend := computePrecommitSend nodes,
    psend := computePrepareSend nodes }

noncomputable def proxy (st : State Private) (node : Node) :
    StateProxy Private :=
  let leader := AbstractHotStuffView.leader st.extra.params st.nodes.length
  let leaderok := decide (∃ node : Node, HonestNode st.nodes leader node)
  { extra := st.extra, stable := st.stable, delay := st.delay, time := st.time,
    size := st.nodes.length, node := node, leaderok := leaderok,
    xz := summarize st.time st.delay st.nodes, nodes := st.nodes }

def CommitReceiveTransitionOk (codec : Codec.Bytes Message)
    (pcall : PrivateCall Private) (st : StateProxy Private)
    (id : NodeID) (evt : Event) (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  match evt with
  | .message msg sigs =>
    (codec.dec msg).isSome = true ∧
    st.extra.send.isSome = true ∧
    st.xz.committable = true ∧
    (pcall.commit (HotStuffRoundAPI.checkViewProof unseal_) st.extra.priv id
        msg sigs).isSome = true ∧
    (pcall.commit (HotStuffRoundAPI.checkViewProof unseal_) st.extra.priv id
      msg sigs).get!.2 = st.extra.send.get!.1 ∧
    st.node.ccert.isNone = true ∧
    CheckViewProof pcall unseal_ st.extra.priv st.node id evt
  | _ => False

def PrecommitReceiveTransitionOk (codec : Codec.Bytes Message)
    (pcall : PrivateCall Private) (st : StateProxy Private)
    (id : NodeID) (evt : Event) (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  match evt with
  | .message msg sigs =>
    (codec.dec msg).isSome = true ∧
    st.extra.send.isSome = true ∧
    st.node.lock.isNone = true ∧
    st.xz.pcsend.isSome = true ∧
    (pcall.precommit (HotStuffRoundAPI.checkViewProof unseal_) st.extra.priv id
        msg sigs).isSome = true ∧
    (pcall.precommit (HotStuffRoundAPI.checkViewProof unseal_) st.extra.priv id
      msg sigs).get!.2 = st.xz.pcsend.get!
  | _ => False

def PrepareReceiveTransitionOk (codec : Codec.Bytes Message)
    (pcall : PrivateCall Private) (st : StateProxy Private)
    (id : NodeID) (evt : Event) (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  match evt with
  | .message msg sigs =>
    (codec.dec msg).isSome = true ∧
    st.extra.send.isSome = true ∧
    st.node.pcert.isNone = true ∧
    st.xz.psend.isSome = true ∧
    (pcall.prepare (HotStuffRoundAPI.checkViewProof unseal_) st.extra.priv id
        msg sigs).isSome = true ∧
    (pcall.prepare (HotStuffRoundAPI.checkViewProof unseal_) st.extra.priv id
      msg sigs).get!.2 = st.xz.psend.get!
  | _ => False

def NewViewReceiveTransitionOk (codec : Codec.Bytes Message)
    (pcall : PrivateCall Private) (st : StateProxy Private)
    (id : NodeID) (evt : Event) (unseal_ : PreprepareAPI.UnsealQ)
    (checkEntry : HSViewChangeVoteAPI.CheckViewProofQ)
    (eccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ) : Prop :=
  match evt with
  | .message msg sigs =>
    (codec.dec msg).isSome = true ∧
    (pcall.nvrecv checkEntry eccheck st.extra.priv id msg sigs).isSome = true ∧
    ¬ st.node.nvrecv = true ∧
    st.xz.msent = true ∧
    CheckEntryProof pcall checkEntry st.extra.priv st.node id evt ∧
    ¬ CommitReceiveTransitionOk codec pcall st id evt unseal_
  | _ => False

def VoteEntersOnStep (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : StateProxy Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base, EnumeratedNetwork.transitionEvent crypto tr.base with
  | .local_ dest ctx (.message ..), .message msg sigs =>
    st.node.eproof.isNone = true ∧
    ∃ p, pcall.eproof st.extra.priv dest msg sigs = some p ∧
      ctx.checkEntry p () = true
  | _, _ => False

def InterruptWakeTransitionOk (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx .interrupt =>
    dest < st.size ∧
    st.node.vproof.isNone = true ∧
    (match ctx.interrupt () with | .propose .. => True | _ => False)
  | .local_ dest ctx (.message ..) =>
    dest < st.size ∧
    st.node.vproof.isNone = true ∧
    VoteEntersOnStep pcall crypto st tr ∧
    (match ctx.interrupt () with | .propose .. => True | _ => False)
  | _ => False

noncomputable def nextNodeViewProof (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : StateProxy Private)
    (tr : Transition Private Nonce) :
    Option (ViewProof × ViewValue × Option ValueCertificate) :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  if st.node.vproof.isSome = true then
    st.node.vproof
  else
    match tr.base with
    | .local_ dest ctx l =>
      let unseal_ := ctx.unseal_
      if (match l with | .timeout _ => True | _ => False) then
        st.node.vproof
      else if InterruptWakeTransitionOk pcall crypto st tr then
        match ctx.interrupt () with
        | .propose val pay ocert => some (pay, val, ocert)
        | _ => st.node.vproof
      else
        match l, evt with
        | .message .., .message msg sigs =>
          match messageViewProof pcall unseal_
              (decide (¬ NotStopped st.node ctx)) st.extra.priv dest msg
              sigs with
          | some p => some (p, (unseal_ p ()).get!.1, (unseal_ p ()).get!.2)
          | none => st.node.vproof
        | _, _ => st.node.vproof
    | .global _ => st.node.vproof

noncomputable def nextNodeEntryProof (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : StateProxy Private)
    (tr : Transition Private Nonce) : Option ViewProof :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  if st.node.eproof.isSome = true then
    st.node.eproof
  else
    match tr.base with
    | .local_ _ ctx .interrupt =>
      match ctx.interrupt () with
      | .wake p => some p
      | .propose _ pay _ => proposalEntry pay
      | .noop => st.node.eproof
    | .local_ dest ctx (.message ..) =>
      match evt with
      | .message msg sigs =>
        let rentry : Option ViewProof :=
          if st.node.vproof.isNone = true then
            (messageViewProof pcall ctx.unseal_ false st.extra.priv dest msg
              sigs).bind proposalEntry
          else none
        match rentry with
        | some p => some p
        | none =>
          match pcall.eproof st.extra.priv dest msg sigs with
          | some p =>
            if ctx.checkEntry p () = true then some p else st.node.eproof
          | none => st.node.eproof
      | _ => st.node.eproof
    | _ => st.node.eproof

def TimeoutOk (_node : Node) (time : Time)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ _ (.timeout ltime) =>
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
    (view := stepFailures tr)
  TimeoutOk st.node st.time tr ∧
  (match tr.base with
   | .local_ _ ctx (.timeout ltime) =>
     let time := if ltime > st.node.time then ltime else st.node.time
     let start := if st.node.eproof.isNone = true then time else st.node.start
     ¬ ctx.left () = true ∧
     ¬ st.node.vcsent = true ∧
     start + duration < time ∧
     st.node.eproof.isSome = true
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
  CheckPrepareCertificateMonotonic pcall.pccertx priv priv' ∧
  CheckPrepareCertificateMonotonic pcall.ccertx priv priv' ∧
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
      ValidContextNodes pcall st.extra.priv st.nodes ctx.toReads
        st.extra.params.view ∧
      ValidContextExtra st.extra ctx.unseal_ ∧
      ((∀ pay, (ctx.unseal_ pay ()).isSome = true →
        (HotStuffBlock.decodeProposal pay).isSome = true) ∧
       (∀ val pay oc, ctx.interrupt () = .propose val pay oc →
        (HotStuffBlock.decodeProposal pay).isSome = true))
  | .global _ => True

def MayVoteSend (extra : ExtraState Private) (node : Node)
    (ctx : HotStuffViewAPI.Context) : Prop :=
  extra.send.isSome = true ∧ extra.send.get!.2.isSome = true ∧
    node.pvote.isNone = true ∧ node.lock.isNone = true ∧
    node.ccert.isNone = true →
    ctx.mayVote extra.send.get!.2.get! = true

def NotStoppedOk (node : Node) (ctx : HotStuffViewAPI.Context) : Prop :=
  NotStopped node ctx ∨ node.ccert.isSome = true

noncomputable def nextPrepareVote (pcall : PrivateCall Private) (evt : Event)
    (st : StateProxy Private)
    (tr : Transition Private Nonce)
    (vproof' : Option (ViewProof × ViewValue × Option ValueCertificate)) :
    Option (ViewValue × ViewProof) :=
  if st.node.pvote.isSome = true then
    st.node.pvote
  else
    match tr.base with
    | .local_ dest ctx _ =>
      if tr.abs.pvote.isSome = true ∧
          (match evt with
            | .message msg sigs =>
              pcall.pproof ctx.unseal_ st.extra.priv dest msg sigs =
                some tr.abs.pvote.get!
            | _ => False) ∧
          (ctx.unseal_ tr.abs.pvote.get! ()).isSome = true ∧
          ctx.mayVote tr.abs.pvote.get! = true ∧
          NotStopped st.node ctx ∧ vproof'.isSome = true then
        some ((ctx.unseal_ tr.abs.pvote.get! ()).get!.1, tr.abs.pvote.get!)
      else st.node.pvote
    | _ => st.node.pvote

noncomputable def nextNodeLocal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (tr : Transition Private Nonce) : Node :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let vproof := nextNodeViewProof pcall crypto st tr
  let eproof := nextNodeEntryProof pcall crypto st tr
  let start := if st.node.eproof.isNone = true ∧ eproof.isSome = true then
      st.node.time else st.node.start
  let pvote := nextPrepareVote pcall evt st tr vproof
  let priv := if NextCheckCertificateValid pcall st.extra.priv tr.abs.priv then
      tr.abs.priv else st.extra.priv
  let base : Node :=
    { st.node with start := start, vproof := vproof, eproof := eproof,
                   pvote := pvote }
  let isMsg := (match tr.base with
    | .local_ _ _ (.message ..) => True | _ => False)
  match tr.base with
  | .global _ => st.node
  | .local_ dest ctx l =>
    if CommitReceiveTransitionOk codec pcall st dest evt ctx.unseal_ then
      match evt with
      | .message msg sigs =>
        let ccert := pcall.commit (HotStuffRoundAPI.checkViewProof ctx.unseal_)
          st.extra.priv dest msg sigs
        let cert := { ccert.get!.1 with view := st.extra.params.view }
        { base with ccert := some (cert, st.extra.send.get!.1) }
      | _ => base
    else if isMsg ∧ vproof.isSome = true ∧
        PrecommitReceiveTransitionOk codec pcall st dest evt ctx.unseal_ ∧
        ¬ NewViewReceiveTransitionOk codec pcall st dest evt ctx.unseal_
          ctx.checkEntry ctx.checkEarlierCertificate then
      let rcv := match evt with
        | .message msg sigs =>
          pcall.precommit (HotStuffRoundAPI.checkViewProof ctx.unseal_)
            st.extra.priv dest msg sigs
        | _ => none
      let lock := setCertificateView rcv st.extra.params.view
      if st.node.lock.isNone = true ∧ st.extra.send.isSome = true ∧
          pcall.pccertx priv lock.get!.1 = some lock.get!.2 ∧
          pcall.pccertx st.extra.priv lock.get!.1 =
            some st.extra.send.get!.1 then
        { base with lock := lock,
                    cvote := decide (NotStopped st.node ctx) }
      else base
    else if isMsg ∧ vproof.isSome = true ∧
        PrepareReceiveTransitionOk codec pcall st dest evt ctx.unseal_ ∧
        ¬ NewViewReceiveTransitionOk codec pcall st dest evt ctx.unseal_
          ctx.checkEntry ctx.checkEarlierCertificate then
      let rcv := match evt with
        | .message msg sigs =>
          pcall.prepare (HotStuffRoundAPI.checkViewProof ctx.unseal_)
            st.extra.priv dest msg sigs
        | _ => none
      let pcert := setCertificateView rcv st.extra.params.view
      if st.node.pcert.isNone = true ∧ st.extra.send.isSome = true ∧
          pcall.pcertx priv pcert.get!.1 = some pcert.get!.2 ∧
          pcall.pcertx st.extra.priv pcert.get!.1 =
            some st.extra.send.get!.1 then
        { base with pcert := pcert,
                    pcommit := decide (NotStopped st.node ctx) }
      else base
    else if isMsg then
      let nvrecv := st.node.nvrecv ||
        decide (NewViewReceiveTransitionOk codec pcall st dest evt ctx.unseal_
          ctx.checkEntry ctx.checkEarlierCertificate)
      let early := decide (NodeEarlySendOk st tr ∧ eproof.isSome = true)
      { base with nvrecv := nvrecv,
                  vcsent := st.node.vcsent || early,
                  payload := if early then ctx.getPrepareCertificate ()
                    else st.node.payload }
    else if TimeoutOk st.node st.time tr then
      match l with
      | .timeout ltime =>
        let time := if ltime > st.node.time then ltime else st.node.time
        if NodeFirstSendOk st tr then
          { base with time := time, vcsent := true,
                      payload := ctx.getPrepareCertificate () }
        else
          { base with time := time }
      | _ => base
    else
      base

inductive Task where
  | commitF (dest : NodeID)
  | terminateF (dest : NodeID)
  | relayF (dest : NodeID)
  deriving DecidableEq, Repr, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig HotStuffViewAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := HotStuffViewAPI.Context
  Query := HotStuffViewAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := (·.toPublicParameters)
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if id = dest ∧ id < st.nodes.length then
      nextNodeLocal pcall crypto codec (proxy st node) tr
    else
      node
  | .global _ => node

def HonestSendTransitionOk (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  let leader := AbstractHotStuffView.leader st.extra.params st.size
  match tr.base with
  | .local_ dest ctx .interrupt =>
    dest = leader ∧
    st.leaderok = true ∧
    st.extra.send.isNone = true ∧
    (match ctx.interrupt () with | .propose .. => True | _ => False)
  | .local_ dest ctx (.message ..) =>
    dest = leader ∧
    st.leaderok = true ∧
    st.extra.send.isNone = true ∧
    VoteEntersOnStep pcall crypto st tr ∧
    (match ctx.interrupt () with | .propose .. => True | _ => False)
  | _ => False

def MaliciousSendTransitionOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx (.message ..) =>
    ¬ st.leaderok = true ∧
    st.extra.send.isNone = true ∧
    tr.abs.msend.isSome = true ∧
    (ctx.unseal_ tr.abs.msend.get! ()).isSome = true
  | _ => False

noncomputable def nextSend (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : StateProxy Private)
    (tr : Transition Private Nonce) : Option (ViewValue × Option ViewProof) :=
  if st.extra.send.isSome = true then
    st.extra.send
  else if HonestSendTransitionOk pcall crypto st tr then
    match tr.base with
    | .local_ _ ctx _ =>
      match ctx.interrupt () with
      | .propose val pay _ => some (val, some pay)
      | _ => st.extra.send
    | .global _ => st.extra.send
  else if MaliciousSendTransitionOk st tr then
    match tr.base with
    | .local_ _ ctx _ =>
      let mval := (ctx.unseal_ tr.abs.msend.get! ()).get!
      some (mval.1, none)
    | .global _ => st.extra.send
  else
    st.extra.send

def PerturbCommitProtocolStable (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  let entered := (nextNodeEntryProof pcall crypto st tr).isSome = true
  match tr.base with
  | .local_ dest ctx l =>
    (¬ st.leaderok = true ∨ ((match l with | .message .. => True | _ => False) ∧
        st.extra.send.isSome = true) ∨
      ((match l with | .interrupt => True | _ => False) ∧
        (match ctx.interrupt () with | .propose .. => True | _ => False)) ∨
      ((match l with | .message .. => True | _ => False) ∧
        (dest = AbstractHotStuffView.leader st.extra.params st.size ∨
          (match ctx.interrupt () with | .propose .. => True | _ => False)) ∧
        entered))
  | .global _ => False

def NextCommitProtocolStable (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  let entered := (nextNodeEntryProof pcall crypto st tr).isSome = true
  match tr.base with
  | .local_ _ ctx _ =>
    let active := st.xz.active || (!st.xz.committed && st.extra.committing)
    if st.extra.cstable = true ∧ active = true ∧
        (entered → NotStoppedOk st.node ctx ∧
          MayVoteSend st.extra st.node ctx) then
      st.stable = true ∨
      ¬ PerturbCommitProtocolStable pcall crypto st tr ∨
      tr.abs.cstable = true
    else
      tr.abs.cstable = true
  | .global _ =>
    st.extra.cstable = true

def TimelyStep (st : StateProxy Private) (tr : Transition Private Nonce) :
    Prop :=
  match tr.base with
  | .local_ _ ctx _ =>
    (st.node.ccert.isSome = true ∧ ctx.left () = true) ∨
    ((st.node.eproof.isSome = true →
      DelayOk st.delay (ProtocolDefinitions.duration st.extra.params.duration0
        st.size (ctx.failures ()))) ∧
    ¬ ctx.left () = true ∧
    MayVoteSend st.extra st.node ctx)
  | .global _ => True

noncomputable def nextPrepareCertificates (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : StateProxy Private)
    (tr : Transition Private Nonce) : Finset (ValueCertificate × ViewValue) :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest ctx (.message ..) =>
    let pcertx :=
      checkCertificate (anyCertx pcall) ctx.checkEarlierCertificate
      st.extra.params.view
    match evt with
    | .message msg sigs =>
      let pcert' := pcall.pcert' st.extra.priv dest msg sigs
        ctx.checkEarlierCertificate ctx.checkEntry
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
        tr.abs.vdeadline.get! ≤ st.extra.vdeadline.get!
      then tr.abs.vdeadline.get!
      else st.extra.vdeadline.get!
    some deadline'
  else if st.stable = true ∧ pstable' = true ∧ ¬ st.xz.msent = true ∧
      xz'.msent = true then
    let time' := if ValidAcquireDeadline st.time st.delay tr.abs
      then tr.abs.vdeadline.get! else st.time
    some time'
  else if ¬ xz'.msent = true then
    none
  else if tr.abs.vdeadline.isSome = true then
    let time' := if ValidAcquireDeadline st.time st.delay tr.abs
      then tr.abs.vdeadline.get!
      else if st.extra.vdeadline.isSome = true then st.extra.vdeadline.get!
      else st.time
    let deadline' := if st.extra.vdeadline.isSome = true ∧
        st.extra.vdeadline.get! < time' then st.extra.vdeadline else some time'
    deadline'
  else
    tr.abs.vdeadline

def ArmsEntry (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : StateProxy Private) (tr : Transition Private Nonce) (d : NodeID) :
    Prop :=
  (∃ n, HonestNode st.nodes d n) ∧ st.stable = true ∧
    st.node.eproof.isNone = true ∧
    (nextNodeEntryProof pcall crypto st tr).isSome = true

def KeepsEntry (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : StateProxy Private) (tr : Transition Private Nonce) (d : NodeID) :
    Prop :=
  (∃ n, HonestNode st.nodes d n) ∧ st.stable = true ∧
    (st.extra.entryreach d).isSome = true ∧
    match tr.base with
    | .local_ dest _ _ =>
      if d = dest then (nextNodeEntryProof pcall crypto st tr).isNone = true
      else ∀ n, HonestNode st.nodes d n → n.eproof.isNone = true
    | .global _ => False

def minOpt (a b : Option Time) : Option Time :=
  match a, b with
  | some x, some y => some (min x y)
  | some x, none => some x
  | none, b => b

noncomputable def entryreachNext (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : StateProxy Private)
    (tr : Transition Private Nonce) (d : NodeID) : Option Time :=
  let o1 := if ArmsEntry pcall crypto st tr d
    then minOpt (tr.abs.entryreach d) (some (st.time + st.delay))
    else tr.abs.entryreach d
  if KeepsEntry pcall crypto st tr d then minOpt o1 (st.extra.entryreach d) else o1

theorem minOpt_some_left {x : Time} {b : Option Time} :
    ∃ y ≤ x, minOpt (some x) b = some y := by
  cases b with
  | none => exact ⟨x, le_refl _, rfl⟩
  | some p => exact ⟨min x p, min_le_left _ _, rfl⟩

theorem minOpt_some_right {a : Option Time} {p : Time} :
    ∃ y ≤ p, minOpt a (some p) = some y := by
  cases a with
  | none => exact ⟨p, le_refl _, rfl⟩
  | some x => exact ⟨min x p, min_le_right _ _, rfl⟩

theorem minOpt_left_eq {x : Time} {b : Option Time}
    (h : ∀ p, b = some p → x ≤ p) : minOpt (some x) b = some x := by
  cases b with
  | none => rfl
  | some p => exact congrArg some (min_eq_left (h p rfl))

theorem entryreachNext_arm {pcall : PrivateCall Private}
    {crypto : Cryptosystem Nonce} {st : StateProxy Private}
    {tr : Transition Private Nonce} {d : NodeID}
    (ha : ArmsEntry pcall crypto st tr d) :
    ∃ x ≤ st.time + st.delay, entryreachNext pcall crypto st tr d = some x := by
  simp only [entryreachNext]
  rw [if_pos ha]
  obtain ⟨y, hy, he⟩ := minOpt_some_right (a := tr.abs.entryreach d)
    (p := st.time + st.delay)
  rw [he]
  by_cases hk : KeepsEntry pcall crypto st tr d
  · rw [if_pos hk]
    obtain ⟨z, hz, hz'⟩ := minOpt_some_left (x := y) (b := st.extra.entryreach d)
    exact ⟨z, le_trans hz hy, hz'⟩
  · rw [if_neg hk]
    exact ⟨y, hy, rfl⟩

theorem entryreachNext_keep {pcall : PrivateCall Private}
    {crypto : Cryptosystem Nonce} {st : StateProxy Private}
    {tr : Transition Private Nonce} {d : NodeID} {p : Time}
    (hk : KeepsEntry pcall crypto st tr d) (hp : st.extra.entryreach d = some p) :
    ∃ x ≤ p, entryreachNext pcall crypto st tr d = some x := by
  simp only [entryreachNext]
  rw [if_pos hk, hp]
  exact minOpt_some_right

theorem entryreachNext_eq {pcall : PrivateCall Private}
    {crypto : Cryptosystem Nonce} {st : StateProxy Private}
    {tr : Transition Private Nonce} {d : NodeID}
    (hA : ArmsEntry pcall crypto st tr d →
      ∃ t, tr.abs.entryreach d = some t ∧ t ≤ st.time + st.delay)
    (hK : KeepsEntry pcall crypto st tr d → ∀ p, st.extra.entryreach d = some p →
      ∃ t, tr.abs.entryreach d = some t ∧ t ≤ p) :
    entryreachNext pcall crypto st tr d = tr.abs.entryreach d := by
  simp only [entryreachNext]
  have h1 : (if ArmsEntry pcall crypto st tr d
      then minOpt (tr.abs.entryreach d) (some (st.time + st.delay))
      else tr.abs.entryreach d) = tr.abs.entryreach d := by
    by_cases ha : ArmsEntry pcall crypto st tr d
    · rw [if_pos ha]
      obtain ⟨t, ht, hle⟩ := hA ha
      rw [ht]
      exact minOpt_left_eq fun q hq => by cases hq; exact hle
    · rw [if_neg ha]
  rw [h1]
  by_cases hk : KeepsEntry pcall crypto st tr d
  · rw [if_pos hk]
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hk.2.2.1
    obtain ⟨t, ht, hle⟩ := hK hk p hp
    rw [ht]
    exact minOpt_left_eq fun q hq => by rw [hp] at hq; cases hq; exact hle
  · rw [if_neg hk]

noncomputable def nextExtra (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : StateProxy Private) (tr : Transition Private Nonce) (xz' : Summary) :
    ExtraState Private :=
  let vproof := nextNodeViewProof pcall crypto st tr
  let vproofok := st.node.vproof.isNone = true → vproof.isSome = true
  let send := if vproofok then nextSend pcall crypto st tr else st.extra.send
  match tr.base with
  | .global _ => st.extra
  | .local_ _ _ _ =>
    let newsend := st.extra.send.isNone = true ∧ send.isSome = true ∧
        send.get!.2.isSome = true
    let cstable := NextCommitProtocolStable pcall crypto st tr
    let vstable := NextViewProtocolStable st tr
    let vdeadline := nextViewDeadline st xz' tr (decide vstable)
    let committing := (st.stable = true ∧ st.extra.cstable = true ∧
        cstable ∧ newsend ∧ st.xz.sync = true ∧ st.xz.active = true ∧
        st.xz.esent = false) ∨
      (st.stable = true ∧ st.extra.committing = true ∧
        (TimelyStep st tr ∨ st.xz.committed = true)) ∨
      tr.abs.committing = true
    let pcerts := nextPrepareCertificates pcall crypto st tr
    let priv := if NextCheckCertificateValid pcall st.extra.priv tr.abs.priv
      then tr.abs.priv else st.extra.priv
    { st.extra with priv := priv, send := send, pcerts := pcerts,
                    committing := decide committing,
                    cstable := decide cstable, vstable := decide vstable,
                    vdeadline := vdeadline,
                    entryreach := entryreachNext pcall crypto st tr }

noncomputable def nextNodes (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (nodes : List (Option Node))
    (tr : Transition Private Nonce) : List (Option Node) :=
  match tr.base with
  | .local_ dest _ _ =>
    ifHonest nodes dest (fun _ =>
      nodes.set dest (some (nextNodeLocal pcall crypto codec st tr))) nodes
  | .global _ => nodes

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun node =>
      let sp := proxy st node
      let nodes := nextNodes pcall crypto codec sp st.nodes tr
      nextExtra pcall crypto sp tr (summarize st.time st.delay nodes))
      st.extra

def SomeNodeStarted (nodes : List (Option Node)) : Prop :=
  ∃ id node, HonestNode nodes id node ∧ node.eproof.isSome = true

def NoHonestCommit (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node.ccert.isNone = true

def LiveContextAt (extra : ExtraState Private) (node : Node)
    (ctx : HotStuffViewAPI.Context) : Prop :=
  (node.ccert.isSome = true ∧ ctx.left () = true) ∨
  (¬ ctx.left () = true ∧ ctx.failures () ≤ extra.params.view ∧
    MayVoteSend extra node ctx)

def LiveStep (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    ∀ node, HonestNode st.nodes dest node → LiveContextAt st.extra node ctx
  | .global _ => True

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
    st.stable = true ∧
    LiveStep st tr
    →
    match tr.base with
    | .local_ dest ctx (.message ..) =>
      dest = tdest ∧
      CommitReceiveTransitionOk codec pcall (proxy st node) dest evt ctx.unseal_
    | _ => False
  | .terminateF tdest =>
    ∀ node, HonestNode st.nodes tdest node →
    ¬ node.nvrecv = true ∧
    node.ccert.isNone = true ∧
    SomeNodeStarted st.nodes ∧
    NoHonestCommit st.nodes ∧
    st.stable = true ∧
    LiveStep st tr
    →
    match tr.base with
    | .local_ dest ctx (.message ..) =>
      dest = tdest ∧
      (NewViewReceiveTransitionOk codec pcall (proxy st node) dest evt
          ctx.unseal_ ctx.checkEntry ctx.checkEarlierCertificate ∨
        CommitReceiveTransitionOk codec pcall (proxy st node) dest evt
          ctx.unseal_)
    | _ => False
  | .relayF tdest =>
    ∀ node, HonestNode st.nodes tdest node →
    node.eproof.isNone = true ∧
    (st.extra.entryreach tdest).isSome = true ∧
    SomeNodeStarted st.nodes ∧
    st.stable = true
    →
    (nextNode pcall crypto codec st tr tdest node).eproof.isSome = true

noncomputable def Fair (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  FairHelper pcall crypto codec task st tr

def NowCommitOkAt (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (st : StateProxy Private) (id : NodeID) (evt : Event)
    (nowCommit : Option (ValueCertificate × ViewValue))
    (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  (nowCommit.isSome = true ↔
    CommitReceiveTransitionOk codec pcall st id evt unseal_) ∧
  (nowCommit.isSome = true →
    st.extra.send.isSome = true ∧
    nowCommit.get!.2 = st.extra.send.get!.1 ∧
    nowCommit.get!.1.view = st.extra.params.view ∧
    pcall.ccertx st.extra.priv nowCommit.get!.1 = some nowCommit.get!.2)

def NowCommitOk (pcall : PrivateCall Private) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event) (node : Node)
    (check : HotStuffViewAPI.Reads → Option (ValueCertificate × ViewValue)) :
    Prop :=
  ∀ r : HotStuffViewAPI.Reads,
    NowCommitOkAt codec pcall (proxy st node) id evt (check r) r.unseal_

def NowPhaseOk (st : State Private)
    (certx : ValueCertificate → Option ViewValue) (vsend : Option ViewValue)
    (check : HotStuffViewAPI.Reads → Option (ValueCertificate × ViewValue)) :
    Prop :=
  ∀ r : HotStuffViewAPI.Reads,
    (check r).isSome = true →
      st.extra.send.isSome = true ∧
      (check r).get!.2 = st.extra.send.get!.1 ∧
      vsend = some (check r).get!.2 ∧
      (check r).get!.1.view = st.extra.params.view ∧
      certx (check r).get!.1 = some (check r).get!.2

def NowEnterViewOk (evt : Event)
    (check : HotStuffViewAPI.Reads → Option ViewProof) : Prop :=
  ∀ r : HotStuffViewAPI.Reads,
    (check r).isSome = true →
      (match evt with | .message .. => True | _ => False) ∧
      (r.checkEntry (check r).get! () = true ∨
        ∃ pay, (r.unseal_ pay ()).isSome = true ∧
          proposalEntry pay = some (check r).get!)

def NowPhaseComplete (receive : HotStuffViewAPI.Reads → Prop)
    (check : HotStuffViewAPI.Reads → Option (ValueCertificate × ViewValue)) :
    Prop :=
  ∀ r : HotStuffViewAPI.Reads, receive r → (check r).isSome = true

def NowEnterViewComplete (pcall : PrivateCall Private) (st : State Private)
    (node : Node) (id : NodeID) (evt : Event)
    (check : HotStuffViewAPI.Reads → Option ViewProof) : Prop :=
  ∀ r : HotStuffViewAPI.Reads,
    match evt with
    | .message msg sigs =>
      node.vproof.isNone = true →
      ((messageViewProof pcall r.unseal_ false st.extra.priv id msg
          sigs).bind proposalEntry).isSome = true →
      (check r).isSome = true
    | _ => True

def NowEnterViewExact (pcall : PrivateCall Private) (st : State Private)
    (node : Node) (id : NodeID) (evt : Event)
    (check : HotStuffViewAPI.Reads → Option ViewProof) : Prop :=
  ∀ r : HotStuffViewAPI.Reads,
    match evt with
    | .message msg sigs =>
      let rentry : Option ViewProof :=
        if node.vproof.isNone = true then
          (messageViewProof pcall r.unseal_ false st.extra.priv id msg
            sigs).bind proposalEntry
        else none
      (rentry.isSome = true → check r = rentry) ∧
      (∀ p, check r = some p →
        rentry = some p ∨
        (rentry = none ∧ node.eproof.isNone = true ∧
          pcall.eproof st.extra.priv id msg sigs = some p ∧
          r.checkEntry p () = true)) ∧
      (rentry = none → node.eproof.isNone = true → ∀ p,
        pcall.eproof st.extra.priv id msg sigs = some p →
        r.checkEntry p () = true → check r = some p)
    | _ => True

def NowProposalOk (evt : Event)
    (check : HotStuffViewAPI.Reads →
      Option (HotStuffBlock.Block × Option (ValueCertificate × ViewValue))) :
    Prop :=
  ∀ r : HotStuffViewAPI.Reads,
    (check r).isSome = true →
      (match evt with | .message .. => True | _ => False) ∧
      ∃ pay prop, (r.unseal_ pay ()).isSome = true ∧
        HotStuffBlock.decodeProposal pay = some prop ∧
        (check r).get!.1 = prop.block ∧
        (match (check r).get!.2 with
         | none => prop.highQC = none
         | some (c, v) => prop.highQC = some c ∧
             r.checkEarlierCertificate c () = some v)

def NowProposalExact (pcall : PrivateCall Private) (priv : Private)
    (id : NodeID) (evt : Event)
    (check : HotStuffViewAPI.Reads →
      Option (HotStuffBlock.Block × Option (ValueCertificate × ViewValue))) :
    Prop :=
  ∀ r : HotStuffViewAPI.Reads,
    match evt with
    | .message msg sigs =>
      ∀ pay, pcall.pproof r.unseal_ priv id msg sigs = some pay →
        (r.unseal_ pay ()).isSome = true →
        check r = (HotStuffBlock.decodeProposal pay).bind fun p =>
          match p.highQC with
          | none => some (p.block, none)
          | some c => (r.checkEarlierCertificate c ()).map
              (fun v => (p.block, some (c, v)))
    | _ => True

def CheckPrepareCertificateLocalizes
    (check : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (certx : ValueCertificate → Option ViewValue) : Prop :=
  ∀ cert, check cert () = certx cert

def CheckPrepareCertificateConsistent (pcertx : ValueCertificate →
        Option ViewValue) (pcerts : Finset (ValueCertificate ×
        ViewValue)) : Prop :=
  ∀ pcert, pcert ∈ pcerts → pcertx pcert.1 = some pcert.2

def privateCertificateValue (pcall : PrivateCall Private)
    (epcertx : ValueCertificate → Option ViewValue)
    (priv : Private) (view : View) (pcert : ValueCertificate) :
    Option ViewValue :=
  if pcert.view = view then
    anyCertx pcall priv pcert
  else
    epcertx pcert

def SendFresh (send : Option (ValueCertificate × ViewValue))
    (pcert : Option ValueCertificate) : Prop :=
  if send.isNone = true then
    True
  else if pcert.isNone = true then
    False
  else
    pcert.get!.view ≥ send.get!.1.view

noncomputable def sendFreshPartition (nodes : List (Option Node))
    (pcert : Option ValueCertificate) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun id : Fin nodes.length =>
    nodes[id].isSome && nodes[id].get!.vcsent &&
        decide (SendFresh nodes[id].get!.payload pcert))

def NodesSendsFresh (nodes : List (Option Node))
    (pcert : Option ValueCertificate) : Prop :=
  Quorum.majority (Partition.count (seqHonest nodes))
    (Partition.count (sendFreshPartition nodes pcert)) = true

def NowViewChangeCertificateOkAt (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message) (st : State Private) (id : NodeID)
    (evt : Event) (node : Node)
    (now : Option (ViewProof × Option (ValueCertificate × ViewValue)))
    (r : HotStuffViewAPI.Reads)
    (epcertx : ValueCertificate → Option ViewValue) : Prop :=
  let pcertx := privateCertificateValue pcall epcertx st.extra.priv
    st.extra.params.view
  let sp := proxy st node
  (now.isSome = true ↔
    NewViewReceiveTransitionOk codec pcall sp id evt r.unseal_ r.checkEntry
      r.checkEarlierCertificate) ∧
  (now.isSome = true →
    match evt with
    | .message msg sigs =>
      NodesSendsFresh st.nodes (now.get!.2.map (·.1)) ∧
      ProtocolDefinitions.NewViewProofShape now.get!.1 ∧
      (CheckPrepareCertificateLocalizes r.checkEarlierCertificate epcertx ∧
          CheckPrepareCertificateConsistent pcertx st.extra.pcerts →
        let pcert' := pcall.pcert' st.extra.priv id msg sigs
          r.checkEarlierCertificate r.checkEntry
        let pcerts := if pcert'.isSome = true ∧
          (pcertx pcert'.get!).isSome = true then
            st.extra.pcerts ∪ {(pcert'.get!, (pcertx pcert'.get!).get!)}
          else st.extra.pcerts
        let pcert := pcall.vcertx st.extra.priv pcertx now.get!.1
        pcert.isSome = true ∧
        pcert.get! = now.get!.2.map (·.1) ∧
        (now.get!.2.isSome = true →
          now.get!.2.get! ∈ pcerts ∧
          some now.get!.2.get!.2 = pcertx now.get!.2.get!.1))
    | _ => False)

def NowViewChangeCertificateOk (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message) (st : State Private) (id : NodeID)
    (evt : Event) (node : Node)
    (check : HotStuffViewAPI.Reads →
      Option (ViewProof × Option (ValueCertificate × ViewValue))) : Prop :=
  ∀ r epcertx,
    NowViewChangeCertificateOkAt pcall codec st id evt node (check r) r epcertx

def CheckViewProofLocalizesAt
    (epcertx : ValueCertificate → Option ViewValue)
    (pcertx : ValueCertificate → Option ViewValue)
    (ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (vres : Option (Option (ValueCertificate × ViewValue)))
    (pcert : Option (Option ValueCertificate)) : Prop :=
  CheckPrepareCertificateLocalizes ccheck epcertx
  →
  (pcert.isSome = true ↔ vres.isSome = true) ∧
  (pcert.isSome = true → (pcert.get!.isNone = true → vres.get!.isNone = true) ∧
    (pcert.get!.isSome = true → vres.get!.isSome = true ∧
      vres.get!.get!.1 = pcert.get!.get! ∧
      some vres.get!.get!.2 = pcertx pcert.get!.get!))

def CheckViewProofLocalizes (pcall : PrivateCall Private) (priv : Private)
    (check : HotStuffViewAPI.Reads → ViewProof →
      RuntimeLibrary.FutureOption (Option (ValueCertificate × ViewValue)))
    (view : View) : Prop :=
  ∀ (r : HotStuffViewAPI.Reads) epcertx vproof,
    let pcertx := privateCertificateValue pcall epcertx priv view
    CheckViewProofLocalizesAt epcertx pcertx r.checkEarlierCertificate
      (check r vproof ()) (pcall.vcertx priv pcertx vproof)

def CheckViewProofSecure (st : State Private) (vcertx : Private →
      (ValueCertificate → Option ViewValue) → ViewProof →
        Option (Option ValueCertificate)) : Prop :=
  ∀ vproof pcertx,
    let pcert := vcertx st.extra.priv pcertx vproof
    pcert.isSome = true
    →
    NodesSendsFresh st.nodes pcert.get!

def CheckReceivedNewViewMessageOk (pcall : PrivateCall Private)
    (st : State Private)
    (check : HotStuffViewAPI.Reads → ViewProof →
      RuntimeLibrary.FutureOption (Option (ValueCertificate × ViewValue))) :
    Prop :=
  CheckViewProofLocalizes pcall st.extra.priv check st.extra.params.view ∧
  CheckViewProofSecure st pcall.vcertx

def CheckCertificateSecure (pcall : PrivateCall Private)
    (ex : ExtraState Private)
    (check : HotStuffRoundAPI.CheckCertificateQ) (send : Option ViewValue) :
    Prop :=
  ∀ cert, check cert () = anyCertx pcall ex.priv cert ∧
    ((check cert ()).isSome = true → cert.view = ex.params.view ∧
      check cert () = send)

def CheckCommitCertificateSecure (pcall : PrivateCall Private)
    (ex : ExtraState Private) (check : HotStuffRoundAPI.CheckCertificateQ)
    (send : Option ViewValue) (csend : Option ViewValue) : Prop :=
  ∀ cert, check cert () = pcall.ccertx ex.priv cert ∧
    ((check cert ()).isSome = true → cert.view = ex.params.view ∧
      check cert () = send ∧ csend = check cert ())

def CheckPhaseCertificatesVoted (pcall : PrivateCall Private)
    (st : State Private) : Prop :=
  (∀ cert, (pcall.pcertx st.extra.priv cert).isSome = true →
    computePrepareSend st.nodes = pcall.pcertx st.extra.priv cert) ∧
  (∀ cert, (pcall.pccertx st.extra.priv cert).isSome = true →
    computePrecommitSend st.nodes = pcall.pccertx st.extra.priv cert)

def PrivateViewProofCheckMonotonicAt (vcertx : Private → (ValueCertificate →
          Option ViewValue) → ViewProof → Option (Option ValueCertificate))
    (epcertx : ValueCertificate → Option ViewValue)
    (epcertx' : ValueCertificate → Option ViewValue)
    (priv : Private) (vproof : ViewProof) : Prop :=
  (vcertx priv epcertx vproof).isSome = true →
    vcertx priv epcertx' vproof = vcertx priv epcertx vproof

def PrivateViewProofCheckMonotonic (vcertx : Private → (ValueCertificate →
          Option ViewValue) → ViewProof →
        Option (Option ValueCertificate)) : Prop :=
  ∀ epcertx epcertx' priv vproof,
    CheckEarlierPrepareCertificateMonotonic epcertx epcertx' →
    PrivateViewProofCheckMonotonicAt vcertx epcertx epcertx' priv vproof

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
    (commit : HotStuffRoundAPI.CheckViewProofQ → Private → NodeID →
      Runtime.Message → List Signature → Option (ValueCertificate ×
            ViewValue)) : Prop :=
  ∀ check check' priv id msg sigs, CheckViewProofEquivalent check check' →
    commit check priv id msg sigs = commit check' priv id msg sigs

def NowPrecommitStores (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message) (st : State Private) (node : Node)
    (id : NodeID) (evt : Event)
    (check : HotStuffViewAPI.Reads → Option (ValueCertificate × ViewValue)) :
    Prop :=
  ∀ r : HotStuffViewAPI.Reads, (check r).isSome = true →
    node.lock.isSome = true ∨ node.ccert.isSome = true ∨
    CommitReceiveTransitionOk codec pcall (proxy st node) id evt r.unseal_ ∨
    (PrecommitReceiveTransitionOk codec pcall (proxy st node) id evt
        r.unseal_ ∧
      (∀ ce ec, ¬ NewViewReceiveTransitionOk codec pcall (proxy st node) id evt
        r.unseal_ ce ec) ∧
      (match evt with
        | .message msg sigs =>
          node.vproof.isSome = true ∨
          ∀ stopped : Bool, (messageViewProof pcall r.unseal_ stopped
            st.extra.priv id msg sigs).isSome = true
        | _ => False) ∧
      (match evt with
        | .message msg sigs =>
          let lock := setCertificateView (pcall.precommit
            (HotStuffRoundAPI.checkViewProof r.unseal_) st.extra.priv id msg
              sigs) st.extra.params.view
          pcall.pccertx st.extra.priv lock.get!.1 = some st.extra.send.get!.1 ∧
          lock.get!.2 = st.extra.send.get!.1
        | _ => False))

def QueryValidHelper (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : HotStuffViewAPI.Query) : Prop :=
  let send := if st.extra.send.isSome = true then
    some st.extra.send.get!.1 else none
  (∀ node, HonestNode st.nodes id node →
    NowCommitOk pcall codec st id evt node query.nowCommit ∧
    NowPhaseOk st (pcall.pcertx st.extra.priv) (computePrepareSend st.nodes)
      query.nowPrepare ∧
    NowPhaseOk st (pcall.pccertx st.extra.priv)
      (computePrecommitSend st.nodes) query.nowPrecommit ∧
    (query.timedOut () = node.vcsent) ∧
    NowEnterViewOk evt query.nowEnterView ∧
    NowProposalOk evt query.nowProposal ∧
    NowProposalExact pcall st.extra.priv id evt query.nowProposal ∧
    NowViewChangeCertificateOk pcall codec st id evt node
      query.nowViewChangeCertificate ∧
    NowPhaseComplete (fun r => PrecommitReceiveTransitionOk codec pcall
      (proxy st node) id evt r.unseal_) query.nowPrecommit ∧
    NowPhaseComplete (fun r => PrepareReceiveTransitionOk codec pcall
      (proxy st node) id evt r.unseal_) query.nowPrepare ∧
    NowEnterViewComplete pcall st node id evt query.nowEnterView ∧
    NowEnterViewExact pcall st node id evt query.nowEnterView ∧
    NowPrecommitStores pcall codec st node id evt query.nowPrecommit) ∧
  CheckReceivedNewViewMessageOk pcall st query.checkViewChangeCertificate ∧
  CheckCertificateSecure pcall st.extra query.checkCertificate send ∧
  CheckCommitCertificateSecure pcall st.extra query.checkCommitCertificate send
    (computeCommitSend st.nodes) ∧
  CheckPhaseCertificatesVoted pcall st ∧
  PrivateViewProofCheckMonotonic pcall.vcertx ∧
  PrivateCallViewProofEquivalence pcall.vproof ∧
  PrivateCallCommitEquivalence pcall.commit

def LeaderQuiet (pcall : PrivateCall Private) (st : State Private) : Prop :=
  let ld := leader st.extra.params st.nodes.length
  (∃ n : Node, HonestNode st.nodes ld n) →
  (∀ u msg sigs, pcall.vproof u st.extra.priv ld msg sigs = none) ∧
  (st.extra.send = none →
    ∀ u msg sigs, pcall.pproof u st.extra.priv ld msg sigs = none) ∧
  (∀ u id msg sigs p, pcall.pproof u st.extra.priv id msg sigs = some p →
    ∃ v, st.extra.send = some (v, some p))

def QueryValid (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : HotStuffViewAPI.Query) : Prop :=
  QueryValidHelper pcall codec st id evt query ∧ LeaderQuiet pcall st

def ReadsEquivalence (r r' : HotStuffViewAPI.Reads) : Prop :=
  UnsealEquivalent r.unseal_ r'.unseal_ ∧
  CheckViewProofEquivalent r.checkEntry r'.checkEntry ∧
  r.getPrepareCertificate () = r'.getPrepareCertificate () ∧
  (∀ cert, r.checkEarlierCertificate cert () =
    r'.checkEarlierCertificate cert ()) ∧
  r.left () = r'.left () ∧
  r.failures () = r'.failures () ∧
  (∀ pay, r.mayVote pay = r'.mayVote pay)

def ContextEquivalence (ctx : HotStuffViewAPI.Context)
    (ctx' : HotStuffViewAPI.Context) : Prop :=
  ctx.interrupt () = ctx'.interrupt () ∧
  ReadsEquivalence ctx.toReads ctx'.toReads

def QueryEquivalence (qy : HotStuffViewAPI.Query)
    (qy' : HotStuffViewAPI.Query) : Prop :=
  (∀ r r', ReadsEquivalence r r' →
    qy.nowPrepare r = qy'.nowPrepare r' ∧
    qy.nowPrecommit r = qy'.nowPrecommit r' ∧
    qy.nowCommit r = qy'.nowCommit r' ∧
    qy.nowViewChangeCertificate r = qy'.nowViewChangeCertificate r' ∧
    (∀ pf, qy.checkViewChangeCertificate r pf () =
      qy'.checkViewChangeCertificate r' pf ()) ∧
    qy.nowEnterView r = qy'.nowEnterView r' ∧
    qy.nowProposal r = qy'.nowProposal r') ∧
  (∀ cert, qy.checkCertificate cert () = qy'.checkCertificate cert ()) ∧
  (∀ cert, qy.checkCommitCertificate cert () =
    qy'.checkCommitCertificate cert ()) ∧
  qy.timedOut () = qy'.timedOut ()

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Eqvctx := ContextEquivalence,
      Eqvqy := QueryEquivalence,
      Init := fun pcall0 _ => Init pcall0,
      Tickp := TickOk,
      Qyp := fun _ codec pcall0 => QueryValid (pcall0 codec) codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

def contextStep : (sig (Codec.Bytes Message → PrivateCall Private) Private
      Message).ContextStep Nonce :=
  some fun _ codec pcall0 => ContextStep (pcall0 codec)

abbrev Route (Private Params CNode Message Nonce Prefix : Type) :=
  ProofBuilder.Route Params CNode (ExtraState Private)
    (ExtraTransition Private) Node Message HotStuffViewAPI.Context Nonce Task
    Prefix

def Reachable (pcall : Codec.Bytes Message → PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option HotStuffViewAPI.Parameters))
    (rte : Route Private HotStuffViewAPI.Parameters CNode Message Nonce Prefix)
    (prog : NetworkAbstraction.Program HotStuffViewAPI.Parameters CNode Message
        HotStuffViewAPI.Context)
    (iface : ProofBuilder.Interface CNode Message HotStuffViewAPI.Query) :
    Prop :=
  ProofBuilder.ReducedConditions crypto addr codec params rte prog iface spec pcall
    contextStep

noncomputable def proofSpec : ProofBuilder.Spec
      (sig (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractHotStuffView
