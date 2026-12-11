import Framework.Pbftaux.Spec.AbstractProtocol2Sum
import Lib4H.HotStuffRound.Guards
import Lib4H.HSViewChangeVote.Guards
import Lib4H.HotStuffView.Guards
import Lib4H.HotStuff.HotStuffViewImplementation

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffViewRestriction

abbrev ExtraState (P1 P2 : Type) :=
  JoinProgram2Sum.X2 (AbstractHotStuffRound.ExtraState P1)
    (AbstractHSViewChangeVote.ExtraState P2)

abbrev Node :=
    JoinProgram2Sum.X2 AbstractHotStuffRound.Node AbstractHSViewChangeVote.Node

abbrev State (P1 P2 : Type) :=
    ProofBuilder.AbstractState (ExtraState P1 P2) Node

abbrev ExtraTransition (P1 P2 : Type) :=
  JoinProgram2Sum.X2 (AbstractHotStuffRound.ExtraTransition P1)
    (AbstractHSViewChangeVote.ExtraTransition P2)

abbrev Context := HotStuffViewImplementation.Context2

abbrev Transition (P1 P2 Nonce : Type) :=
  AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
    (ExtraTransition P1 P2)

abbrev Query := HotStuffViewImplementation.Query2

abbrev Task :=
    JoinProgram2Sum.U2 AbstractHotStuffRound.Task AbstractHSViewChangeVote.Task

abbrev Message (M1 M2 : Type) := JoinProgram2Sum.U2 M1 M2

abbrev sig (PC P1 P2 M : Type) :
    ProofBuilder.Sig HotStuffViewImplementation.Parameters2 PC M :=
  .mk (ExtraState P1 P2) (ExtraTransition P1 P2) Node Context Query Task

abbrev Vertex (PC P1 P2 M Nonce : Type) :=
  ProofBuilder.Vertex (sig PC P1 P2 M) Nonce

abbrev PrePrivateCall (M1 M2 P1 P2 : Type) := JoinProgram2Sum.X2
  (Codec.Bytes M1 → AbstractHotStuffRound.PrivateCall P1)
  (Codec.Bytes M2 → AbstractHSViewChangeVote.PrivateCall P2)

abbrev PrivateCall (P1 P2 : Type) := JoinProgram2Sum.X2
  (AbstractHotStuffRound.PrivateCall P1)
  (AbstractHSViewChangeVote.PrivateCall P2)

def applyCodec {M1 M2 P1 P2 : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (Message M1 M2)) : PrivateCall P1 P2 :=
  { first := pcall0.first (AbstractProtocol2Sum.codec1 codec),
    second := pcall0.second (AbstractProtocol2Sum.codec2 codec) }

structure Private (P1 P2 : Type) where
  extra : ExtraState P1 P2
  nodes : List (Option Node)

abbrev Edge (P1 P2 Message Nonce : Type) := ProofBuilder.AbstractEdge
  (ExtraState P1 P2)
  (AbstractHotStuffView.ExtraState (Private P1 P2))
  (ExtraTransition P1 P2)
  (AbstractHotStuffView.ExtraTransition (Private P1 P2))
  Node
  AbstractHotStuffView.Node
  Message
  Query
  HotStuffViewAPI.Context
  Nonce
  Task
  AbstractHotStuffView.Task
  Nat

def nodesCommitSends (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    if nodes[i].isSome ∧ nodes[i].get!.first.pccert.isSome ∧
        nodes[i].get!.first.cvote.isSome then
      some nodes[i].get!.first.pccert.get!.2.1
    else
      none)

theorem nodesCommitSends_spec (nodes : List (Option Node)) :
    nodes.length = (nodesCommitSends nodes).length := by
  simp [nodesCommitSends]

noncomputable def computeCommitSend (nodes : List (Option Node)) :
    Option ViewValue :=
  let honest := Partition.count (AbstractHotStuffView.seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesCommitSends nodes))
  if id < nodes.length ∧ nodes[id]!.isSome ∧
      nodes[id]!.get!.first.pccert.isSome ∧
      nodes[id]!.get!.first.cvote.isSome then
    some nodes[id]!.get!.first.pccert.get!.2.1
  else
    none

noncomputable def interpretCommit {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (pcall : PrivateCall P1 P2)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ) (priv : Private P1 P2)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) : Option
      (ValueCertificate × ViewValue) :=
  let phase := pcall.first.phase pfcheck priv.extra.first.priv id msg sigs
  match codec.dec msg, phase with
  | some (.first _), .commit cert val =>
    let csend := computeCommitSend priv.nodes
    if csend.isSome ∧ val ≠ csend.get! then
      none
    else
      some (cert, val)
  | _, _ => none

noncomputable def interpretViewProof {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (pcall : PrivateCall P1 P2)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : Private P1 P2)
    (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewProof :=
  match codec.dec msg with
  | some (.first _) =>
    pcall.first.vproof unseal_ priv.extra.first.priv id msg sigs
  | _ => none

noncomputable def interpretEntryProof {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (pcall : PrivateCall P1 P2)
    (priv : Private P1 P2) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewProof :=
  let ovote := pcall.second.vote msg sigs
  match codec.dec msg with
  | some (.second _) =>
    if ovote.isSome ∧ id < priv.nodes.length ∧ priv.nodes[id]!.isSome ∧
        ovote.get!.src < priv.nodes.length then
      let node := priv.nodes[id]!.get!.second
      let snode := if priv.nodes[ovote.get!.src]!.isSome then
          some priv.nodes[ovote.get!.src]!.get!.second
        else none
      if AbstractHSViewChangeVote.MessageEnterOk pcall.second node snode
          ovote.get! (fun _ => Runtime.Future.const true) then
        some ovote.get!.proof
      else
        none
    else if ovote.isSome then
      none
    else
      pcall.second.entry msg
  | _ => none

noncomputable def interpretProposalProof {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (pcall : PrivateCall P1 P2)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : Private P1 P2)
    (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewProof :=
  match codec.dec msg with
  | some (.first _) =>
    pcall.first.pproof unseal_ priv.extra.first.priv id msg sigs
  | _ => none

noncomputable def interpretPrecommit {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (pcall : PrivateCall P1 P2)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ) (priv : Private P1 P2)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) : Option
      (ValueCertificate × ViewValue) :=
  let phase := pcall.first.pcphase pfcheck priv.extra.first.priv id msg sigs
  match codec.dec msg, phase with
  | some (.first _), .commit cert val =>
    if AbstractHotStuffRound.computePrecommitSend
        (AbstractProtocol2Sum.nodes1 priv.nodes) = some val then
      some (cert, val)
    else
      none
  | _, _ => none

noncomputable def interpretPrepare {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (pcall : PrivateCall P1 P2)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ) (priv : Private P1 P2)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) : Option
      (ValueCertificate × ViewValue) :=
  let phase := pcall.first.pphase pfcheck priv.extra.first.priv id msg sigs
  match codec.dec msg, phase with
  | some (.first _), .commit cert val =>
    if AbstractHotStuffRound.computePrepareSend
        (AbstractProtocol2Sum.nodes1 priv.nodes) = some val then
      some (cert, val)
    else
      none
  | _, _ => none

def roundAnyCertx {P1 : Type} (pcall : AbstractHotStuffRound.PrivateCall P1)
    (priv : P1) (cert : ValueCertificate) : Option ViewValue :=
  AbstractHotStuffRound.firstSome (pcall.certx priv cert)
    (pcall.pccertx priv cert) (pcall.ccertx priv cert)

def checkPrepareCertificate {P1 : Type} (view : View) (priv : P1)
    (checkCurrentCertificate : P1 → ValueCertificate → Option ViewValue)
    (checkEarlierCertificate : HSViewChangeVoteAPI.CheckPrepareCertificateQ) :
    HSViewChangeVoteAPI.CheckPrepareCertificateQ :=
  fun (pcert : ValueCertificate) =>
    let res := checkCurrentCertificate priv pcert
    if pcert.view = view then
      fun () => res
    else
      checkEarlierCertificate pcert

noncomputable def interpretAddPrepareCertificate {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (pcall : PrivateCall P1 P2)
    (priv : Private P1 P2) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature)
    (eccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : HSViewChangeVoteAPI.CheckViewProofQ) : Option ValueCertificate :=
  let ovote := pcall.second.vote msg sigs
  let ccheck := checkPrepareCertificate priv.extra.second.params.view
    priv.extra.first.priv (roundAnyCertx pcall.first) eccheck
  if ovote.isSome ∧ ovote.get!.pcert.isSome ∧
      pcall.second.Pcert' priv.extra.second.priv id msg sigs ccheck pfcheck then
    let pcert := ovote.get!.pcert.get!
    let oval := ccheck pcert ()
    if oval.isSome then
      match codec.dec msg with
      | some (.second _) => some pcert
      | _ => none
    else
      none
  else
    none

def interpretCheckCurrentPrepareCertificate {M1 M2 P1 P2 : Type}
    (_codec : Codec.Bytes (Message M1 M2)) (pcall : PrivateCall P1 P2)
    (priv : Private P1 P2) (pcert : ValueCertificate) : Option ViewValue :=
  pcall.first.certx priv.extra.first.priv pcert

def interpretCheckCurrentPrecommitCertificate {M1 M2 P1 P2 : Type}
    (_codec : Codec.Bytes (Message M1 M2)) (pcall : PrivateCall P1 P2)
    (priv : Private P1 P2) (cert : ValueCertificate) : Option ViewValue :=
  pcall.first.pccertx priv.extra.first.priv cert

def interpretCheckCurrentCommitCertificate {M1 M2 P1 P2 : Type}
    (_codec : Codec.Bytes (Message M1 M2)) (pcall : PrivateCall P1 P2)
    (priv : Private P1 P2) (cert : ValueCertificate) : Option ViewValue :=
  pcall.first.ccertx priv.extra.first.priv cert

def nodesSent (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && nodes[i].get!.second.send.isSome)

theorem nodesSent_spec (nodes : List (Option Node)) :
    nodes.length = (nodesSent nodes).length := by
  simp [nodesSent]

def nodesViewChangeSent (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && nodes[i].get!.second.send.isSome)

theorem nodesViewChangeSent_spec (nodes : List (Option Node)) :
    nodes.length = (nodesViewChangeSent nodes).length := by
  simp [nodesViewChangeSent]

def MajorityViewChangeSent (nodes : List (Option Node)) : Prop :=
  Quorum.majority (Partition.count (AbstractHotStuffView.seqHonest nodes))
    (Partition.count (nodesViewChangeSent nodes)) = true

noncomputable def interpretEnterNewView {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (pcall : PrivateCall P1 P2)
    (vccheck : HSViewChangeVoteAPI.CheckViewProofQ)
    (eccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (priv : Private P1 P2) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewValue :=
  let ccheck := checkPrepareCertificate priv.extra.second.params.view
    priv.extra.first.priv (roundAnyCertx pcall.first) eccheck
  let ovote := pcall.second.vote msg sigs
  if id < priv.nodes.length ∧ priv.nodes[id]!.isSome ∧ ovote.isSome ∧
      ovote.get!.src < priv.nodes.length ∧
      (match codec.dec
          msg with | some (.second _) => True | _ => False) then
    let node := priv.nodes[id]!.get!.second
    let snode0 := priv.nodes[ovote.get!.src]!
    let snode := match snode0 with
      | some n => some n.second
      | none => none
    if AbstractHSViewChangeVote.MessageReceiveOk pcall.second
        (AbstractProtocol2Sum.codec2 codec)
        priv.nodes.length (decide (MajorityViewChangeSent priv.nodes))
          priv.extra.second.priv node snode id
        (Runtime.Event.message msg sigs) ccheck vccheck then
      pcall.second.voteNewCertificate ccheck priv.extra.second.priv id
          ovote.get!.src ovote.get!.raw sigs
    else
      none
  else
    none

def interpretCheckViewProof {M1 M2 P1 P2 : Type}
    (_codec : Codec.Bytes (Message M1 M2)) (pcall : PrivateCall P1 P2)
    (priv : Private P1 P2) (pcertx : (ValueCertificate →
        Option ViewValue)) : ViewProof → Option (Option ValueCertificate) :=
  pcall.second.vcertx priv.extra.second.priv pcertx

noncomputable def interpretPrivateCall {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (Message M1 M2)) :
    AbstractHotStuffView.PrivateCall (Private P1 P2) :=
  let pcall := applyCodec pcall0 codec
  { commit := interpretCommit codec pcall,
    precommit := interpretPrecommit codec pcall,
    prepare := interpretPrepare codec pcall,
    nvrecv := interpretEnterNewView codec pcall,
    vproof := interpretViewProof codec pcall,
    pproof := interpretProposalProof codec pcall,
    eproof := interpretEntryProof codec pcall,
    pcertx := interpretCheckCurrentPrepareCertificate codec pcall,
    pccertx := interpretCheckCurrentPrecommitCertificate codec pcall,
    ccertx := interpretCheckCurrentCommitCertificate codec pcall,
    vcertx := interpretCheckViewProof codec pcall,
    pcert' := interpretAddPrepareCertificate codec pcall }

def interpretPrivate {P1 P2 : Type} (st : State P1 P2) : Private P1 P2 :=
  { extra := st.extra, nodes := st.nodes }

def InterpretContextOkNodeAt {P1 P2 : Type} (extra : ExtraState P1 P2)
    (node : Node) : Prop :=
  (node.first.pcert.isSome = true →
    extra.first.send.isSome = true ∧ node.first.pcert.get!.2.1 =
      extra.first.send.get!.1) ∧
  (node.first.pccert.isSome = true →
    extra.first.send.isSome = true ∧ node.first.pccert.get!.2.1 =
      extra.first.send.get!.1) ∧
  (node.first.ccert.isSome = true →
    extra.first.send.isSome = true ∧ node.first.ccert.get!.2 =
      extra.first.send.get!.1)

def InterpretContextOkNodes {P1 P2 : Type} (extra : ExtraState P1 P2)
    (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
    InterpretContextOkNodeAt extra nodes[id]!.get!

def InterpretContextOkExtra {P1 P2 : Type} (extra : ExtraState P1 P2)
    (nodes : List (Option Node)) : Prop :=
  InterpretContextOkNodes extra nodes

def InterpretContextOkDeadline {P1 P2 : Type} (st : State P1 P2) : Prop :=
  (st.extra.first.send.isNone = true → st.extra.first.deadline.isNone = true) ∧
  (st.extra.first.deadline.isSome = true →
      st.time ≤ st.extra.first.deadline.get! + 1)

def InterpretContextOk {P1 P2 : Type} (st : State P1 P2) : Prop :=
  InterpretContextOkExtra st.extra st.nodes ∧
  InterpretContextOkDeadline st

def NodeCommitsBeforeTimeout {P1 P2 : Type} (extra : ExtraState P1 P2)
    (nodes : List (Option Node)) (delay : Time) (id : NodeID) : Prop :=
  let bound := AbstractHotStuffView.committingTimer delay
  id < nodes.length ∧
  nodes[id]!.isSome = true ∧
  extra.first.deadline.isSome = true
  →
  let node := nodes[id]!.get!
  if node.second.vproof.isSome then
    extra.first.deadline.get! < node.second.start + bound
  else
    extra.first.deadline.get! < node.second.time + bound

def AllNodesCommitBeforeTimeout {P1 P2 : Type} (extra : ExtraState P1 P2)
    (nodes : List (Option Node)) (delay : Time) : Prop :=
  ∀ id : NodeID, NodeCommitsBeforeTimeout extra nodes delay id

def AboutToCommit {P1 P2 : Type} (st : State P1 P2) : Prop :=
  st.extra.first.pstable = true ∧
  st.extra.first.send.isSome = true ∧
  st.extra.first.send.get!.2.isSome = true ∧

  st.extra.first.deadline.isSome = true ∧
  AllNodesCommitBeforeTimeout st.extra st.nodes st.delay ∧

  (∀ id, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
     st.nodes[id]!.get!.second.send.isNone = true)

def AllCommitDelivered (nodes : List (Option Node)) : Prop :=
  ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
    nodes[id]!.get!.first.ccert.isSome = true

def InterpretCommitting {P1 P2 : Type} (st : State P1 P2) : Prop :=
  AllCommitDelivered st.nodes ∨
  AboutToCommit st

noncomputable def interpretExtra {M1 M2 P1 P2 : Type}
    (_codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2) :
    AbstractHotStuffView.ExtraState (Private P1 P2) :=
  let params : AbstractHotStuffView.Parameters :=
    { leader0 := st.extra.first.params.leader0, duration0 :=
        st.extra.second.params.duration0,
      view := st.extra.first.params.view }
  let priv := interpretPrivate st
  { params := params, priv := priv, send := st.extra.first.send, pcerts :=
      st.extra.second.pcerts,
    committing := decide (InterpretCommitting st),
    cstable := st.extra.first.pstable, vstable := st.extra.second.pstable,
    vdeadline := st.extra.second.deadline,
    entryreach := st.extra.second.entryreach }

def interpretNodeHelper (node : Node) : AbstractHotStuffView.Node :=
  let pvote := if node.first.pvote.isSome ∧ node.first.precv.isSome then
      some (node.first.pvote.get!, node.first.precv.get!.2)
    else none
  { start := node.second.start, time := node.second.time,
    eproof := node.second.vproof.map (·.1),
    vproof := node.first.vproof,
    pvote := pvote,
    pcert := node.first.pcert.map (fun p => (p.1, p.2.1)),
    pcommit := node.first.pcert.isSome && node.first.pcvote.isSome,
    lock := node.first.pccert.map (fun p => (p.1, p.2.1)),
    cvote := node.first.pccert.isSome && node.first.cvote.isSome,
    ccert := node.first.ccert,
    vcsent := node.second.send.isSome,
    payload := node.second.send.getD none,
    nvrecv := node.second.recv }

def interpretNode {M1 M2 P1 P2 : Type}
    (_codec : Codec.Bytes (Message M1 M2)) (_st : State P1 P2)
    (_id : NodeID) (node : Node) : AbstractHotStuffView.Node :=
  interpretNodeHelper node

structure NextArgs (M1 M2 P1 P2 Nonce : Type) where
  crypto : Cryptosystem Nonce
  cparams : List (Option HotStuffViewImplementation.Parameters2)
  codec : Codec.Bytes (Message M1 M2)
  ctx0 : Context
  pcall0 : PrePrivateCall M1 M2 P1 P2
  st : State P1 P2
  tr : Transition P1 P2 Nonce
  qy : Option Query

def base1 {M1 M2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2))
    (tr : EnumeratedNetwork.Transition HotStuffViewAPI.Context Nonce)
    (ctx0 : Context) (qy : Option Query) :
    EnumeratedNetwork.Transition HotStuffRoundAPI.Context Nonce :=
  match tr with
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr
    let ctx := match qy with
      | some q => HotStuffViewImplementation.context codec evt q trctx
      | none => ctx0
    let wtr : EnumeratedNetwork.Transition Context Nonce := .local_ dest ctx l
    AbstractProtocol2Sum.lockstep1 codec wtr
  | .global g => .global g

def transition1 {M1 M2 P1 P2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (tr : Transition P1 P2 Nonce)
    (ctx0 : Context) (qy : Option Query) :
    AbstractHotStuffRound.Transition P1 Nonce :=
  { base := base1 crypto codec tr.base ctx0 qy, abs := tr.abs.first }

def transition2 {M1 M2 P1 P2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (tr : Transition P1 P2 Nonce)
    (ctx0 : Context) (qy : Option Query) :
    AbstractHSViewChangeVote.Transition P2 Nonce :=
  match tr.base with
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let ctx := match qy with
      | some q => HotStuffViewImplementation.context codec evt q trctx
      | none => ctx0
    let wtr : EnumeratedNetwork.Transition Context Nonce := .local_ dest ctx l
    { base := AbstractProtocol2Sum.lockstep2 codec wtr, abs :=
        tr.abs.second }
  | .global g => { base := .global g, abs := tr.abs.second }

def ExistsViewChangeSent (nodes : List (Option Node)) : Prop :=
  Partition.count (nodesViewChangeSent nodes) > 0

def AllViewChangeDelivered (nodes : List (Option Node)) : Prop :=
  ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
    nodes[id]!.get!.second.recv = true

def EphemeralBroadcastValidContextAt (node : Node)
    (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  node.first.vproof.isSome = true →
    (unseal_ node.first.vproof.get!.1 ()).isSome = true

def EphemeralBroadcastValidContext (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
    EphemeralBroadcastValidContextAt nodes[id]!.get! unseal_

noncomputable def summarize1 (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ) : AbstractHotStuffRound.Summary :=
  { validContext := decide (EphemeralBroadcastValidContext nodes unseal_),
    csend := AbstractHotStuffRound.computeCommitSend
      (AbstractProtocol2Sum.nodes1 nodes),
    pcsend := AbstractHotStuffRound.computePrecommitSend
      (AbstractProtocol2Sum.nodes1 nodes),
    psend := AbstractHotStuffRound.computePrepareSend
      (AbstractProtocol2Sum.nodes1 nodes),
    voted := decide (AbstractHotStuffRound.SomeVoted
        (AbstractProtocol2Sum.nodes1 nodes)),
    delivered := decide (AllCommitDelivered nodes) }

noncomputable def summarize2 (nodes : List (Option Node)) :
    AbstractHSViewChangeVote.Summary :=
  { esent := decide (ExistsViewChangeSent nodes), msent :=
      decide (MajorityViewChangeSent nodes),
    delivered := decide (AllViewChangeDelivered nodes) }

def ViewChangeValidContextAt (node : Node)
    (ctx : HSViewChangeVoteAPI.Context) : Prop :=
  (node.second.vproof.isSome = true →
      ctx.checkViewProof node.second.vproof.get!.1 () = true) ∧
  (node.second.send.isSome = true ∧ node.second.send.get!.isSome = true →
    ctx.checkPrepareCertificate node.second.send.get!.get!.1 () =
      some node.second.send.get!.get!.2)

def ViewChangeValidContext (nodes : List (Option Node))
    (ctx : HSViewChangeVoteAPI.Context) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
    ViewChangeValidContextAt nodes[id]!.get! ctx

def leader {P1 P2 : Type} (extra : ExtraState P1 P2) (size : NodeID) : NodeID :=
  ProtocolDefinitions.leader (leader0 := extra.first.params.leader0)
    (size := size) (view := extra.first.params.view)

noncomputable def proxy1 {P1 P2 Nonce : Type} (_crypto : Cryptosystem Nonce)
    (_pcall : AbstractHotStuffRound.PrivateCall P1) (st : State P1 P2)
    (node : AbstractHotStuffRound.Node) (unseal_ : PreprepareAPI.UnsealQ) :
    AbstractHotStuffRound.StateProxy P1 :=
  let leader := HotStuffViewRestriction.leader st.extra st.nodes.length
  let leaderok :=
    decide (leader < st.nodes.length ∧ st.nodes[leader]!.isSome = true ∧
    ¬ st.nodes[leader]!.get!.first.retired)
  { extra := st.extra.first, node := node, leaderok := leaderok,
      stable := st.stable,
    delay := st.delay, time := st.time, size := st.nodes.length,
    xz := summarize1 st.nodes unseal_ }

noncomputable def proxy2 {P1 P2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (pcall : AbstractHSViewChangeVote.PrivateCall P2) (st : State P1 P2)
    (tr2 : AbstractHSViewChangeVote.Transition P2 Nonce)
    (node : AbstractHSViewChangeVote.Node) :
    AbstractHSViewChangeVote.StateProxy P2 :=
  let evt2 := EnumeratedNetwork.transitionEvent crypto tr2.base
  let src := match evt2 with
    | .message msg sigs =>
      if (pcall.vote msg sigs).isSome then (pcall.vote msg sigs).get!.src else 0
    | _ => 0
  let snode := if src < st.nodes.length ∧ st.nodes[src]!.isSome = true then
      some st.nodes[src]!.get!.second
    else none
  { extra := st.extra.second, node := node, snode := snode,
    stable := st.stable, delay := st.delay, time := st.time, size :=
      st.nodes.length,
    xz := summarize2 st.nodes }

noncomputable def nextNodes {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : List (Option Node) :=
  let pcall := applyCodec args.pcall0 args.codec
  match args.tr.base with
  | .local_ dest ctx _ =>
    if dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true then
      let codec1 := AbstractProtocol2Sum.codec1 args.codec
      let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy
      let st1 :=
          proxy1 args.crypto pcall.first args.st args.st.nodes[dest]!.get!.first
          ctx.unseal_
      let rnode := AbstractHotStuffRound.nextNodeLocal pcall.first
          args.crypto codec1 st1 tr1

      let codec2 := AbstractProtocol2Sum.codec2 args.codec
      let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy
      let st2 := proxy2 args.crypto pcall.second args.st tr2
          args.st.nodes[dest]!.get!.second
      let vcnode :=
          AbstractHSViewChangeVote.nextNodeLocal pcall.second args.crypto
          codec2 st2 tr2

      args.st.nodes.set dest (some { first := rnode, second := vcnode })
    else
      args.st.nodes
  | .global _ => args.st.nodes

noncomputable def stepNodes {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Option (Node × Node) :=
  match args.tr.base with
  | .local_ dest _ _ =>
    if dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true then
      some (args.st.nodes[dest]!.get!, (nextNodes args)[dest]!.get!)
    else
      none
  | .global _ => none

noncomputable def interpretNextViewProof {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Option ViewProof :=
  match stepNodes args with
  | some (n, n') =>
    if n.first.vproof.isNone = true ∧ n'.first.vproof.isSome = true then
      some n'.first.vproof.get!.1
    else
      none
  | none => none

noncomputable def interpretNextEntryProof {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Option ViewProof :=
  match stepNodes args with
  | some (n, n') =>
    if n.second.vproof.isNone = true ∧ n'.second.vproof.isSome = true then
      some n'.second.vproof.get!.1
    else
      none
  | none => none

noncomputable def interpretNextPrepareVote {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Option ViewProof :=
  match stepNodes args with
  | some (n, n') =>
    if n.first.pvote.isNone = true ∧ n'.first.pvote.isSome = true ∧
        n'.first.precv.isSome = true then
      some n'.first.precv.get!.2
    else
      none
  | none => none

noncomputable def interpretMaliciousSend {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Option ViewProof :=
  let pcall := applyCodec args.pcall0 args.codec
  let crypto := args.crypto
  let tr := args.tr
  let st := args.st
  let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy

  match tr.base with
  | .local_ dest ctx _ =>
    if dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true then
      let st1 :=
          proxy1 args.crypto pcall.first args.st args.st.nodes[dest]!.get!.first
          ctx.unseal_

      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      if AbstractHotStuffRound.MaliciousSendTransitionOk pcall.first
          crypto st1 tr1 then
        match evt with
        | .message msg sigs =>
          let pproof := pcall.first.pproof ctx.unseal_
              st.extra.first.priv dest msg sigs
          if pproof.isSome then
            some pproof.get!
          else
            none
        | _ =>
          none
      else
        none
    else
      none
  | .global _ => none

noncomputable def InterpretNextEarlySend {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Prop :=
  (match args.tr.base with
    | .local_ _ _ (.message ..) => True
    | _ => False) ∧
  match stepNodes args with
  | some (n, n') =>
    n.second.send.isNone = true ∧ n'.second.send.isSome = true
  | none => False

noncomputable def interpretNextPrepareCertificate {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    Option (ValueCertificate × ViewValue) :=
  match stepNodes args with
  | some (n, n') =>
    if n.first.pcert.isNone = true ∧ n'.first.pcert.isSome = true then
      some (n'.first.pcert.get!.1, n'.first.pcert.get!.2.1)
    else
      none
  | none => none

noncomputable def interpretNextPrecommitCertificate {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    Option (ValueCertificate × ViewValue) :=
  match stepNodes args with
  | some (n, n') =>
    if n.first.pccert.isNone = true ∧ n'.first.pccert.isSome = true then
      some (n'.first.pccert.get!.1, n'.first.pccert.get!.2.1)
    else
      none
  | none => none

def NodeTickOk (nodes : List (Option Node)) (time : Time)
    (delay : Time) (id : NodeID) : Prop :=
  id < nodes.length ∧
  nodes[id]!.isSome = true
  →
  time ≤ nodes[id]!.get!.second.time + delay

def NodesTickOk (nodes : List (Option Node)) (time : Time)
    (delay : Time) : Prop :=
  ∀ id : NodeID, NodeTickOk nodes time delay id

def ViewChangeTickOk (nodes : List (Option Node)) (deadline : Option Time)
    (time : Time) (delay : Time) (stable : Bool) : Prop :=
  (deadline.isSome = true → time ≤ deadline.get!) ∧
  (stable = true → NodesTickOk nodes time delay)

def TickOk {P1 P2 : Type} (st : State P1 P2) : Prop :=
  AbstractHotStuffRound.TickOkHelper st.extra.first.deadline st.time ∧
  (ViewChangeTickOk st.nodes st.extra.second.deadline st.time st.delay st.stable ∧
    AbstractHSViewChangeVote.EntryreachOk st.extra.second.entryreach st.time)

noncomputable def nextExtra {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (nodes' : List (Option Node)) : ExtraState P1 P2 :=
  let pcall := applyCodec args.pcall0 args.codec
  match args.tr.base with
  | .local_ dest ctx _ =>
    let ER := AbstractHSViewChangeVote.entryreachAt pcall.second args.crypto
      (AbstractProtocol2Sum.codec2 args.codec) args.st.extra.second.entryreach
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).abs.entryreach
      args.st.stable (AbstractProtocol2Sum.state2 args.st)
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
    if dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true then
      let codec1 := AbstractProtocol2Sum.codec1 args.codec
      let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy
      let st1 :=
          proxy1 args.crypto pcall.first args.st args.st.nodes[dest]!.get!.first
          ctx.unseal_
      let xz1' := summarize1 nodes' ctx.unseal_
      let rextra :=
          AbstractHotStuffRound.nextExtra pcall.first args.crypto
          codec1 st1 xz1' tr1

      let codec2 := AbstractProtocol2Sum.codec2 args.codec
      let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy
      let st2 := proxy2 args.crypto pcall.second args.st tr2
          args.st.nodes[dest]!.get!.second
      let xz2' := summarize2 nodes'
      let vcextra := AbstractHSViewChangeVote.nextExtra pcall.second
          args.crypto codec2 st2 xz2' tr2

      { first := rextra, second := { vcextra with entryreach := ER } }
    else
      args.st.extra
  | .global _ => args.st.extra

noncomputable def next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : State P1 P2 :=
  if (match args.tr.base with | .global .tick => True | _ => False) ∧
    ¬ TickOk args.st then
    args.st
  else
    match args.tr.base with
    | .global g =>
      let rx := args.st.extra.first
      let rx' := { rx with ctxok := rx.ctxok || args.tr.abs.first.ctxok,
                           broken := rx.broken && args.tr.abs.first.broken }
      let inter := { args.st with extra := { args.st.extra with first := rx' } }
      match g with
      | .stabilize => { inter with stable := true }
      | .tick => { inter with time := args.st.time + 1 }
      | .noop => args.st
    | .local_ _ _ _ =>
      let nodes := nextNodes args
      let extra := nextExtra args nodes
      let inter := { args.st with extra := extra }
      { inter with nodes := nodes }

noncomputable def interpretTransition {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (cparams : List (Option HotStuffViewImplementation.Parameters2))
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (tr : Transition P1 P2 Nonce) (qy : Option Query) :
    AbstractHotStuffView.ExtraTransition (Private P1 P2) :=
  let spec1 := AbstractHotStuffRound.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
  let spec2 := AbstractHSViewChangeVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
  let ctx0 : Context := { first := spec1.ctx0, second := spec2.ctx0 }
  let args : NextArgs M1 M2 P1 P2 Nonce :=
    { crypto := crypto, cparams := cparams, codec := codec, ctx0 := ctx0,
        pcall0 := pcall0,
      st := st, tr := tr, qy := qy }
  let st' := next args

  let extra' := interpretExtra codec st'
  let committing' := extra'.committing

  let msend := interpretMaliciousSend args

  { priv := extra'.priv, cstable := extra'.cstable, vstable := extra'.vstable,
    msend := msend,
    prepare := interpretNextPrepareCertificate args,
    precommit := interpretNextPrecommitCertificate args,
    committing := committing', earlysend :=
      decide (InterpretNextEarlySend args),
    vproof := interpretNextViewProof args,
    eproof := interpretNextEntryProof args,
    pvote := interpretNextPrepareVote args,
    vdeadline := extra'.vdeadline, entryreach := extra'.entryreach }

def ContextStepArgs {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Prop :=
  AbstractHotStuffView.ContextStep (interpretPrivateCall args.pcall0 args.codec)
    (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
      interpretNode args.st)
    { base := args.tr.base,
      abs := interpretTransition args.pcall0 args.cparams args.crypto
        args.codec args.st args.tr args.qy }

noncomputable def measure_ {P1 P2 Message : Type}
    (_codec : Codec.Bytes Message)
    (atask : AbstractHotStuffView.Task) (st : State P1 P2) :
    Nat × ProofBuilder.AbstractTask Task :=
  match atask with
  | .commitF dest => (0, .extraF (.first { dest := dest }))
  | .terminateF dest =>
    if !st.stable then
      (2 + st.nodes.length, .stabilizeF)
    else if ¬ MajorityViewChangeSent st.nodes then
      let hpart := AbstractHotStuffView.seqHonest st.nodes
      let spart := nodesViewChangeSent st.nodes
      let nspart := Partition.compl_ spart hpart
      let id := SeqUtil.find nspart
      let left := if id ≤ st.nodes.length then st.nodes.length - id else 0
      (1 + left, .extraF (.second (.sendF id)))
    else
      (0, .extraF (.second (.receiveF dest)))
  | .relayF dest => (0, .extraF (.second (.relayF dest)))

def NodeTimedOut {P1 P2 : Type} (st : State P1 P2) (id : NodeID) : Prop :=
  id < st.nodes.length ∧
  st.nodes[id]!.isSome = true ∧
  st.nodes[id]!.get!.second.vproof.isSome = true ∧
  st.nodes[id]!.get!.second.start +
    AbstractHotStuffView.committingTimer st.delay < st.time

def NoNodesTimedOut {P1 P2 : Type} (st : State P1 P2) : Prop :=
  ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    ¬ NodeTimedOut st id

def EntryProofBare (vcvproof : Option (ViewProof × ViewValue ×
      Option ValueCertificate)) : Prop :=
  vcvproof.isSome = true →
    vcvproof.get!.2.1 = none ∧ vcvproof.get!.2.2 = none

def PvoteMatch (node : AbstractHotStuffRound.Node) : Prop :=
  node.pvote.isSome = true →
    node.precv.isSome = true ∧ node.pvote.get! = node.precv.get!.1

theorem nodes1_getElem (nodes : List (Option Node)) (i : Nat)
    (h : i < (AbstractProtocol2Sum.nodes1 nodes).length) :
    (AbstractProtocol2Sum.nodes1 nodes)[i] =
      Option.map (fun n => n.first)
      (nodes[i]'(by simpa [AbstractProtocol2Sum.nodes1] using h)) := by
  simp only [AbstractProtocol2Sum.nodes1, Dafny.Seq.getElem_gen,
      Fin.getElem_fin]
  split <;> simp_all

theorem nodes2_getElem (nodes : List (Option Node)) (i : Nat)
    (h : i < (AbstractProtocol2Sum.nodes2 nodes).length) :
    (AbstractProtocol2Sum.nodes2 nodes)[i] =
      Option.map (fun n => n.second)
      (nodes[i]'(by simpa [AbstractProtocol2Sum.nodes2] using h)) := by
  simp only [AbstractProtocol2Sum.nodes2, Dafny.Seq.getElem_gen,
      Fin.getElem_fin]
  split <;> simp_all

theorem nodes1_getElem! (nodes : List (Option Node)) (i : Nat) :
    (AbstractProtocol2Sum.nodes1 nodes)[i]! =
      Option.map (fun n => n.first) nodes[i]! := by
  have hl := AbstractProtocol2Sum.nodes1_spec nodes
  by_cases h : i < nodes.length
  · rw [getElem!_pos nodes i h, getElem!_pos _ i (by omega), nodes1_getElem]
  · rw [getElem!_neg nodes i h, getElem!_neg _ i (by omega)]; rfl

theorem nodes2_getElem! (nodes : List (Option Node)) (i : Nat) :
    (AbstractProtocol2Sum.nodes2 nodes)[i]! =
      Option.map (fun n => n.second) nodes[i]! := by
  have hl := AbstractProtocol2Sum.nodes2_spec nodes
  by_cases h : i < nodes.length
  · rw [getElem!_pos nodes i h, getElem!_pos _ i (by omega), nodes2_getElem]
  · rw [getElem!_neg nodes i h, getElem!_neg _ i (by omega)]; rfl

theorem seqHonest_nodes1 (nodes : List (Option Node)) :
    AbstractHotStuffView.seqHonest nodes = AbstractHotStuffRound.seqHonest
        (AbstractProtocol2Sum.nodes1 nodes) := by
  have hl := AbstractProtocol2Sum.nodes1_spec nodes
  apply List.ext_getElem
  · simp [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes,
        AbstractHotStuffRound.seqHonest, hl,
        -AbstractProtocol2Sum.nodes1_length,
        -AbstractProtocol2Sum.nodes2_length]
  · intro i h1 h2
    simp only [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes,
      AbstractHotStuffRound.seqHonest, List.getElem_map]
    rw [nodes1_getElem]; simp

theorem seqHonest_nodes2 (nodes : List (Option Node)) :
    AbstractHotStuffView.seqHonest nodes = AbstractHSViewChangeVote.seqHonest
        (AbstractProtocol2Sum.nodes2 nodes) := by
  have hl := AbstractProtocol2Sum.nodes2_spec nodes
  apply List.ext_getElem
  · simp [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes,
        AbstractHSViewChangeVote.seqHonest, hl,
        -AbstractProtocol2Sum.nodes1_length,
        -AbstractProtocol2Sum.nodes2_length]
  · intro i h1 h2
    simp only [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes,
      AbstractHSViewChangeVote.seqHonest, List.getElem_map]
    rw [nodes2_getElem]; simp

def CvoteIsFlagNodeAt (node : Node) : Prop :=
  ¬ node.first.retired ∧
  AbstractHotStuffRound.CvoteIsFlagAt node.first ∧
  AbstractHotStuffRound.PcvoteIsFlagAt node.first

theorem commit_send_bridge (nodes : List (Option Node))
    (h : ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
      CvoteIsFlagNodeAt nodes[id]!.get!) :
    AbstractHotStuffRound.nodesCommitSends
      (AbstractProtocol2Sum.nodes1 nodes) = nodesCommitSends nodes ∧
    AbstractHotStuffRound.computeCommitSend
      (AbstractProtocol2Sum.nodes1 nodes) = computeCommitSend nodes := by
  have hl := AbstractProtocol2Sum.nodes1_spec nodes
  have key : ∀ n : Node, CvoteIsFlagNodeAt n →
      n.first.cvote = (if n.first.pccert.isSome = true ∧
        n.first.cvote.isSome = true then some n.first.pccert.get!.2.1
        else none) := by
    rintro n ⟨hr, hf, -⟩
    have e := hf hr
    rcases hp : n.first.pccert with _ | ⟨a, b, c⟩
    · simp only [hp] at e; simp [e]
    · cases c <;> simp only [hp] at e <;> simp [e]
  have hN : AbstractHotStuffRound.nodesCommitSends
      (AbstractProtocol2Sum.nodes1 nodes) = nodesCommitSends nodes := by
    apply List.ext_getElem
    · simp [nodesCommitSends, AbstractHotStuffRound.nodesCommitSends, hl,
          -AbstractProtocol2Sum.nodes1_length,
          -AbstractProtocol2Sum.nodes2_length]
    · intro i h1 h2
      have hi : i < nodes.length := by simpa [nodesCommitSends] using h2
      simp only [nodesCommitSends, AbstractHotStuffRound.nodesCommitSends,
        Dafny.Seq.getElem_gen, Fin.getElem_fin]
      rw [nodes1_getElem]
      have hc := h i
      rw [getElem!_pos nodes i hi] at hc
      cases hn : nodes[i] with
      | none => simp
      | some n =>
        rw [hn] at hc
        have e := key n (hc ⟨hi, rfl⟩)
        simp only [Option.map_some, Option.isSome_some, Option.get!_some,
          true_and]
        exact e
  refine ⟨hN, ?_⟩
  rw [AbstractHotStuffRound.computeCommitSend_eq]
  simp only [computeCommitSend, hN, ← seqHonest_nodes1, nodes1_getElem!, ← hl]
  generalize SeqUtil.find _ = id
  by_cases hid : id < nodes.length
  · have hc := h id
    cases hn : nodes[id]! with
    | none => simp
    | some n =>
      rw [hn] at hc
      have e := key n (hc ⟨hid, rfl⟩)
      simp only [hid, Option.map_some, Option.isSome_some, Option.get!_some,
        true_and]
      simpa using e
  · simp [hid]

def NodeInvar {P1 P2 : Type} (st : State P1 P2) (id : NodeID) : Prop :=
  id < st.nodes.length ∧
  st.nodes[id]!.isSome = true
  →
  let node := st.nodes[id]!.get!
  (node.second.time ≤ st.time) ∧
  (node.second.start ≤ node.second.time) ∧
  (node.second.vproof.isNone = true → node.second.start = 0) ∧
  (node.second.vproof.isNone = true → node.second.send.isNone = true) ∧
  EntryProofBare node.second.vproof ∧
  CvoteIsFlagNodeAt node ∧
  (node.first.pcert.isSome = true ∨ node.first.pccert.isSome = true →
    st.extra.first.send.isSome = true) ∧
  PvoteMatch node.first

def NodesInvar {P1 P2 : Type} (st : State P1 P2) : Prop :=
  ∀ id : NodeID, NodeInvar st id

def RoundLatchOk {P1 P2 : Type} (st : State P1 P2) : Prop :=
  st.extra.first.ctxok = true ∧ st.extra.first.broken = false

def EngagedEnteredInv {P1 P2 : Type} (st : State P1 P2) : Prop :=
  ∀ id, id < st.nodes.length → st.nodes[id]!.isSome = true →
    (st.nodes[id]!.get!.first.precv.isSome = true ∨
      st.nodes[id]!.get!.first.pcert.isSome = true ∨
      st.nodes[id]!.get!.first.pccert.isSome = true ∨
      st.nodes[id]!.get!.first.ccert.isSome = true ∨
      st.nodes[id]!.get!.first.vproof.isSome = true) →
    st.nodes[id]!.get!.second.vproof.isSome = true

def Invar {P1 P2 Message Nonce : Type} (_crypto : Cryptosystem Nonce)
    (_codec : Codec.Bytes Message) (st : State P1 P2) : Prop :=
  let leader := AbstractHotStuffRound.leader st.extra.first.params
    st.nodes.length
  (st.extra.first.send.isSome = true ∧
    st.extra.first.send.get!.2.isSome = true →
    leader < st.nodes.length ∧ st.nodes[leader]!.isSome = true) ∧
  st.extra.first.params.view = st.extra.second.params.view ∧

  (st.extra.second.deadline.isSome = true →
    st.extra.second.deadline.get! ≤ st.time + (st.delay + 1) + (st.delay + 1)) ∧
  (¬ MajorityViewChangeSent st.nodes → st.extra.second.deadline.isNone = true) ∧

  NodesInvar st ∧
  0 < Partition.count (AbstractHotStuffView.seqHonest st.nodes) ∧
  InterpretContextOk st ∧
  RoundLatchOk st ∧ EngagedEnteredInv st

theorem commit_send_bridge_invar {P1 P2 : Type} (st : State P1 P2)
    (h : NodesInvar st) : AbstractHotStuffRound.nodesCommitSends
      (AbstractProtocol2Sum.nodes1 st.nodes) =
      nodesCommitSends st.nodes ∧ AbstractHotStuffRound.computeCommitSend
      (AbstractProtocol2Sum.nodes1 st.nodes) =
      computeCommitSend st.nodes ∧ AbstractHotStuffRound.NoneRetiredNodes
      (AbstractProtocol2Sum.nodes1 st.nodes) := by
  have hc : ∀ id : NodeID, id < st.nodes.length ∧
      st.nodes[id]!.isSome = true → CvoteIsFlagNodeAt st.nodes[id]!.get! :=
        fun id hid => (h id hid).2.2.2.2.2.1
  obtain ⟨h1, h2⟩ := commit_send_bridge st.nodes hc
  refine ⟨h1, h2, ?_⟩
  have hl := AbstractProtocol2Sum.nodes1_spec st.nodes
  rw [AbstractHotStuffRound.noneRetiredNodes_iff]
  rintro id ⟨hid, hs⟩
  rw [nodes1_getElem!] at hs ⊢
  rw [← hl] at hid
  cases hn : st.nodes[id]! with
  | none => rw [hn] at hs; simp at hs
  | some n =>
    have := (hc id ⟨hid, by rw [hn]; rfl⟩).1
    rw [hn] at this
    simpa using this

noncomputable def QueryValidity {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Prop :=
  let spec1 := AbstractHotStuffRound.spec (Private := P1) (Message := M1)
    (Nonce := Nonce)
  let spec2 := AbstractHSViewChangeVote.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)
  let qyp := AbstractProtocol2Sum.QueryOk
    (spec1.Qyp args.crypto (AbstractProtocol2Sum.codec1 args.codec)
      args.pcall0.first)
    (spec2.Qyp args.crypto (AbstractProtocol2Sum.codec2 args.codec)
      args.pcall0.second)
  ProofBuilder.QueryValidity args.crypto args.codec qyp args.st
    args.tr.base args.qy

end HotStuffViewRestriction
