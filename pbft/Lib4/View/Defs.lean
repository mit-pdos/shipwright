import Framework.Pbftaux.Spec.AbstractProtocol2Sum
import Lib4.EphemeralBroadcast.Guards
import Lib4.Pbft3.JoinToView
import Lib4.Pbft3.ViewImplementation
import Lib4.View.Guards
import Lib4.ViewChangeVote.Guards
import Lib4.View.AbstractProtocol2ViewChange

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ViewRestriction

abbrev ExtraState (P1 P2 : Type) :=
  JoinToView.X2 (AbstractEphemeralBroadcast.ExtraState P1)
    (AbstractViewChangeVote.ExtraState P2)

abbrev Node :=
    JoinToView.X2 AbstractEphemeralBroadcast.Node AbstractViewChangeVote.Node

abbrev State (P1 P2 : Type) :=
    ProofBuilder.AbstractState (ExtraState P1 P2) Node

abbrev ExtraTransition (P1 P2 : Type) :=
  JoinToView.X2 (AbstractEphemeralBroadcast.ExtraTransition P1)
    (AbstractViewChangeVote.ExtraTransition P2)

abbrev Context :=
    JoinToView.X2 EphemeralBroadcastAPI.Context ViewChangeVoteAPI.Context

abbrev Transition (P1 P2 Nonce : Type) :=
  AbstractNetwork.Transition ViewAPI.Context Nonce (ExtraTransition P1 P2)

abbrev Query :=
    JoinToView.X2 EphemeralBroadcastAPI.Query ViewChangeVoteAPI.Query

abbrev Task :=
    JoinToView.U2 AbstractEphemeralBroadcast.Task AbstractViewChangeVote.Task

abbrev Message (M1 M2 : Type) := JoinToView.U2 M1 M2

abbrev sig (PC P1 P2 M : Type) :
    ProofBuilder.Sig ViewImplementation.Parameters2 PC M :=
  .mk (ExtraState P1 P2) (ExtraTransition P1 P2) Node Context Query Task

abbrev Vertex (PC P1 P2 M Nonce : Type) :=
  ProofBuilder.Vertex (sig PC P1 P2 M) Nonce

abbrev PrePrivateCall (M1 M2 P1 P2 : Type) := JoinToView.X2
  (Codec.Bytes M1 → AbstractEphemeralBroadcast.PrivateCall P1)
  (Codec.Bytes M2 → AbstractViewChangeVote.PrivateCall P2)

abbrev PrivateCall (P1 P2 : Type) := JoinToView.X2
  (AbstractEphemeralBroadcast.PrivateCall P1)
  (AbstractViewChangeVote.PrivateCall P2)

def applyCodec {M1 M2 P1 P2 : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) : PrivateCall P1 P2 :=
  { first := pcall0.first (AbstractProtocol2ViewChange.codec1 codec),
    second := pcall0.second (AbstractProtocol2ViewChange.codec2 codec) }

structure Private (P1 P2 : Type) where
  extra : ExtraState P1 P2
  nodes : List (Option Node)

abbrev Edge (P1 P2 Message Nonce : Type) := ProofBuilder.AbstractEdge
  (ExtraState P1 P2)
  (AbstractView.ExtraState (Private P1 P2))
  (ExtraTransition P1 P2)
  (AbstractView.ExtraTransition (Private P1 P2))
  Node
  AbstractView.Node
  Message
  Query
  ViewAPI.Context
  Nonce
  Task
  AbstractView.Task
  Nat

def nodesCommitSends (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    if nodes[i].isSome ∧ nodes[i].get!.first.pcert.isSome ∧
        nodes[i].get!.first.cvote.isSome then
      some nodes[i].get!.first.pcert.get!.2
    else
      none)

theorem nodesCommitSends_spec (nodes : List (Option Node)) :
    nodes.length = (nodesCommitSends nodes).length := by
  simp [nodesCommitSends]

noncomputable def computeCommitSend (nodes : List (Option Node)) :
    Option ViewValue :=
  let honest := Partition.count (AbstractView.seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesCommitSends nodes))
  if id < nodes.length ∧ nodes[id]!.isSome ∧
      nodes[id]!.get!.first.pcert.isSome ∧
      nodes[id]!.get!.first.cvote.isSome then
    some nodes[id]!.get!.first.pcert.get!.2
  else
    none

noncomputable def interpretCommit {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (pcall : PrivateCall P1 P2)
    (pfcheck : ViewAPI.CheckViewProofQ) (priv : Private P1 P2)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) : Option
      (ValueCertificate × ViewValue) :=
  let phase := pcall.first.phase pfcheck priv.extra.first.priv id msg sigs
  match codec.dec msg, phase with
  | some (.broadcast _), .commit cert val =>
    let csend := computeCommitSend priv.nodes
    if csend.isSome ∧ val ≠ csend.get! then
      none
    else
      some (cert, val)
  | _, _ => none

noncomputable def interpretViewProof {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (pcall : PrivateCall P1 P2)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : Private P1 P2)
    (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewProof :=
  let ovote := pcall.second.vote msg sigs
  match codec.dec msg with
  | none => none
  | some (.viewChange _) =>
    if ovote.isSome ∧ id < priv.nodes.length ∧ priv.nodes[id]!.isSome ∧
        ovote.get!.src < priv.nodes.length then
      let node := priv.nodes[id]!.get!.second
      let snode := if priv.nodes[ovote.get!.src]!.isSome then
          some priv.nodes[ovote.get!.src]!.get!.second
        else none
      if AbstractViewChangeVote.MessageEnterOk pcall.second node
          snode ovote.get! (ViewAPI.checkViewProof unseal_) then
        some ovote.get!.proof
      else
        none
    else
      none
  | some (.broadcast _) =>
    pcall.first.vproof unseal_ priv.extra.first.priv id msg sigs

def checkPrepareCertificate {P1 : Type} (view : View) (priv : P1)
    (checkCurrentCertificate : P1 → ValueCertificate → Option ViewValue)
    (checkEarlierCertificate : ViewAPI.CheckPrepareCertificateQ) :
    ViewAPI.CheckPrepareCertificateQ :=
  fun (pcert : ValueCertificate) =>
    let res := checkCurrentCertificate priv pcert
    if pcert.view = view then
      fun () => res
    else
      checkEarlierCertificate pcert

noncomputable def interpretAddPrepareCertificate {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (pcall : PrivateCall P1 P2)
    (priv : Private P1 P2) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) (eccheck : ViewAPI.CheckPrepareCertificateQ)
    (pfcheck : ViewAPI.CheckViewProofQ) : Option ValueCertificate :=
  let ovote := pcall.second.vote msg sigs
  let ccheck := checkPrepareCertificate priv.extra.second.params.view
    priv.extra.first.priv pcall.first.certx eccheck
  if ovote.isSome ∧ ovote.get!.pcert.isSome ∧
      pcall.second.Pcert' priv.extra.second.priv id msg sigs ccheck pfcheck then
    let pcert := ovote.get!.pcert.get!
    let oval := ccheck pcert ()
    if oval.isSome then
      match codec.dec msg with
      | some (.viewChange _) => some pcert
      | _ => none
    else
      none
  else
    none

def interpretCheckCurrentPrepareCertificate {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (pcall : PrivateCall P1 P2)
    (priv : Private P1 P2) (pcert : ValueCertificate) : Option ViewValue :=
  pcall.first.certx priv.extra.first.priv pcert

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
  Quorum.majority (Partition.count (AbstractView.seqHonest nodes))
    (Partition.count (nodesViewChangeSent nodes)) = true

noncomputable def interpretEnterNewView {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (pcall : PrivateCall P1 P2)
    (vccheck : ViewAPI.CheckViewProofQ)
    (eccheck : ViewAPI.CheckPrepareCertificateQ) (priv : Private P1 P2)
    (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewValue :=
  let ccheck := checkPrepareCertificate priv.extra.second.params.view
    priv.extra.first.priv pcall.first.certx eccheck
  let ovote := pcall.second.vote msg sigs
  if id < priv.nodes.length ∧ priv.nodes[id]!.isSome ∧ ovote.isSome ∧
      ovote.get!.src < priv.nodes.length ∧
      (match codec.dec
          msg with | some (.viewChange _) => True | _ => False) then
    let node := priv.nodes[id]!.get!.second
    let snode0 := priv.nodes[ovote.get!.src]!
    let snode := match snode0 with
      | some n => some n.second
      | none => none
    if AbstractViewChangeVote.MessageReceiveOk pcall.second codec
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
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (pcall : PrivateCall P1 P2)
    (priv : Private P1 P2) (pcertx : (ValueCertificate →
        Option ViewValue)) : ViewProof → Option (Option ValueCertificate) :=
  pcall.second.vcertx priv.extra.second.priv pcertx

noncomputable def interpretPrivateCall {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) :
    AbstractView.PrivateCall (Private P1 P2) :=
  let pcall := applyCodec pcall0 codec
  { commit := interpretCommit codec pcall,
    nvrecv := interpretEnterNewView codec pcall,
    vproof := interpretViewProof codec pcall,
    pcertx := interpretCheckCurrentPrepareCertificate codec pcall,
    vcertx := interpretCheckViewProof codec pcall,
    pcert' := interpretAddPrepareCertificate codec pcall }

def interpretPrivate {P1 P2 : Type} (st : State P1 P2) : Private P1 P2 :=
  { extra := st.extra, nodes := st.nodes }

def InterpretContextOkNodeAt {P1 P2 : Type} (extra : ExtraState P1 P2)
    (node : Node) : Prop :=
  node.first.pcert.isSome = true →
    extra.first.send.isSome = true ∧ node.first.pcert.get!.2 =
      extra.first.send.get!.1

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
    (nodes : List (Option Node)) (id : NodeID) : Prop :=
  let duration :=
    ProtocolDefinitions.duration (duration0 := extra.second.params.duration0)
    (size := nodes.length) (view := extra.second.params.view)

  id < nodes.length ∧
  nodes[id]!.isSome = true ∧
  extra.first.deadline.isSome = true
  →
  let node := nodes[id]!.get!
  if node.second.vproof.isSome then
    extra.first.deadline.get! < node.second.start + duration
  else
    extra.first.deadline.get! < node.second.time + duration

def AllNodesCommitBeforeTimeout {P1 P2 : Type} (extra : ExtraState P1 P2)
    (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, NodeCommitsBeforeTimeout extra nodes id

def AboutToCommit {P1 P2 : Type} (st : State P1 P2) : Prop :=
  st.extra.first.pstable = true ∧
  st.extra.first.send.isSome = true ∧
  st.extra.first.send.get!.2.isSome = true ∧

  st.extra.first.deadline.isSome = true ∧
  AllNodesCommitBeforeTimeout st.extra st.nodes

def AllCommitDelivered (nodes : List (Option Node)) : Prop :=
  ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
    nodes[id]!.get!.first.ccert.isSome = true

def InterpretCommitting {P1 P2 : Type} (st : State P1 P2) : Prop :=
  AllCommitDelivered st.nodes ∨
  AboutToCommit st

noncomputable def interpretExtra {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2) :
    AbstractView.ExtraState (Private P1 P2) :=
  let params : AbstractView.Parameters :=
    { leader0 := st.extra.first.params.leader0, duration0 :=
        st.extra.second.params.duration0,
      view := st.extra.first.params.view }
  let priv := interpretPrivate st
  { params := params, priv := priv, send := st.extra.first.send, pcerts :=
      st.extra.second.pcerts,
    committing := decide (InterpretCommitting st),
    cstable := st.extra.first.pstable, vstable := st.extra.second.pstable,
    vdeadline := st.extra.second.deadline }

def interpretNodeHelper (node : Node) : AbstractView.Node :=
  let pcert := if node.second.send.isSome then node.second.send.get!
    else node.first.pcert
  let pcommit := node.first.pcert.isSome && node.first.cvote.isSome
  { start := node.second.start, time := node.second.time, vproof :=
      node.first.vproof, pcert := pcert,
    pcommit := pcommit, ccert := node.first.ccert.map (·.2), vcsent :=
      node.second.send.isSome,
    nvrecv := node.second.recv }

def interpretNode {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2)
    (id : NodeID) (node : Node) : AbstractView.Node :=
  interpretNodeHelper node

structure NextArgs (M1 M2 P1 P2 Nonce : Type) where
  crypto : Cryptosystem Nonce
  cparams : List (Option ViewImplementation.Parameters2)
  codec : Codec.Bytes (JoinToView.U2 M1 M2)
  ctx0 : Context
  pcall0 : PrePrivateCall M1 M2 P1 P2
  st : State P1 P2
  tr : Transition P1 P2 Nonce
  qy : Option Query

def base1 {M1 M2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (tr : EnumeratedNetwork.Transition ViewAPI.Context Nonce) (ctx0 : Context)
    (qy : Option Query) :
    EnumeratedNetwork.Transition EphemeralBroadcastAPI.Context Nonce :=
  match tr with
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr
    let ctx := match qy with
      | some q => ViewImplementation.context codec evt q trctx
      | none => ctx0
    let wtr : EnumeratedNetwork.Transition Context Nonce := .local_ dest ctx l
    AbstractProtocol2ViewChange.lockstep1 codec wtr
  | .global g => .global g

def transition1 {M1 M2 P1 P2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (tr : Transition P1 P2 Nonce)
    (ctx0 : Context) (qy : Option Query) :
    AbstractEphemeralBroadcast.Transition P1 Nonce :=
  { base := base1 crypto codec tr.base ctx0 qy, abs := tr.abs.first }

def transition2 {M1 M2 P1 P2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (tr : Transition P1 P2 Nonce)
    (ctx0 : Context) (qy : Option Query) :
    AbstractViewChangeVote.Transition P2 Nonce :=
  match tr.base with
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let ctx := match qy with
      | some q => ViewImplementation.context codec evt q trctx
      | none => ctx0
    let wtr : EnumeratedNetwork.Transition Context Nonce := .local_ dest ctx l
    let rtr :
        AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2) :=
      { base := wtr, abs := tr.abs }
    { base := AbstractProtocol2ViewChange.lockstep2 codec rtr.base, abs :=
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
    (unseal_ : PreprepareAPI.UnsealQ) : AbstractEphemeralBroadcast.Summary :=
  { csend := AbstractEphemeralBroadcast.computeCommitSend
      (AbstractProtocol2ViewChange.nodes1 nodes),
    voted := decide (AbstractEphemeralBroadcast.SomeVoted
        (AbstractProtocol2ViewChange.nodes1 nodes)),
    delivered := decide (AllCommitDelivered nodes) }

noncomputable def summarize2 (nodes : List (Option Node)) :
    AbstractViewChangeVote.Summary :=
  { esent := decide (ExistsViewChangeSent nodes), msent :=
      decide (MajorityViewChangeSent nodes),
    delivered := decide (AllViewChangeDelivered nodes) }

def ViewChangeValidContextAt (node : Node) (ctx : ViewChangeVoteAPI.Context) :
    Prop :=
  (node.second.vproof.isSome = true →
      ctx.checkViewProof node.second.vproof.get!.1 () = true) ∧
  (node.second.send.isSome = true ∧ node.second.send.get!.isSome = true →
    ctx.checkPrepareCertificate node.second.send.get!.get!.1 () =
      some node.second.send.get!.get!.2)

def ViewChangeValidContext (nodes : List (Option Node))
    (ctx : ViewChangeVoteAPI.Context) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
    ViewChangeValidContextAt nodes[id]!.get! ctx

def leader {P1 P2 : Type} (extra : ExtraState P1 P2) (size : NodeID) : NodeID :=
  ProtocolDefinitions.leader (leader0 := extra.first.params.leader0)
    (size := size) (view := extra.first.params.view)

noncomputable def proxy1 {P1 P2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (pcall : AbstractEphemeralBroadcast.PrivateCall P1) (st : State P1 P2)
    (node : AbstractEphemeralBroadcast.Node) (unseal_ : PreprepareAPI.UnsealQ) :
    AbstractEphemeralBroadcast.StateProxy P1 :=
  let leader := ViewRestriction.leader st.extra st.nodes.length
  let leaderok :=
    decide (leader < st.nodes.length ∧ st.nodes[leader]!.isSome = true ∧
    ¬ st.nodes[leader]!.get!.first.retired)
  { extra := st.extra.first, node := node, leaderok := leaderok,
      stable := st.stable,
    delay := st.delay, time := st.time, size := st.nodes.length,
    xz := summarize1 st.nodes unseal_ }

noncomputable def proxy2 {P1 P2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (pcall : AbstractViewChangeVote.PrivateCall P2) (st : State P1 P2)
    (tr2 : AbstractViewChangeVote.Transition P2 Nonce)
    (node : AbstractViewChangeVote.Node) :
    AbstractViewChangeVote.StateProxy P2 :=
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

noncomputable def interpretNextViewProof {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    Option ViewProof :=
  let pcall := applyCodec args.pcall0 args.codec
  let st := args.st
  let tr := args.tr

  match tr.base, args.qy with
  | .local_ id ctx _, some _ =>
    if id < st.nodes.length ∧ st.nodes[id]!.isSome = true then
      let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy
      let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy
      let st1 := proxy1 args.crypto pcall.first args.st
          args.st.nodes[id]!.get!.first ctx.pp.unseal_
      let st2 := proxy2 args.crypto pcall.second args.st tr2
          args.st.nodes[id]!.get!.second
      let evt1 := EnumeratedNetwork.transitionEvent args.crypto tr1.base
      let evt2 := EnumeratedNetwork.transitionEvent args.crypto tr2.base
      if st.nodes[id]!.get!.first.vproof.isNone then
        match evt1 with
        | .message msg1 sigs1 =>
          match tr1.base with
          | .local_ dest1 ctx1 _ =>
            let vproof :=
                pcall.first.vproof ctx1.unseal_ st1.extra.priv dest1 msg1 sigs1
            let pproof :=
                pcall.first.pproof ctx1.unseal_ st1.extra.priv dest1 msg1 sigs1

            if vproof.isSome ∧ (ctx1.unseal_ vproof.get! ()).isSome then
              vproof
            else if pproof.isSome ∧ (ctx1.unseal_ pproof.get! ()).isSome ∧
                st.nodes[id]!.get!.second.send.isNone then
              pproof
            else
              none
          | .global _ =>
            none
        | _ =>
          match evt2 with
          | .message msg2 sigs2 =>
            let vcvote := pcall.second.vote msg2 sigs2
            if vcvote.isSome ∧ vcvote.get!.src < st2.size ∧
                AbstractViewChangeVote.MessageEnterOk pcall.second st2.node
                  st2.snode vcvote.get!
                  (ViewAPI.checkViewProof ctx.pp.unseal_) then
              some vcvote.get!.proof
            else
              none
          | _ => none
      else
        none
    else
      none
  | _, _ => none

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
          ctx.pp.unseal_

      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      if AbstractEphemeralBroadcast.MaliciousSendTransitionOk pcall.first
          crypto st1 tr1 then
        match evt with
        | .message msg sigs =>
          let pproof := pcall.first.pproof ctx.pp.unseal_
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
  let pcall := applyCodec args.pcall0 args.codec
  let evt := EnumeratedNetwork.transitionEvent args.crypto args.tr.base
  let codec := args.codec
  match evt with
  | .message msg sigs =>
    match codec.dec msg with
    | some (.viewChange _) =>
      let ovote := pcall.second.vote msg sigs
      match args.tr.base with
      | .local_ dest _ _ =>
        if ovote.isSome ∧ ovote.get!.src < args.st.nodes.length ∧
            dest < args.st.nodes.length ∧
            args.st.nodes[dest]!.isSome = true then
          let tr2 :=
              transition2 args.crypto args.codec args.tr args.ctx0 args.qy
          let sp2 := proxy2 args.crypto pcall.second args.st tr2
              args.st.nodes[dest]!.get!.second
          AbstractViewChangeVote.NodeEarlySendOk pcall.second ovote.get! sp2 tr2
        else
          False
      | .global _ => False
    | _ => False
  | _ => False

def NextPrepareCertificateOk {P1 P2 Nonce : Type} (pcall : PrivateCall P1 P2)
    (st : State P1 P2) (tr : Transition P1 P2 Nonce) : Prop :=
  tr.abs.first.prepare.isSome = true
  →
  let pcrt :=
    { tr.abs.first.prepare.get! with view := st.extra.first.params.view }
  st.extra.first.send.isSome = true →
    pcall.first.certx st.extra.first.priv pcrt = some st.extra.first.send.get!.1

noncomputable def InterpretNextPrepareCertificateCond {M1 M2 P1 P2 Nonce : Type}
    (pcall : PrivateCall P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2)
    (tr : Transition P1 P2 Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let csend := computeCommitSend st.nodes
  let codec1 := AbstractProtocol2ViewChange.codec1 codec

  st.extra.first.send.isSome = true ∧
  match tr.base with
  | .local_ dest ctx _ =>
    dest < st.nodes.length ∧
    st.nodes[dest]!.isSome = true ∧
    tr.abs.first.prepare.isSome = true ∧
    (match evt with
      | .message msg _ =>
        (match codec.dec msg with
          | some (.broadcast _) => True
          | _ => False)
      | _ => False) ∧
    st.nodes[dest]!.get!.second.send.isNone = true ∧
    NextPrepareCertificateOk pcall st tr ∧
    ¬ AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec1 ctx.pp.unseal_
      pcall.first csend
      st.nodes.length st.extra.first.priv st.nodes[dest]!.get!.first dest evt
  | .global _ => False

noncomputable def interpretNextPrepareCertificate {M1 M2 P1 P2 Nonce : Type}
    (pcall : PrivateCall P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2)
    (tr : Transition P1 P2 Nonce) : Option (ValueCertificate × ViewValue) :=
  if InterpretNextPrepareCertificateCond pcall crypto codec st tr then
    some (tr.abs.first.prepare.get!, st.extra.first.send.get!.1)
  else
    none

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
  AbstractEphemeralBroadcast.TickOkHelper st.extra.first.deadline st.time ∧
  ViewChangeTickOk st.nodes st.extra.second.deadline st.time st.delay st.stable

noncomputable def nextNodes {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : List (Option Node) :=
  let pcall := applyCodec args.pcall0 args.codec
  match args.tr.base with
  | .local_ dest ctx _ =>
    if dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true then
      let codec1 := AbstractProtocol2ViewChange.codec1 args.codec
      let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy
      let st1 :=
          proxy1 args.crypto pcall.first args.st args.st.nodes[dest]!.get!.first
          ctx.pp.unseal_
      let ebnode := AbstractEphemeralBroadcast.nextNodeLocal pcall.first
          args.crypto codec1 st1 tr1

      let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy
      let st2 := proxy2 args.crypto pcall.second args.st tr2
          args.st.nodes[dest]!.get!.second
      let vcnode :=
          AbstractViewChangeVote.nextNodeLocal pcall.second args.crypto
          args.codec st2 tr2

      args.st.nodes.set dest (some { first := ebnode, second := vcnode })
    else
      args.st.nodes
  | .global _ => args.st.nodes

noncomputable def nextExtra {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (nodes' : List (Option Node)) : ExtraState P1 P2 :=
  let pcall := applyCodec args.pcall0 args.codec
  match args.tr.base with
  | .local_ dest ctx _ =>
    if dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true then
      let codec1 := AbstractProtocol2ViewChange.codec1 args.codec
      let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy
      let st1 :=
          proxy1 args.crypto pcall.first args.st args.st.nodes[dest]!.get!.first
          ctx.pp.unseal_
      let xz1' := summarize1 nodes' ctx.pp.unseal_
      let ebextra :=
          AbstractEphemeralBroadcast.nextExtra pcall.first args.crypto
          codec1 st1 xz1' tr1

      let codec2 := AbstractProtocol2ViewChange.codec2 args.codec
      let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy
      let st2 := proxy2 args.crypto pcall.second args.st tr2
          args.st.nodes[dest]!.get!.second
      let xz2' := summarize2 nodes'
      let vcextra := AbstractViewChangeVote.nextExtra pcall.second args.crypto
          codec2 st2 xz2' tr2

      { first := ebextra, second := vcextra }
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
      let inter := args.st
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
    (cparams : List (Option ViewImplementation.Parameters2))
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2)
    (tr : Transition P1 P2 Nonce) (qy : Option Query) :
    AbstractView.ExtraTransition (Private P1 P2) :=
  let spec1 := AbstractEphemeralBroadcast.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
  let spec2 := AbstractViewChangeVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
  let ctx0 : Context := { first := spec1.ctx0, second := spec2.ctx0 }
  let args : NextArgs M1 M2 P1 P2 Nonce :=
    { crypto := crypto, cparams := cparams, codec := codec, ctx0 := ctx0,
        pcall0 := pcall0,
      st := st, tr := tr, qy := qy }
  let st' := next args

  let extra' := interpretExtra codec st'
  let committing' := extra'.committing

  let pcall := applyCodec pcall0 codec

  let msend := interpretMaliciousSend args

  let prepare := interpretNextPrepareCertificate pcall crypto codec st tr

  { priv := extra'.priv, cstable := extra'.cstable, vstable := extra'.vstable,
    msend := msend, prepare := prepare,
    committing := committing', earlysend :=
      decide (InterpretNextEarlySend args),
    vproof := interpretNextViewProof args, vdeadline := extra'.vdeadline }

def ContextStepArgs {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Prop :=
  AbstractView.ContextStep (interpretPrivateCall args.pcall0 args.codec)
    (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
      interpretNode args.st)
    { base := args.tr.base,
      abs := interpretTransition args.pcall0 args.cparams args.crypto
        args.codec args.st args.tr args.qy }

noncomputable def measure_ {P1 P2 Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractView.Task) (st : State P1 P2) :
    Nat × ProofBuilder.AbstractTask Task :=
  match atask with
  | .commitF dest => (0, .extraF (.broadcast { dest := dest }))
  | .terminateF dest =>
    if !st.stable then
      (2 + st.nodes.length, .stabilizeF)
    else if ¬ MajorityViewChangeSent st.nodes then
      let hpart := AbstractView.seqHonest st.nodes
      let spart := nodesViewChangeSent st.nodes
      let nspart := Partition.compl_ spart hpart
      let id := SeqUtil.find nspart
      let left := if id ≤ st.nodes.length then st.nodes.length - id else 0
      (1 + left, .extraF (.viewChange (.sendF id)))
    else
      (0, .extraF (.viewChange (.receiveF dest)))

def NodeTimedOut {P1 P2 : Type} (st : State P1 P2) (id : NodeID) : Prop :=
  let duration :=
    ProtocolDefinitions.duration (duration0 := st.extra.second.params.duration0)
    (size := st.nodes.length) (view := st.extra.second.params.view)

  id < st.nodes.length ∧
  st.nodes[id]!.isSome = true ∧
  st.nodes[id]!.get!.second.vproof.isSome = true ∧
  st.nodes[id]!.get!.second.start + duration < st.time

def NoNodesTimedOut {P1 P2 : Type} (st : State P1 P2) : Prop :=
  ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    ¬ NodeTimedOut st id

def ViewProofMatch (ebvproof : Option (ViewProof × ViewValue ×
      Option ValueCertificate)) (vcvproof : Option (ViewProof × ViewValue ×
      Option ValueCertificate)) : Prop :=
  ebvproof = vcvproof

theorem nodes1_getElem (nodes : List (Option Node)) (i : Nat)
    (h : i < (AbstractProtocol2ViewChange.nodes1 nodes).length) :
    (AbstractProtocol2ViewChange.nodes1 nodes)[i] =
      Option.map (fun n => n.first)
      (nodes[i]'(by simpa [AbstractProtocol2ViewChange.nodes1] using h)) := by
  simp only [AbstractProtocol2ViewChange.nodes1, Dafny.Seq.getElem_gen,
      Fin.getElem_fin]
  split <;> simp_all

theorem nodes2_getElem (nodes : List (Option Node)) (i : Nat)
    (h : i < (AbstractProtocol2ViewChange.nodes2 nodes).length) :
    (AbstractProtocol2ViewChange.nodes2 nodes)[i] =
      Option.map (fun n => n.second)
      (nodes[i]'(by simpa [AbstractProtocol2ViewChange.nodes2] using h)) := by
  simp only [AbstractProtocol2ViewChange.nodes2, Dafny.Seq.getElem_gen,
      Fin.getElem_fin]
  split <;> simp_all

theorem nodes1_getElem! (nodes : List (Option Node)) (i : Nat) :
    (AbstractProtocol2ViewChange.nodes1 nodes)[i]! =
      Option.map (fun n => n.first) nodes[i]! := by
  have hl := AbstractProtocol2ViewChange.nodes1_spec nodes
  by_cases h : i < nodes.length
  · rw [getElem!_pos nodes i h, getElem!_pos _ i (by omega), nodes1_getElem]
  · rw [getElem!_neg nodes i h, getElem!_neg _ i (by omega)]; rfl

theorem nodes2_getElem! (nodes : List (Option Node)) (i : Nat) :
    (AbstractProtocol2ViewChange.nodes2 nodes)[i]! =
      Option.map (fun n => n.second) nodes[i]! := by
  have hl := AbstractProtocol2ViewChange.nodes2_spec nodes
  by_cases h : i < nodes.length
  · rw [getElem!_pos nodes i h, getElem!_pos _ i (by omega), nodes2_getElem]
  · rw [getElem!_neg nodes i h, getElem!_neg _ i (by omega)]; rfl

theorem seqHonest_nodes1 (nodes : List (Option Node)) :
    AbstractView.seqHonest nodes = AbstractEphemeralBroadcast.seqHonest
        (AbstractProtocol2ViewChange.nodes1 nodes) := by
  have hl := AbstractProtocol2ViewChange.nodes1_spec nodes
  apply List.ext_getElem
  · simp [AbstractView.seqHonest, EnumeratedNetwork.honestNodes,
        AbstractEphemeralBroadcast.seqHonest, hl,
        -AbstractProtocol2Sum.nodes1_length,
        -AbstractProtocol2Sum.nodes2_length]
  · intro i h1 h2
    simp only [AbstractView.seqHonest, EnumeratedNetwork.honestNodes,
      AbstractEphemeralBroadcast.seqHonest, List.getElem_map]
    rw [nodes1_getElem]; simp

theorem seqHonest_nodes2 (nodes : List (Option Node)) :
    AbstractView.seqHonest nodes = AbstractViewChangeVote.seqHonest
        (AbstractProtocol2ViewChange.nodes2 nodes) := by
  have hl := AbstractProtocol2ViewChange.nodes2_spec nodes
  apply List.ext_getElem
  · simp [AbstractView.seqHonest, EnumeratedNetwork.honestNodes,
        AbstractViewChangeVote.seqHonest, hl,
        -AbstractProtocol2Sum.nodes1_length,
        -AbstractProtocol2Sum.nodes2_length]
  · intro i h1 h2
    simp only [AbstractView.seqHonest, EnumeratedNetwork.honestNodes,
      AbstractViewChangeVote.seqHonest, List.getElem_map]
    rw [nodes2_getElem]; simp

def CvoteIsFlagNodeAt (node : Node) : Prop :=
  ¬ node.first.retired ∧
  AbstractEphemeralBroadcast.CvoteIsFlagAt node.first

theorem commit_send_bridge (nodes : List (Option Node))
    (h : ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
      CvoteIsFlagNodeAt nodes[id]!.get!) :
    AbstractEphemeralBroadcast.nodesCommitSends
      (AbstractProtocol2ViewChange.nodes1 nodes) = nodesCommitSends nodes ∧
    AbstractEphemeralBroadcast.computeCommitSend
      (AbstractProtocol2ViewChange.nodes1 nodes) = computeCommitSend nodes := by
  have hl := AbstractProtocol2ViewChange.nodes1_spec nodes
  have hN : AbstractEphemeralBroadcast.nodesCommitSends
      (AbstractProtocol2ViewChange.nodes1 nodes) = nodesCommitSends nodes := by
    apply List.ext_getElem
    · simp [nodesCommitSends, AbstractEphemeralBroadcast.nodesCommitSends, hl,
          -AbstractProtocol2Sum.nodes1_length,
          -AbstractProtocol2Sum.nodes2_length]
    · intro i h1 h2
      have hi : i < nodes.length := by simpa [nodesCommitSends] using h2
      simp only [nodesCommitSends, AbstractEphemeralBroadcast.nodesCommitSends,
        Dafny.Seq.getElem_gen, Fin.getElem_fin]
      rw [nodes1_getElem]
      have hc := h i
      rw [getElem!_pos nodes i hi] at hc
      cases hn : nodes[i] with
      | none => simp
      | some n =>
        rw [hn] at hc
        obtain ⟨hr, hf⟩ := hc ⟨hi, rfl⟩
        simp only [Option.get!_some, AbstractEphemeralBroadcast.CvoteIsFlagAt]
            at hr hf
        have e := hf hr
        rcases hp : n.first.pcert with _ | ⟨a, b⟩ <;>
          cases hc : n.first.cvote <;> simp [hp, hc] at e ⊢; exact e
  refine ⟨hN, ?_⟩
  rw [AbstractEphemeralBroadcast.computeCommitSend_eq]
  simp only [computeCommitSend, hN, ← seqHonest_nodes1, nodes1_getElem!, ← hl]
  generalize SeqUtil.find _ = id
  by_cases hid : id < nodes.length
  · have hc := h id
    cases hn : nodes[id]! with
    | none => simp
    | some n =>
      rw [hn] at hc
      obtain ⟨hr, hf⟩ := hc ⟨hid, rfl⟩
      simp only [Option.get!_some, AbstractEphemeralBroadcast.CvoteIsFlagAt]
          at hr hf
      have e := hf hr
      rcases hp : n.first.pcert with _ | ⟨a, b⟩ <;>
        cases hc : n.first.cvote <;> simp [hp, hc, hid] at e ⊢; exact e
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
  ViewProofMatch node.first.vproof node.second.vproof ∧
  CvoteIsFlagNodeAt node ∧
  (node.first.pcert.isSome = true → st.extra.first.send.isSome = true) ∧
  (NoNodesTimedOut st → node.second.send.isNone = true) ∧

  (node.second.send.isNone = true ∧ node.first.pcert.isSome = true →
      node.first.cvote.isSome = true) ∧

  (node.second.send.isSome = true ∧ node.first.pcert.isSome = true ∧
    node.first.cvote.isSome = true → node.second.send.get!.isSome = true) ∧

  (node.second.send.isSome = true ∧ node.second.send.get!.isSome = true ∧
      node.first.pcert.isSome = true ∧ node.first.cvote.isSome = true →
    (node.first.pcert.get!.1 = node.second.send.get!.get!.1) ∧
    (node.first.pcert.get!.2 = node.second.send.get!.get!.2))

def NodesInvar {P1 P2 : Type} (st : State P1 P2) : Prop :=
  ∀ id : NodeID, NodeInvar st id

def Invar {P1 P2 Message Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State P1 P2) : Prop :=
  let leader := AbstractEphemeralBroadcast.leader st.extra.first.params
    st.nodes.length
  (st.extra.first.send.isSome = true ∧
    st.extra.first.send.get!.2.isSome = true →
    leader < st.nodes.length ∧ st.nodes[leader]!.isSome = true) ∧
  st.extra.first.params.view = st.extra.second.params.view ∧

  (st.extra.second.deadline.isSome = true →
    st.extra.second.deadline.get! ≤ st.time + (st.delay + 1) + (st.delay + 1)) ∧
  (¬ MajorityViewChangeSent st.nodes → st.extra.second.deadline.isNone = true) ∧

  NodesInvar st ∧
  0 < Partition.count (AbstractView.seqHonest st.nodes) ∧
  InterpretContextOk st

theorem commit_send_bridge_invar {P1 P2 : Type} (st : State P1 P2)
    (h : NodesInvar st) : AbstractEphemeralBroadcast.nodesCommitSends
      (AbstractProtocol2ViewChange.nodes1 st.nodes) =
      nodesCommitSends st.nodes ∧ AbstractEphemeralBroadcast.computeCommitSend
      (AbstractProtocol2ViewChange.nodes1 st.nodes) =
      computeCommitSend st.nodes ∧ AbstractEphemeralBroadcast.NoneRetiredNodes
      (AbstractProtocol2ViewChange.nodes1 st.nodes) := by
  have hc : ∀ id : NodeID, id < st.nodes.length ∧
      st.nodes[id]!.isSome = true → CvoteIsFlagNodeAt st.nodes[id]!.get! :=
        fun id hid => (h id hid).2.2.2.2.2.1
  obtain ⟨h1, h2⟩ := commit_send_bridge st.nodes hc
  refine ⟨h1, h2, ?_⟩
  have hl := AbstractProtocol2ViewChange.nodes1_spec st.nodes
  rw [AbstractEphemeralBroadcast.noneRetiredNodes_iff]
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
  let spec1 := AbstractEphemeralBroadcast.spec (Private := P1) (Message := M1)
    (Nonce := Nonce)
  let spec2 := AbstractViewChangeVote.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)
  let qyp := AbstractProtocol2ViewChange.QueryOk
    (spec1.Qyp args.crypto (AbstractProtocol2Sum.codec1 args.codec)
      args.pcall0.first)
    (spec2.Qyp args.crypto (AbstractProtocol2Sum.codec2 args.codec)
      args.pcall0.second)
  ProofBuilder.QueryValidity args.crypto args.codec qyp args.st
    args.tr.base args.qy

end ViewRestriction
