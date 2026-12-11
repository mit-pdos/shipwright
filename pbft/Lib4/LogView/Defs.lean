import Framework.Pbftaux.Spec.AbstractProtocol2Sum
import Lib4.EphemeralLog.Spec
import Lib4.EphemeralLog.Guards
import Lib4.LogView.Guards
import Lib4.Pbft3.JoinToView
import Lib4.Pbft3.LogViewImplementation
import Lib4.ViewChangeVote.Guards
import Lib4.View.AbstractProtocol2ViewChange

open Runtime (NodeID Signature)
open ProtocolDefinitions (SeqNum View ViewValue ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogViewRestriction

abbrev ExtraState (P1 P2 : Type) :=
  JoinToView.X2 (AbstractEphemeralLog.ExtraState P1)
    (AbstractViewChangeVote.ExtraState P2)

abbrev Node :=
    JoinToView.X2 AbstractEphemeralLog.Node AbstractViewChangeVote.Node

abbrev State (P1 P2 : Type) :=
    ProofBuilder.AbstractState (ExtraState P1 P2) Node

abbrev ExtraTransition (P1 P2 : Type) :=
  JoinToView.X2 (AbstractEphemeralLog.ExtraTransition P1)
    (AbstractViewChangeVote.ExtraTransition P2)

abbrev Context :=
    JoinToView.X2 EphemeralLogAPI.Context ViewChangeVoteAPI.Context

abbrev Transition (P1 P2 Nonce : Type) :=
  AbstractNetwork.Transition LogViewAPI.Context Nonce (ExtraTransition P1 P2)

abbrev Query := JoinToView.X2 EphemeralLogAPI.Query ViewChangeVoteAPI.Query

abbrev Task :=
    JoinToView.U2 AbstractEphemeralLog.Task AbstractViewChangeVote.Task

abbrev Message (M1 M2 : Type) := JoinToView.U2 M1 M2

abbrev sig (PC P1 P2 M : Type) :
    ProofBuilder.Sig LogViewImplementation.Parameters2 PC M :=
  .mk (ExtraState P1 P2) (ExtraTransition P1 P2) Node Context Query Task

abbrev Vertex (PC P1 P2 M Nonce : Type) :=
  ProofBuilder.Vertex (sig PC P1 P2 M) Nonce

abbrev PrePrivateCall (M1 M2 P1 P2 : Type) := JoinToView.X2
  (Codec.Bytes M1 → AbstractEphemeralLog.PrivateCall P1)
  (Codec.Bytes M2 → AbstractViewChangeVote.PrivateCall P2)

abbrev PrivateCall (P1 P2 : Type) := JoinToView.X2
  (AbstractEphemeralLog.PrivateCall P1)
  (AbstractViewChangeVote.PrivateCall P2)

structure Private (P1 P2 : Type) where
  extra : ExtraState P1 P2
  nodes : List (Option Node)

abbrev Edge (P1 P2 Message Nonce : Type) := ProofBuilder.AbstractEdge
  (ExtraState P1 P2)
  (AbstractLogView.ExtraState (Private P1 P2))
  (ExtraTransition P1 P2)
  (AbstractLogView.ExtraTransition (Private P1 P2))
  Node
  AbstractLogView.Node
  Message
  Query
  LogViewAPI.Context
  Nonce
  Task
  AbstractLogView.Task
  Nat

def applyCodec {M1 M2 P1 P2 : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) : PrivateCall P1 P2 :=
  { first := pcall0.first (SumCodec2View.codec1 codec),
    second := pcall0.second (SumCodec2View.codec2 codec) }

def interpretPrivate {P1 P2 : Type} (st : State P1 P2) : Private P1 P2 :=
  { extra := st.extra, nodes := st.nodes }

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

def AllCommitDelivered (nodes : List (Option Node)) : Prop :=
  ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
    nodes[id]!.get!.first.ccert.isSome = true

def AboutToCommit {P1 P2 : Type} (st : State P1 P2) : Prop :=
  st.extra.first.pstable = true ∧
  st.extra.first.send.isSome = true ∧
  st.extra.first.send.get!.2.isSome = true ∧
  st.extra.first.deadline.isSome = true ∧
  AllNodesCommitBeforeTimeout st.extra st.nodes

def InterpretCommitting {P1 P2 : Type} (st : State P1 P2) : Prop :=
  AllCommitDelivered st.nodes ∨
  AboutToCommit st

def InterpretContextOkDeadline {P1 P2 : Type} (st : State P1 P2) : Prop :=
  st.extra.first.deadline.isSome = true →
    st.time ≤ st.extra.first.deadline.get! + 1

def pcertsOf (pcerts : Finset (ValueCertificate × ViewValue)) : Set
      (ValueCertificate × ViewValue) :=
  {x | x ∈ pcerts}

noncomputable def interpretExtra {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2) :
    AbstractLogView.ExtraState (Private P1 P2) :=
  let params : AbstractLogView.Parameters :=
    { leader0 := st.extra.first.params.leader0,
      duration0 := st.extra.second.params.duration0,
      entry := st.extra.first.params.entry,
      view := st.extra.second.params.view }
  { params := params,
    priv := interpretPrivate st,
    send := st.extra.first.send,
    sentry := st.extra.first.sentry,
    evalues := st.extra.first.evalues,
    pcerts := pcertsOf st.extra.second.pcerts,
    committing := decide (InterpretCommitting st),
    cstable := st.extra.first.pstable,
    vstable := st.extra.second.pstable,
    vdeadline := st.extra.second.deadline,
    cdeadline := st.extra.first.deadline }

def interpretNodeHelper (node : Node) : AbstractLogView.Node :=
  let pcert := node.first.pcert
  { start := node.second.start,
    time := node.second.time,
    vproof := node.first.vproof,
    vcproof := node.second.vproof,
    pcert := pcert,
    ccert := node.first.ccert,
    vcommit := node.first.vcommit,
    ventry := node.first.ventry,
    vcsent := node.second.send.isSome,
    vccert := if node.second.send.isSome ∧ node.second.send.get!.isSome then some node.second.send.get!.get!
      else none,
    nvrecv := node.second.recv }

def interpretNode {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2)
    (id : NodeID) (node : Node) : AbstractLogView.Node :=
  interpretNodeHelper node

noncomputable def cVertex {M1 M2 P1 P2 Nonce : Type} :
    Vertex (PrePrivateCall M1 M2 P1 P2) P1 P2 (Message M1 M2) Nonce :=
  let spec1 := @AbstractEphemeralLog.spec P1 M1 Nonce
  let spec2 := @AbstractViewChangeVote.spec P2 M2 Nonce
  AbstractProtocol2ViewChange.spec spec1 spec2

structure NextArgs (M1 M2 P1 P2 Nonce : Type) where
  crypto : Cryptosystem Nonce
  cparams : List (Option LogViewImplementation.Parameters2)
  codec : Codec.Bytes (JoinToView.U2 M1 M2)
  pcall0 : PrePrivateCall M1 M2 P1 P2
  st : State P1 P2
  tr : Transition P1 P2 Nonce
  qy : Option Query

noncomputable def restrictedTransition {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2) :=
  let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
  let brtr :=
    ProofBuilder.restrictTransition LogViewImplementation.context args.crypto
    args.codec vx.ctx0 args.qy args.tr.base
  { base := brtr, abs := args.tr.abs }

noncomputable def QueryValidity {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Prop :=
  let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
  ProofBuilder.QueryValidity args.crypto args.codec
    (vx.Qyp args.crypto args.codec args.pcall0) args.st args.tr.base args.qy

def checkPrepareCertificate {P1 : Type} (view : View) (priv : P1)
    (checkCurrentCertificate : P1 → ValueCertificate → Option ViewValue)
    (checkEarlierCertificate : LogViewAPI.CheckPrepareCertificateQ) :
    LogViewAPI.CheckPrepareCertificateQ :=
  fun (pcert : ValueCertificate) =>
    let res := checkCurrentCertificate priv pcert
    if pcert.view = view then
      fun () => res
    else
      checkEarlierCertificate pcert

def nodesViewChangeSent (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && nodes[i].get!.second.send.isSome)

theorem nodesViewChangeSent_spec (nodes : List (Option Node)) :
    nodes.length = (nodesViewChangeSent nodes).length := by
  simp [nodesViewChangeSent]

def MajorityViewChangeSent (nodes : List (Option Node)) : Prop :=
  Quorum.majority (Partition.count (AbstractLogView.seqHonest nodes))
    (Partition.count (nodesViewChangeSent nodes)) = true

noncomputable def interpretEnterNewView {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (pcall : PrivateCall P1 P2)
    (vccheck : LogViewAPI.CheckViewProofQ)
    (eccheck : LogViewAPI.CheckPrepareCertificateQ) (priv : Private P1 P2)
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

noncomputable def interpretPrivateCall {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) :
    AbstractLogView.PrivateCall (Private P1 P2) :=
  let pcall := applyCodec pcall0 codec
  {
    commit := fun (unseal_ : PreprepareAPI.UnsealQ) (priv : Private P1 P2)
        (id : NodeID)
        (msg : Runtime.Message) (sigs : List Signature) =>
      pcall.first.commit unseal_ priv.extra.first.priv id msg sigs,
    nvrecv := interpretEnterNewView codec pcall,
    vproof := fun (unseal_ : PreprepareAPI.UnsealQ) (priv : Private P1 P2)
        (id : NodeID)
        (msg : Runtime.Message) (sigs : List Signature) =>
      pcall.first.vproof unseal_ priv.extra.first.priv id msg sigs,
    pcertx := fun (priv : Private P1 P2) (cert : ValueCertificate) =>
      pcall.first.certx priv.extra.first.priv cert,
    entryx := fun (priv : Private P1 P2) (cert : ValueCertificate) =>
      pcall.first.entryx priv.extra.first.priv cert,
    vcertx := fun (priv : Private P1 P2)
        (cx : ValueCertificate → Option ViewValue) =>
      pcall.second.vcertx priv.extra.second.priv cx,
    pcert' := fun (priv : Private P1 P2) (id : NodeID)
        (msg : Runtime.Message) (sigs : List Signature)
          (ec : LogViewAPI.CheckPrepareCertificateQ)
        (pf : LogViewAPI.CheckViewProofQ) =>
      let ovote := pcall.second.vote msg sigs
      let ccheck := checkPrepareCertificate priv.extra.second.params.view
        priv.extra.first.priv pcall.first.certx ec
      if ovote.isSome ∧ ovote.get!.pcert.isSome ∧
          pcall.second.Pcert' priv.extra.second.priv id msg sigs ccheck pf then
        let pcert := ovote.get!.pcert.get!
        if (ccheck pcert ()).isSome ∧ (match codec.dec
                msg with | some (.viewChange _) => True | _ => False) then
          some pcert
        else
          none
      else
        none,
    StepsEntry := fun (msg : Runtime.Message) (entry : SeqNum) =>
      let omsg := codec.dec msg
      ¬ (match omsg with | some (.broadcast _) => True | _ => False) ∨
        pcall.first.msgentry msg = some entry }

noncomputable def AbstractValidContextNodes {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Prop :=
  let ast := ProofBuilder.semiInterpretStateExtra args.codec
    interpretExtra interpretNode args.st
  match args.tr.base with
  | .local_ _ ctx _ =>
    AbstractLogView.ValidContextNodes
      (interpretPrivateCall args.pcall0 args.codec)
      ast.extra.priv ast.nodes ctx.unseal_ ctx.checkEarlierPrepareCertificate
      ast.extra.params.view
  | .global _ => True

noncomputable def next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : State P1 P2 :=
  let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
  ProofBuilder.next vx.Tickp (vx.extra' args.crypto args.codec args.pcall0)
    (vx.node' args.crypto args.codec args.pcall0) args.st
    (restrictedTransition args)

noncomputable def interpretTransition {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (cparams : List (Option LogViewImplementation.Parameters2))
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2)
    (tr : Transition P1 P2 Nonce) (qy : Option Query) :
    AbstractLogView.ExtraTransition (Private P1 P2) :=
  let args : NextArgs M1 M2 P1 P2 Nonce :=
    { crypto := crypto, cparams := cparams, codec := codec, pcall0 :=
        pcall0, st := st,
      tr := tr, qy := qy }
  let st' := next args
  let extra' := interpretExtra codec st'
  { priv := extra'.priv,
    evalues := extra'.evalues,
    cstable := extra'.cstable,
    vstable := extra'.vstable,
    msend :=
      match tr.base with
      | .local_ dest ctx _ =>
        if dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
            st.extra.first.send.isNone ∧ st'.extra.first.send.isSome ∧
            st'.extra.first.send.get!.2.isNone then
          match EnumeratedNetwork.transitionEvent crypto tr.base with
          | .message msg sigs =>
            let pp := (applyCodec pcall0 codec).first.pproof ctx.unseal_
              st.extra.first.priv dest msg sigs
            if pp.isSome then some pp.get! else none
          | _ =>
            none
        else
          none
      | .global _ => none,
    nprepare := tr.abs.first.nprepare,
    committing := extra'.committing,
    earlysend := decide (match tr.base with
      | .local_ dest _ (.message _ _ _ _) =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
        st.nodes[dest]!.get!.second.send.isNone = true ∧
        dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
        st'.nodes[dest]!.get!.second.send.isSome = true
      | _ => False),
    vproof := match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome then
          st'.nodes[dest]!.get!.first.vproof.map (·.1)
        else none
      | .global _ => none,
    vcproof := match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome then
          st'.nodes[dest]!.get!.second.vproof
        else none
      | .global _ => none,
    vdeadline := extra'.vdeadline,
    cdeadline := extra'.cdeadline }

noncomputable def measure_ {P1 P2 Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractLogView.Task) (st : State P1 P2) :
    Nat × ProofBuilder.AbstractTask Task :=
  match atask with
  | .commitF dest => (0, .extraF (.broadcast { dest := dest }))
  | .terminateF dest =>
    if !st.stable then
      (2 + st.nodes.length, .stabilizeF)
    else if ¬ MajorityViewChangeSent st.nodes then
      let hpart := AbstractLogView.seqHonest st.nodes
      let spart := nodesViewChangeSent st.nodes
      let nspart := Partition.compl_ spart hpart
      let id := SeqUtil.find nspart
      let left := if id ≤ st.nodes.length then st.nodes.length - id else 0
      (1 + left, .extraF (.viewChange (.sendF id)))
    else
      (0, .extraF (.viewChange (.receiveF dest)))

def ParamsViewsAgree {P1 P2 : Type} (st : State P1 P2) : Prop :=
  st.extra.first.params.view = st.extra.second.params.view

def SentryIsSend {P1 P2 : Type} (st : State P1 P2) : Prop :=
  st.extra.first.sentry =
    (if st.extra.first.send.isSome then
        some st.extra.first.params.entry else none)

def NodeTimedOut {P1 P2 : Type} (st : State P1 P2) (id : NodeID) : Prop :=
  let duration :=
    ProtocolDefinitions.duration (duration0 := st.extra.second.params.duration0)
    (size := st.nodes.length) (view := st.extra.second.params.view)
  id < st.nodes.length ∧
  st.nodes[id]!.isSome = true ∧
  st.nodes[id]!.get!.second.vproof.isSome = true ∧
  st.nodes[id]!.get!.second.start + duration < st.time

def NoNodesTimedOut {P1 P2 : Type} (st : State P1 P2) : Prop :=
  ∀ id : NodeID, ¬ NodeTimedOut st id

def VotesFollowTimeouts {P1 P2 : Type} (st : State P1 P2) : Prop :=
  NoNodesTimedOut st →
    ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
      st.nodes[id]!.get!.second.send.isNone = true

def SendProofImpliesLeader {P1 P2 : Type} (st : State P1 P2) : Prop :=
  let leader := AbstractEphemeralLog.leader st.extra.first.params
    st.nodes.length
  st.extra.first.send.isSome = true ∧ st.extra.first.send.get!.2.isSome = true →
    leader < st.nodes.length ∧ st.nodes[leader]!.isSome = true

def ViewDeadlineBounds {P1 P2 : Type} (st : State P1 P2) : Prop :=
  (st.extra.second.deadline.isSome = true →
    st.extra.second.deadline.get! ≤ st.time + (st.delay + 1) + (st.delay + 1)) ∧
  (¬ MajorityViewChangeSent st.nodes → st.extra.second.deadline.isNone = true)

def InvarAt {P1 P2 : Type} (st : State P1 P2) : Prop :=
  ParamsViewsAgree st ∧
  SentryIsSend st ∧
  VotesFollowTimeouts st ∧
  SendProofImpliesLeader st ∧
  ViewDeadlineBounds st

def Invar {M1 M2 P1 P2 Nonce : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2) : Prop :=
  InvarAt st ∧
  InterpretContextOkDeadline st

noncomputable def refinement {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (aparams : List (Option LogViewAPI.Parameters))
    (crypto : Cryptosystem Nonce) : Edge P1 P2 (Message M1 M2) Nonce :=
  let cparams := ProofBuilder.mapParams LogViewImplementation.pp aparams
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition pcall0 cparams,
    measure := measure_,
    Invar := Invar pcall0 }

noncomputable def Traverses {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (aparams : List (Option LogViewAPI.Parameters)) : Prop :=
  let spec1 := @AbstractEphemeralLog.spec P1 M1 Nonce
  let spec2 := @AbstractViewChangeVote.spec P2 M2 Nonce
  let cparams := ProofBuilder.mapParams LogViewImplementation.pp aparams

  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall0 aparams crypto)
    LogViewImplementation.context LogViewImplementation.interface
      cparams aparams
    (AbstractProtocol2ViewChange.spec spec1 spec2) pcall0
    AbstractLogView.spec (interpretPrivateCall pcall0)
    (AbstractProtocol2Sum.contextStep spec1 spec2
      AbstractEphemeralLog.contextStep AbstractViewChangeVote.contextStep)
    AbstractLogView.contextStep

end LogViewRestriction
