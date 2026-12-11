import Lib4.EphemeralBroadcast.Spec
import Lib4.EphemeralVote.Guards
import Lib4.EphemeralBroadcast.Guards
import Framework.Link.Spec
import Lib4.Pbft3.EphemeralBroadcastImplementation
import Framework.Pbftaux.Spec.AbstractProtocol3
import Lib4.Preprepare.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractPreprepare

theorem nowSendable_old {Private Message : Type}
    {priv : PrivateCall Private} {codec : Codec.Bytes Message}
    {ex : ExtraState Private} {nodes : List (Option Node)} {leader id : NodeID}
    {evt : Event}
    {msg : Option (ViewValue × Option ValueCertificate ×
      ViewProof)} {unseal_ : PreprepareAPI.UnsealQ} :
    NowSendableMessageOkAt priv codec ex nodes leader id evt msg unseal_ →
    (msg.isSome = true ↔ id < nodes.length ∧ nodes[id]!.isSome = true ∧
        AcceptMessage codec unseal_ priv ex
          (decide (∃ n, HonestNode nodes leader n ∧ n.retired = false))
            nodes[id]!.get! id evt) ∧ (msg.isSome = true →
      let rmsg := match evt with | .message msg _ =>
                                  (priv.decode msg).get! | _ => default
      msg.get! = ((unseal_ rmsg ()).get!.1, (unseal_ rmsg ()).get!.2, rmsg)) :=
  fun h => ⟨h.1.trans (exists_honestNode_iff_get! _ _ _), h.2⟩

end AbstractPreprepare

namespace EphemeralBroadcastRestriction

abbrev ExtraState (P1 P2 P3 : Type) :=
  JoinProgram3.X3 (AbstractPreprepare.ExtraState P1)
    (AbstractEphemeralVote.ExtraState P2) (AbstractEphemeralVote.ExtraState P3)

abbrev Node :=
  JoinProgram3.X3 AbstractPreprepare.Node AbstractEphemeralVote.Node
    AbstractEphemeralVote.Node

abbrev State (P1 P2 P3 : Type) :=
    ProofBuilder.AbstractState (ExtraState P1 P2 P3) Node

abbrev ExtraTransition (P1 P2 P3 : Type) :=
  JoinProgram3.X3 (AbstractPreprepare.ExtraTransition P1)
    (AbstractEphemeralVote.ExtraTransition P2)
    (AbstractEphemeralVote.ExtraTransition P3)

abbrev Context :=
  JoinProgram3.X3 PreprepareAPI.Context EphemeralVoteAPI.Context
    EphemeralVoteAPI.Context

abbrev Transition (P1 P2 P3 Nonce : Type) :=
  AbstractNetwork.Transition EphemeralBroadcastAPI.Context Nonce
    (ExtraTransition P1 P2 P3)

abbrev Query :=
  JoinProgram3.X3 PreprepareAPI.Query EphemeralVoteAPI.Query
    EphemeralVoteAPI.Query

abbrev Task :=
  JoinProgram3.U3 AbstractPreprepare.Task AbstractEphemeralVote.Task
    AbstractEphemeralVote.Task

abbrev Message (M1 M2 M3 : Type) := JoinProgram3.U3 M1 M2 M3

abbrev sig (PC P1 P2 P3 M : Type) :
    ProofBuilder.Sig EphemeralBroadcastImplementation.Parameters3 PC M :=
  .mk (ExtraState P1 P2 P3) (ExtraTransition P1 P2 P3) Node Context Query Task

abbrev Vertex (PC P1 P2 P3 M Nonce : Type) :=
  ProofBuilder.Vertex (sig PC P1 P2 P3 M) Nonce

abbrev PrePrivateCall (M1 M2 M3 P1 P2 P3 : Type) :=
  JoinProgram3.X3 (Codec.Bytes M1 → AbstractPreprepare.PrivateCall P1)
    (Codec.Bytes M2 → AbstractEphemeralVote.PrivateCall P2)
    (Codec.Bytes M3 → AbstractEphemeralVote.PrivateCall P3)

abbrev PrivateCall (P1 P2 P3 : Type) :=
  JoinProgram3.X3 (AbstractPreprepare.PrivateCall P1)
    (AbstractEphemeralVote.PrivateCall P2)
    (AbstractEphemeralVote.PrivateCall P3)

def applyCodec {M1 M2 M3 P1 P2 P3 : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) : PrivateCall P1 P2 P3 :=
  ⟨pcall0.pp (AbstractProtocol3.codec1 codec),
    pcall0.p (AbstractProtocol3.codec2 codec),
    pcall0.c (AbstractProtocol3.codec3 codec)⟩

structure Private (P1 P2 P3 : Type) where
  preprepare : P1
  prepare : P2
  commit : P3
  leader : NodeID
  view : View
  ppextra : AbstractPreprepare.ExtraState P1
  nodes : List (Option Node)

abbrev Edge (P1 P2 P3 Message Nonce : Type) := ProofBuilder.AbstractEdge
  (ExtraState P1 P2 P3)
  (AbstractEphemeralBroadcast.ExtraState (Private P1 P2 P3))
  (ExtraTransition P1 P2 P3)
  (AbstractEphemeralBroadcast.ExtraTransition (Private P1 P2 P3))
  Node
  AbstractEphemeralBroadcast.Node
  Message
  Query
  EphemeralBroadcastAPI.Context
  Nonce
  Task
  AbstractEphemeralBroadcast.Task
  Nat

def leader {P1 P2 P3 : Type} (st : State P1 P2 P3) : NodeID :=
  ProtocolDefinitions.leader (leader0 := st.extra.pp.params.leader0)
    (size := st.nodes.length) (view := st.extra.pp.params.view)

def RetiredAt (node : Node) : Prop :=
  node.pp.retired ∨ node.p.retired ∨ node.c.retired

def LeaderOkNodes (leader : NodeID) (nodes : List (Option Node)) : Prop :=
  leader < nodes.length ∧ nodes[leader]!.isSome ∧
    ¬ nodes[leader]!.get!.pp.retired

def LeaderOkC {P1 P2 P3 : Type} (st : State P1 P2 P3) : Prop :=
  LeaderOkNodes (leader st) st.nodes

def LeaderOkA {P1 P2 P3 : Type} (st : State P1 P2 P3) : Prop :=
  leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome ∧
    ¬ RetiredAt st.nodes[leader st]!.get!

def nodesPrepareSends (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => n.p.send
    | none => none)

noncomputable def computePrepareSend (nodes : List (Option Node)) :
    Option ViewValue :=
  let honest := Partition.count (AbstractEphemeralBroadcast.seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesPrepareSends nodes))
  if id < nodes.length ∧ nodes[id]!.isSome then nodes[id]!.get!.p.send else none

def UnanimousPrepare (nodes : List (Option Node)) (val : ViewValue) : Prop :=
  ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome →
    nodes[id]!.get!.p.send.isSome ∧ nodes[id]!.get!.p.send.get! = val

def nodesCommitSends (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => n.c.send
    | none => none)

theorem nodesCommitSends_spec (nodes : List (Option Node)) :
    nodes.length = (nodesCommitSends nodes).length := by
  simp [nodesCommitSends]

noncomputable def computeCommitSend (nodes : List (Option Node)) :
    Option ViewValue :=
  let honest := Partition.count (AbstractEphemeralBroadcast.seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesCommitSends nodes))
  if id < nodes.length ∧ nodes[id]!.isSome ∧ nodes[id]!.get!.c.send.isSome then
    some nodes[id]!.get!.c.send.get!
  else none

def UnanimousCommit (nodes : List (Option Node)) (val : ViewValue) : Prop :=
  ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome →
    nodes[id]!.get!.c.send.isSome ∧ nodes[id]!.get!.c.send.get! = val

def AllPreprepareDelivered (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
    nodes[id]!.get!.pp.recv.isSome

def AllPreprepareDeliveredU (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome ∧
    ¬ RetiredAt nodes[id]!.get! → nodes[id]!.get!.pp.recv.isSome

def AllPrepareDeliveredU (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome ∧
    ¬ RetiredAt nodes[id]!.get! → nodes[id]!.get!.p.recv.isSome

def AllPrepareDelivered (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
    nodes[id]!.get!.p.recv.isSome

def AllCommitDelivered (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
    nodes[id]!.get!.c.recv.isSome

def interpretPrivate {P1 P2 P3 : Type} (st : State P1 P2 P3) :
    Private P1 P2 P3 :=
  { preprepare := st.extra.pp.priv, prepare := st.extra.p.priv, commit :=
      st.extra.c.priv,
    leader := EphemeralBroadcastRestriction.leader st, view :=
      st.extra.p.params.view, ppextra := st.extra.pp,
    nodes := st.nodes }

def SomeRetired (nodes : List (Option Node)) : Prop :=
  ∃ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome ∧
    RetiredAt nodes[id]!.get!

noncomputable def interpretDeadline {P1 P2 P3 : Type} (delay : Time)
    (ex : ExtraState P1 P2 P3) (nodes : List (Option Node)) : Option Time :=
  let leader := ProtocolDefinitions.leader (leader0 := ex.pp.params.leader0)
    (size := nodes.length) (view := ex.pp.params.view)

  let psend := computePrepareSend nodes
  let csend := computeCommitSend nodes

  if AllCommitDelivered nodes then
    none
  else if SomeRetired nodes then
    none
  else if ¬ (leader < nodes.length ∧ nodes[leader]!.isSome ∧
        ¬ RetiredAt nodes[leader]!.get!) then
    none
  else if ex.c.deadline.isSome then
    ex.c.deadline
  else if csend.isSome ∧ UnanimousCommit nodes csend.get! then
    none
  else if ex.p.deadline.isSome then
    some (ex.p.deadline.get! + delay + delay + 1 + 1 + 1)
  else if psend.isSome ∧ UnanimousPrepare nodes psend.get! then
    none
  else if ex.pp.deadline.isSome then
    some (ex.pp.deadline.get! + delay + delay + delay + delay + 1 +
        1 + 1 + 1 + 1 + 1)
  else
    none

structure NodeOk {P1 P2 P3 : Type} (st : State P1 P2 P3) (id : NodeID)
    (node : Node) : Prop where
  vproofEq : node.p.vproof = node.c.vproof
  pSendVproof : ¬ RetiredAt node → node.p.send.isSome → node.p.vproof.isSome
  cSendVproof : ¬ RetiredAt node → node.c.send.isSome → node.c.vproof.isSome
  retiredReset : RetiredAt node →
    node.pp.recv.isNone ∧ node.p.vproof.isNone ∧ node.p.recv.isNone
  ppRecvSend : node.pp.recv.isSome ∧ LeaderOkC st → st.extra.pp.send.isSome
  ppRecvLeader : node.pp.recv.isSome →
    if st.extra.pp.send.isSome then
      True
    else
      ¬ LeaderOkC st
  pRecvQuorum : node.p.recv.isSome → (computePrepareSend st.nodes).isSome ∧
    (computePrepareSend st.nodes).get! = node.p.recv.get!.2
  pSendRecv : ¬ RetiredAt node → node.p.send.isSome → node.pp.recv.isSome ∧
    node.p.send.get! = node.pp.recv.get!.1
  cSendRecv : ¬ RetiredAt node → node.c.send.isSome → node.p.recv.isSome ∧
    node.c.send.get! = node.p.recv.get!.2
  cSendQuorum : node.c.send.isSome → (computePrepareSend st.nodes).isSome ∧
    node.c.send.get! = (computePrepareSend st.nodes).get!
  pSendProposed : node.p.send.isSome ∧ LeaderOkC st → st.extra.pp.send.isSome
  ppRetired : node.pp.retired → id = leader st
  pRetired : node.p.retired → node.p.send.isSome
  cRetired : node.c.retired → node.c.send.isSome

def NodeInvar {P1 P2 P3 : Type} (st : State P1 P2 P3) (id : NodeID) : Prop :=
  id < st.nodes.length ∧ st.nodes[id]!.isSome → NodeOk st id st.nodes[id]!.get!

def NodesInvar {P1 P2 P3 : Type} (st : State P1 P2 P3) : Prop :=
  ∀ id : NodeID, NodeInvar st id

structure CtxNodeOk {P1 P2 P3 : Type} (st : State P1 P2 P3) (node : Node) :
    Prop where
  ppRecvProposal : st.extra.pp.send.isSome ∧ node.pp.recv.isSome →
    st.extra.pp.send.get!.1 = node.pp.recv.get!.1
  cRecvQuorum : node.c.recv.isSome → (computeCommitSend st.nodes).isSome ∧
    (computeCommitSend st.nodes).get! = node.c.recv.get!.2
  retiredNoCert : RetiredAt node → node.c.recv.isNone
  pSendProposal : LeaderOkC st ∧ st.extra.pp.send.isSome ∧ node.p.send.isSome →
    node.p.send.get! = st.extra.pp.send.get!.1

def InterpretContextOkNodeAt {P1 P2 P3 : Type} (st : State P1 P2 P3)
    (id : NodeID) : Prop :=
  id < st.nodes.length ∧ st.nodes[id]!.isSome → CtxNodeOk st st.nodes[id]!.get!

def InterpretContextOkDeadline {P1 P2 P3 : Type} (st : State P1 P2 P3) : Prop :=
  st.extra.c.deadline.isSome → st.time ≤ st.extra.c.deadline.get! + 1 ∧
    st.extra.c.deadline.get! ≤ st.time + st.delay + st.delay + 2 ∧
    AllPrepareDeliveredU st.nodes ∧
    (computeCommitSend st.nodes).isSome ∧
    UnanimousCommit st.nodes (computeCommitSend st.nodes).get!

structure Sane {P1 P2 P3 : Type} (st : State P1 P2 P3) : Prop where
  nodes : NodesInvar st
  ppPView : st.extra.pp.params.view = st.extra.p.params.view
  ppCView : st.extra.pp.params.view = st.extra.c.params.view
  ppSendLeader : st.extra.pp.send.isSome → LeaderOkC st
  ppNoSendDeadline : st.extra.pp.send.isNone ∧ leader st < st.nodes.length ∧
    st.nodes[leader st]!.isSome → st.extra.pp.deadline.isNone
  leaderRetired : leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome ∧
    RetiredAt st.nodes[leader st]!.get! → st.nodes[leader st]!.get!.pp.retired
  ppDeadline : st.extra.pp.deadline.isSome →
    st.time ≤ st.extra.pp.deadline.get! + 1 ∧
    st.extra.pp.deadline.get! ≤ st.time + st.delay ∧
    st.stable ∧ ¬ AllPreprepareDelivered st.nodes
  honest : 0 < Partition.count (AbstractEphemeralBroadcast.seqHonest st.nodes)
  pDeadline : st.extra.p.deadline.isSome →
    st.time ≤ st.extra.p.deadline.get! + 1 ∧
    st.extra.p.deadline.get! ≤ st.time + st.delay + st.delay + 2 ∧
    AllPreprepareDeliveredU st.nodes ∧
    (computePrepareSend st.nodes).isSome ∧
    UnanimousPrepare st.nodes (computePrepareSend st.nodes).get!
  pDelivered : AllPrepareDelivered st.nodes → st.extra.p.deadline.isNone
  ppDelivered : AllPreprepareDelivered st.nodes → st.extra.pp.deadline.isNone
  ctxNodes : ∀ id : NodeID, InterpretContextOkNodeAt st id
  cDeadline : InterpretContextOkDeadline st

noncomputable def interpretSend {P1 P2 P3 : Type} (st : State P1 P2 P3) : Option
      (ViewValue × Option ViewProof) :=
  let _leader := EphemeralBroadcastRestriction.leader st
  if st.extra.pp.send.isSome then
    some (st.extra.pp.send.get!.1, some st.extra.pp.send.get!.2)
  else if ¬ LeaderOkA st ∧ (computePrepareSend st.nodes).isSome then
    some ((computePrepareSend st.nodes).get!, none)
  else
    none

def InterpretProtocolStableNodeFor (nodes : List (Option Node))
    (id : NodeID) : Prop :=
  id < nodes.length ∧ nodes[id]!.isSome →
    let node := nodes[id]!.get!
    (node.pp.recv.isSome → node.p.send = some node.pp.recv.get!.1) ∧
    (node.p.recv.isSome → node.c.send = some node.p.recv.get!.2)

def InterpretProtocolStableNodes (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, InterpretProtocolStableNodeFor nodes id

def InterpretProtocolStableLive {P1 P2 P3 : Type} (st : State P1 P2 P3) :
    Prop :=
  let psend := computePrepareSend st.nodes
  (st.extra.pp.send.isSome ∧
    ¬ (psend.isSome ∧ UnanimousPrepare st.nodes psend.get!) →
    st.extra.pp.deadline.isSome) ∧
  st.extra.p.pstable ∧
  st.extra.c.pstable ∧
  InterpretProtocolStableNodes st.nodes ∧
  (AllPrepareDelivered st.nodes ∧ ¬ AllCommitDelivered st.nodes →
      st.extra.c.deadline.isSome)

def InterpretProtocolStable {P1 P2 P3 : Type} (st : State P1 P2 P3) : Prop :=
  SomeRetired st.nodes ∨ InterpretProtocolStableLive st

noncomputable def interpretExtraState {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3) :
    AbstractEphemeralBroadcast.ExtraState (Private P1 P2 P3) :=
  let params : AbstractEphemeralBroadcast.Parameters :=
    { leader0 := st.extra.pp.params.leader0, view := st.extra.pp.params.view }
  let priv := interpretPrivate st
  let _leader := EphemeralBroadcastRestriction.leader st
  let send := interpretSend st
  let pstable := decide
    (InterpretProtocolStable st)
  let deadline := interpretDeadline st.delay st.extra st.nodes
  { params := params, priv := priv, send := send, pstable := pstable,
    deadline := deadline }

noncomputable def interpretNodeHelper (node : Node) :
    AbstractEphemeralBroadcast.Node :=
  { vproof := node.p.vproof, pcert := node.p.recv, ccert := node.c.recv,
    precv := node.pp.recv,
    cvote := node.c.send,
    retired := decide (RetiredAt node) }

def pNodeAt {P1 P2 P3 Nonce : Type} (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) : AbstractEphemeralVote.Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest < st.nodes.length ∧
        st.nodes[dest]!.isSome then st.nodes[dest]!.get!.p
    else { vproof := none, send := none, recv := none, retired := false }
  | .global _ =>
      { vproof := none, send := none, recv := none, retired := false }

def cNodeAt {P1 P2 P3 Nonce : Type} (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) : AbstractEphemeralVote.Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest < st.nodes.length ∧
        st.nodes[dest]!.isSome then st.nodes[dest]!.get!.c
    else { vproof := none, send := none, recv := none, retired := false }
  | .global _ =>
      { vproof := none, send := none, recv := none, retired := false }

noncomputable def interpretNode {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (id : NodeID) (node : Node) : AbstractEphemeralBroadcast.Node :=
  interpretNodeHelper node

def TickOk {P1 P2 P3 : Type} (st : State P1 P2 P3) : Prop :=
  AbstractPreprepare.TickOkHelper st.extra.pp.deadline st.time ∧
  AbstractEphemeralVote.TickOkHelper st.extra.p.deadline st.time ∧
  AbstractEphemeralVote.TickOkHelper st.extra.c.deadline st.time

def transition1 {M1 M2 M3 P1 P2 P3 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context) (qy : Option Query) :
    AbstractPreprepare.Transition P1 Nonce :=
  match tr.base with
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let ctx := match qy with
      | some q => EphemeralBroadcastImplementation.context codec evt q trctx
      | none => ctx0
    let wtr : EnumeratedNetwork.Transition Context Nonce := .local_ dest ctx l
    let rtr :
        AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2 P3) :=
      { base := wtr, abs := tr.abs }
    { base := AbstractProtocol3.lockstep1 codec rtr.base, abs := tr.abs.pp }
  | .global g => { base := .global g, abs := tr.abs.pp }

def transition2 {M1 M2 M3 P1 P2 P3 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context) (qy : Option Query) :
    AbstractEphemeralVote.Transition P2 Nonce :=
  match tr.base with
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let ctx := match qy with
      | some q => EphemeralBroadcastImplementation.context codec evt q trctx
      | none => ctx0
    let wtr : EnumeratedNetwork.Transition Context Nonce := .local_ dest ctx l
    let rtr :
        AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2 P3) :=
      { base := wtr, abs := tr.abs }
    { base := AbstractProtocol3.lockstep2 codec rtr.base, abs := tr.abs.p }
  | .global g => { base := .global g, abs := tr.abs.p }

def transition3 {M1 M2 M3 P1 P2 P3 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (tr : Transition P1 P2 P3 Nonce) (ctx0 : Context) (qy : Option Query) :
    AbstractEphemeralVote.Transition P3 Nonce :=
  match tr.base with
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let ctx := match qy with
      | some q => EphemeralBroadcastImplementation.context codec evt q trctx
      | none => ctx0
    let wtr : EnumeratedNetwork.Transition Context Nonce := .local_ dest ctx l
    let rtr :
        AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2 P3) :=
      { base := wtr, abs := tr.abs }
    { base := AbstractProtocol3.lockstep3 codec rtr.base, abs := tr.abs.c }
  | .global g => { base := .global g, abs := tr.abs.c }

noncomputable def nextNodes {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (pcall : PrivateCall P1 P2 P3) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) : List (Option Node) :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
      let leader := EphemeralBroadcastRestriction.leader st
      let leaderok := decide (LeaderOkC st)
      let ppnode := AbstractPreprepare.nextNodeLocal crypto codec pcall.pp
        st.extra.pp leaderok
        leader st.time (transition1 crypto codec tr ctx0 qy)
          st.nodes[dest]!.get!.pp
      let pnode := AbstractEphemeralVote.nextNodeLocal pcall.p crypto
        (AbstractProtocol3.codec2 codec) (computePrepareSend st.nodes)
          st.extra.p st.nodes.length
        st.time (transition2 crypto codec tr ctx0 qy) st.nodes[dest]!.get!.p
      let cnode := AbstractEphemeralVote.nextNodeLocal pcall.c crypto
        (AbstractProtocol3.codec3 codec) (computeCommitSend st.nodes) st.extra.c
          st.nodes.length
        st.time (transition3 crypto codec tr ctx0 qy) st.nodes[dest]!.get!.c
      st.nodes.set dest (some ⟨ppnode, pnode, cnode⟩)
    else
      st.nodes
  | .global _ => st.nodes

def ValidPrepareContextAt (node : Node) (ctx : EphemeralVoteAPI.Context) :
    Prop :=
  node.p.vproof.isSome → (ctx.unseal_ node.p.vproof.get!.1 ()).isSome

def ValidPrepareContext (nodes : List (Option Node))
    (ctx : EphemeralVoteAPI.Context) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
    ValidPrepareContextAt nodes[id]!.get! ctx

def ValidCommitContextAt (node : Node) (ctx : EphemeralVoteAPI.Context) :
    Prop :=
  node.c.vproof.isSome → (ctx.unseal_ node.c.vproof.get!.1 ()).isSome

def ValidCommitContext (nodes : List (Option Node))
    (ctx : EphemeralVoteAPI.Context) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
    ValidCommitContextAt nodes[id]!.get! ctx

def PerturbPrepareProtocolStable {P1 P2 P3 Nonce : Type} (st : State P1 P2 P3)
    (tr : AbstractEphemeralVote.Transition P2 Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
    ((match l with
        | .message _ src _ _ =>
          src < st.nodes.length ∧ st.nodes[src]!.isSome ∧
              st.nodes[src]!.get!.p.send.isSome
        | _ => False) ∨
      ((match l with | .interrupt => True | _ => False) ∧
        (match ctx.interrupt () with | .send .. => True | _ => False)))
  | .global _ => False

def PerturbCommitProtocolStable {P1 P2 P3 Nonce : Type} (st : State P1 P2 P3)
    (tr : AbstractEphemeralVote.Transition P3 Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
    ((match l with
        | .message _ src _ _ =>
          src < st.nodes.length ∧ st.nodes[src]!.isSome ∧
              st.nodes[src]!.get!.c.send.isSome
        | _ => False) ∨
      ((match l with | .interrupt => True | _ => False) ∧
        (match ctx.interrupt () with | .send .. => True | _ => False)))
  | .global _ => False

noncomputable def nextExtra {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (pcall : PrivateCall P1 P2 P3) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query)
    (nodes' : List (Option Node)) : ExtraState P1 P2 P3 :=
  match tr.base, qy with
  | .local_ dest trctx _, some _ =>
    if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
      let leader := EphemeralBroadcastRestriction.leader st
      let leaderok :=
          decide (leader < st.nodes.length ∧ st.nodes[leader]!.isSome)
      let ppdelivered' := AllPreprepareDelivered nodes'

      let psend0 := computePrepareSend st.nodes
      let psend0' := computePrepareSend nodes'
      let psend :=
          if psend0.isSome ∧
          UnanimousPrepare st.nodes psend0.get! then psend0 else none
      let psend' :=
          if psend0'.isSome ∧
          UnanimousPrepare nodes' psend0'.get! then psend0' else none
      let pdelivered' := AllPrepareDelivered nodes'

      let csend0 := computeCommitSend st.nodes
      let csend0' := computeCommitSend nodes'
      let csend :=
          if csend0.isSome ∧
          UnanimousCommit st.nodes csend0.get! then csend0 else none
      let csend' :=
          if csend0'.isSome ∧
          UnanimousCommit nodes' csend0'.get! then csend0' else none
      let cdelivered' := AllCommitDelivered nodes'

      let tr1 := transition1 crypto codec tr ctx0 qy
      let tr2 := transition2 crypto codec tr ctx0 qy
      let tr3 := transition3 crypto codec tr ctx0 qy
      let evt1 := EnumeratedNetwork.transitionEvent crypto tr1.base
      let ppinterrupt :=
          EphemeralBroadcastImplementation.preprepareInterrupt trctx evt1
      let ppex := { AbstractPreprepare.nextExtra st.extra.pp
          st.stable st.time st.delay
          (decide (AbstractPreprepare.InterruptTransitionOk leader
            leaderok st.extra.pp (transition1 crypto codec tr ctx0 qy)))
          (decide ppdelivered') tr.abs.pp.deadline ppinterrupt
          (decide (AbstractPreprepare.Retiring st.time tr1))
          (decide
              (AbstractPreprepare.Retiring st.time tr1 ∧ dest = leader)) with
        priv := tr.abs.pp.priv }
      let pex := AbstractEphemeralVote.nextExtra pcall.p.certx st.stable st.time
        st.delay st.extra.p
        (decide (PerturbPrepareProtocolStable st
            (transition2 crypto codec tr ctx0 qy)))
        psend psend' (decide pdelivered')
          (decide (AbstractEphemeralVote.Retiring st.time tr2)) tr.abs.p
      let cex := AbstractEphemeralVote.nextExtra pcall.c.certx st.stable st.time
        st.delay st.extra.c
        (decide (PerturbCommitProtocolStable st
            (transition3 crypto codec tr ctx0 qy)))
        csend csend' (decide cdelivered')
          (decide (AbstractEphemeralVote.Retiring st.time tr3)) tr.abs.c
      ⟨ppex, pex, cex⟩
    else
      st.extra
  | _, _ => st.extra

noncomputable def next {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) :
    State P1 P2 P3 :=
  if (match tr.base with | .global .tick => true | _ => false) = true ∧
    ¬ TickOk st then
    st
  else
    match tr.base with
    | .global g =>
      let inter := st
      match g with
      | .stabilize => { inter with stable := true }
      | .tick => { inter with time := st.time + 1 }
      | .noop =>
        st
    | .local_ _ _ _ =>
      let nodes := nextNodes crypto codec ctx0 pcall st tr qy
      let extra := EphemeralBroadcastRestriction.nextExtra crypto codec ctx0
          pcall st tr qy nodes
      let inter := { st with extra := extra }
      { inter with nodes := nodes }

noncomputable def interpretTransitionHelper {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (ctx0 : Context)
    (st : State P1 P2 P3) (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) :
    AbstractEphemeralBroadcast.ExtraTransition (Private P1 P2 P3) :=
  let st' := next pcall crypto codec ctx0 st tr qy
  let precv' := match tr.base with
    | .local_ dest _ _ =>
      if dest < st'.nodes.length ∧
          st'.nodes[dest]!.isSome then st'.nodes[dest]!.get!.p.recv
      else none
    | .global _ => none
  { priv := interpretPrivate st',
    msend := (computePrepareSend st'.nodes).isSome,
    prepare := precv'.map (·.1),
    precv := match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧
            st'.nodes[dest]!.isSome then st'.nodes[dest]!.get!.pp.recv
        else none
      | .global _ => none,
    deadline := interpretDeadline st'.delay st'.extra st'.nodes,
    pstable := decide (InterpretProtocolStable st'),
    send := interpretSend st',
    retired := match tr.base with
      | .local_ dest _ _ =>
        decide (dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome) &&
          (interpretNodeHelper st'.nodes[dest]!.get!).retired
      | .global _ => false }

noncomputable def interpretTransition {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3)
    (cparams : List (Option EphemeralBroadcastImplementation.Parameters3))
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) (qy : Option Query) :
    AbstractEphemeralBroadcast.ExtraTransition (Private P1 P2 P3) :=
  let pcall := applyCodec pcall0 codec
  let spec1 :=
      AbstractPreprepare.spec (Private := P1) (Message := M1) (Nonce := Nonce)
  let spec2 := AbstractEphemeralVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
  let spec3 := AbstractEphemeralVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
  let ctx0 : Context := ⟨spec1.ctx0, spec2.ctx0, spec3.ctx0⟩
  interpretTransitionHelper pcall crypto codec ctx0 st tr qy

def nodesPrepareSendsNone (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && nodes[i].get!.p.send.isNone)

theorem nodesPrepareSendsNone_spec (nodes : List (Option Node)) :
    nodes.length = (nodesPrepareSendsNone nodes).length := by
  simp [nodesPrepareSendsNone]

def nodesCommitSendsNone (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && nodes[i].get!.c.send.isNone)

theorem nodesCommitSendsNone_spec (nodes : List (Option Node)) :
    nodes.length = (nodesCommitSendsNone nodes).length := by
  simp [nodesCommitSendsNone]

noncomputable def measure_ {P1 P2 P3 Message : Type}
    (codec : Codec.Bytes Message) (atask : AbstractEphemeralBroadcast.Task)
    (st : State P1 P2 P3) : Nat × ProofBuilder.AbstractTask Task :=
  let psend := computePrepareSend st.nodes
  let csend := computeCommitSend st.nodes
  if csend.isSome ∧ UnanimousCommit st.nodes csend.get! then
    (0, .extraF (.commit { dest := atask.dest }))
  else if psend.isSome ∧ UnanimousPrepare st.nodes psend.get! then
    let cpart := nodesCommitSendsNone st.nodes
    let cid0 := SeqUtil.find cpart
    let cid := if cid0 < st.nodes.length then st.nodes.length - cid0 else 0
    (1 + cid, .extraF (.prepare { dest := cid0 }))
  else
    let ppart := nodesPrepareSendsNone st.nodes
    let pid0 := SeqUtil.find ppart
    let pid := if pid0 < st.nodes.length then st.nodes.length - pid0 else 0
    (2 + st.nodes.length + pid, .extraF (.preprepare { dest := pid0 }))

def Invar {P1 P2 P3 Message Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State P1 P2 P3) : Prop :=
  Sane st

def RobustNodeAt {P1 P2 P3 : Type} (st : State P1 P2 P3) (id : NodeID) : Prop :=
  id < st.nodes.length ∧ st.nodes[id]!.isSome →
    (st.nodes[id]!.get!.p.vproof.isSome → st.nodes[id]!.get!.c.vproof.isSome)

def RobustNodes {P1 P2 P3 : Type} (st : State P1 P2 P3) : Prop :=
  ∀ id : NodeID, RobustNodeAt st id

def LatchStep {P1 P2 P3 Nonce : Type} (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
      RetiredAt st.nodes[dest]!.get! → ctx.retire () = true
  | .global _ => True

def BroadcastContextStep {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) (st : State P1 P2 P3)
    (tr : Transition P1 P2 P3 Nonce) : Prop :=
  let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
    interpretNode st
  LatchStep st tr ∧
  match tr.base with
  | .local_ dest ctx _ =>
    dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
    AbstractEphemeralBroadcast.ValidContextExtra ast.extra ctx.unseal_ ∧
    AbstractEphemeralBroadcast.ValidContextNodes ast.nodes ctx.unseal_
  | .global _ => True

theorem broadcastContextStep_local {M1 M2 M3 P1 P2 P3 Nonce : Type}
    {codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)} {st : State P1 P2 P3}
    {tr : Transition P1 P2 P3 Nonce} (h : BroadcastContextStep codec st tr)
    {d c l} (hb : tr.base = .local_ d c l)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome = true) :
    AbstractEphemeralBroadcast.ValidContextExtra
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st).extra c.unseal_ ∧
    AbstractEphemeralBroadcast.ValidContextNodes
      (ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st).nodes c.unseal_ := by
  have := h.2; simp only [hb] at this; exact this hd

noncomputable def refinement {M1 M2 M3 P1 P2 P3 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3)
    (aparams : List (Option EphemeralBroadcastAPI.Parameters))
    (crypto : Cryptosystem Nonce) : Edge P1 P2 P3 (Message M1 M2 M3) Nonce :=
  let cparams :=
    ProofBuilder.mapParams EphemeralBroadcastImplementation.pp aparams
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtraState,
    refn := interpretNode,
    reftr := interpretTransition pcall0 cparams,
    measure := measure_,
    Invar := Invar }

noncomputable def interpretPhaseHelper {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pcall : PrivateCall P1 P2 P3)
    (pfcheck : EphemeralBroadcastAPI.CheckViewProofQ) (priv : Private P1 P2 P3)
    (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : AbstractEphemeralBroadcast.Phase :=
  if id < priv.nodes.length ∧ priv.nodes[id]!.isSome then
    if AbstractEphemeralVote.AcceptCertificateHelper
        (AbstractProtocol3.codec3 codec) pfcheck
        pcall.c priv.commit (computeCommitSend priv.nodes) priv.nodes.length
        priv.nodes[id]!.get!.c id msg sigs then
      let vote := (pcall.c.decode msg sigs).get!
      let cert : ValueCertificate :=
        { view := priv.view, votedata := vote.raw,
          voters :=
            pcall.c.newCertificate priv.commit id vote.src vote.raw sigs }
      .commit cert vote.val
    else
      .noop
  else
    .noop

noncomputable def interpretPhase {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pcall : PrivateCall P1 P2 P3)
    (pfcheck : EphemeralBroadcastAPI.CheckViewProofQ) (priv : Private P1 P2 P3)
    (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : AbstractEphemeralBroadcast.Phase :=
  interpretPhaseHelper codec pcall pfcheck priv id msg sigs

noncomputable def interpretViewProofHelper {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pcall : PrivateCall P1 P2 P3) (unseal_ : PreprepareAPI.UnsealQ)
    (priv : Private P1 P2 P3) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Option ViewProof :=
  let pfcheck := EphemeralBroadcastAPI.checkViewProof unseal_
  let _leaderok :=
    decide (priv.leader < priv.nodes.length ∧ priv.nodes[priv.leader]!.isSome)
  if (codec.dec msg).isSome ∧ id < priv.nodes.length ∧
    priv.nodes[id]!.isSome then
    let node := priv.nodes[id]!.get!
    if node.p.vproof.isNone then
      if (match codec.dec msg with | some (.prepare _) => true | _ => false) =
          true ∧ AbstractEphemeralVote.AcceptVoteHelper codec pfcheck
            pcall.p priv.prepare priv.nodes.length node.p id msg sigs then
        (pcall.p.decode msg sigs).get!.proof
      else if
            (match codec.dec msg with | some (.commit _) => true | _ => false) =
            true ∧
          node.c.vproof.isNone ∧
            AbstractEphemeralVote.AcceptVoteHelper codec pfcheck
            pcall.c priv.commit priv.nodes.length node.c id msg sigs then
        (pcall.c.decode msg sigs).get!.proof
      else
        none
    else
      none
  else
    none

noncomputable def interpretPreprepareProofHelper {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pcall : PrivateCall P1 P2 P3)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : Private P1 P2 P3) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Option ViewProof :=
  if (codec.dec msg).isSome ∧
      (match codec.dec msg with | some (.preprepare _) => true | _ => false) =
        true ∧
      id < priv.nodes.length ∧ priv.nodes[id]!.isSome then
    let codec1 := AbstractProtocol3.codec1 codec

    let leaderok := decide (LeaderOkNodes priv.leader priv.nodes)
    if AbstractPreprepare.AcceptMessage codec1 unseal_ pcall.pp
        priv.ppextra leaderok
        priv.nodes[id]!.get!.pp id (.message msg sigs) then
      some (pcall.pp.decode msg).get!
    else
      none
  else
    none

noncomputable def interpretViewProof {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pcall : PrivateCall P1 P2 P3) (unseal_ : PreprepareAPI.UnsealQ)
    (priv : Private P1 P2 P3) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewProof :=
  interpretViewProofHelper codec pcall unseal_ priv id msg sigs

noncomputable def interpretPreprepareProof {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pcall : PrivateCall P1 P2 P3) (unseal_ : PreprepareAPI.UnsealQ)
    (priv : Private P1 P2 P3) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewProof :=
  interpretPreprepareProofHelper codec pcall unseal_ priv id msg sigs

def privateCheckPrepareCertificate {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pcall : PrivateCall P1 P2 P3) (priv : Private P1 P2 P3)
    (cert : ValueCertificate) : Option ViewValue :=
  pcall.p.certx priv.prepare cert

def privateCheckCommitCertificate {M1 M2 M3 P1 P2 P3 : Type}
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3))
    (pcall : PrivateCall P1 P2 P3) (priv : Private P1 P2 P3)
    (cert : ValueCertificate) : Option ViewValue :=
  pcall.c.certx priv.commit cert

noncomputable def interpretPrivateCall {M1 M2 M3 P1 P2 P3 : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 P1 P2 P3)
    (codec : Codec.Bytes (JoinProgram3.U3 M1 M2 M3)) :
    AbstractEphemeralBroadcast.PrivateCall (Private P1 P2 P3) :=
  let pcall := applyCodec pcall0 codec
  { phase := interpretPhase codec pcall, vproof :=
      interpretViewProof codec pcall,
    pproof := interpretPreprepareProof codec pcall,
    certx := privateCheckPrepareCertificate codec pcall,
    ccertx := privateCheckCommitCertificate codec pcall }

end EphemeralBroadcastRestriction
