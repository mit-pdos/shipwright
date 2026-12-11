import Lib4H.HotStuffRound.Spec
import Lib4H.RelayedVote.Guards
import Lib4H.HotStuffRound.Guards
import Framework.Link.Spec
import Lib4H.HotStuff.HotStuffRoundImplementation
import Framework.Pbftaux.Spec.AbstractProtocol2Sum
import Framework.Pbftaux.Spec.AbstractProtocol3
import Lib4.Preprepare.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffRoundRestriction

theorem AbstractPreprepare.nowSendable_old {Private Message : Type}
    {priv : _root_.AbstractPreprepare.PrivateCall Private}
    {codec : Codec.Bytes Message}
    {ex : _root_.AbstractPreprepare.ExtraState Private}
    {nodes : List (Option _root_.AbstractPreprepare.Node)} {leader id : NodeID}
    {evt : Event}
    {msg : Option (ViewValue × Option ValueCertificate ×
      ViewProof)} {unseal_ : PreprepareAPI.UnsealQ} :
    _root_.AbstractPreprepare.NowSendableMessageOkAt priv codec ex nodes leader
      id evt msg unseal_ →
    (msg.isSome = true ↔ id < nodes.length ∧ nodes[id]!.isSome = true ∧
        _root_.AbstractPreprepare.AcceptMessage codec unseal_ priv ex
          (decide (∃ n, HonestNode nodes leader n ∧ n.retired = false))
            nodes[id]!.get! id evt) ∧ (msg.isSome = true →
      let rmsg := match evt with | .message msg _ =>
                                  (priv.decode msg).get! | _ => default
      msg.get! = ((unseal_ rmsg ()).get!.1, (unseal_ rmsg ()).get!.2, rmsg)) :=
  fun h => ⟨h.1.trans (exists_honestNode_iff_get! _ _ _), h.2⟩

abbrev ExtraState (P1 P2 P3 P4 : Type) :=
  JoinProgram2Sum.X2 (_root_.AbstractPreprepare.ExtraState P1)
    (JoinProgram3.X3 (AbstractRelayedVote.ExtraState P2)
      (AbstractRelayedVote.ExtraState P3) (AbstractRelayedVote.ExtraState P4))

abbrev Node :=
  JoinProgram2Sum.X2 _root_.AbstractPreprepare.Node
    (JoinProgram3.X3 AbstractRelayedVote.Node AbstractRelayedVote.Node
      AbstractRelayedVote.Node)

abbrev State (P1 P2 P3 P4 : Type) :=
    ProofBuilder.AbstractState (ExtraState P1 P2 P3 P4) Node

abbrev ExtraTransition (P1 P2 P3 P4 : Type) :=
  JoinProgram2Sum.X2 (_root_.AbstractPreprepare.ExtraTransition P1)
    (JoinProgram3.X3 (AbstractRelayedVote.ExtraTransition P2)
      (AbstractRelayedVote.ExtraTransition P3)
      (AbstractRelayedVote.ExtraTransition P4))

abbrev Context :=
  JoinProgram2Sum.X2 PreprepareAPI.Context
    (JoinProgram3.X3 RelayedVoteAPI.Context RelayedVoteAPI.Context
      RelayedVoteAPI.Context)

abbrev Transition (P1 P2 P3 P4 Nonce : Type) :=
  AbstractNetwork.Transition HotStuffRoundAPI.Context Nonce
    (ExtraTransition P1 P2 P3 P4)

abbrev Query :=
  JoinProgram2Sum.X2 PreprepareAPI.Query
    (JoinProgram3.X3 RelayedVoteAPI.Query RelayedVoteAPI.Query
      RelayedVoteAPI.Query)

abbrev Task :=
  JoinProgram2Sum.U2 _root_.AbstractPreprepare.Task
    (JoinProgram3.U3 AbstractRelayedVote.Task AbstractRelayedVote.Task
      AbstractRelayedVote.Task)

abbrev Message (M1 M2 M3 M4 : Type) :=
  JoinProgram2Sum.U2 M1 (JoinProgram3.U3 M2 M3 M4)

abbrev sig (PC P1 P2 P3 P4 M : Type) :
    ProofBuilder.Sig HotStuffRoundImplementation.Parameters4 PC M :=
  .mk (ExtraState P1 P2 P3 P4) (ExtraTransition P1 P2 P3 P4) Node Context Query
    Task

abbrev Vertex (PC P1 P2 P3 P4 M Nonce : Type) :=
  ProofBuilder.Vertex (sig PC P1 P2 P3 P4 M) Nonce

abbrev PrePrivateCall (M1 M2 M3 M4 P1 P2 P3 P4 : Type) :=
  JoinProgram2Sum.X2 (Codec.Bytes M1 → _root_.AbstractPreprepare.PrivateCall P1)
    (JoinProgram3.X3 (Codec.Bytes M2 → AbstractRelayedVote.PrivateCall P2)
      (Codec.Bytes M3 → AbstractRelayedVote.PrivateCall P3)
      (Codec.Bytes M4 → AbstractRelayedVote.PrivateCall P4))

abbrev PrivateCall (P1 P2 P3 P4 : Type) :=
  JoinProgram2Sum.X2 (_root_.AbstractPreprepare.PrivateCall P1)
    (JoinProgram3.X3 (AbstractRelayedVote.PrivateCall P2)
      (AbstractRelayedVote.PrivateCall P3)
      (AbstractRelayedVote.PrivateCall P4))

abbrev codecPP {M1 M2 M3 M4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) : Codec.Bytes M1 :=
  AbstractProtocol2Sum.codec1 codec

abbrev codecP {M1 M2 M3 M4 : Type} (codec : Codec.Bytes (Message M1 M2 M3 M4)) :
    Codec.Bytes M2 :=
  AbstractProtocol3.codec1 (AbstractProtocol2Sum.codec2 codec)

abbrev codecPC {M1 M2 M3 M4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) : Codec.Bytes M3 :=
  AbstractProtocol3.codec2 (AbstractProtocol2Sum.codec2 codec)

abbrev codecC {M1 M2 M3 M4 : Type} (codec : Codec.Bytes (Message M1 M2 M3 M4)) :
    Codec.Bytes M4 :=
  AbstractProtocol3.codec3 (AbstractProtocol2Sum.codec2 codec)

def applyCodec {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) : PrivateCall P1 P2 P3 P4 :=
  ⟨pcall0.first (codecPP codec),
    ⟨pcall0.second.pp (codecP codec), pcall0.second.p (codecPC codec),
      pcall0.second.c (codecC codec)⟩⟩

structure Private (P1 P2 P3 P4 : Type) where
  preprepare : P1
  prepare : P2
  precommit : P3
  commit : P4
  leader : NodeID
  view : View
  ppextra : _root_.AbstractPreprepare.ExtraState P1
  pparams : AbstractRelayedVote.Parameters
  pcparams : AbstractRelayedVote.Parameters
  cparams : AbstractRelayedVote.Parameters
  nodes : List (Option Node)

abbrev Edge (P1 P2 P3 P4 Message Nonce : Type) := ProofBuilder.AbstractEdge
  (ExtraState P1 P2 P3 P4)
  (AbstractHotStuffRound.ExtraState (Private P1 P2 P3 P4))
  (ExtraTransition P1 P2 P3 P4)
  (AbstractHotStuffRound.ExtraTransition (Private P1 P2 P3 P4))
  Node
  AbstractHotStuffRound.Node
  Message
  Query
  HotStuffRoundAPI.Context
  Nonce
  Task
  AbstractHotStuffRound.Task
  Nat

def leader {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) : NodeID :=
  ProtocolDefinitions.leader (leader0 := st.extra.first.params.leader0)
    (size := st.nodes.length) (view := st.extra.first.params.view)

def RetiredAt (node : Node) : Prop :=
  node.first.retired ∨ node.second.pp.retired ∨ node.second.p.retired ∨
    node.second.c.retired

def LeaderOkNodes (leader : NodeID) (nodes : List (Option Node)) : Prop :=
  leader < nodes.length ∧ nodes[leader]!.isSome ∧
    ¬ nodes[leader]!.get!.first.retired

def LeaderOkC {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) : Prop :=
  LeaderOkNodes (leader st) st.nodes

def LeaderOkA {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) : Prop :=
  leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome ∧
    ¬ RetiredAt st.nodes[leader st]!.get!

def nodesPrepareSends (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => n.second.pp.send
    | none => none)

theorem nodesPrepareSends_spec (nodes : List (Option Node)) :
    nodes.length = (nodesPrepareSends nodes).length := by
  simp [nodesPrepareSends]

noncomputable def computePrepareSend (nodes : List (Option Node)) :
    Option ViewValue :=
  let honest := Partition.count (AbstractHotStuffRound.seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesPrepareSends nodes))
  if id < nodes.length ∧ nodes[id]!.isSome then nodes[id]!.get!.second.pp.send
  else none

def UnanimousPrepare (nodes : List (Option Node)) (val : ViewValue) : Prop :=
  ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome →
    nodes[id]!.get!.second.pp.send.isSome ∧
      nodes[id]!.get!.second.pp.send.get! = val

def nodesPrecommitSends (nodes : List (Option Node)) :
    List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => n.second.p.send
    | none => none)

theorem nodesPrecommitSends_spec (nodes : List (Option Node)) :
    nodes.length = (nodesPrecommitSends nodes).length := by
  simp [nodesPrecommitSends]

noncomputable def computePrecommitSend (nodes : List (Option Node)) :
    Option ViewValue :=
  let honest := Partition.count (AbstractHotStuffRound.seqHonest nodes)
  let id := SeqUtil.find
    (SpecLibrary.honestMajorities honest (nodesPrecommitSends nodes))
  if id < nodes.length ∧ nodes[id]!.isSome ∧
      nodes[id]!.get!.second.p.send.isSome then
    some nodes[id]!.get!.second.p.send.get!
  else none

def UnanimousPrecommit (nodes : List (Option Node)) (val : ViewValue) : Prop :=
  ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome →
    nodes[id]!.get!.second.p.send.isSome ∧
      nodes[id]!.get!.second.p.send.get! = val

def nodesCommitSends (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some n => n.second.c.send
    | none => none)

theorem nodesCommitSends_spec (nodes : List (Option Node)) :
    nodes.length = (nodesCommitSends nodes).length := by
  simp [nodesCommitSends]

noncomputable def computeCommitSend (nodes : List (Option Node)) :
    Option ViewValue :=
  let honest := Partition.count (AbstractHotStuffRound.seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesCommitSends nodes))
  if id < nodes.length ∧ nodes[id]!.isSome ∧
      nodes[id]!.get!.second.c.send.isSome then
    some nodes[id]!.get!.second.c.send.get!
  else none

noncomputable def computePhasePrecommitSend (nodes : List (Option Node)) :
    Option ViewValue :=
  let honest := Partition.count (AbstractHotStuffRound.seqHonest nodes)
  let id := SeqUtil.find
    (SpecLibrary.honestMajorities honest (nodesPrecommitSends nodes))
  if id < nodes.length ∧ nodes[id]!.isSome ∧
      nodes[id]!.get!.second.pp.recv.isSome then
    some nodes[id]!.get!.second.pp.recv.get!.2
  else none

noncomputable def computePhaseCommitSend (nodes : List (Option Node)) :
    Option ViewValue :=
  let honest := Partition.count (AbstractHotStuffRound.seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesCommitSends nodes))
  if id < nodes.length ∧ nodes[id]!.isSome ∧
      nodes[id]!.get!.second.p.recv.isSome then
    some nodes[id]!.get!.second.p.recv.get!.2
  else none

def UnanimousCommit (nodes : List (Option Node)) (val : ViewValue) : Prop :=
  ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome →
    nodes[id]!.get!.second.c.send.isSome ∧
      nodes[id]!.get!.second.c.send.get! = val

def AllPreprepareDelivered (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
    nodes[id]!.get!.first.recv.isSome

def AllPreprepareDeliveredU (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome ∧
    ¬ RetiredAt nodes[id]!.get! → nodes[id]!.get!.first.recv.isSome

def AllPrepareDeliveredU (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome ∧
    ¬ RetiredAt nodes[id]!.get! → nodes[id]!.get!.second.pp.recv.isSome

def AllPrecommitDeliveredU (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome ∧
    ¬ RetiredAt nodes[id]!.get! → nodes[id]!.get!.second.p.recv.isSome

def AllPrepareDelivered (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
    nodes[id]!.get!.second.pp.recv.isSome

def AllPrecommitDelivered (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
    nodes[id]!.get!.second.p.recv.isSome

def AllCommitDelivered (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
    nodes[id]!.get!.second.c.recv.isSome

def interpretPrivate {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) :
    Private P1 P2 P3 P4 :=
  { preprepare := st.extra.first.priv, prepare := st.extra.second.pp.priv,
    precommit := st.extra.second.p.priv, commit := st.extra.second.c.priv,
    leader := HotStuffRoundRestriction.leader st, view :=
      st.extra.second.pp.params.view, ppextra := st.extra.first,
    pparams := st.extra.second.pp.params,
    pcparams := st.extra.second.p.params,
    cparams := st.extra.second.c.params,
    nodes := st.nodes }

def SomeRetired (nodes : List (Option Node)) : Prop :=
  ∃ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome ∧
    RetiredAt nodes[id]!.get!

def ReadyPrepare (params : AbstractRelayedVote.Parameters)
    (nodes : List (Option Node)) : Prop :=
  (computePrepareSend nodes).isSome ∧
  AbstractRelayedVote.Ready params
    (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes))
    (computePrepareSend nodes)

def ReadyPrecommit (params : AbstractRelayedVote.Parameters)
    (nodes : List (Option Node)) : Prop :=
  (computePrecommitSend nodes).isSome ∧
  AbstractRelayedVote.Ready params
    (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes))
    (computePrecommitSend nodes)

def ReadyCommit (params : AbstractRelayedVote.Parameters)
    (nodes : List (Option Node)) : Prop :=
  (computeCommitSend nodes).isSome ∧
  AbstractRelayedVote.Ready params
    (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes))
    (computeCommitSend nodes)

def ReadyLeaderPrepare (params : AbstractRelayedVote.Parameters)
    (nodes : List (Option Node)) : Prop :=
  AbstractRelayedVote.LeaderHolds params
    (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes))

def ReadyLeaderPrecommit (params : AbstractRelayedVote.Parameters)
    (nodes : List (Option Node)) : Prop :=
  AbstractRelayedVote.LeaderHolds params
    (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes))

def ReadyLeaderCommit (params : AbstractRelayedVote.Parameters)
    (nodes : List (Option Node)) : Prop :=
  AbstractRelayedVote.LeaderHolds params
    (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes))

noncomputable def interpretDeadline {P1 P2 P3 P4 : Type} (delay : Time)
    (ex : ExtraState P1 P2 P3 P4) (nodes : List (Option Node)) : Option Time :=
  let leader := ProtocolDefinitions.leader (leader0 := ex.first.params.leader0)
    (size := nodes.length) (view := ex.first.params.view)

  let psend := computePrepareSend nodes
  let pcsend := computePrecommitSend nodes
  let csend := computeCommitSend nodes

  if AllCommitDelivered nodes then
    none
  else if SomeRetired nodes then
    none
  else if ¬ (leader < nodes.length ∧ nodes[leader]!.isSome ∧
        ¬ RetiredAt nodes[leader]!.get!) then
    none
  else if ex.second.c.deadline.isSome then
    ex.second.c.deadline
  else if ReadyCommit ex.second.c.params nodes then
    none
  else if ex.second.p.deadline.isSome then
    some (ex.second.p.deadline.get! + (3 * delay + 3) + 1)
  else if ReadyPrecommit ex.second.p.params nodes then
    none
  else if ex.second.pp.deadline.isSome then
    some (ex.second.pp.deadline.get! + 2 * ((3 * delay + 3) + 1))
  else if ReadyPrepare ex.second.pp.params nodes then
    none
  else if ex.first.deadline.isSome then
    some (ex.first.deadline.get! + 3 * ((3 * delay + 3) + 1))
  else
    none

def NodeInvar {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) (id : NodeID) :
    Prop :=
  let leader := HotStuffRoundRestriction.leader st

  id < st.nodes.length ∧
  st.nodes[id]!.isSome
  →
  let node := st.nodes[id]!.get!
  let pr := node.second.pp
  let pc := node.second.p
  let cm := node.second.c
  let ret := RetiredAt node

  pr.vproof = pc.vproof ∧

  (¬ ret → pr.send.isSome → pr.vproof.isSome) ∧
  (¬ ret → pc.send.isSome → pc.vproof.isSome) ∧

  (ret → node.first.recv.isNone ∧ pc.vproof.isNone ∧ pr.recv.isNone) ∧

  (node.first.recv.isSome ∧ LeaderOkC st → st.extra.first.send.isSome) ∧

  (node.first.recv.isSome →
    if st.extra.first.send.isSome then
      True
    else
      ¬ LeaderOkC st) ∧

  (pr.recv.isSome → (computePrepareSend st.nodes).isSome ∧
    (computePrepareSend st.nodes).get! = pr.recv.get!.2) ∧

  (¬ ret → pr.send.isSome → node.first.recv.isSome ∧
    pr.send.get! = node.first.recv.get!.1) ∧

  (¬ ret → pc.send.isSome → pr.recv.isSome ∧ pc.send.get! = pr.recv.get!.2) ∧

  (pc.send.isSome → (computePrepareSend st.nodes).isSome ∧
    pc.send.get! = (computePrepareSend st.nodes).get!) ∧

  (pr.send.isSome ∧ LeaderOkC st → st.extra.first.send.isSome) ∧

  (node.first.retired → id = leader) ∧
  (pr.retired → pr.send.isSome) ∧
  (pc.retired → pc.send.isSome) ∧
  (cm.retired → cm.send.isSome)

def NodesInvar {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) : Prop :=
  ∀ id : NodeID, NodeInvar st id

def Sane {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) : Prop :=
  let leader := HotStuffRoundRestriction.leader st
  NodesInvar st ∧
  ¬ st.extra.second.pp.broken ∧
  ¬ st.extra.second.p.broken ∧
  ¬ st.extra.second.c.broken ∧
  st.extra.second.pp.ctxok ∧
  (st.extra.first.params.view = st.extra.second.pp.params.view) ∧
  (st.extra.first.params.view = st.extra.second.p.params.view) ∧
  (st.extra.first.params.view = st.extra.second.c.params.view) ∧
  (st.extra.first.params.leader0 = st.extra.second.pp.params.leader0) ∧
  (st.extra.first.params.leader0 = st.extra.second.p.params.leader0) ∧
  (st.extra.first.params.leader0 = st.extra.second.c.params.leader0) ∧
  (st.extra.first.send.isSome → LeaderOkA st) ∧
  (st.extra.first.send.isNone ∧ leader < st.nodes.length ∧
    st.nodes[leader]!.isSome → st.extra.first.deadline.isNone) ∧
  (leader < st.nodes.length ∧ st.nodes[leader]!.isSome ∧
    RetiredAt st.nodes[leader]!.get! →
    st.nodes[leader]!.get!.first.retired ∨
      st.nodes[leader]!.get!.second.c.retired) ∧
  (st.extra.first.deadline.isSome → st.time ≤ st.extra.first.deadline.get! + 1 ∧
    st.extra.first.deadline.get! ≤ st.time + st.delay ∧
    st.stable ∧ ¬ AllPreprepareDelivered st.nodes) ∧
  0 < Partition.count (AbstractHotStuffRound.seqHonest st.nodes) ∧

  (st.extra.second.pp.deadline.isSome →
    st.time ≤ st.extra.second.pp.deadline.get! + 1 ∧
    st.extra.second.pp.deadline.get! ≤ st.time + (3 * st.delay + 3) ∧
    (ReadyPrepare st.extra.second.pp.params st.nodes ∨ SomeRetired st.nodes)) ∧

  (AllPrepareDelivered st.nodes → st.extra.second.pp.deadline.isNone) ∧
  (AllPreprepareDelivered st.nodes → st.extra.first.deadline.isNone)

def InterpretContextOkNodeAt {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4)
    (id : NodeID) : Prop :=
  id < st.nodes.length ∧ st.nodes[id]!.isSome →
    let node := st.nodes[id]!.get!
    (st.extra.first.send.isSome ∧ node.first.recv.isSome →
      st.extra.first.send.get!.1 = node.first.recv.get!.1) ∧
    (node.second.p.recv.isSome → (computePrecommitSend st.nodes).isSome ∧
      (computePrecommitSend st.nodes).get! = node.second.p.recv.get!.2) ∧
    (node.second.c.recv.isSome → (computeCommitSend st.nodes).isSome ∧
      (computeCommitSend st.nodes).get! = node.second.c.recv.get!.2) ∧
    (RetiredAt node → node.second.p.recv.isNone ∧ node.second.c.recv.isNone) ∧
    (¬ RetiredAt node → node.second.c.send.isSome →
      node.second.c.vproof.isSome) ∧
    (¬ RetiredAt node → node.second.c.send.isSome → node.second.p.recv.isSome ∧
      node.second.c.send.get! = node.second.p.recv.get!.2) ∧
    (node.second.c.send.isSome → (computePrepareSend st.nodes).isSome ∧
      node.second.c.send.get! = (computePrepareSend st.nodes).get!) ∧
    node.second.p.vproof = node.second.c.vproof ∧
    (LeaderOkC st ∧ st.extra.first.send.isSome ∧ node.second.pp.send.isSome →
      node.second.pp.send.get! = st.extra.first.send.get!.1) ∧
    ((node.second.p.recv.isSome → node.second.p.vproof.isSome) ∧
      (node.second.c.recv.isSome → node.second.c.vproof.isSome))

def InterpretContextOkNode {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) :
    Prop :=
  ∀ id : NodeID, InterpretContextOkNodeAt st id

def InterpretContextOkDeadline {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) :
    Prop :=
  (st.extra.second.p.deadline.isSome →
    st.time ≤ st.extra.second.p.deadline.get! + 1 ∧
    st.extra.second.p.deadline.get! ≤ st.time + (3 * st.delay + 3) ∧
    (ReadyPrecommit st.extra.second.p.params st.nodes ∨ SomeRetired st.nodes)) ∧
  (st.extra.second.c.deadline.isSome →
    st.time ≤ st.extra.second.c.deadline.get! + 1 ∧
    st.extra.second.c.deadline.get! ≤ st.time + (3 * st.delay + 3) ∧
    (ReadyCommit st.extra.second.c.params st.nodes ∨ SomeRetired st.nodes))

def InterpretContextOk {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) : Prop :=
  Sane st ∧
  st.extra.second.pp.ctxok ∧
  st.extra.second.p.ctxok ∧
  st.extra.second.c.ctxok ∧
  InterpretContextOkNode st ∧
  InterpretContextOkDeadline st

noncomputable def interpretSend {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) :
    Option (ViewValue × Option ViewProof) :=
  let _leader := HotStuffRoundRestriction.leader st
  if st.extra.first.send.isSome then
    some (st.extra.first.send.get!.1, some st.extra.first.send.get!.2)
  else if ¬ LeaderOkA st ∧ (computePrepareSend st.nodes).isSome then
    some ((computePrepareSend st.nodes).get!, none)
  else
    none

def InterpretProtocolStableNodeFor (pcok : Bool) (nodes : List (Option Node))
    (id : NodeID) : Prop :=
  id < nodes.length ∧ nodes[id]!.isSome →
    let node := nodes[id]!.get!
    (node.second.p.recv.isNone → node.second.c.recv.isNone →
      node.first.recv.isSome →
      node.second.pp.send = some node.first.recv.get!.1) ∧
    (node.second.c.recv.isNone → node.second.pp.recv.isSome →
      node.second.p.send = some node.second.pp.recv.get!.2) ∧
    (pcok = true → node.second.c.recv.isNone → node.second.p.recv.isSome →
      node.second.c.send = some node.second.p.recv.get!.2)

def InterpretProtocolStableNodes (pcok : Bool) (nodes : List (Option Node)) :
    Prop :=
  ∀ id : NodeID, InterpretProtocolStableNodeFor pcok nodes id

def CertAtLeaderPrepare {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) : Prop :=
  ∀ i : NodeID, i < st.nodes.length ∧ st.nodes[i]!.isSome ∧
    st.nodes[i]!.get!.second.pp.recv.isSome →
    leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome ∧
      st.nodes[leader st]!.get!.second.pp.recv.isSome

def CertAtLeaderPrecommit {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) :
    Prop :=
  ∀ i : NodeID, i < st.nodes.length ∧ st.nodes[i]!.isSome ∧
    st.nodes[i]!.get!.second.p.recv.isSome →
    leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome ∧
      st.nodes[leader st]!.get!.second.p.recv.isSome

def CertAtLeaderCommit {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) : Prop :=
  ∀ i : NodeID, i < st.nodes.length ∧ st.nodes[i]!.isSome ∧
    st.nodes[i]!.get!.second.c.recv.isSome →
    leader st < st.nodes.length ∧ st.nodes[leader st]!.isSome ∧
      st.nodes[leader st]!.get!.second.c.recv.isSome

def InterpretProtocolStableLive {P1 P2 P3 P4 : Type}
    (st : State P1 P2 P3 P4) : Prop :=
  (st.extra.first.send.isSome ∧
    ¬ ReadyPrepare st.extra.second.pp.params st.nodes →
    st.extra.first.deadline.isSome) ∧
  st.extra.second.pp.pstable ∧
  st.extra.second.p.pstable ∧
  st.extra.second.c.pstable ∧
  InterpretProtocolStableNodes st.extra.second.p.ctxok st.nodes ∧
  (ReadyPrepare st.extra.second.pp.params st.nodes ∧
    ¬ AllPrepareDelivered st.nodes → st.extra.second.pp.deadline.isSome) ∧
  (ReadyPrecommit st.extra.second.p.params st.nodes ∧
    ¬ AllPrecommitDelivered st.nodes → st.extra.second.p.deadline.isSome) ∧
  (ReadyCommit st.extra.second.c.params st.nodes ∧
    ¬ AllCommitDelivered st.nodes → st.extra.second.c.deadline.isSome) ∧
  CertAtLeaderPrepare st ∧
  CertAtLeaderPrecommit st ∧
  CertAtLeaderCommit st

def InterpretProtocolStable {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) :
    Prop :=
  SomeRetired st.nodes ∨ ¬ LeaderOkA st ∨ InterpretProtocolStableLive st

noncomputable def interpretExtraState {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4) :
    AbstractHotStuffRound.ExtraState (Private P1 P2 P3 P4) :=
  let params : AbstractHotStuffRound.Parameters :=
    { leader0 := st.extra.first.params.leader0,
      view := st.extra.first.params.view }
  let priv := interpretPrivate st
  let _leader := HotStuffRoundRestriction.leader st
  let send := interpretSend st
  let ctxok := decide (InterpretContextOk st)
  let pstable := decide (InterpretProtocolStable st)
  let deadline := interpretDeadline st.delay st.extra st.nodes

  let broken := decide (¬ Sane st)
  { params := params, priv := priv, send := send, ctxok := ctxok,
      pstable := pstable,
    deadline := deadline, broken := broken }

noncomputable def interpretNodeHelper (node : Node) :
    AbstractHotStuffRound.Node :=
  let pcert :=
    if node.second.pp.recv.isSome then
      some (node.second.pp.recv.get!.1, node.second.pp.recv.get!.2,
        node.second.p.send.isSome)
    else none
  let pccert :=
    if node.second.p.recv.isSome then
      some (node.second.p.recv.get!.1, node.second.p.recv.get!.2,
        node.second.c.send.isSome)
    else none
  { vproof := node.second.p.vproof, pcert := pcert, pccert := pccert,
    ccert := node.second.c.recv,
    precv := node.first.recv,
    pvote := node.second.pp.send,
    pcvote := node.second.p.send,
    cvote := node.second.c.send,
    retired := decide (RetiredAt node) }

def pNodeAt {P1 P2 P3 P4 Nonce : Type} (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) : AbstractRelayedVote.Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest < st.nodes.length ∧
        st.nodes[dest]!.isSome then st.nodes[dest]!.get!.second.pp
    else { vproof := none, send := none, recv := none, retired := false }
  | .global _ =>
      { vproof := none, send := none, recv := none, retired := false }

def pcNodeAt {P1 P2 P3 P4 Nonce : Type} (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) : AbstractRelayedVote.Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest < st.nodes.length ∧
        st.nodes[dest]!.isSome then st.nodes[dest]!.get!.second.p
    else { vproof := none, send := none, recv := none, retired := false }
  | .global _ =>
      { vproof := none, send := none, recv := none, retired := false }

def cNodeAt {P1 P2 P3 P4 Nonce : Type} (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) : AbstractRelayedVote.Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest < st.nodes.length ∧
        st.nodes[dest]!.isSome then st.nodes[dest]!.get!.second.c
    else { vproof := none, send := none, recv := none, retired := false }
  | .global _ =>
      { vproof := none, send := none, recv := none, retired := false }

noncomputable def interpretNode {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (id : NodeID) (node : Node) : AbstractHotStuffRound.Node :=
  interpretNodeHelper node

def TickOk {P1 P2 P3 P4 : Type} (st : State P1 P2 P3 P4) : Prop :=
  _root_.AbstractPreprepare.TickOkHelper st.extra.first.deadline st.time ∧
  AbstractRelayedVote.TickOkHelper st.extra.second.pp.deadline st.time ∧
  AbstractRelayedVote.TickOkHelper st.extra.second.p.deadline st.time ∧
  AbstractRelayedVote.TickOkHelper st.extra.second.c.deadline st.time

def transition1 {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (qy : Option Query) :
    _root_.AbstractPreprepare.Transition P1 Nonce :=
  match tr.base with
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let ctx := match qy with
      | some q => HotStuffRoundImplementation.context codec evt q trctx
      | none => ctx0
    let wtr : EnumeratedNetwork.Transition Context Nonce := .local_ dest ctx l
    let rtr : AbstractNetwork.Transition Context Nonce
        (ExtraTransition P1 P2 P3 P4) := { base := wtr, abs := tr.abs }
    { base := AbstractProtocol2Sum.lockstep1 codec rtr.base,
      abs := tr.abs.first }
  | .global g => { base := .global g, abs := tr.abs.first }

def transition2 {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (qy : Option Query) :
    AbstractRelayedVote.Transition P2 Nonce :=
  match tr.base with
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let ctx := match qy with
      | some q => HotStuffRoundImplementation.context codec evt q trctx
      | none => ctx0
    let wtr : EnumeratedNetwork.Transition Context Nonce := .local_ dest ctx l
    let rtr : AbstractNetwork.Transition Context Nonce
        (ExtraTransition P1 P2 P3 P4) := { base := wtr, abs := tr.abs }
    { base := AbstractProtocol3.lockstep1 (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.lockstep2 codec rtr.base),
      abs := tr.abs.second.pp }
  | .global g => { base := .global g, abs := tr.abs.second.pp }

def transition3 {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (qy : Option Query) :
    AbstractRelayedVote.Transition P3 Nonce :=
  match tr.base with
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let ctx := match qy with
      | some q => HotStuffRoundImplementation.context codec evt q trctx
      | none => ctx0
    let wtr : EnumeratedNetwork.Transition Context Nonce := .local_ dest ctx l
    let rtr : AbstractNetwork.Transition Context Nonce
        (ExtraTransition P1 P2 P3 P4) := { base := wtr, abs := tr.abs }
    { base := AbstractProtocol3.lockstep2 (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.lockstep2 codec rtr.base),
      abs := tr.abs.second.p }
  | .global g => { base := .global g, abs := tr.abs.second.p }

def transition4 {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (tr : Transition P1 P2 P3 P4 Nonce) (ctx0 : Context) (qy : Option Query) :
    AbstractRelayedVote.Transition P4 Nonce :=
  match tr.base with
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let ctx := match qy with
      | some q => HotStuffRoundImplementation.context codec evt q trctx
      | none => ctx0
    let wtr : EnumeratedNetwork.Transition Context Nonce := .local_ dest ctx l
    let rtr : AbstractNetwork.Transition Context Nonce
        (ExtraTransition P1 P2 P3 P4) := { base := wtr, abs := tr.abs }
    { base := AbstractProtocol3.lockstep3 (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.lockstep2 codec rtr.base),
      abs := tr.abs.second.c }
  | .global g => { base := .global g, abs := tr.abs.second.c }

noncomputable def nextNodes {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (pcall : PrivateCall P1 P2 P3 P4) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) :
    List (Option Node) :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
      let leader := HotStuffRoundRestriction.leader st
      let node := st.nodes[dest]!.get!
      let leaderok := decide (LeaderOkC st)
      let ppnode := _root_.AbstractPreprepare.nextNodeLocal crypto
        (codecPP codec) pcall.first st.extra.first leaderok leader st.time
        (transition1 crypto codec tr ctx0 qy) node.first
      let pnode := AbstractRelayedVote.nextNodeLocal pcall.second.pp crypto
        (codecP codec) (computePrepareSend st.nodes) st.extra.second.pp
        st.nodes.length st.time (transition2 crypto codec tr ctx0 qy)
        node.second.pp
      let pcnode := AbstractRelayedVote.nextNodeLocal pcall.second.p crypto
        (codecPC codec) (computePrecommitSend st.nodes) st.extra.second.p
        st.nodes.length st.time (transition3 crypto codec tr ctx0 qy)
        node.second.p
      let cnode := AbstractRelayedVote.nextNodeLocal pcall.second.c crypto
        (codecC codec) (computeCommitSend st.nodes) st.extra.second.c
        st.nodes.length st.time (transition4 crypto codec tr ctx0 qy)
        node.second.c
      st.nodes.set dest (some ⟨ppnode, ⟨pnode, pcnode, cnode⟩⟩)
    else
      st.nodes
  | .global _ => st.nodes

def ValidPrepareContextAt (node : Node) (ctx : RelayedVoteAPI.Context) : Prop :=
  node.second.pp.vproof.isSome →
    (ctx.unseal_ node.second.pp.vproof.get!.1 ()).isSome

def ValidPrepareContext (nodes : List (Option Node))
    (ctx : RelayedVoteAPI.Context) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
    ValidPrepareContextAt nodes[id]!.get! ctx

def ValidPrecommitContextAt (node : Node) (ctx : RelayedVoteAPI.Context) :
    Prop :=
  node.second.p.vproof.isSome →
    (ctx.unseal_ node.second.p.vproof.get!.1 ()).isSome

def ValidPrecommitContext (nodes : List (Option Node))
    (ctx : RelayedVoteAPI.Context) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
    ValidPrecommitContextAt nodes[id]!.get! ctx

def ValidCommitContextAt (node : Node) (ctx : RelayedVoteAPI.Context) : Prop :=
  node.second.c.vproof.isSome →
    (ctx.unseal_ node.second.c.vproof.get!.1 ()).isSome

def ValidCommitContext (nodes : List (Option Node))
    (ctx : RelayedVoteAPI.Context) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
    ValidCommitContextAt nodes[id]!.get! ctx

def PerturbPrepareProtocolStable {P1 P2 P3 P4 Nonce : Type}
    (st : State P1 P2 P3 P4) (nodes' : List (Option Node))
    (tr : AbstractRelayedVote.Transition P2 Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
    ((match l with
        | .message _ src _ _ =>
          src < st.nodes.length ∧ st.nodes[src]!.isSome ∧
            (st.nodes[src]!.get!.second.pp.send.isSome ∨
              st.nodes[src]!.get!.second.pp.recv.isSome)
        | _ => False) ∨
      ((match l with | .interrupt => True | _ => False) ∧
        (match ctx.interrupt () with | .send .. => True | _ => False)) ∨
      ((match l with | .message .. => True | _ => False) ∧
        dest = AbstractRelayedVote.leaderOf st.extra.second.pp.params
          st.nodes.length ∧
        ∀ n, HonestNode (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes'))
          dest n → n.recv.isSome = true))
  | .global _ => False

def PerturbPrecommitProtocolStable {P1 P2 P3 P4 Nonce : Type}
    (st : State P1 P2 P3 P4) (nodes' : List (Option Node))
    (tr : AbstractRelayedVote.Transition P3 Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
    ((match l with
        | .message _ src _ _ =>
          src < st.nodes.length ∧ st.nodes[src]!.isSome ∧
            (st.nodes[src]!.get!.second.p.send.isSome ∨
              st.nodes[src]!.get!.second.p.recv.isSome)
        | _ => False) ∨
      ((match l with | .interrupt => True | _ => False) ∧
        (match ctx.interrupt () with | .send .. => True | _ => False)) ∨
      ((match l with | .message .. => True | _ => False) ∧
        dest = AbstractRelayedVote.leaderOf st.extra.second.p.params
          st.nodes.length ∧
        ∀ n, HonestNode (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes'))
          dest n → n.recv.isSome = true))
  | .global _ => False

def PerturbCommitProtocolStable {P1 P2 P3 P4 Nonce : Type}
    (st : State P1 P2 P3 P4) (nodes' : List (Option Node))
    (tr : AbstractRelayedVote.Transition P4 Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
    ((match l with
        | .message _ src _ _ =>
          src < st.nodes.length ∧ st.nodes[src]!.isSome ∧
            (st.nodes[src]!.get!.second.c.send.isSome ∨
              st.nodes[src]!.get!.second.c.recv.isSome)
        | _ => False) ∨
      ((match l with | .interrupt => True | _ => False) ∧
        (match ctx.interrupt () with | .send .. => True | _ => False)) ∨
      ((match l with | .message .. => True | _ => False) ∧
        dest = AbstractRelayedVote.leaderOf st.extra.second.c.params
          st.nodes.length ∧
        ∀ n, HonestNode (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes'))
          dest n → n.recv.isSome = true))
  | .global _ => False

noncomputable def nextExtra {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (pcall : PrivateCall P1 P2 P3 P4) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (nodes' : List (Option Node)) : ExtraState P1 P2 P3 P4 :=
  match tr.base, qy with
  | .local_ dest trctx _, some q =>
    if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
      let leader := HotStuffRoundRestriction.leader st
      let leaderok :=
          decide (leader < st.nodes.length ∧ st.nodes[leader]!.isSome)
      let ppdelivered' := AllPreprepareDelivered nodes'

      let psend0 := computePrepareSend st.nodes
      let psend0' := computePrepareSend nodes'
      let psend :=
          if ReadyPrepare st.extra.second.pp.params st.nodes then psend0 else none
      let psend' :=
          if ReadyPrepare st.extra.second.pp.params nodes' then psend0' else none
      let pdelivered' := AllPrepareDelivered nodes'

      let pcsend0 := computePrecommitSend st.nodes
      let pcsend0' := computePrecommitSend nodes'
      let pcsend :=
          if ReadyPrecommit st.extra.second.p.params st.nodes then pcsend0 else none
      let pcsend' :=
          if ReadyPrecommit st.extra.second.p.params nodes' then pcsend0' else none
      let pcdelivered' := AllPrecommitDelivered nodes'

      let csend0 := computeCommitSend st.nodes
      let csend0' := computeCommitSend nodes'
      let csend :=
          if ReadyCommit st.extra.second.c.params st.nodes then csend0 else none
      let csend' :=
          if ReadyCommit st.extra.second.c.params nodes' then csend0' else none
      let cdelivered' := AllCommitDelivered nodes'

      let ctxok : Prop := dest < st.nodes.length ∧ st.nodes[dest]!.isSome

      let tr1 := transition1 crypto codec tr ctx0 qy
      let tr2 := transition2 crypto codec tr ctx0 qy
      let tr3 := transition3 crypto codec tr ctx0 qy
      let tr4 := transition4 crypto codec tr ctx0 qy
      let evt1 := EnumeratedNetwork.transitionEvent crypto tr1.base
      let evt2 := EnumeratedNetwork.transitionEvent crypto tr2.base
      let evt3 := EnumeratedNetwork.transitionEvent crypto tr3.base
      let evt4 := EnumeratedNetwork.transitionEvent crypto tr4.base
      let ppinterrupt :=
          HotStuffRoundImplementation.preprepareInterrupt trctx evt1
      let pctx := HotStuffRoundImplementation.prepareContext q trctx evt2
      let pcctx := HotStuffRoundImplementation.precommitContext q trctx evt3
      let cctx := HotStuffRoundImplementation.commitContext q trctx evt4
      let st2 := AbstractProtocol2Sum.state2 st
      let ppex := { _root_.AbstractPreprepare.nextExtra st.extra.first
          st.stable st.time st.delay
          (decide (_root_.AbstractPreprepare.InterruptTransitionOk leader
            leaderok st.extra.first tr1))
          (decide ppdelivered') tr.abs.first.deadline ppinterrupt
          (decide (_root_.AbstractPreprepare.Retiring st.time tr1))
          (decide (_root_.AbstractPreprepare.Retiring st.time tr1 ∧
                dest = leader)) with
        priv := tr.abs.first.priv }
      let pex := AbstractRelayedVote.nextExtra pcall.second.pp.certx st.stable
        st.time st.delay st.extra.second.pp
        (decide (ctxok → ValidPrepareContext st.nodes pctx))
        (decide (AbstractRelayedVote.ContextStepOk (pNodeAt st tr) tr2))
        (decide (PerturbPrepareProtocolStable st nodes' tr2))
        psend psend' (decide pdelivered')
        (decide (AbstractRelayedVote.Retiring st.time tr2))
        (decide (¬ AbstractRelayedVote.RetireOk (pNodeAt st tr) tr2))
        (decide (AbstractRelayedVote.LeaderHonest
          (AbstractProtocol3.state1 st2)))
        (decide (AbstractRelayedVote.CertAtLeader st.extra.second.pp.params
          (AbstractProtocol3.nodes1 (AbstractProtocol2Sum.nodes2 nodes'))))
        tr.abs.second.pp
      let pcex := AbstractRelayedVote.nextExtra pcall.second.p.certx st.stable
        st.time st.delay st.extra.second.p
        (decide (ctxok → ValidPrecommitContext st.nodes pcctx))
        (decide (AbstractRelayedVote.ContextStepOk (pcNodeAt st tr) tr3))
        (decide (PerturbPrecommitProtocolStable st nodes' tr3))
        pcsend pcsend' (decide pcdelivered')
        (decide (AbstractRelayedVote.Retiring st.time tr3))
        (decide (¬ AbstractRelayedVote.RetireOk (pcNodeAt st tr) tr3))
        (decide (AbstractRelayedVote.LeaderHonest
          (AbstractProtocol3.state2 st2)))
        (decide (AbstractRelayedVote.CertAtLeader st.extra.second.p.params
          (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 nodes'))))
        tr.abs.second.p
      let cex := AbstractRelayedVote.nextExtra pcall.second.c.certx st.stable
        st.time st.delay st.extra.second.c
        (decide (ctxok → ValidCommitContext st.nodes cctx))
        (decide (AbstractRelayedVote.ContextStepOk (cNodeAt st tr) tr4))
        (decide (PerturbCommitProtocolStable st nodes' tr4))
        csend csend' (decide cdelivered')
        (decide (AbstractRelayedVote.Retiring st.time tr4))
        (decide (¬ AbstractRelayedVote.RetireOk (cNodeAt st tr) tr4))
        (decide (AbstractRelayedVote.LeaderHonest
          (AbstractProtocol3.state3 st2)))
        (decide (AbstractRelayedVote.CertAtLeader st.extra.second.c.params
          (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 nodes'))))
        tr.abs.second.c
      ⟨ppex, ⟨pex, pcex, cex⟩⟩
    else
      st.extra
  | _, _ => st.extra

noncomputable def next {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : State P1 P2 P3 P4 :=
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
      | .noop => st
    | .local_ _ _ _ =>
      let nodes := nextNodes crypto codec ctx0 pcall st tr qy
      let extra := HotStuffRoundRestriction.nextExtra crypto codec ctx0
          pcall st tr qy nodes
      let inter := { st with extra := extra }
      { inter with nodes := nodes }

noncomputable def interpretTransitionHelper
    {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) :
    AbstractHotStuffRound.ExtraTransition (Private P1 P2 P3 P4) :=
  let st' := next pcall crypto codec ctx0 st tr qy
  let precv' := match tr.base with
    | .local_ dest _ _ =>
      if dest < st'.nodes.length ∧
          st'.nodes[dest]!.isSome then st'.nodes[dest]!.get!.second.pp.recv
      else none
    | .global _ => none
  let pcrecv' := match tr.base with
    | .local_ dest _ _ =>
      if dest < st'.nodes.length ∧
          st'.nodes[dest]!.isSome then st'.nodes[dest]!.get!.second.p.recv
      else none
    | .global _ => none
  let crecv' := match tr.base with
    | .local_ dest _ _ =>
      if dest < st'.nodes.length ∧
          st'.nodes[dest]!.isSome then st'.nodes[dest]!.get!.second.c.recv
      else none
    | .global _ => none
  { priv := interpretPrivate st',
    msend := (computePrepareSend st'.nodes).isSome,
    prepare := precv',
    precommit := pcrecv',
    commit := crecv',
    precv := match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧
            st'.nodes[dest]!.isSome then st'.nodes[dest]!.get!.first.recv
        else none
      | .global _ => none,
    deadline := interpretDeadline st'.delay st'.extra st'.nodes,
    ctxok := decide (InterpretContextOk st'),
    pstable := decide (InterpretProtocolStable st'),
    send := interpretSend st',
    retired := match tr.base with
      | .local_ dest _ _ =>
        decide (dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome) &&
          (interpretNodeHelper st'.nodes[dest]!.get!).retired
      | .global _ => false,
    pvote := match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome then
          (interpretNodeHelper st'.nodes[dest]!.get!).pvote
        else none
      | .global _ => none,
    pcvote := match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome then
          (interpretNodeHelper st'.nodes[dest]!.get!).pcvote
        else none
      | .global _ => none,
    cvote := match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome then
          (interpretNodeHelper st'.nodes[dest]!.get!).cvote
        else none
      | .global _ => none,
    pcert := match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome then
          (interpretNodeHelper st'.nodes[dest]!.get!).pcert
        else none
      | .global _ => none,
    pccert := match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome then
          (interpretNodeHelper st'.nodes[dest]!.get!).pccert
        else none
      | .global _ => none,
    broken := decide (¬ Sane st'),
    vproof := match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome then
          (interpretNodeHelper st'.nodes[dest]!.get!).vproof
        else none
      | .global _ => none }

noncomputable def interpretTransition {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query) :
    AbstractHotStuffRound.ExtraTransition (Private P1 P2 P3 P4) :=
  let pcall := applyCodec pcall0 codec
  let spec1 := _root_.AbstractPreprepare.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
  let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
  let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
  let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
  let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
  interpretTransitionHelper pcall crypto codec ctx0 st tr qy

def nodesPrepareSendsNone (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && nodes[i].get!.second.pp.send.isNone)

theorem nodesPrepareSendsNone_spec (nodes : List (Option Node)) :
    nodes.length = (nodesPrepareSendsNone nodes).length := by
  simp [nodesPrepareSendsNone]

def nodesPrecommitSendsNone (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && nodes[i].get!.second.p.send.isNone)

theorem nodesPrecommitSendsNone_spec (nodes : List (Option Node)) :
    nodes.length = (nodesPrecommitSendsNone nodes).length := by
  simp [nodesPrecommitSendsNone]

def nodesCommitSendsNone (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && nodes[i].get!.second.c.send.isNone)

theorem nodesCommitSendsNone_spec (nodes : List (Option Node)) :
    nodes.length = (nodesCommitSendsNone nodes).length := by
  simp [nodesCommitSendsNone]

def nodesPreprepareRecvNone (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && nodes[i].get!.first.recv.isNone)

theorem nodesPreprepareRecvNone_spec (nodes : List (Option Node)) :
    nodes.length = (nodesPreprepareRecvNone nodes).length := by
  simp [nodesPreprepareRecvNone]

def nodesPrepareRecvNone (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && nodes[i].get!.second.pp.recv.isNone)

theorem nodesPrepareRecvNone_spec (nodes : List (Option Node)) :
    nodes.length = (nodesPrepareRecvNone nodes).length := by
  simp [nodesPrepareRecvNone]

def nodesPrecommitRecvNone (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && nodes[i].get!.second.p.recv.isNone)

theorem nodesPrecommitRecvNone_spec (nodes : List (Option Node)) :
    nodes.length = (nodesPrecommitRecvNone nodes).length := by
  simp [nodesPrecommitRecvNone]

noncomputable def measure_ {P1 P2 P3 P4 Message : Type}
    (codec : Codec.Bytes Message) (atask : AbstractHotStuffRound.Task)
    (st : State P1 P2 P3 P4) : Nat × ProofBuilder.AbstractTask Task :=
  if ReadyCommit st.extra.second.c.params st.nodes then
    (0, .extraF (.second (.commit { dest := atask.dest })))
  else if ReadyPrecommit st.extra.second.p.params st.nodes then
    let cpart := nodesPrecommitRecvNone st.nodes
    let cid0 := SeqUtil.find cpart
    let cid := if cid0 < st.nodes.length then st.nodes.length - cid0 else 0
    (1 + cid, .extraF (.second (.prepare { dest := cid0 })))
  else if ReadyPrepare st.extra.second.pp.params st.nodes then
    let pcpart := nodesPrepareRecvNone st.nodes
    let pcid0 := SeqUtil.find pcpart
    let pcid :=
      if pcid0 < st.nodes.length then st.nodes.length - pcid0 else 0
    (2 + st.nodes.length + pcid,
      .extraF (.second (.preprepare { dest := pcid0 })))
  else
    let ppart := nodesPreprepareRecvNone st.nodes
    let pid0 := SeqUtil.find ppart
    let pid := if pid0 < st.nodes.length then st.nodes.length - pid0 else 0
    (3 + 2 * st.nodes.length + pid, .extraF (.first { dest := pid0 }))

def Invar {P1 P2 P3 P4 Message Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State P1 P2 P3 P4) : Prop :=
  Sane st

def EdgeInvar {P1 P2 P3 P4 Message Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State P1 P2 P3 P4) : Prop :=
  (st.extra.first.params.view = st.extra.second.pp.params.view) ∧
  (st.extra.first.params.view = st.extra.second.p.params.view) ∧
  (st.extra.first.params.view = st.extra.second.c.params.view) ∧
  (st.extra.first.params.leader0 = st.extra.second.pp.params.leader0) ∧
  (st.extra.first.params.leader0 = st.extra.second.p.params.leader0) ∧
  (st.extra.first.params.leader0 = st.extra.second.c.params.leader0) ∧
  0 < Partition.count (AbstractHotStuffRound.seqHonest st.nodes)

def LatchStep {P1 P2 P3 P4 Nonce : Type} (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
      RetiredAt st.nodes[dest]!.get! → ctx.retire () = true
  | .global _ => True

noncomputable def refinement {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (aparams : List (Option HotStuffRoundAPI.Parameters))
    (crypto : Cryptosystem Nonce) :
    Edge P1 P2 P3 P4 (Message M1 M2 M3 M4) Nonce :=
  let cparams := ProofBuilder.mapParams HotStuffRoundImplementation.pp aparams
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtraState,
    refn := interpretNode,
    reftr := interpretTransition pcall0 cparams,
    measure := measure_,
    Invar := EdgeInvar }

noncomputable def interpretPhaseHelper {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ)
    (priv : Private P1 P2 P3 P4) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : AbstractHotStuffRound.Phase :=
  if id < priv.nodes.length ∧ priv.nodes[id]!.isSome then
    let csend := computeCommitSend priv.nodes
    let cnode := priv.nodes[id]!.get!.second.c
    if AbstractRelayedVote.AcceptCertificateHelper (codecC codec) pfcheck
        pcall.second.c priv.cparams priv.commit csend priv.nodes.length cnode
        id msg sigs then
      let vote := (pcall.second.c.decode msg sigs).get!
      let cert : ValueCertificate :=
        { view := priv.view, votedata := vote.raw,
          voters := pcall.second.c.newCertificate priv.commit id vote.src
            vote.raw sigs }
      .commit cert vote.val
    else if AbstractRelayedVote.AcceptRelayedCertificateHelper (codecC codec)
        pfcheck pcall.second.c priv.cparams priv.commit csend
        priv.nodes.length cnode id msg sigs then
      let dc := (pcall.second.c.decodeCert msg sigs).get!
      let cert : ValueCertificate :=
        { view := priv.view, votedata := dc.1, voters := dc.2.1 }
      .commit cert csend.get!
    else
      .noop
  else
    .noop

noncomputable def interpretPrecommitPhase {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ)
    (priv : Private P1 P2 P3 P4) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : AbstractHotStuffRound.Phase :=
  if id < priv.nodes.length ∧ priv.nodes[id]!.isSome then
    let vsend := computePrecommitSend priv.nodes
    let vnode := priv.nodes[id]!.get!.second.p
    if AbstractRelayedVote.AcceptCertificateHelper (codecPC codec) pfcheck
        pcall.second.p priv.pcparams priv.precommit vsend priv.nodes.length
        vnode id msg sigs then
      let vote := (pcall.second.p.decode msg sigs).get!
      let cert : ValueCertificate :=
        { view := priv.view, votedata := vote.raw,
          voters := pcall.second.p.newCertificate priv.precommit id vote.src
            vote.raw sigs }
      .commit cert vote.val
    else if AbstractRelayedVote.AcceptRelayedCertificateHelper (codecPC codec)
        pfcheck pcall.second.p priv.pcparams priv.precommit vsend
        priv.nodes.length vnode id msg sigs then
      let dc := (pcall.second.p.decodeCert msg sigs).get!
      let cert : ValueCertificate :=
        { view := priv.view, votedata := dc.1, voters := dc.2.1 }
      .commit cert vsend.get!
    else
      .noop
  else
    .noop

noncomputable def interpretPreparePhase {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ)
    (priv : Private P1 P2 P3 P4) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : AbstractHotStuffRound.Phase :=
  if id < priv.nodes.length ∧ priv.nodes[id]!.isSome then
    let vsend := computePrepareSend priv.nodes
    let vnode := priv.nodes[id]!.get!.second.pp
    if AbstractRelayedVote.AcceptCertificateHelper (codecP codec) pfcheck
        pcall.second.pp priv.pparams priv.prepare vsend priv.nodes.length
        vnode id msg sigs then
      let vote := (pcall.second.pp.decode msg sigs).get!
      let cert : ValueCertificate :=
        { view := priv.view, votedata := vote.raw,
          voters := pcall.second.pp.newCertificate priv.prepare id vote.src
            vote.raw sigs }
      .commit cert vote.val
    else if AbstractRelayedVote.AcceptRelayedCertificateHelper (codecP codec)
        pfcheck pcall.second.pp priv.pparams priv.prepare vsend
        priv.nodes.length vnode id msg sigs then
      let dc := (pcall.second.pp.decodeCert msg sigs).get!
      let cert : ValueCertificate :=
        { view := priv.view, votedata := dc.1, voters := dc.2.1 }
      .commit cert vsend.get!
    else
      .noop
  else
    .noop

noncomputable def interpretPhase {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ)
    (priv : Private P1 P2 P3 P4) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : AbstractHotStuffRound.Phase :=
  interpretPhaseHelper codec pcall pfcheck priv id msg sigs

def EntersView {M P : Type} (codec : Codec.Bytes M)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ)
    (vv : AbstractRelayedVote.PrivateCall P)
    (params : AbstractRelayedVote.Parameters) (priv : P) (size : NodeID)
    (node : AbstractRelayedVote.Node) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Prop :=
  node.vproof.isNone ∧
    (AbstractRelayedVote.AcceptVoteHelper codec pfcheck vv params priv size
        node id msg sigs ∨
      AbstractRelayedVote.AcceptCertificateMessageHelper codec pfcheck vv
        params priv size node id msg sigs)

noncomputable def interpretViewProofHelper {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4) (unseal_ : PreprepareAPI.UnsealQ)
    (priv : Private P1 P2 P3 P4) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Option ViewProof :=
  let pfcheck := HotStuffRoundAPI.checkViewProof unseal_
  let _leaderok :=
    decide (priv.leader < priv.nodes.length ∧ priv.nodes[priv.leader]!.isSome)
  if (codec.dec msg).isSome ∧ id < priv.nodes.length ∧
    priv.nodes[id]!.isSome then
    let node := priv.nodes[id]!.get!
    if node.second.p.vproof.isNone then
      if (match codec.dec msg with
            | some (.second (.preprepare _)) => true | _ => false) = true ∧
          EntersView (codecP codec) pfcheck pcall.second.pp priv.pparams
            priv.prepare priv.nodes.length node.second.pp id msg sigs then
        some (AbstractRelayedVote.messageProof pcall.second.pp msg sigs)
      else if (match codec.dec msg with
            | some (.second (.prepare _)) => true | _ => false) = true ∧
          EntersView (codecPC codec) pfcheck pcall.second.p priv.pcparams
            priv.precommit priv.nodes.length node.second.p id msg sigs then
        some (AbstractRelayedVote.messageProof pcall.second.p msg sigs)
      else if (match codec.dec msg with
            | some (.second (.commit _)) => true | _ => false) = true ∧
          EntersView (codecC codec) pfcheck pcall.second.c priv.cparams
            priv.commit priv.nodes.length node.second.c id msg sigs then
        some (AbstractRelayedVote.messageProof pcall.second.c msg sigs)
      else
        none
    else
      none
  else
    none

noncomputable def interpretPreprepareProofHelper
    {M1 M2 M3 M4 P1 P2 P3 P4 : Type} (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : Private P1 P2 P3 P4)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    Option ViewProof :=
  if (codec.dec msg).isSome ∧
      (match codec.dec msg with | some (.first _) => true | _ => false) = true ∧
      id < priv.nodes.length ∧ priv.nodes[id]!.isSome then
    let codec1 := codecPP codec
    let leaderok := decide (LeaderOkNodes priv.leader priv.nodes)
    if _root_.AbstractPreprepare.AcceptMessage codec1 unseal_ pcall.first
        priv.ppextra leaderok
        priv.nodes[id]!.get!.first id (.message msg sigs) then
      some (pcall.first.decode msg).get!
    else
      none
  else
    none

noncomputable def interpretViewProof {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4) (unseal_ : PreprepareAPI.UnsealQ)
    (priv : Private P1 P2 P3 P4) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewProof :=
  interpretViewProofHelper codec pcall unseal_ priv id msg sigs

noncomputable def interpretPreprepareProof {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4) (unseal_ : PreprepareAPI.UnsealQ)
    (priv : Private P1 P2 P3 P4) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewProof :=
  interpretPreprepareProofHelper codec pcall unseal_ priv id msg sigs

def privateCheckPrepareCertificate {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4) (priv : Private P1 P2 P3 P4)
    (cert : ValueCertificate) : Option ViewValue :=
  pcall.second.pp.certx priv.prepare cert

def privateCheckPrecommitCertificate {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4) (priv : Private P1 P2 P3 P4)
    (cert : ValueCertificate) : Option ViewValue :=
  pcall.second.p.certx priv.precommit cert

def privateCheckCommitCertificate {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4) (priv : Private P1 P2 P3 P4)
    (cert : ValueCertificate) : Option ViewValue :=
  pcall.second.c.certx priv.commit cert

noncomputable def interpretPrivateCall {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) :
    AbstractHotStuffRound.PrivateCall (Private P1 P2 P3 P4) :=
  let pcall := applyCodec pcall0 codec
  { phase := interpretPhase codec pcall,
    pcphase := interpretPrecommitPhase codec pcall,
    pphase := interpretPreparePhase codec pcall, vproof :=
      interpretViewProof codec pcall,
    pproof := interpretPreprepareProof codec pcall,
    certx := privateCheckPrepareCertificate codec pcall,
    pccertx := privateCheckPrecommitCertificate codec pcall,
    ccertx := privateCheckCommitCertificate codec pcall }

theorem interpretPrecommitPhase_inv {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ)
    (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature)
    (h : interpretPrecommitPhase codec pcall pfcheck (interpretPrivate st) d msg
        sigs ≠ .noop) : (d < st.nodes.length ∧ st.nodes[d]!.isSome) ∧
    (AbstractRelayedVote.AcceptCertificateHelper
      (codecPC codec) pfcheck pcall.second.p st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.p d msg sigs ∨
     AbstractRelayedVote.AcceptRelayedCertificateHelper
      (codecPC codec) pfcheck pcall.second.p st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.p d msg sigs) := by
  unfold interpretPrecommitPhase interpretPrivate at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  · exact ⟨h1, Or.inl h2⟩
  · exact ⟨h1, Or.inr h3⟩
  · exact absurd rfl h
  · exact absurd rfl h

theorem interpretPrecommitPhase_vote {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ)
    (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hacc : AbstractRelayedVote.AcceptCertificateHelper
      (codecPC codec) pfcheck pcall.second.p st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.p d msg sigs) :
    interpretPrecommitPhase codec pcall pfcheck
        (interpretPrivate st) d msg sigs =
      .commit (⟨st.extra.second.pp.params.view,
          (pcall.second.p.decode msg sigs).get!.raw,
          pcall.second.p.newCertificate st.extra.second.p.priv d
            (pcall.second.p.decode msg sigs).get!.src
            (pcall.second.p.decode msg sigs).get!.raw sigs⟩ : ValueCertificate)
        (pcall.second.p.decode msg sigs).get!.val := by
  unfold interpretPrecommitPhase interpretPrivate
  dsimp only
  rw [if_pos hd, if_pos hacc]

theorem interpretPrecommitPhase_relayed {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ)
    (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hnacc : ¬ AbstractRelayedVote.AcceptCertificateHelper
      (codecPC codec) pfcheck pcall.second.p st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.p d msg sigs)
    (hrel : AbstractRelayedVote.AcceptRelayedCertificateHelper
      (codecPC codec) pfcheck pcall.second.p st.extra.second.p.params
        st.extra.second.p.priv (computePrecommitSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.p d msg sigs) :
    interpretPrecommitPhase codec pcall pfcheck
        (interpretPrivate st) d msg sigs =
      .commit (⟨st.extra.second.pp.params.view,
          (pcall.second.p.decodeCert msg sigs).get!.1,
          (pcall.second.p.decodeCert msg sigs).get!.2.1⟩ : ValueCertificate)
        (computePrecommitSend st.nodes).get! := by
  unfold interpretPrecommitPhase interpretPrivate
  dsimp only
  rw [if_pos hd, if_neg hnacc, if_pos hrel]

theorem interpretPreparePhase_inv {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ)
    (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature)
    (h : interpretPreparePhase codec pcall pfcheck (interpretPrivate st) d msg
        sigs ≠ .noop) : (d < st.nodes.length ∧ st.nodes[d]!.isSome) ∧
    (AbstractRelayedVote.AcceptCertificateHelper
      (codecP codec) pfcheck pcall.second.pp st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.pp d msg sigs ∨
     AbstractRelayedVote.AcceptRelayedCertificateHelper
      (codecP codec) pfcheck pcall.second.pp st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.pp d msg sigs) := by
  unfold interpretPreparePhase interpretPrivate at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  · exact ⟨h1, Or.inl h2⟩
  · exact ⟨h1, Or.inr h3⟩
  · exact absurd rfl h
  · exact absurd rfl h

theorem interpretPreparePhase_vote {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ)
    (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hacc : AbstractRelayedVote.AcceptCertificateHelper
      (codecP codec) pfcheck pcall.second.pp st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.pp d msg sigs) :
    interpretPreparePhase codec pcall pfcheck (interpretPrivate st) d msg sigs =
      .commit (⟨st.extra.second.pp.params.view,
          (pcall.second.pp.decode msg sigs).get!.raw,
          pcall.second.pp.newCertificate st.extra.second.pp.priv d
            (pcall.second.pp.decode msg sigs).get!.src
            (pcall.second.pp.decode msg sigs).get!.raw sigs⟩ : ValueCertificate)
        (pcall.second.pp.decode msg sigs).get!.val := by
  unfold interpretPreparePhase interpretPrivate
  dsimp only
  rw [if_pos hd, if_pos hacc]

theorem interpretPreparePhase_relayed {M1 M2 M3 M4 P1 P2 P3 P4 : Type}
    (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (pcall : PrivateCall P1 P2 P3 P4)
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ)
    (st : State P1 P2 P3 P4) (d : Nat)
    (msg : Runtime.Message) (sigs : List Signature)
    (hd : d < st.nodes.length ∧ st.nodes[d]!.isSome)
    (hnacc : ¬ AbstractRelayedVote.AcceptCertificateHelper
      (codecP codec) pfcheck pcall.second.pp st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.pp d msg sigs)
    (hrel : AbstractRelayedVote.AcceptRelayedCertificateHelper
      (codecP codec) pfcheck pcall.second.pp st.extra.second.pp.params
        st.extra.second.pp.priv (computePrepareSend st.nodes) st.nodes.length
        st.nodes[d]!.get!.second.pp d msg sigs) :
    interpretPreparePhase codec pcall pfcheck (interpretPrivate st) d msg sigs =
      .commit (⟨st.extra.second.pp.params.view,
          (pcall.second.pp.decodeCert msg sigs).get!.1,
          (pcall.second.pp.decodeCert msg sigs).get!.2.1⟩ : ValueCertificate)
        (computePrepareSend st.nodes).get! := by
  unfold interpretPreparePhase interpretPrivate
  dsimp only
  rw [if_pos hd, if_neg hnacc, if_pos hrel]

end HotStuffRoundRestriction
