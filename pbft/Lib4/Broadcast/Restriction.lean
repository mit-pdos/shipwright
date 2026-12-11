import Framework.Linkaux.JoinNetwork2Sum
import Framework.HonestNodeProof
import Lib4.Broadcast.Guards
import Lib4.LogMultiview.Guards
import Lib4.OptionalBroadcast.Invar
import Lib4.Pbft3.BroadcastImplementation
import Framework.Link.AbstractProof
import Framework.Link.ParamsProof
import Framework.Linkaux.OkFrom

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum View ViewValue ViewProof)
open EnumeratedNetwork (Cryptosystem)

open Classical

namespace BroadcastRestriction

abbrev ExtraState (P1 P2 : Type) :=
  JoinToExample.X2 (AbstractLogMultiview.ExtraState P1)
    (AbstractClient.ExtraState P2)

abbrev Node := JoinToExample.X2 AbstractLogMultiview.Node AbstractClient.Node

abbrev State (P1 P2 : Type) :=
    ProofBuilder.AbstractState (ExtraState P1 P2) Node

abbrev ExtraTransition (P1 P2 : Type) :=
  JoinToExample.X2 (AbstractLogMultiview.ExtraTransition P1)
    (AbstractClient.ExtraTransition P2)

abbrev Context := JoinToExample.X2 LogMultiviewAPI.Context ClientAPI.Context

abbrev Transition (P1 P2 Nonce : Type) :=
  AbstractNetwork.Transition BroadcastAPI.Context Nonce (ExtraTransition P1 P2)

abbrev Query := JoinToExample.X2 LogMultiviewAPI.Query ClientAPI.Query

abbrev Task := JoinToExample.U2 AbstractLogMultiview.Task AbstractClient.Task

abbrev Message (M1 M2 : Type) := JoinToExample.U2 M1 M2

abbrev sig (PC P1 P2 M : Type) :
    ProofBuilder.Sig BroadcastImplementation.Parameters2 PC M :=
  .mk (ExtraState P1 P2) (ExtraTransition P1 P2) Node Context Query Task

abbrev Vertex (PC P1 P2 M Nonce : Type) :=
  ProofBuilder.Vertex (sig PC P1 P2 M) Nonce

abbrev PrePrivateCall (M1 M2 P1 P2 : Type) := JoinToExample.X2
  (Codec.Bytes M1 → AbstractLogMultiview.PrivateCall P1)
  (Codec.Bytes M2 → AbstractClient.PrivateCall P2)

abbrev PrivateCall (P1 P2 : Type) := JoinToExample.X2
  (AbstractLogMultiview.PrivateCall P1)
  (AbstractClient.PrivateCall P2)

structure Private (P1 P2 : Type) where
  extra : ExtraState P1 P2
  nodes : List (Option Node)

abbrev Edge (P1 P2 Message Nonce : Type) := ProofBuilder.AbstractEdge
  (ExtraState P1 P2)
  (AbstractBroadcast.ExtraState (Private P1 P2))
  (ExtraTransition P1 P2)
  (AbstractBroadcast.ExtraTransition (Private P1 P2))
  Node
  AbstractBroadcast.Node
  Message
  Query
  BroadcastAPI.Context
  Nonce
  Task
  AbstractBroadcast.Task
  Nat

def applyCodec {M1 M2 P1 P2 : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) : PrivateCall P1 P2 :=
  { first := pcall0.first (SumCodec2Example.codec1 codec),
    second := pcall0.second (SumCodec2Example.codec2 codec) }

def interpretPrivate {P1 P2 : Type} (st : State P1 P2) : Private P1 P2 :=
  { extra := st.extra, nodes := st.nodes }

def nodeResponseValues (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    if nodes[i].isSome then nodes[i].get!.second.sendresp else none)

theorem nodeResponseValues_spec (nodes : List (Option Node)) :
    nodes.length = (nodeResponseValues nodes).length := by
  simp [nodeResponseValues]

noncomputable def remainingResponsePartition (nodes : List (Option Node)) :
    Partition.T :=
  let respvals := nodeResponseValues nodes
  let hpart := AbstractClient.seqHonest nodes
  let vpart := SpecLibrary.seqMatch respvals none
  Partition.and_ hpart vpart

def nodesNotStarted (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && nodes[i].get!.second.recvreq.isNone)

theorem nodesNotStarted_spec (nodes : List (Option Node)) :
    nodes.length = (nodesNotStarted nodes).length := by
  simp [nodesNotStarted]

def AllNodesStarted (nodes : List (Option Node)) : Prop :=
  SeqUtil.find (nodesNotStarted nodes) = (nodesNotStarted nodes).length

def interpretExtra {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2) :
    AbstractBroadcast.ExtraState (Private P1 P2) :=
  { params := { client := st.extra.second.params.client },
    priv := interpretPrivate st,
    send := st.extra.second.send,
    recv := st.extra.second.recv.isSome }

def interpretNode {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (id : NodeID) (node : Node) : AbstractBroadcast.Node :=
  {}

noncomputable def childVertex {M1 M2 P1 P2 Nonce : Type} :
    Vertex (PrePrivateCall M1 M2 P1 P2) P1 P2 (Message M1 M2) Nonce :=
  AbstractProtocol2OptionalBroadcast.spec
    (AbstractLogMultiview.spec (Private := P1) (Message := M1) (Nonce := Nonce))
    (AbstractClient.spec (Private := P2) (Message := M2) (Nonce := Nonce))

structure NextArgs (M1 M2 P1 P2 Nonce : Type) where
  crypto : Cryptosystem Nonce
  cparams : List (Option BroadcastImplementation.Parameters2)
  codec : Codec.Bytes (JoinToExample.U2 M1 M2)
  pcall0 : PrePrivateCall M1 M2 P1 P2
  st : State P1 P2
  tr : Transition P1 P2 Nonce
  qy : Option Query

noncomputable def restrictedTransition {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2) :=
  let vx1 := childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
    (Nonce := Nonce)
  let brtr :=
    ProofBuilder.restrictTransition BroadcastImplementation.context args.crypto
    args.codec vx1.ctx0 args.qy args.tr.base
  { base := brtr, abs := args.tr.abs }

noncomputable def next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : State P1 P2 :=
  let vx1 := childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
    (Nonce := Nonce)
  ProofBuilder.next vx1.Tickp (vx1.extra' args.crypto args.codec args.pcall0)
    (vx1.node' args.crypto args.codec args.pcall0) args.st
    (restrictedTransition args)

noncomputable def interpretTransition {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (cparams : List (Option BroadcastImplementation.Parameters2))
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (tr : Transition P1 P2 Nonce) (qy : Option Query) :
    AbstractBroadcast.ExtraTransition (Private P1 P2) :=
  let st' := next
    { crypto := crypto, cparams := cparams, codec := codec, pcall0 :=
        pcall0, st := st,
      tr := tr, qy := qy }
  { priv := interpretPrivate st' }

def MatchingResponse (nodes : List (Option Node))
    (resp : Option ViewValue) : Prop :=
  ∃ sid : NodeID, sid < nodes.length ∧ nodes[sid]!.isSome = true ∧
    nodes[sid]!.get!.second.sendresp = resp

noncomputable def interpretReceive {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (pcall : PrivateCall P1 P2)
    (priv : Private P1 P2) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewValue :=
  let codec2 := AbstractProtocol2OptionalBroadcast.codec2 codec
  if (codec2.dec msg).isSome = true then
    let resp := pcall.second.response priv.extra.second.priv id msg sigs
    if MatchingResponse priv.nodes resp then
      resp
    else
      none
  else
    none

noncomputable def interpretPrivateCall {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) :
    AbstractBroadcast.PrivateCall (Private P1 P2) :=
  let pcall := applyCodec pcall0 codec
  { recv := interpretReceive codec pcall }

noncomputable def measure_ {P1 P2 Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractBroadcast.Task) (st : State P1 P2) :
    Nat × ProofBuilder.AbstractTask Task :=
  if st.extra.second.send.isSome = true then
    let nvpart := remainingResponsePartition st.nodes
    let id := SeqUtil.find nvpart
    if id < nvpart.length then
      if AllNodesStarted st.nodes then
        (nvpart.length - id,
            .extraF (.view (AbstractLogMultiview.Task.terminationF id)))
      else
        let nspart := nodesNotStarted st.nodes
        let id1 := SeqUtil.find nspart
        (nvpart.length + 1 + nspart.length - id1,
            .extraF (.client (.requestF id1)))
    else
      (0, .extraF (.client .responseF))
  else
    (0, .tickF)

def ClientOk {P1 P2 : Type} (st : State P1 P2) : Prop :=
  let client := st.extra.second.params.client
  client < st.nodes.length ∧ st.nodes[client]!.isSome = true

def NodeInvarAt {P1 P2 : Type} (st : State P1 P2) (id : NodeID) : Prop :=
  id < st.nodes.length ∧ st.nodes[id]!.isSome = true
  →
  let node := st.nodes[id]!.get!
  (node.second.sendresp.isSome = true →
      node.second.sendresp.get!.isSome = true) ∧
  (ClientOk st ∧ node.second.sendresp.isSome = true →
    st.extra.second.send.isSome = true ∧
    node.second.sendresp.get! = some st.extra.second.send.get!) ∧
  (node.first.committed = true → node.second.sendresp.isSome = true) ∧
  (node.second.recvreq.isSome = true → node.first.vcproof.isSome = true)

def NodesInvar {P1 P2 : Type} (st : State P1 P2) : Prop :=
  ∀ id : NodeID, NodeInvarAt st id

def NodeUnsealAt {M1 M2 P1 P2 : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (id : NodeID) : Prop :=
  let pcall := applyCodec pcall0 codec
  id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
    st.nodes[id]!.get!.first.vproof.isSome = true
  →
  (pcall.second.unseal_ st.extra.second.priv
      st.nodes[id]!.get!.first.vproof.get!).isSome = true

def NodeRequestAt {M1 M2 P1 P2 : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (id : NodeID) : Prop :=
  let pcall := applyCodec pcall0 codec
  id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
    st.nodes[id]!.get!.second.recvreq.isSome = true
  →
  let req := st.nodes[id]!.get!.second.recvreq.get!
  pcall.second.unseal_ st.extra.second.priv req.2 = some req.1

def ExtraReqsAt {M1 M2 P1 P2 : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (r : ViewValue × ViewProof) : Prop :=
  let pcall := applyCodec pcall0 codec
  r ∈ st.extra.first.reqs
  →
  pcall.second.unseal_ st.extra.second.priv r.2 = r.1 ∧ r.1.isSome = true

def ExtraProofsAt {M1 M2 P1 P2 : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (q : ViewProof) : Prop :=
  let pcall := applyCodec pcall0 codec
  q ∈ st.extra.first.proofs
  →
  (pcall.second.unseal_ st.extra.second.priv q).isSome = true

def UnsealInvar {M1 M2 P1 P2 : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2) : Prop :=
  (∀ id : NodeID, NodeUnsealAt pcall0 codec st id) ∧
  (∀ id : NodeID, NodeRequestAt pcall0 codec st id) ∧
  (∀ r : ViewValue × ViewProof, ExtraReqsAt pcall0 codec st r) ∧
  (∀ q : ViewProof, ExtraProofsAt pcall0 codec st q)

def Invar {M1 M2 P1 P2 Nonce : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2) : Prop :=
  NodesInvar st ∧ UnsealInvar pcall0 codec st

noncomputable def refinement {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (aparams : List (Option BroadcastImplementation.ImplParameters))
    (crypto : Cryptosystem Nonce) : Edge P1 P2 (Message M1 M2) Nonce :=
  let cparams := ProofBuilder.mapParams BroadcastImplementation.pp aparams
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition pcall0 cparams,
    measure := measure_,
    Invar := Invar pcall0 }

noncomputable def proof {M1 M2 P1 P2 Nonce : Type} : ProofBuilder.Edge Nonce Nat
          (sig (PrePrivateCall M1 M2 P1 P2) P1 P2 (JoinToExample.U2 M1 M2))
          (AbstractBroadcast.sig
          (PrivParams := BroadcastImplementation.PrivateParameters)
          (Codec.Bytes (JoinToExample.U2 M1 M2) → AbstractBroadcast.PrivateCall
          (Private P1 P2))
          (Private P1 P2) (JoinToExample.U2 M1 M2)) :=
  let spec1 := AbstractLogMultiview.spec (Private := P1) (Message := M1)
    (Nonce := Nonce)
  let spec2 := AbstractClient.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)

  { ref := refinement,
    cspec :=
      { ParamsOk := ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.Agree
              LogMultiviewAPI.Parameters.toPublicParameters)
          (ProofBuilder.Params.Agree
              (fun p : ClientImplementation.ImplParameters =>
              p.toPublicParameters)),
        vx := AbstractProtocol2OptionalBroadcast.spec spec1 spec2 },
    aspec := AbstractBroadcast.proofSpec,
    apcall := interpretPrivateCall (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2),
    prog := BroadcastImplementation.edge,
    ImplParamsOk := fun _ => BroadcastImplementation.implParamsOk,
    cContextStep := AbstractProtocol2Sum.contextStep spec1 spec2
      AbstractLogMultiview.contextStep none }

theorem preprepareUnseal_apply (check : ViewProof → RuntimeLibrary.FutureOption
        ProtocolDefinitions.Value) (pf : ViewProof) :
    BroadcastImplementation.preprepareUnseal check pf () =
      (check pf ()).map some := by
  simp only [BroadcastImplementation.preprepareUnseal]
  cases check pf () <;> rfl

theorem client_queryValid_at {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (st : State P1 P2) (id : NodeID) (evt : Event) (qy : ClientAPI.Query)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : AbstractClient.QueryValid
      (pcall0.second (AbstractProtocol2OptionalBroadcast.codec2 codec)) crypto
      (AbstractProtocol2OptionalBroadcast.codec2 codec)
      (AbstractProtocol2OptionalBroadcast.state2 st) id evt qy) :
    AbstractClient.QueryValidHelper
      (pcall0.second (AbstractProtocol2OptionalBroadcast.codec2 codec))
      crypto (AbstractProtocol2OptionalBroadcast.codec2 codec)
      (AbstractClient.proxy
        (pcall0.second (AbstractProtocol2OptionalBroadcast.codec2 codec)) crypto
        (AbstractProtocol2OptionalBroadcast.state2 st)) id evt qy
          st.nodes[id]!.get!.second := by
  have hn2 : (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes)[id]!.isSome =
      true := by
    rw [AbstractProtocol2OptionalBroadcast.nodes2_getElem!, Option.isSome_map];
        exact h2.2
  have hg : (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes)[id]!.get! =
      st.nodes[id]!.get!.second := by
    rw [AbstractProtocol2OptionalBroadcast.nodes2_getElem!]
    cases h : st.nodes[id]! with
    | none => rw [h] at h2; simp at h2
    | some n => rfl
  simp only [AbstractClient.queryValid_old,
    AbstractProtocol2OptionalBroadcast.state2,
    AbstractProtocol2OptionalBroadcast.nodes2_length, h2.1, hn2, and_self,
      ite_true, hg] at h3
  exact h3

theorem codec2_eq {M1 M2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) :
    SumCodec2Example.codec2 codec =
      AbstractProtocol2OptionalBroadcast.codec2 codec := rfl

theorem response_is_clientValue {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (id : NodeID) (evt : Event) (qy : Query) (commit : Option
        (SeqNum × ViewValue))
    (h2 : UnsealInvar pcall0 codec st) (h3 : ClientOk st)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h5 : AbstractLogMultiview.QueryValid
      (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec))
      (AbstractProtocol2OptionalBroadcast.codec1 codec)
      (AbstractProtocol2OptionalBroadcast.state1 st) id evt qy.first)
    (h6 : AbstractClient.QueryValid
      (pcall0.second (AbstractProtocol2OptionalBroadcast.codec2 codec)) crypto
      (AbstractProtocol2OptionalBroadcast.codec2 codec)
      (AbstractProtocol2OptionalBroadcast.state2 st) id evt qy.second)
    (h7 : commit = qy.first.nowCommit
      (BroadcastImplementation.preprepareUnseal qy.second.checkReceivedMessage))
    (h8 : commit.isSome = true ∧ commit.get!.2.isSome = true) :
    st.extra.second.send.isSome = true ∧
    commit.get!.2 = some st.extra.second.send.get! := by
  obtain ⟨-, -, hreqs, -⟩ := h2
  have hn1 : (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes)[id]!.isSome =
      true := by
    rw [AbstractProtocol2OptionalBroadcast.nodes1_getElem!, Option.isSome_map];
        exact h4.2
  have hn2 : (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes)[id]!.isSome =
      true := by
    rw [AbstractProtocol2OptionalBroadcast.nodes2_getElem!, Option.isSome_map];
        exact h4.2
  simp only [AbstractLogMultiview.queryValid_old,
    AbstractProtocol2OptionalBroadcast.state1,
    AbstractProtocol2OptionalBroadcast.nodes1_length, h4.1, hn1, and_self,
      ite_true] at h5
  obtain ⟨-, hv, -⟩ := h5
      (BroadcastImplementation.preprepareUnseal qy.second.checkReceivedMessage)
  rw [← h7] at hv
  obtain ⟨r, hr, hr1⟩ := hv h8
  obtain ⟨hu, hrs⟩ := hreqs r hr
  simp only [AbstractClient.queryValid_old,
    AbstractProtocol2OptionalBroadcast.state2,
    AbstractProtocol2OptionalBroadcast.nodes2_length, h4.1, hn2, and_self,
      ite_true] at h6
  obtain ⟨-, -, hchk, -⟩ := h6
  obtain ⟨hc1, hc2⟩ := hchk r.2
  have hcok : (AbstractClient.proxy
      (pcall0.second (AbstractProtocol2OptionalBroadcast.codec2 codec))
      crypto (AbstractProtocol2OptionalBroadcast.state2 st)).clientok =
        true := by
    simp
      only [AbstractClient.proxy_old, AbstractProtocol2OptionalBroadcast.state2,
      AbstractProtocol2OptionalBroadcast.nodes2_length,
      AbstractProtocol2OptionalBroadcast.nodes2_getElem!,
        Option.isSome_map, h3.1, h3.2,
      decide_true, Bool.and_self]
  simp only [applyCodec, codec2_eq] at hu
  have hsome : (qy.second.checkReceivedMessage r.2 ()).isSome = true := by
    rw [hc1]; simp only [AbstractClient.proxy_old]
    rw [hu]; exact hrs
  obtain ⟨hs1, hs2⟩ := hc2 hsome hcok
  simp only [AbstractClient.proxy_old] at hs1 hs2
  refine ⟨hs1, ?_⟩
  rw [hs2, hu, ← hr1]
  cases h : r.1 with
  | none => rw [h] at hrs; simp at hrs
  | some v => rfl

theorem contextValid_at {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (id : NodeID) (evt : Event) (qy : Query) (h1 : UnsealInvar pcall0 codec st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : AbstractClient.QueryValid
      (pcall0.second (AbstractProtocol2OptionalBroadcast.codec2 codec)) crypto
      (AbstractProtocol2OptionalBroadcast.codec2 codec)
      (AbstractProtocol2OptionalBroadcast.state2 st) id evt qy.second) :
    AbstractLogMultiview.ValidContextNodes
      (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes)
      (BroadcastImplementation.preprepareUnseal
          qy.second.checkReceivedMessage) ∧
    AbstractLogMultiview.ValidContextExtra st.extra.first
      (BroadcastImplementation.preprepareUnseal
          qy.second.checkReceivedMessage) ∧
    (let req := qy.second.outstandingRequest ()
     let unseal_ :=
       BroadcastImplementation.preprepareUnseal qy.second.checkReceivedMessage
     req.isSome = true
     →
     unseal_ req.get!.2 () = some (some req.get!.1)) := by
  obtain ⟨hnu, hnr, hreqs, hprf⟩ := h1
  obtain ⟨-, -, hchk, hout⟩ :=
      client_queryValid_at pcall0 crypto codec st id evt qy.second h2 h3
  have hc : ∀ pf, qy.second.checkReceivedMessage pf () =
      (applyCodec pcall0 codec).second.unseal_ st.extra.second.priv pf :=
        fun pf => (hchk pf).1
  simp only [preprepareUnseal_apply]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [AbstractLogMultiview.validContextNodes_iff]
    rintro nid ⟨hl, hs⟩ hvp
    rw [AbstractProtocol2OptionalBroadcast.nodes1_length] at hl
    rw [AbstractProtocol2OptionalBroadcast.nodes1_getElem!, Option.isSome_map]
        at hs
    have hg : (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes)[nid]!.get! =
        st.nodes[nid]!.get!.first := by
      rw [AbstractProtocol2OptionalBroadcast.nodes1_getElem!]
      cases h : st.nodes[nid]! with
      | none => rw [h] at hs; simp at hs
      | some n => rfl
    rw [hg] at hvp ⊢
    have := hnu nid ⟨hl, hs, hvp⟩
    rw [preprepareUnseal_apply, hc]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
    rw [hv]; simp
  · intro r hr
    obtain ⟨e1, e2⟩ := hreqs r hr
    refine ⟨?_, e2⟩
    rw [preprepareUnseal_apply, hc, e1]
    cases h : r.1 with
    | none => rw [h] at e2; simp at e2
    | some v => rfl
  · intro q hq
    have := hprf q hq
    simp only [AbstractLogMultiview.ValidContextProofAt]
    rw [preprepareUnseal_apply, hc]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
    rw [hv]; simp
  · intro hreq
    have hnr' := hnr id ⟨h2.1, h2.2, by rw [← hout]; exact hreq⟩
    simp only at hnr'
    rw [← hout] at hnr'
    have e1 := hnr'
    rw [hc, e1]; rfl

theorem partition_find_none (part : Partition.T) :
    (SeqUtil.find part = part.length ↔ part = Partition.noneN part.length) := by
  rw [Partition.noneN_eq]
  induction part with
  | nil => simp [SeqUtil.find_nil]
  | cons a l ih =>
    rw [SeqUtil.find_cons]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.replicate_succ, List.cons.injEq, true_and, ← ih]
      omega
    · simp [List.replicate_succ]

theorem ap_next_nodes {ES ET N C NN : Type}
    (tickOk : ProofBuilder.AbstractState ES N → Prop)
    (nextExtra : ProofBuilder.AbstractState ES N →
      AbstractNetwork.Transition C NN ET → ES)
    (nextNode : ProofBuilder.AbstractState ES N →
      AbstractNetwork.Transition C NN ET → NodeID → N → N)
    (st : ProofBuilder.AbstractState ES N)
    (tr : AbstractNetwork.Transition C NN ET) :
    ((ProofBuilder.next tickOk nextExtra nextNode st tr).nodes = st.nodes ∨
      (ProofBuilder.next tickOk nextExtra nextNode st tr).nodes =
        ProofBuilder.nextNodes nextNode st tr) ∧
    ((ProofBuilder.next tickOk nextExtra nextNode st tr).extra = st.extra ∨
      (ProofBuilder.next tickOk nextExtra nextNode st tr).extra =
        nextExtra st tr) := by
  simp only [ProofBuilder.next]
  split_ifs
  · exact ⟨Or.inl rfl, Or.inl rfl⟩
  · rcases tr with ⟨⟨g⟩ | ⟨dest, ctx, l⟩, abs⟩
    · cases g
      · exact ⟨Or.inl rfl, Or.inr rfl⟩
      · exact ⟨Or.inl rfl, Or.inr rfl⟩
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inr rfl, Or.inr rfl⟩

theorem ap_nextNodes_getElem! {ES ET N C NN : Type}
    (nextNode : ProofBuilder.AbstractState ES N →
      AbstractNetwork.Transition C NN ET → NodeID → N → N)
    (st : ProofBuilder.AbstractState ES N)
    (tr : AbstractNetwork.Transition C NN ET) (i : Nat) :
    (ProofBuilder.nextNodes nextNode st tr)[i]! =
      (st.nodes[i]!).map (nextNode st tr i) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_pos _ i hi]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.nextNodes] using hi),
        getElem!_neg _ i hi]
    rfl

theorem next_node {M1 M2 P1 P2 Nonce : Type} (args : NextArgs M1 M2 P1 P2 Nonce)
    (i : Nat) : (next args).nodes.length = args.st.nodes.length ∧
    ((next args).nodes[i]! = args.st.nodes[i]! ∨
      (next args).nodes[i]! = (args.st.nodes[i]!).map
        (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).node' args.crypto args.codec args.pcall0) args.st
            (restrictedTransition args) i)) := by
  obtain ⟨h | h, -⟩ := ap_next_nodes
    (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).Tickp
    ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).extra' args.crypto args.codec args.pcall0)
    ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).node' args.crypto args.codec args.pcall0)
    args.st (restrictedTransition args)
  · simp only [next]; rw [h]; exact ⟨rfl, Or.inl rfl⟩
  · simp only [next]; rw [h, ap_nextNodes_getElem!, ProofBuilder.nextNodes_spec]
    exact ⟨rfl, Or.inr rfl⟩

theorem child_node_c {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2))
    (i : Nat) (n : Node) :
    (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).node' crypto codec pcall0) st tr i n).second =
    AbstractClient.nextNode
      (pcall0.second (AbstractProtocol2OptionalBroadcast.codec2 codec)) crypto
      (AbstractProtocol2OptionalBroadcast.codec2 codec)
      (AbstractProtocol2OptionalBroadcast.state2 st)
      (AbstractProtocol2OptionalBroadcast.transition2 codec
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).ctx0 st tr) i n.second :=
  rfl

theorem child_node_v {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2))
    (i : Nat) (n : Node) :
    (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).node' crypto codec pcall0) st tr i n).first =
    AbstractLogMultiview.nextNode
      (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec)) crypto
      (AbstractProtocol2OptionalBroadcast.codec1 codec)
      (AbstractProtocol2OptionalBroadcast.state1 st)
      (AbstractProtocol2OptionalBroadcast.transition1 codec
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).ctx0 st tr) i n.first :=
  rfl

theorem client_nextNode_mono {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message → AbstractClient.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractClient.State Private)
    (tr : AbstractClient.Transition Private Nonce)
    (i : Nat) (node : AbstractClient.Node) : (node.sendresp.isSome = true →
      (AbstractClient.nextNode (pcall0 codec) crypto codec st tr i
          node).sendresp = node.sendresp) ∧ (node.recvreq.isSome = true →
      (AbstractClient.nextNode (pcall0 codec) crypto codec st tr i
          node).recvreq = node.recvreq) := by
  simp only [AbstractClient.nextNode]
  split
  · split_ifs
    · unfold AbstractClient.nextNodeLocal
      split
      next dest ctx l hb =>
        by_cases h1 : AbstractClient.RequestReceiveOk codec (pcall0 codec)
          (AbstractClient.proxy (pcall0 codec) crypto st) dest
          (EnumeratedNetwork.transitionEvent crypto tr.base) node
        · have hn : node.recvreq.isNone = true := h1.1
          simp only [h1, ↓reduceIte]
          constructor
          · intro _; split <;> rfl
          · intro h; simp_all
        · simp only [h1, ↓reduceIte]
          by_cases h2 : AbstractClient.ResponseSendOk
            (AbstractClient.proxy (pcall0 codec) crypto st) tr node
          · have hn : node.sendresp.isNone = true := by
              unfold AbstractClient.ResponseSendOk at h2
              rw [hb] at h2
              cases l <;> simp_all
            simp only [h2, ↓reduceIte]
            constructor
            · intro h; simp_all
            · intro _; split <;> rfl
          · simp [h2]
      · simp
    · simp
  · simp

theorem sendresp_monotone {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    (next args).nodes.length = args.st.nodes.length ∧
    (∀ id : NodeID, id < args.st.nodes.length →
      ((next args).nodes[id]!.isSome = args.st.nodes[id]!.isSome) ∧
      (args.st.nodes[id]!.isSome = true ∧
        args.st.nodes[id]!.get!.second.sendresp.isSome = true →
        (next args).nodes[id]!.get!.second.sendresp =
          args.st.nodes[id]!.get!.second.sendresp)) := by
  refine ⟨(next_node args 0).1, fun id _ => ?_⟩
  rcases (next_node args id).2 with h | h <;> rw [h]
  · exact ⟨rfl, fun _ => rfl⟩
  · cases hn : args.st.nodes[id]! with
    | none => simp
    | some n =>
      refine ⟨rfl, fun ⟨_, hs⟩ => ?_⟩
      simp only [Option.map_some, Option.get!_some] at hs ⊢
      rw [child_node_c]
      exact (client_nextNode_mono _ _ _ _ _ _ _).1 hs

theorem next_extra {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    (next args).extra = args.st.extra ∨ (next args).extra =
        ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).extra' args.crypto args.codec args.pcall0) args.st
          (restrictedTransition args) :=
  (ap_next_nodes (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).Tickp
    ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).extra' args.crypto args.codec args.pcall0)
    ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).node' args.crypto args.codec args.pcall0)
    args.st (restrictedTransition args)).2

theorem child_extra_c {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2)) :
    (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).extra' crypto codec pcall0) st tr).second =
    AbstractClient.nextBase
      (pcall0.second (AbstractProtocol2OptionalBroadcast.codec2 codec)) crypto
      (AbstractProtocol2OptionalBroadcast.codec2 codec)
      (AbstractProtocol2OptionalBroadcast.state2 st)
      (AbstractProtocol2OptionalBroadcast.transition2 codec
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).ctx0 st tr) :=
  rfl

theorem child_extra_v {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2)) :
    (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).extra' crypto codec pcall0) st tr).first =
    AbstractLogMultiview.nextBase
      (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec)) crypto
      (AbstractProtocol2OptionalBroadcast.codec1 codec)
      (AbstractProtocol2OptionalBroadcast.state1 st)
      (AbstractProtocol2OptionalBroadcast.transition1 codec
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).ctx0 st tr) :=
  rfl

theorem client_nextBase_send {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message → AbstractClient.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractClient.State Private)
    (tr : AbstractClient.Transition Private Nonce)
    (h : st.extra.send.isSome = true) :
    (AbstractClient.nextBase (pcall0 codec) crypto codec st tr).send =
      st.extra.send := by
  simp only [AbstractClient.nextBase_old]
  split
  · rfl
  · have hno : ¬ AbstractClient.RequestSendOk
        (AbstractClient.proxy (pcall0 codec) crypto st) tr := by
      intro hr
      unfold AbstractClient.RequestSendOk at hr
      split at hr
      · simp only [AbstractClient.proxy_old] at hr
        have h3 := hr.2.2.1
        cases hs : st.extra.send <;> simp_all
      · exact hr
    split_ifs
    · simp only [AbstractClient.nextExtra]
      split
      · simp only [hno, ↓reduceIte]; rfl
      · rfl
    · rfl

theorem recvreq_monotone {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    (next args).nodes.length = args.st.nodes.length ∧
    (args.st.extra.second.send.isSome = true → (next args).extra.second.send =
        args.st.extra.second.send) ∧ (∀ id : NodeID, id < args.st.nodes.length →
      ((next args).nodes[id]!.isSome = args.st.nodes[id]!.isSome) ∧
      (args.st.nodes[id]!.isSome = true ∧
        args.st.nodes[id]!.get!.second.recvreq.isSome = true →
        (next args).nodes[id]!.get!.second.recvreq =
          args.st.nodes[id]!.get!.second.recvreq)) := by
  refine ⟨(next_node args 0).1, fun hs => ?_, fun id _ => ?_⟩
  · rcases next_extra args with h | h <;> rw [h]
    rw [child_extra_c]
    exact client_nextBase_send _ _ _ _ _ hs
  rcases (next_node args id).2 with h | h <;> rw [h]
  · exact ⟨rfl, fun _ => rfl⟩
  · cases hn : args.st.nodes[id]! with
    | none => simp
    | some n =>
      refine ⟨rfl, fun ⟨_, hs⟩ => ?_⟩
      simp only [Option.map_some, Option.get!_some] at hs ⊢
      rw [child_node_c]
      exact (client_nextNode_mono _ _ _ _ _ _ _).2 hs

theorem nodeResponseValues_getElem! (nodes : List (Option Node)) (i : Nat) :
    (nodeResponseValues nodes)[i]! = (nodes[i]!).bind (·.second.sendresp) := by
  by_cases h : i < nodes.length
  · rw [getElem!_pos _ i (by simpa [nodeResponseValues] using h),
        getElem!_pos nodes i h]
    simp only [nodeResponseValues, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    cases nodes[i] <;> simp
  · rw [getElem!_neg _ i (by simpa [nodeResponseValues] using h),
        getElem!_neg nodes i h]
    rfl

theorem remainingResponsePartition_length (nodes : List (Option Node)) :
    (remainingResponsePartition nodes).length = nodes.length := by
  simp [remainingResponsePartition, Partition.and_eq, AbstractClient.seqHonest,
    EnumeratedNetwork.honestNodes, SpecLibrary.seqMatch, nodeResponseValues]

theorem remainingResponsePartition_getElem!
    (nodes : List (Option Node)) (i : Nat) :
    (remainingResponsePartition nodes)[i]! = true ↔
      i < nodes.length ∧ ∃ n, nodes[i]! = some n ∧
        n.second.sendresp = none := by
  have hl : (AbstractClient.seqHonest nodes).length =
      (SpecLibrary.seqMatch (nodeResponseValues nodes) none).length := by
    simp [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes, SpecLibrary.seqMatch,
        nodeResponseValues]
  by_cases h : i < nodes.length
  · have h' : i < (remainingResponsePartition nodes).length := by
      rw [remainingResponsePartition_length]; exact h
    rw [getElem!_pos _ i h']
    simp only [remainingResponsePartition, Partition.and_eq hl,
      List.getElem_zipWith, Bool.and_eq_true]
    have e1 := OptionalBroadcastRestriction.seqHonest_getElem! nodes i
    have e2 := OptionalBroadcastRestriction.seqMatch_getElem!
        (nodeResponseValues nodes) none i
    have hl1 : i < (AbstractClient.seqHonest nodes).length := by
      simpa [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes] using h
    have hl2 :
        i < (SpecLibrary.seqMatch (nodeResponseValues nodes) none).length := by
      simpa [SpecLibrary.seqMatch, nodeResponseValues] using h
    rw [getElem!_pos _ i hl1] at e1
    rw [getElem!_pos _ i hl2] at e2
    rw [e1, e2, nodeResponseValues_getElem!]
    have hl3 : i < (nodeResponseValues nodes).length := by
      rw [← nodeResponseValues_spec]; exact h
    simp only [hl3, h, decide_true, Bool.true_and, decide_eq_true_eq, true_and]
    cases nodes[i]! <;> simp
  · rw [getElem!_neg _ i (by rw [remainingResponsePartition_length]; exact h)]
    simp [h]

theorem find_at! (part : Partition.T) (i : Nat) (h : i < SeqUtil.find part) :
    part[i]! = false := by
  have hl := (SeqUtil.find_spec part).1
  rw [getElem!_pos part i (by omega)]
  exact SeqUtil.find_at part i h

theorem find_true! (part : Partition.T) (h : SeqUtil.find part < part.length) :
    part[SeqUtil.find part]! = true := by
  rw [getElem!_pos part _ h]
  exact (SeqUtil.find_spec part).2 h

theorem answered_clientValue {P1 P2 : Type} (st : State P1 P2)
    (h1 : NodesInvar st)
    (h2 : ClientOk st) (id : Nat) (n : Node) (hid : id < st.nodes.length)
    (hn : st.nodes[id]! = some n) (hs : n.second.sendresp ≠ none) :
    st.extra.second.send.isSome = true ∧
      n.second.sendresp = some (some st.extra.second.send.get!) := by
  have := h1 id ⟨hid, by rw [hn]; rfl⟩
  simp only [hn, Option.get!_some] at this
  have hs' : n.second.sendresp.isSome = true := Option.isSome_iff_ne_none.mpr hs
  obtain ⟨e1, e2⟩ := this.2.1 ⟨h2, hs'⟩
  refine ⟨e1, ?_⟩
  rw [← e2, Option.some_get!]; simp [hs']

theorem all_answered_unanimous {P1 P2 : Type} (st : State P1 P2)
    (h1 : NodesInvar st) (h2 : ClientOk st)
    (h3 : st.extra.second.send.isSome = true)
    (h4 : SeqUtil.find (remainingResponsePartition st.nodes) =
        st.nodes.length) : AbstractClient.NodesUnanimousResponse
      (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes) := by
  have hall : ∀ i n, i < st.nodes.length → st.nodes[i]! = some n →
      n.second.sendresp = some (some st.extra.second.send.get!) := by
    intro i n hi hn
    have hf := find_at! (remainingResponsePartition st.nodes) i (by omega)
    have hne : n.second.sendresp ≠ none := by
      intro hc
      have := (remainingResponsePartition_getElem! st.nodes i).2 ⟨hi, n, hn, hc⟩
      rw [hf] at this; simp at this
    exact (answered_clientValue st h1 h2 i n hi hn hne).2
  obtain ⟨hc1, hc2⟩ := h2
  obtain ⟨cn, hcn⟩ := Option.isSome_iff_exists.mp hc2
  rw [AbstractClient.nodesUnanimousResponse_iff]
  refine ⟨st.extra.second.params.client, by simpa using hc1, ?_, ?_, ?_⟩
  · rw [AbstractProtocol2OptionalBroadcast.nodes2_getElem!, hcn]; rfl
  · rw [AbstractProtocol2OptionalBroadcast.nodes2_getElem!, hcn]
    simp [hall _ cn hc1 hcn]
  · rw [AbstractClient.allNodesResponseMatch_iff]
    rintro i ⟨hi, hs⟩
    rw [AbstractProtocol2OptionalBroadcast.nodes2_length] at hi
    rw [AbstractProtocol2OptionalBroadcast.nodes2_getElem!] at hs ⊢
    rw [AbstractProtocol2OptionalBroadcast.nodes2_getElem!, hcn]
    rw [Option.isSome_map] at hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    rw [hn]
    simp [hall _ cn hc1 hcn, hall _ n hi hn]

theorem client_nodeResponseValues_getElem!
    (nodes : List (Option AbstractClient.Node)) (i : Nat) :
    (AbstractClient.nodeResponseValues nodes)[i]! =
      (nodes[i]!).bind (·.sendresp) := by
  by_cases h : i < nodes.length
  · rw [getElem!_pos _ i (by simpa [AbstractClient.nodeResponseValues] using h),
      getElem!_pos nodes i h]
    simp only [AbstractClient.nodeResponseValues, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    cases nodes[i] <;> simp
  · rw [getElem!_neg _ i (by simpa [AbstractClient.nodeResponseValues] using h),
      getElem!_neg nodes i h]
    rfl

theorem matchingResponse_iff {P1 P2 Nonce : Type}
    (pc : AbstractClient.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (st : State P1 P2)
    (resp : Option ViewValue) (hr : resp.isSome = true) :
    MatchingResponse st.nodes resp ↔ AbstractClient.MatchingResponse
        (AbstractClient.proxy pc crypto
            (AbstractProtocol2OptionalBroadcast.state2 st)) resp := by
  simp only [MatchingResponse, AbstractClient.MatchingResponse,
    AbstractClient.proxy_old,
    AbstractClient.summarize, AbstractProtocol2OptionalBroadcast.state2]
  constructor
  · rintro ⟨sid, hl, hs, he⟩
    refine
        ⟨sid, by rw [AbstractClient.nodeResponseValues_spec]; simpa using hl,
                  ?_⟩
    rw [client_nodeResponseValues_getElem!,
        AbstractProtocol2OptionalBroadcast.nodes2_getElem!]
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    rw [hn] at he ⊢; simpa using he
  · rintro ⟨sid, hl, he⟩
    rw [AbstractClient.nodeResponseValues_spec,
        AbstractProtocol2OptionalBroadcast.nodes2_length] at hl
    rw [client_nodeResponseValues_getElem!,
        AbstractProtocol2OptionalBroadcast.nodes2_getElem!] at he
    cases hn : st.nodes[sid]! with
    | none => rw [hn] at he; subst he; simp at hr
    | some n =>
      rw [hn] at he
      exact ⟨sid, hl, by rw [hn]; rfl, by rw [hn]; simpa using he⟩

theorem terminateOk_agree_aux {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (id : NodeID) (evt : Event) (h1 : NodesInvar st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let pcall := applyCodec pcall0 codec
    let apcall := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let asp := AbstractBroadcast.proxy (apcall codec) crypto ast
    let st2 := AbstractClient.proxy pcall.second crypto
      (AbstractProtocol2OptionalBroadcast.state2 st)
    (AbstractBroadcast.TerminateOk codec (apcall codec) asp id evt ↔
      AbstractClient.TerminateOk
        (AbstractProtocol2OptionalBroadcast.codec2 codec) pcall.second st2 id
        evt) ∧
    (match evt with
     | .message msg sigs =>
       AbstractBroadcast.TerminateOk codec (apcall codec) asp id evt →
         (apcall codec).recv asp.extra.priv id msg sigs =
           pcall.second.response st.extra.second.priv id msg sigs
     | _ => True) := by
  intro pcall apcall ast asp st2
  cases evt with
  | interrupt => exact ⟨⟨fun h => h.elim, fun h => h.elim⟩, trivial⟩
  | timeout t => exact ⟨⟨fun h => h.elim, fun h => h.elim⟩, trivial⟩
  | message msg sigs =>
    have hrecv : (apcall codec).recv asp.extra.priv id msg sigs =
        if
          ((AbstractProtocol2OptionalBroadcast.codec2 codec).dec
            msg).isSome then
          (if MatchingResponse st.nodes
              (pcall.second.response st.extra.second.priv id msg sigs) then
            pcall.second.response st.extra.second.priv id msg sigs else none)
        else none := rfl
    have hcl : asp.extra.params.client = st2.extra.params.client := rfl
    have hsend : asp.extra.send = st.extra.second.send := rfl
    have hdec :
        ((AbstractProtocol2OptionalBroadcast.codec2 codec).dec msg).isSome =
        true → (codec.dec msg).isSome = true := by
      simp only [AbstractProtocol2OptionalBroadcast.codec2,
                 AbstractProtocol2OptionalBroadcast.decode2,
        SumCodec2Example.decode2]
      split <;> simp_all
    have hfwd : AbstractClient.TerminateOk
        (AbstractProtocol2OptionalBroadcast.codec2 codec) pcall.second
        st2 id (.message msg sigs) →
        AbstractBroadcast.TerminateOk codec (apcall codec) asp id
          (.message msg sigs) ∧
        (apcall codec).recv asp.extra.priv id msg sigs =
          pcall.second.response st.extra.second.priv id msg sigs := by
      rintro ⟨hd2, hid, hrs, hm⟩
      have hp : st2.extra.priv = st.extra.second.priv := rfl
      rw [hp] at hrs hm
      have hm' := (matchingResponse_iff pcall.second crypto st _ hrs).2 hm
      have he : (apcall codec).recv asp.extra.priv id msg sigs =
          pcall.second.response st.extra.second.priv id msg sigs := by
        rw [hrecv]; simp only [hd2, ↓reduceIte, hm']
      refine ⟨⟨hdec hd2, hid, ?_⟩, he⟩
      dsimp only
      rw [he]
      obtain ⟨sid, hsl, hss, hse⟩ := hm'
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hss
      have hinv := h1 sid
      simp only [NodeInvarAt, hn, Option.get!_some] at hinv hse
      have hinv := hinv ⟨hsl, rfl⟩
      have hcok : ClientOk st := by
        have : id = st.extra.second.params.client := hid
        exact ⟨this ▸ h2.1, this ▸ h2.2⟩
      have hrs' : n.second.sendresp.isSome = true := by rw [hse]; exact hrs
      rw [← hse]
      refine ⟨hrs', fun _ => hinv.1 hrs', fun _ => ?_⟩
      rw [hsend]
      exact hinv.2.1 ⟨hcok, hrs'⟩
    have hbwd : AbstractBroadcast.TerminateOk codec (apcall codec) asp id
        (.message msg sigs) → AbstractClient.TerminateOk
          (AbstractProtocol2OptionalBroadcast.codec2 codec) pcall.second
          st2 id (.message msg sigs) := by
      rintro ⟨-, hid, hrs, -, -⟩
      rw [hrecv] at hrs
      split at hrs
      next hd2 =>
        split at hrs
        next hm =>
          exact ⟨hd2, hid, hrs,
              (matchingResponse_iff pcall.second crypto st _ hrs).1 hm⟩
        · simp at hrs
      · simp at hrs
    exact ⟨⟨hbwd, fun h => (hfwd h).1⟩, fun h => (hfwd (hbwd h)).2⟩

theorem nowCommit_converse_aux {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (id : NodeID) (evt : Event) (qy : Query)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h2 : ¬ (st.nodes[id]!.get!.first.committed = true))
 (h4 : AbstractLogMultiview.QueryValid
      (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec))
      (AbstractProtocol2OptionalBroadcast.codec1 codec)
      (AbstractProtocol2OptionalBroadcast.state1 st) id evt qy.first) (h5 :
      let codec1 := AbstractProtocol2OptionalBroadcast.codec1 codec
      AbstractLogMultiview.CommitReceiveTransitionOk codec1
        (pcall0.first codec1) st.extra.first id evt
        (BroadcastImplementation.preprepareUnseal
            qy.second.checkReceivedMessage)) :
    let commit := qy.first.nowCommit
      (BroadcastImplementation.preprepareUnseal qy.second.checkReceivedMessage)
    commit.isSome = true ∧ commit.get!.2.isSome = true := by
  have hn1 : (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes)[id]!.isSome =
      true := by
    rw [AbstractProtocol2OptionalBroadcast.nodes1_getElem!, Option.isSome_map];
        exact h1.2
  have hg : (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes)[id]!.get! =
      st.nodes[id]!.get!.first := by
    rw [AbstractProtocol2OptionalBroadcast.nodes1_getElem!]
    cases h : st.nodes[id]! with
    | none => rw [h] at h1; simp at h1
    | some n => rfl
  simp only [AbstractLogMultiview.queryValid_old,
    AbstractProtocol2OptionalBroadcast.state1,
    AbstractProtocol2OptionalBroadcast.nodes1_length, h1.1, hn1, and_self,
      ite_true] at h4
  obtain ⟨-, -, hc⟩ := (AbstractLogMultiview.nowCommitOkAt_old _ _ _ _ _ _ _).1
    (h4 (BroadcastImplementation.preprepareUnseal
        qy.second.checkReceivedMessage))
  exact hc ⟨by simpa using h1.1, hn1, by rw [hg]; exact h2, h5⟩

theorem restrictedTransition_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (trctx : BroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest trctx l) (q : Query)
    (hq : args.qy = some q) : restrictedTransition args =
      { base := .local_ dest (BroadcastImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l)) q trctx)
            l,
        abs := args.tr.abs } := by
  simp [restrictedTransition, ProofBuilder.restrictTransition, hb, hq]

theorem queryValidity_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : ProofBuilder.QueryValidity args.crypto args.codec
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).Qyp args.crypto args.codec args.pcall0)
      args.st args.tr.base args.qy)
    (dest : Nat) (trctx : BroadcastAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest trctx l)
    (hd : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    ∃ q, args.qy = some q ∧ AbstractLogMultiview.QueryValid (args.pcall0.first
        (AbstractProtocol2OptionalBroadcast.codec1 args.codec))
        (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
        (AbstractProtocol2OptionalBroadcast.state1 args.st) dest
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l)) q.first ∧
      AbstractClient.QueryValid (args.pcall0.second
        (AbstractProtocol2OptionalBroadcast.codec2 args.codec)) args.crypto
        (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
        (AbstractProtocol2OptionalBroadcast.state2 args.st) dest
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l))
          q.second := by
  obtain ⟨h1a, h1b⟩ := h1
  rw [hb] at h1a h1b
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (h1a.mp hd)
  refine ⟨q, hq, ?_⟩
  have := h1b q hq
  exact this

theorem lockstep1_message {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (tr : EnumeratedNetwork.Transition (JoinToExample.X2 C1 C2) NN) (d : Nat) (c : C1)
    (cr : Time)
    (s : NodeID) (m : EnumeratedNetwork.Message) (p : List (EnumeratedNetwork.Message × NN))
    (h : AbstractProtocol2OptionalBroadcast.lockstep1 codec tr = .local_ d c
        (.message cr s m p)) :
    ∃ ctx : JoinToExample.X2 C1 C2, tr = .local_ d ctx (.message cr s m p) ∧
      c = ctx.first ∧ ∃ m1, codec.dec m = some (.view m1) := by
  unfold AbstractProtocol2OptionalBroadcast.lockstep1 at h
  rcases tr with ⟨g⟩ | ⟨d', ctx, l⟩
  · simp at h
  · rcases l with _ | _ | ⟨cr', s', m', p'⟩
    · simp at h
    · simp at h
    · simp only at h
      split at h
      next m1 hm =>
        simp only [EnumeratedNetwork.Transition.local_.injEq,
            EnumeratedNetwork.LocalTransition.message.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨ctx, rfl, rfl, m1, hm⟩
      · simp at h

theorem lockstep2_view {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (d : Nat) (ctx : JoinToExample.X2 C1 C2) (cr : Time) (s : NodeID)
    (m : EnumeratedNetwork.Message) (p : List (EnumeratedNetwork.Message × NN)) (m1 : M1)
    (hm : codec.dec m = some (.view m1)) :
    AbstractProtocol2OptionalBroadcast.lockstep2 codec
      (.local_ d ctx (.message cr s m p)) =
      .local_ d ctx.second .interrupt := by
  simp [AbstractProtocol2OptionalBroadcast.lockstep2, hm]

theorem wrapTransition_local {NN C S N : Type} (ctx0 : C)
    (st : ProofBuilder.AbstractState S N)
    (tr : EnumeratedNetwork.Transition C NN) (d : Nat) (c : C)
    (l : EnumeratedNetwork.LocalTransition NN)
    (h : AbstractProtocol2OptionalBroadcast.wrapTransition ctx0 st tr =
        .local_ d c l) :
    ∃ c', tr = .local_ d c' l ∧
      (d < st.nodes.length ∧ st.nodes[d]!.isSome = true → c = c') := by
  unfold AbstractProtocol2OptionalBroadcast.wrapTransition at h
  rcases tr with ⟨g⟩ | ⟨d', c', l'⟩
  · simp at h
  · simp only at h
    split at h
    next hh =>
      simp only [EnumeratedNetwork.Transition.local_.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, rfl, fun _ => rfl⟩
    next hh =>
      simp only [EnumeratedNetwork.Transition.local_.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨c', rfl, fun h' => absurd ⟨h'.1, by simpa using h'.2⟩ hh⟩

theorem wrapTransition_honest {NN C S N : Type} (ctx0 : C)
    (st : ProofBuilder.AbstractState S N)
    (d : Nat) (c : C) (l : EnumeratedNetwork.LocalTransition NN)
    (h : d < st.nodes.length ∧ st.nodes[d]!.isSome = true) :
    AbstractProtocol2OptionalBroadcast.wrapTransition ctx0 st (.local_ d c l) =
      .local_ d c l := by
  unfold AbstractProtocol2OptionalBroadcast.wrapTransition
  have h2 : st.nodes[d]!.isSome := h.2
  simp only [h.1, h2, and_self, ite_true]

theorem restrictTransition_local {M Ctx NN Ctx0 Q : Type}
    (fn : ProgramQuery.TransparentContext M Q Ctx Ctx0)
    (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M) (ctx0 : Ctx) (qy : Option Q)
    (tr : EnumeratedNetwork.Transition Ctx0 NN)
    (d : Nat) (c : Ctx) (l : EnumeratedNetwork.LocalTransition NN)
    (h : ProofBuilder.restrictTransition fn crypto codec ctx0 qy tr =
        .local_ d c l) :
    ∃ trctx, tr = .local_ d trctx l ∧
      ∀ q, qy = some q →
        c = fn codec (EnumeratedNetwork.transitionEvent crypto tr) q trctx := by
  unfold ProofBuilder.restrictTransition at h
  rcases tr with ⟨g⟩ | ⟨d', c', l'⟩
  · simp at h
  · simp only [EnumeratedNetwork.Transition.local_.injEq] at h
    obtain ⟨rfl, hc, rfl⟩ := h
    refine ⟨c', rfl, fun q hq => ?_⟩
    rw [← hc, hq]

theorem transitionEvent_local {C C' NN : Type}
    (crypto : Cryptosystem NN) (d d' : Nat)
    (c : C) (c' : C') (l : EnumeratedNetwork.LocalTransition NN) :
    EnumeratedNetwork.transitionEvent crypto (.local_ d c l) =
      EnumeratedNetwork.transitionEvent crypto (.local_ d' c' l) := by
  cases l <;> rfl

theorem next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (trctx : BroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest trctx l) :
    next args =
      { args.st with
        extra := ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).extra' args.crypto args.codec args.pcall0) args.st
            (restrictedTransition args),
        nodes := ProofBuilder.nextNodes
          ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
              (Nonce := Nonce)).node' args.crypto args.codec args.pcall0)
          args.st (restrictedTransition args) } := by
  have hr : (restrictedTransition args).base =
      ProofBuilder.restrictTransition BroadcastImplementation.context
        args.crypto args.codec
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).ctx0
        args.qy args.tr.base := rfl
  simp only [next, ProofBuilder.next]
  rw [hr, hb]
  simp only [ProofBuilder.restrictTransition]
  simp

theorem client_nextNode_respond {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message → AbstractClient.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractClient.State Private)
    (tr : AbstractClient.Transition Private Nonce)
    (id : Nat) (node : AbstractClient.Node) (ctx : ClientAPI.Context)
    (htr : tr.base = .local_ id ctx .interrupt)
    (hs : node.sendresp.isNone = true) (o : ViewValue)
    (hi : ctx.interrupt () = .sendResponse o) :
    (AbstractClient.nextNode (pcall0 codec) crypto codec st tr id
        node).sendresp.isSome = true := by
  have hrr : ¬ AbstractClient.RequestReceiveOk codec (pcall0 codec)
      (AbstractClient.proxy (pcall0 codec) crypto st) id
      (EnumeratedNetwork.transitionEvent crypto tr.base) node := by
    intro h; rw [htr] at h; exact h.2
  have hrs : AbstractClient.ResponseSendOk
      (AbstractClient.proxy (pcall0 codec) crypto st) tr node := by
    unfold AbstractClient.ResponseSendOk; rw [htr]; simp only [hi];
        exact ⟨hs, trivial⟩
  simp only [AbstractClient.nextNode, htr, ↓reduceIte,
      AbstractClient.nextNodeLocal]
  rw [htr] at hrr
  simp only [hrr, hrs, ↓reduceIte, hi]
  rfl

theorem commit_receive_answers_aux {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h1 : ProofBuilder.QueryValidity args.crypto args.codec
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).Qyp args.crypto args.codec args.pcall0)
      args.st args.tr.base args.qy)
    (h2 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (h3 : args.st.nodes[id]!.get!.second.sendresp.isNone = true)
    (h4 : ¬ (args.st.nodes[id]!.get!.first.committed = true))
    (h6 :
      let codec1 := AbstractProtocol2OptionalBroadcast.codec1 args.codec
      let vx1 := childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)
      let tr1 := AbstractProtocol2OptionalBroadcast.transition1 args.codec
        vx1.ctx0 args.st (restrictedTransition args)
      match tr1.base with
      | .local_ dest ctx (.message _ _ _ _) =>
        dest = id ∧
        AbstractLogMultiview.CommitReceiveTransitionOk codec1
          (args.pcall0.first codec1)
          args.st.extra.first id (EnumeratedNetwork.transitionEvent args.crypto tr1.base)
            ctx.unseal_
      | _ => False) :
    (next args).nodes.length = args.st.nodes.length ∧
    (next args).nodes[id]!.isSome = true ∧
    (next args).nodes[id]!.get!.second.sendresp.isSome = true := by
  dsimp only at h6
  generalize hT : (AbstractProtocol2OptionalBroadcast.transition1 args.codec
    (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).ctx0 args.st
    (restrictedTransition args)).base = b at h6
  rcases b with ⟨g⟩ | ⟨d, c, _ | _ | ⟨cr, s, m, p⟩⟩ <;> simp only at h6
  obtain ⟨rfl, hcr⟩ := h6
  obtain ⟨ctx1, hw, rfl, m1, hdec⟩ := lockstep1_message _ _ _ _ _ _ _ _ hT
  obtain ⟨ctx2, hr, hcc⟩ := wrapTransition_local _ _ _ _ _ _ hw
  have hcc := hcc h2
  subst hcc
  obtain ⟨trctx, hb, hctx⟩ := restrictTransition_local _ _ _ _ _ _ _ _ _ hr
  obtain ⟨q, hq, hqv1, hqv2⟩ := queryValidity_local args h1 _ _ _ hb h2
  have hctx := hctx q hq
  rw [hb] at hctx
  subst hctx
  rw [transitionEvent_local _ _ _ _ trctx] at hcr
  have hconv :=
      nowCommit_converse_aux args.pcall0 args.crypto args.codec args.st _ _ q
      h2 h4 hqv1 hcr
  rw [next_local args _ _ _ hb]
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2.2
  refine ⟨ProofBuilder.nextNodes_spec _ _ _, ?_, ?_⟩
  · simp only [ap_nextNodes_getElem!, hn, Option.map_some, Option.isSome_some]
  · simp only [ap_nextNodes_getElem!, hn, Option.map_some, Option.get!_some]
    rw [child_node_c]
    have htr2 : (AbstractProtocol2OptionalBroadcast.transition2 args.codec
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)).base =
          .local_ d (BroadcastImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto
              (.local_ d trctx (.message cr s m p))) q trctx).second
          .interrupt := by
      simp only [AbstractProtocol2OptionalBroadcast.transition2]
      rw [hr, wrapTransition_honest _ _ _ _ _ h2, lockstep2_view _ _ _
          _ _ _ _ _ hdec]
    have hs : n.second.sendresp.isNone = true := by rw [hn] at h3; exact h3
    obtain ⟨hc1, hc2⟩ := hconv
    refine client_nextNode_respond _ _ _ _ _ _ _ _ htr2 hs
      (q.first.nowCommit (BroadcastImplementation.preprepareUnseal
          q.second.checkReceivedMessage)).get!.2 ?_
    simp only [BroadcastImplementation.context,
      BroadcastImplementation.clientContext,
      BroadcastImplementation.clientInterrupt, hc1, hc2,
        Bool.and_self, ite_true]

theorem lockstep1_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (tr : EnumeratedNetwork.Transition (JoinToExample.X2 C1 C2) NN) (d : Nat) (c : C1)
    (l' : EnumeratedNetwork.LocalTransition NN)
    (h : AbstractProtocol2OptionalBroadcast.lockstep1 codec tr =
        .local_ d c l') :
    ∃ (ctx : JoinToExample.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN),
      tr = .local_ d ctx l ∧ c = ctx.first ∧ (l' = .interrupt ∨ l' = l) := by
  unfold AbstractProtocol2OptionalBroadcast.lockstep1 at h
  rcases tr with ⟨g⟩ | ⟨d', ctx, l⟩
  · simp at h
  · refine ⟨ctx, l, ?_⟩
    rcases l with _ | _ | ⟨cr', s', m', p'⟩
    · simp only [EnumeratedNetwork.Transition.local_.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, Or.inl rfl⟩
    · simp only [EnumeratedNetwork.Transition.local_.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, Or.inr rfl⟩
    · simp only at h
      split at h
      · simp only [EnumeratedNetwork.Transition.local_.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, Or.inr rfl⟩
      · simp only [EnumeratedNetwork.Transition.local_.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, Or.inl rfl⟩

theorem valid_interrupt_at {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (trctx : BroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest trctx l) (q : Query)
    (hq : args.qy = some q)
    (hd : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (hqv2 : AbstractClient.QueryValid (args.pcall0.second
        (AbstractProtocol2OptionalBroadcast.codec2 args.codec)) args.crypto
        (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
        (AbstractProtocol2OptionalBroadcast.state2 args.st) dest
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l)) q.second) :
    AbstractLogMultiview.ValidContextInterrupt
      (AbstractProtocol2OptionalBroadcast.transition1 args.codec
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).ctx0
        args.st (restrictedTransition args)) := by
  obtain ⟨hsend, -, hchk, -⟩ :=
    client_queryValid_at args.pcall0 args.crypto args.codec args.st dest _
      q.second hd hqv2
  have hT : (AbstractProtocol2OptionalBroadcast.transition1 args.codec
      (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).ctx0
      args.st (restrictedTransition args)).base =
      AbstractProtocol2OptionalBroadcast.lockstep1 args.codec
        (.local_ dest (BroadcastImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l)) q
            trctx) l) := by
    simp only [AbstractProtocol2OptionalBroadcast.transition1]
    rw [restrictedTransition_local args dest trctx l hb q hq]
    rw [wrapTransition_honest _ _ _ _ _ hd]
  unfold AbstractLogMultiview.ValidContextInterrupt
  rw [hT]
  generalize hL : AbstractProtocol2OptionalBroadcast.lockstep1 args.codec
        (.local_ dest (BroadcastImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l))
            q trctx) l) = b
  rcases b with ⟨g⟩ | ⟨d, c, l'⟩
  · trivial
  obtain ⟨ctx, l0, heq, hc, -⟩ := lockstep1_local _ _ _ _ _ hL
  simp only [EnumeratedNetwork.Transition.local_.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  subst hc
  rcases l' with _ | _ | _
  · simp only [BroadcastImplementation.context,
      BroadcastImplementation.viewContext,
      BroadcastImplementation.preprepareInterrupt]
    cases hres : q.second.nowSendableMessage () with
    | none => simp
    | some r =>
      simp only [Option.isSome_some, ↓reduceIte, Option.get!_some]
      intro _
      rw [preprepareUnseal_apply, (hchk r.2).1]
      have hs2 := hsend.2
      rw [hres] at hs2
      have hs2 := hs2 rfl
      rcases l with _ | _ | ⟨cr, s, m, p⟩
      · exact hs2.elim
      · exact hs2.elim
      · obtain ⟨e1, e2⟩ := hs2
        simp only [Option.get!_some] at e1
        subst e1
        simp only [AbstractClient.proxy_old] at e2 ⊢
        rw [e2]; rfl
  · trivial
  · trivial

theorem client_nextBase_honest {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message → AbstractClient.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractClient.State Private)
    (tr : AbstractClient.Transition Private Nonce)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (htr : tr.base = .local_ dest ctx l)
    (hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    let sp := AbstractClient.proxy (pcall0 codec) crypto st
    let evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)
    (AbstractClient.nextBase (pcall0 codec) crypto codec st tr).params =
      st.extra.params ∧
    (AbstractClient.nextBase (pcall0 codec) crypto codec st tr).send =
      (if AbstractClient.RequestSendOk sp tr then
        (match ctx.interrupt () with
         | .sendRequest val => some val
         | _ => st.extra.send)
       else st.extra.send) ∧
    (AbstractClient.nextBase (pcall0 codec) crypto codec st tr).recv =
      (if st.extra.recv.isNone = true ∧ AbstractClient.TerminateOk codec
          (pcall0 codec) sp dest evt then
        (match evt with
         | .message msg sigs =>
             (pcall0 codec).response st.extra.priv dest msg sigs
         | _ => st.extra.recv)
       else st.extra.recv) ∧
    (AbstractClient.nextBase (pcall0 codec) crypto codec st tr).priv =
      (if AbstractClient.UnsealMonotonic (pcall0 codec) st.extra.priv tr.abs.priv then tr.abs.priv
       else st.extra.priv) := by
  intro sp evt
  have hd' : ¬ ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :=
      fun h => h hd
  simp only [AbstractClient.nextBase_old, htr, hd', ↓reduceIte,
      AbstractClient.nextExtra]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem lockstep_labels {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (d : Nat) (ctx : JoinToExample.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ l1 l2, AbstractProtocol2OptionalBroadcast.lockstep1 codec
      (.local_ d ctx l) = .local_ d ctx.first l1 ∧
      AbstractProtocol2OptionalBroadcast.lockstep2 codec (.local_ d ctx l) =
        .local_ d ctx.second l2 ∧
      ((l = .interrupt ∧ l1 = .interrupt ∧ l2 = .interrupt) ∨
       (∃ t, l = .timeout t ∧ l1 = l ∧ l2 = l) ∨
       (∃ cr s m p, l = .message cr s m p ∧
         (((∃ m1, codec.dec m = some (.view m1)) ∧ l1 = l ∧ l2 = .interrupt) ∨
          ((∃ m2, codec.dec m = some (.client m2)) ∧ l1 = .interrupt ∧ l2 = l) ∨
          (codec.dec m = none ∧ l1 = .interrupt ∧ l2 = .interrupt)))) := by
  rcases l with _ | t | ⟨cr, s, m, p⟩
  · exact ⟨_, _, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨_, _, rfl, rfl, Or.inr (Or.inl ⟨t, rfl, rfl, rfl⟩)⟩
  · rcases hm : codec.dec m with _ | ⟨m1⟩ | ⟨m2⟩
    · refine ⟨.interrupt, .interrupt, ?_, ?_,
        Or.inr (Or.inr ⟨cr, s, m, p, rfl, Or.inr (Or.inr ⟨hm, rfl, rfl⟩)⟩)⟩ <;>
        simp [AbstractProtocol2OptionalBroadcast.lockstep1,
              AbstractProtocol2OptionalBroadcast.lockstep2, hm]
    · refine ⟨.message cr s m p, .interrupt, ?_, ?_,
        Or.inr (Or.inr ⟨cr, s, m, p, rfl, Or.inl ⟨⟨m1, hm⟩, rfl, rfl⟩⟩)⟩ <;>
        simp [AbstractProtocol2OptionalBroadcast.lockstep1,
              AbstractProtocol2OptionalBroadcast.lockstep2, hm]
    · refine ⟨.interrupt, .message cr s m p, ?_, ?_, Or.inr
        (Or.inr ⟨cr, s, m, p, rfl, Or.inr (Or.inl ⟨⟨m2, hm⟩, rfl, rfl⟩)⟩)⟩ <;>
        simp [AbstractProtocol2OptionalBroadcast.lockstep1,
              AbstractProtocol2OptionalBroadcast.lockstep2, hm]

theorem semiInterpretNodes_getElem! {Message ES1 N1 N2 : Type}
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ES1 N1 →
        NodeID → N1 → N2)
    (codec : Codec.Bytes Message) (st : ProofBuilder.AbstractState ES1 N1)
    (i : Nat) : (ProofBuilder.semiInterpretNodes refn codec st)[i]! =
      (st.nodes[i]!).map (refn codec st i) := by
  by_cases hi : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.semiInterpretNodes] using hi),
      getElem!_pos _ i hi]
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.semiInterpretNodes] using hi),
      getElem!_neg _ i hi]
    rfl

theorem codec2_dec_isSome {M1 M2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (m : EnumeratedNetwork.Message)
    (h : ((AbstractProtocol2OptionalBroadcast.codec2 codec).dec m).isSome =
        true) : ∃ m2, codec.dec m = some (.client m2) := by
  simp only [AbstractProtocol2OptionalBroadcast.codec2,
    AbstractProtocol2OptionalBroadcast.decode2, SumCodec2Example.decode2] at h
  split at h
  · rename_i m2 hm; exact ⟨m2, hm⟩
  · simp at h

theorem client_terminateOk_evt2 {Private M1 M2 NN C : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (pc : AbstractClient.PrivateCall Private)
    (sp : AbstractClient.StateProxy Private)
    (crypto : Cryptosystem NN) (dest : Nat) (c1 : C)
    (c2 : ClientAPI.Context) (l l1 l2 : EnumeratedNetwork.LocalTransition NN)
    (hrel : (l = .interrupt ∧ l1 = .interrupt ∧ l2 = .interrupt) ∨
       (∃ t, l = .timeout t ∧ l1 = l ∧ l2 = l) ∨
       (∃ cr s m p, l = .message cr s m p ∧
         (((∃ m1, codec.dec m = some (.view m1)) ∧ l1 = l ∧ l2 = .interrupt) ∨
          ((∃ m2, codec.dec m = some (.client m2)) ∧ l1 = .interrupt ∧ l2 = l) ∨
          (codec.dec m = none ∧ l1 = .interrupt ∧ l2 = .interrupt)))) :
    AbstractClient.TerminateOk (AbstractProtocol2OptionalBroadcast.codec2 codec)
      pc sp dest (EnumeratedNetwork.transitionEvent crypto (.local_ dest c2 l2)) ↔
    AbstractClient.TerminateOk (AbstractProtocol2OptionalBroadcast.codec2 codec)
      pc sp dest (EnumeratedNetwork.transitionEvent crypto (.local_ dest c1 l)) := by
  rcases hrel with ⟨rfl, -, rfl⟩ | ⟨t, rfl, -, rfl⟩ | ⟨cr, s, m, p, rfl, hm⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · rcases hm with ⟨⟨m1, hm⟩, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨hm, -, rfl⟩
    · refine ⟨fun h => h.elim, fun h => ?_⟩
      obtain ⟨m2, hm2⟩ := codec2_dec_isSome codec m h.1
      rw [hm] at hm2; cases hm2
    · rw [transitionEvent_local crypto dest dest c2 c1]
    · refine ⟨fun h => h.elim, fun h => ?_⟩
      obtain ⟨m2, hm2⟩ := codec2_dec_isSome codec m h.1
      rw [hm] at hm2; cases hm2

theorem lmv_nextBase_honest {Private Message Nonce : Type}
    (pcall0 : Codec.Bytes Message → AbstractLogMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractLogMultiview.State Private)
    (tr : AbstractLogMultiview.Transition Private Nonce)
    (dest : Nat) (ctx : LogMultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (htr : tr.base = .local_ dest ctx l)
    (hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    AbstractLogMultiview.nextBase (pcall0 codec) crypto codec st tr =
      AbstractLogMultiview.nextExtra (pcall0 codec) crypto codec st tr := by
  have hd' : ¬ ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :=
      fun h => h hd
  simp only [AbstractLogMultiview.nextBase_old, htr, hd', ↓reduceIte]

theorem client_nextNodeLocal_cases {Private Message Nonce : Type}
    (pc : AbstractClient.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (sp : AbstractClient.StateProxy Private)
    (tr : AbstractClient.Transition Private Nonce)
    (node : AbstractClient.Node) :
    AbstractClient.nextNodeLocal pc crypto codec sp tr node = node ∨
    (∃ dest ctx l msg sigs, tr.base = .local_ dest ctx l ∧
      AbstractClient.RequestReceiveOk codec pc sp dest
        (EnumeratedNetwork.transitionEvent crypto tr.base) node ∧
      EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs ∧
      AbstractClient.nextNodeLocal pc crypto codec sp tr node =
        { node with recvreq := pc.request sp.extra.priv dest msg sigs }) ∨
    (∃ dest ctx o, tr.base = .local_ dest ctx .interrupt ∧
      ¬ AbstractClient.RequestReceiveOk codec pc sp dest
        (EnumeratedNetwork.transitionEvent crypto tr.base) node ∧
      node.sendresp.isNone = true ∧ ctx.interrupt () = .sendResponse o ∧
      AbstractClient.nextNodeLocal pc crypto codec sp tr node =
        { node with sendresp := some o }) := by
  unfold AbstractClient.nextNodeLocal
  split
  next dest ctx l hb =>
    by_cases h1 : AbstractClient.RequestReceiveOk codec pc sp dest
        (EnumeratedNetwork.transitionEvent crypto tr.base) node
    · simp only [h1, ↓reduceIte]
      have hrr := h1.2
      generalize he : EnumeratedNetwork.transitionEvent crypto tr.base = e at hrr ⊢
      cases e with
      | message msg sigs =>
        exact Or.inr (Or.inl
            ⟨dest, ctx, l, msg, sigs, hb, by rw [he] at h1; exact h1, rfl, rfl⟩)
      | interrupt => exact hrr.elim
      | timeout t => exact hrr.elim
    · simp only [h1, ↓reduceIte]
      by_cases h2 : AbstractClient.ResponseSendOk sp tr node
      · simp only [h2, ↓reduceIte]
        unfold AbstractClient.ResponseSendOk at h2
        rw [hb] at h2
        rcases l with _ | _ | _
        · obtain ⟨hs, hi⟩ := h2
          generalize hc : ctx.interrupt () = c at hi ⊢
          cases c with
          | sendResponse o =>
            exact Or.inr (Or.inr ⟨dest, ctx, o, hb, h1, hs, hc, rfl⟩)
          | sendRequest v => exact hi.elim
          | noop => exact hi.elim
        · exact h2.elim
        · exact h2.elim
      · simp only [h2, ↓reduceIte]
        simp
  · simp

private theorem ls_is_none_false {α : Type} {o : Option α}
    (h : o.isSome = true) : o.isNone = false := by
  cases o <;> simp_all

private theorem ls_is_none_true {α : Type} {o : Option α}
    (h : ¬ o.isSome = true) : o.isNone = true := by
  cases o <;> simp_all

private theorem ls_eq_none {α : Type} {o : Option α} (h : ¬ o.isSome = true) :
    o = none := by
  cases o <;> simp_all

private theorem ls_and_false {a b : Bool} (h : ¬ (a = true ∧ b = true)) :
    (a && b) = false := by
  cases a <;> cases b <;> simp_all

private theorem local_step_extra {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : NodesInvar args.st) (h2 : UnsealInvar args.pcall0 args.codec args.st)
    (h3 : ProofBuilder.QueryValidity args.crypto args.codec
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).Qyp args.crypto args.codec args.pcall0)
      args.st args.tr.base args.qy)
    (dest : Nat) (trctx : BroadcastAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest trctx l)
    (hd : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    interpretExtra args.codec (next args) = AbstractBroadcast.nextBase
        ((interpretPrivateCall args.pcall0) args.codec) args.crypto args.codec
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st)
        ({ base := args.tr.base,
           abs := interpretTransition args.pcall0 args.cparams args.crypto
             args.codec args.st args.tr args.qy } : AbstractBroadcast.Transition
               (Private P1 P2) Nonce) := by
  obtain ⟨q, hq, hqv1, hqv2⟩ := queryValidity_local args h3 _ _ _ hb hd
  have hR := restrictedTransition_local args dest trctx l hb q hq
  obtain ⟨l1, l2, hL1, hL2, hrel⟩ := lockstep_labels args.codec dest
    (BroadcastImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l)) q trctx) l
  have hT1 : (AbstractProtocol2OptionalBroadcast.transition1 args.codec
      (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).ctx0
      args.st (restrictedTransition args)).base =
        .local_ dest (BroadcastImplementation.context
        args.codec (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l))
          q trctx).first l1 := by
    simp only [AbstractProtocol2OptionalBroadcast.transition1]
    rw [hR, wrapTransition_honest _ _ _ _ _ hd, hL1]
  have hT2 : (AbstractProtocol2OptionalBroadcast.transition2 args.codec
      (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).ctx0
      args.st (restrictedTransition args)).base =
        .local_ dest (BroadcastImplementation.context
        args.codec (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l))
          q trctx).second l2 := by
    simp only [AbstractProtocol2OptionalBroadcast.transition2]
    rw [hR, wrapTransition_honest _ _ _ _ _ hd, hL2]
  have hd2 :
      dest < (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes.length ∧
      (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes[dest]!.isSome =
        true := by
    simp only [AbstractProtocol2OptionalBroadcast.state2,
      AbstractProtocol2OptionalBroadcast.nodes2_length,
      AbstractProtocol2OptionalBroadcast.nodes2_getElem!, Option.isSome_map]
    exact hd
  obtain ⟨hEparams, hEsend, hErecv, hEpriv⟩ :=
    client_nextBase_honest args.pcall0.second args.crypto
    (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
    (AbstractProtocol2OptionalBroadcast.state2 args.st) _ dest _ l2 hT2 hd2
  rw [← child_extra_c] at hEparams hEsend hErecv hEpriv
  have hNext := next_local args _ _ _ hb
  have hdA : dest < (ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st).nodes.length ∧
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
      interpretNode args.st).nodes[dest]!.isSome = true := by
    simp only [ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes_spec,
      semiInterpretNodes_getElem!, Option.isSome_map]
    exact hd
  simp only [AbstractBroadcast.nextBase, hb, ifHonest_eq_ite_get!, hdA,
    and_self, ↓reduceIte, AbstractBroadcast.nextExtra]
  simp only [interpretExtra]
  have hcp : (next args).extra.second =
      (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).extra' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args)).second := by
    rw [hNext]
  rw [hcp, hEsend, hErecv, hEparams]
  congr 1
  ·
    show (if AbstractClient.RequestSendOk
        (AbstractClient.proxy (args.pcall0.second
          (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
          args.crypto (AbstractProtocol2OptionalBroadcast.state2 args.st))
        (AbstractProtocol2OptionalBroadcast.transition2 args.codec
          (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
              (Nonce := Nonce)).ctx0 args.st
          (restrictedTransition args)) then
      (match (BroadcastImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l)) q
            trctx).second.interrupt () with
       | .sendRequest val => some val
       | _ => args.st.extra.second.send)
      else args.st.extra.second.send) =
      (if AbstractBroadcast.RequestSendOk
        (AbstractBroadcast.proxy (interpretPrivateCall args.pcall0 args.codec)
          args.crypto
          (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st))
        ({ base := .local_ dest trctx l,
           abs := interpretTransition args.pcall0 args.cparams args.crypto
             args.codec args.st args.tr args.qy } : AbstractBroadcast.Transition
               (Private P1 P2) Nonce) then
      (match trctx.interrupt () with
       | .send val => some val
       | .noop => args.st.extra.second.send)
      else args.st.extra.second.send)
    unfold AbstractClient.RequestSendOk AbstractBroadcast.RequestSendOk
    rw [hT2]
    simp only [AbstractClient.proxy_old, AbstractBroadcast.proxy_old,
               AbstractProtocol2OptionalBroadcast.state2,
      ProofBuilder.semiInterpretStateExtra, interpretExtra,
      AbstractProtocol2OptionalBroadcast.nodes2_length,
        ProofBuilder.semiInterpretNodes_spec,
      AbstractProtocol2OptionalBroadcast.nodes2_getElem!,
        semiInterpretNodes_getElem!,
      Option.isSome_map]
    by_cases hs : args.st.extra.second.send.isSome = true
    · have hsn : args.st.extra.second.send.isNone = false := ls_is_none_false hs
      rcases l2 with _ | _ | _ <;> rcases l with _ | _ | _ <;>
        simp only [↓reduceIte, List.getElem!_eq_getElem?_getD, Bool.and_eq_true,
          decide_eq_true_eq, hsn, Bool.false_eq_true, false_and, and_false]
    have hsn : args.st.extra.second.send.isNone = true := ls_is_none_true hs
    rcases
        hrel with ⟨rfl, rfl, rfl⟩ | ⟨t, rfl, rfl, rfl⟩ | ⟨cr, s, m, p, rfl, hm⟩
    · simp only [BroadcastImplementation.context,
        BroadcastImplementation.clientContext,
        BroadcastImplementation.clientInterrupt, EnumeratedNetwork.transitionEvent]
      by_cases hcm :
          (q.first.nowCommit (BroadcastImplementation.preprepareUnseal
          q.second.checkReceivedMessage)).isSome = true ∧ (q.first.nowCommit
          (BroadcastImplementation.preprepareUnseal
              q.second.checkReceivedMessage)).get!.2.isSome = true
      · have hcm' :
            ((q.first.nowCommit (BroadcastImplementation.preprepareUnseal
            q.second.checkReceivedMessage)).isSome && (q.first.nowCommit
            (BroadcastImplementation.preprepareUnseal
                q.second.checkReceivedMessage)).get!.2.isSome) =
            true := by rw [hcm.1, hcm.2]; rfl
        have hcf : (decide
            (args.st.extra.second.params.client < args.st.nodes.length) &&
            args.st.nodes[args.st.extra.second.params.client]!.isSome) =
              false := by
          by_contra hB
          have hco : ClientOk args.st := by
            obtain ⟨a, b⟩ : _ ∧ _ := by
              simpa only [Bool.not_eq_false, Bool.and_eq_true,
                  decide_eq_true_eq] using hB
            exact ⟨a, b⟩
          have := response_is_clientValue args.pcall0 args.crypto args.codec
            args.st dest _ q _ h2 hco hd hqv1 hqv2 rfl hcm
          exact hs this.1
        simp only [hcm', hcf]
        simp
      · have hcm' :
            ((q.first.nowCommit (BroadcastImplementation.preprepareUnseal
            q.second.checkReceivedMessage)).isSome && (q.first.nowCommit
            (BroadcastImplementation.preprepareUnseal
                q.second.checkReceivedMessage)).get!.2.isSome) =
            false := ls_and_false hcm
        simp only [hcm', Bool.false_eq_true, ite_false]
        obtain ⟨v, hx⟩
            | hx : (∃ v, trctx.interrupt () = .send v) ∨ trctx.interrupt () = .noop := by
          cases trctx.interrupt () <;> simp
        · simp only [hx]
        · simp only [hx]
    · simp
    · rcases l2 with _ | _ | _
      · simp only [BroadcastImplementation.context,
          BroadcastImplementation.clientContext,
          BroadcastImplementation.clientInterrupt, EnumeratedNetwork.transitionEvent]
        split_ifs <;> first | rfl | exact (by assumption : False).elim
      · simp
      · simp
  ·
    have hTA : AbstractBroadcast.TerminateOk args.codec
        (interpretPrivateCall args.pcall0 args.codec)
        (AbstractBroadcast.proxy (interpretPrivateCall args.pcall0 args.codec)
          args.crypto
          (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st))
        dest
          (EnumeratedNetwork.transitionEvent args.crypto
            (EnumeratedNetwork.Transition.local_ dest trctx l)) ↔
        AbstractClient.TerminateOk
          (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
          (args.pcall0.second
              (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
          (AbstractClient.proxy (args.pcall0.second
            (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
            args.crypto (AbstractProtocol2OptionalBroadcast.state2 args.st))
          dest
            (EnumeratedNetwork.transitionEvent args.crypto
              (EnumeratedNetwork.Transition.local_ dest trctx l)) :=
      (terminateOk_agree_aux args.pcall0 args.crypto args.codec args.st dest
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l)) h1 hd).1
    have hTE := client_terminateOk_evt2 args.codec
      (args.pcall0.second
          (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
      (AbstractClient.proxy (args.pcall0.second
        (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
        args.crypto (AbstractProtocol2OptionalBroadcast.state2 args.st))
          args.crypto dest trctx
      (BroadcastImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l)) q
          trctx).second l l1 l2 hrel
    rw [← hTE] at hTA
    have hr0 :
        (AbstractBroadcast.proxy (interpretPrivateCall args.pcall0 args.codec)
        args.crypto
        (ProofBuilder.semiInterpretStateExtra args.codec
          interpretExtra interpretNode
          args.st)).extra.recv = args.st.extra.second.recv.isSome := rfl
    have hr1 : (AbstractProtocol2OptionalBroadcast.state2 args.st).extra.recv =
        args.st.extra.second.recv := rfl
    rw [hr0, hr1]
    revert hTA
    generalize EnumeratedNetwork.transitionEvent args.crypto
      (EnumeratedNetwork.Transition.local_ dest
      (BroadcastImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto
            (EnumeratedNetwork.Transition.local_ dest trctx l)) q trctx).second
      l2) = e2
    intro hTA
    by_cases hr : args.st.extra.second.recv.isSome = true
    · have hrn : args.st.extra.second.recv.isNone = false := ls_is_none_false hr
      simp [hrn, hr]
    · have hrn : args.st.extra.second.recv = none := ls_eq_none hr
      rw [hrn]
      by_cases ht : AbstractClient.TerminateOk
          (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
          (args.pcall0.second
              (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
          (AbstractClient.proxy (args.pcall0.second
            (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
            args.crypto (AbstractProtocol2OptionalBroadcast.state2 args.st))
              dest e2
      · have hta := hTA.2 ht
        simp only [Option.isNone_none, true_and, ht, ↓reduceIte,
          Option.isSome_none, Bool.false_or, hta, decide_true]
        cases e2 with
        | message msg sigs => exact ht.2.2.1
        | interrupt => exact ht.elim
        | timeout t => exact ht.elim
      · have hta : ¬ _ := fun h => ht (hTA.1 h)
        simp only [Option.isNone_none, true_and, ht, ↓reduceIte,
          Option.isSome_none, Bool.false_or, hta, decide_false]

private theorem local_step_unseal {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h2 : UnsealInvar args.pcall0 args.codec args.st)
    (h3 : ProofBuilder.QueryValidity args.crypto args.codec
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).Qyp args.crypto args.codec args.pcall0)
      args.st args.tr.base args.qy)
    (dest : Nat) (trctx : BroadcastAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest trctx l)
    (hd : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    UnsealInvar args.pcall0 args.codec (next args) := by
  obtain ⟨q, hq, -, hqv2⟩ := queryValidity_local args h3 _ _ _ hb hd
  have hR := restrictedTransition_local args dest trctx l hb q hq
  obtain ⟨l1, l2, hL1, hL2, -⟩ := lockstep_labels args.codec dest
    (BroadcastImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l)) q trctx) l
  have hT1 : (AbstractProtocol2OptionalBroadcast.transition1 args.codec
      (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).ctx0
      args.st (restrictedTransition args)).base =
        .local_ dest (BroadcastImplementation.context
        args.codec (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l))
          q trctx).first l1 := by
    simp only [AbstractProtocol2OptionalBroadcast.transition1]
    rw [hR, wrapTransition_honest _ _ _ _ _ hd, hL1]
  have hT2 : (AbstractProtocol2OptionalBroadcast.transition2 args.codec
      (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).ctx0
      args.st (restrictedTransition args)).base =
        .local_ dest (BroadcastImplementation.context
        args.codec (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l))
          q trctx).second l2 := by
    simp only [AbstractProtocol2OptionalBroadcast.transition2]
    rw [hR, wrapTransition_honest _ _ _ _ _ hd, hL2]
  have hd2 :
      dest < (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes.length ∧
      (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes[dest]!.isSome =
        true := by
    simp only [AbstractProtocol2OptionalBroadcast.state2,
      AbstractProtocol2OptionalBroadcast.nodes2_length,
      AbstractProtocol2OptionalBroadcast.nodes2_getElem!, Option.isSome_map]
    exact hd
  obtain ⟨-, -, -, hEpriv⟩ :=
    client_nextBase_honest args.pcall0.second args.crypto
    (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
    (AbstractProtocol2OptionalBroadcast.state2 args.st) _ dest _ l2 hT2 hd2
  rw [← child_extra_c] at hEpriv
  have hNext := next_local args _ _ _ hb
  have hcp : (next args).extra.second =
      (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).extra' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args)).second := by
    rw [hNext]
  have hvp : (next args).extra.first = AbstractLogMultiview.nextExtra
      (args.pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 args.codec))
      args.crypto (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
      (AbstractProtocol2OptionalBroadcast.state1 args.st)
      (AbstractProtocol2OptionalBroadcast.transition1 args.codec
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)) := by
    rw [hNext]
    have hd1 : (dest <
        (AbstractProtocol2OptionalBroadcast.state1 args.st).nodes.length ∧
        (AbstractProtocol2OptionalBroadcast.state1
            args.st).nodes[dest]!.isSome = true) := by
      simp only [AbstractProtocol2OptionalBroadcast.state1,
        AbstractProtocol2OptionalBroadcast.nodes1_length,
        AbstractProtocol2OptionalBroadcast.nodes1_getElem!, Option.isSome_map]
      exact hd
    exact lmv_nextBase_honest _ _ _ _ _ _ _ _ hT1 hd1
  have hlen : (next args).nodes.length = args.st.nodes.length :=
      (next_node args 0).1
  have hsome : ∀ i : Nat, (next args).nodes[i]!.isSome =
      args.st.nodes[i]!.isSome := by
    intro i
    rcases (next_node args i).2 with h | h <;> rw [h]
    cases args.st.nodes[i]! <;> rfl
  have hmono : ∀ pf, ((applyCodec args.pcall0 args.codec).second.unseal_
      args.st.extra.second.priv pf).isSome = true →
        (applyCodec args.pcall0 args.codec).second.unseal_
        (next args).extra.second.priv pf =
        (applyCodec args.pcall0 args.codec).second.unseal_
          args.st.extra.second.priv pf := by
    intro pf hpf
    rw [hcp, hEpriv]
    split_ifs with hm
    · exact ((hm pf) hpf).symm
    · rfl
  obtain ⟨-, -, hchk, -⟩ :=
    client_queryValid_at args.pcall0 args.crypto args.codec args.st dest _
      q.second hd hqv2
  have hc : ∀ pf, q.second.checkReceivedMessage pf () =
      (applyCodec args.pcall0 args.codec).second.unseal_
        args.st.extra.second.priv pf := fun pf => (hchk pf).1
  have hnode : ∀ i : Nat, (next args).nodes[i]! = (args.st.nodes[i]!).map
      (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).node' args.crypto args.codec args.pcall0) args.st
          (restrictedTransition args) i) := by
    intro i; rw [hNext]; exact ap_nextNodes_getElem!   _ _ _ i
  have hother : ∀ (i : Nat) (n : Node), i ≠ dest →
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).node' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args) i n = n := by
    intro i n hi
    have ev : (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).node' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args) i n).first = n.first := by
      rw [child_node_v]; simp only [AbstractLogMultiview.nextNode, hT1,
          hi, ↓reduceIte]
    have ec : (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).node' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args) i n).second = n.second := by
      rw [child_node_c]; simp
          only [AbstractClient.nextNode, hT2, hi, ↓reduceIte]
    exact congrArg₂ (fun a b => ({ first := a, second := b } : Node)) ev ec
  have hdc : ∀ n : Node,
      (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).node' args.crypto args.codec args.pcall0) args.st
          (restrictedTransition args) dest n).second =
      AbstractClient.nextNodeLocal (args.pcall0.second
        (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
        args.crypto (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
        (AbstractClient.proxy (args.pcall0.second
          (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
          args.crypto (AbstractProtocol2OptionalBroadcast.state2 args.st))
        (AbstractProtocol2OptionalBroadcast.transition2 args.codec
          (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
              (Nonce := Nonce)).ctx0
          args.st (restrictedTransition args)) n.second := by
    intro n
    rw [child_node_c]; simp only [AbstractClient.nextNode, hT2, ↓reduceIte]
  have hU1 : ∀ id :
      NodeID, NodeUnsealAt args.pcall0 args.codec (next args) id := by
    rintro id ⟨hl, hs, hvp⟩
    rw [hlen] at hl
    rw [hsome] at hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have hold := h2.1 id
    simp only [NodeUnsealAt, hn, Option.get!_some] at hold
    rw [hnode, hn, Option.map_some, Option.get!_some] at hvp ⊢
    have hmono' : n.first.vproof.isSome = true →
        ((applyCodec args.pcall0 args.codec).second.unseal_
          (next args).extra.second.priv n.first.vproof.get!).isSome = true := by
      intro h0
      have := hold ⟨hl, rfl, h0⟩
      rw [hmono _ this]; exact this
    by_cases hid : id = dest
    · subst hid
      rw [child_node_v] at hvp ⊢
      simp only [AbstractLogMultiview.nextNode, hT1, ↓reduceIte] at hvp ⊢
      by_cases h0 : n.first.vproof.isSome = true
      · simp only [h0, ↓reduceIte] at hvp ⊢
        exact hmono' h0
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hvp ⊢
        split_ifs at hvp ⊢ with hc1
        · obtain ⟨hsv, hvna⟩ := hc1
          have := (hvna hsv).1
          simp only [BroadcastImplementation.context,
              BroadcastImplementation.viewContext] at this
          rw [preprepareUnseal_apply, Option.isSome_map, hc] at this
          rw [hmono _ this]; exact this
        · exact absurd hvp h0
    · rw [hother _ _ hid] at hvp ⊢
      exact hmono' hvp
  have hU2 : ∀ id :
      NodeID, NodeRequestAt args.pcall0 args.codec (next args) id := by
    rintro id ⟨hl, hs, hrq⟩
    rw [hlen] at hl
    rw [hsome] at hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have hold := h2.2.1 id
    simp only [NodeRequestAt, hn, Option.get!_some] at hold
    rw [hnode, hn, Option.map_some, Option.get!_some] at hrq ⊢
    by_cases h0 : n.second.recvreq.isSome = true
    · have heq :
          (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
              (Nonce := Nonce)).node' args.crypto args.codec args.pcall0)
              args.st
          (restrictedTransition args) id n).second.recvreq =
          n.second.recvreq := by
        rw [child_node_c]; exact (client_nextNode_mono _ _ _ _ _ _ _).2 h0
      simp only [heq]
      have e1 := hold ⟨hl, rfl, h0⟩
      rw [hmono _ (by rw [e1]; rfl)]; exact e1
    · by_cases hid : id = dest
      · subst hid
        rw [hdc] at hrq ⊢
        rcases client_nextNodeLocal_cases (args.pcall0.second
          (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
          args.crypto (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
          (AbstractClient.proxy (args.pcall0.second
            (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
            args.crypto (AbstractProtocol2OptionalBroadcast.state2 args.st))
          (AbstractProtocol2OptionalBroadcast.transition2 args.codec
            (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
                (Nonce := Nonce)).ctx0
            args.st (restrictedTransition args)) n.second with
          he
              | ⟨d', c', l', msg, sigs, hb', hrro, hev, he⟩ | ⟨d', c', o, hb', -, -, -, he⟩
        · rw [he] at hrq; exact absurd hrq h0
        · rw [he]
          obtain ⟨-, hm⟩ := hrro
          rw [hev] at hm
          obtain ⟨-, hreq, hun, -⟩ := hm
          rw [hT2] at hb'
          simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
          obtain ⟨rfl, -, -⟩ := hb'
          simp only [AbstractClient.proxy,
              AbstractProtocol2OptionalBroadcast.state2] at hun ⊢
          have hAC : (applyCodec args.pcall0 args.codec).second =
              args.pcall0.second
                (AbstractProtocol2OptionalBroadcast.codec2 args.codec) := rfl
          rw [hmono _ (by rw [hAC, hun]; rfl)]; exact hun
        · rw [he] at hrq; exact absurd hrq h0
      · rw [hother _ _ hid] at hrq; exact absurd hrq h0
  have hU3 : ∀ r : ViewValue × ViewProof,
      ExtraReqsAt args.pcall0 args.codec (next args) r := by
    intro r hr
    rw [hvp] at hr
    simp only [AbstractLogMultiview.nextExtra] at hr
    rw [hT1] at hr
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hr
    rcases hr with hr | ⟨-, hv1, hv2⟩
    · obtain ⟨e1, e2⟩ := h2.2.2.1 r hr
      refine ⟨?_, e2⟩
      rw [hmono _ (by rw [e1]; exact e2)]; exact e1
    · simp only [BroadcastImplementation.context,
          BroadcastImplementation.viewContext] at hv1
      rw [preprepareUnseal_apply, hc] at hv1
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv2
      rw [hv] at hv1 ⊢
      rw [Option.map_eq_some_iff] at hv1
      obtain ⟨a, ha, hav⟩ := hv1
      cases hav
      refine ⟨?_, rfl⟩
      rw [hmono _ (by rw [ha]; rfl)]; exact ha
  have hU4 : ∀ pf : ViewProof, ExtraProofsAt args.pcall0 args.codec
      (next args) pf := by
    intro pf hr
    rw [hvp] at hr
    simp only [AbstractLogMultiview.nextExtra] at hr
    rw [hT1] at hr
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hr
    rcases hr with hr | ⟨-, hv1, -⟩
    · have e1 := h2.2.2.2 pf hr
      rw [hmono _ e1]; exact e1
    · simp only [BroadcastImplementation.context,
          BroadcastImplementation.viewContext] at hv1
      rw [preprepareUnseal_apply, Option.isSome_map, hc] at hv1
      rw [hmono _ hv1]; exact hv1
  exact ⟨hU1, hU2, hU3, hU4⟩

private theorem local_step_nodes {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : NodesInvar args.st) (h2 : UnsealInvar args.pcall0 args.codec args.st)
    (h3 : ProofBuilder.QueryValidity args.crypto args.codec
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).Qyp args.crypto args.codec args.pcall0)
      args.st args.tr.base args.qy)
    (dest : Nat) (trctx : BroadcastAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest trctx l)
    (hd : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    NodesInvar (next args) := by
  obtain ⟨q, hq, hqv1, hqv2⟩ := queryValidity_local args h3 _ _ _ hb hd
  have hR := restrictedTransition_local args dest trctx l hb q hq
  obtain ⟨l1, l2, hL1, hL2, hrel⟩ := lockstep_labels args.codec dest
    (BroadcastImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l)) q trctx) l
  have hT1 : (AbstractProtocol2OptionalBroadcast.transition1 args.codec
      (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).ctx0
      args.st (restrictedTransition args)).base =
        .local_ dest (BroadcastImplementation.context
        args.codec (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l))
          q trctx).first l1 := by
    simp only [AbstractProtocol2OptionalBroadcast.transition1]
    rw [hR, wrapTransition_honest _ _ _ _ _ hd, hL1]
  have hT2 : (AbstractProtocol2OptionalBroadcast.transition2 args.codec
      (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).ctx0
      args.st (restrictedTransition args)).base =
        .local_ dest (BroadcastImplementation.context
        args.codec (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest trctx l))
          q trctx).second l2 := by
    simp only [AbstractProtocol2OptionalBroadcast.transition2]
    rw [hR, wrapTransition_honest _ _ _ _ _ hd, hL2]
  have hd2 :
      dest < (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes.length ∧
      (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes[dest]!.isSome =
        true := by
    simp only [AbstractProtocol2OptionalBroadcast.state2,
      AbstractProtocol2OptionalBroadcast.nodes2_length,
      AbstractProtocol2OptionalBroadcast.nodes2_getElem!, Option.isSome_map]
    exact hd
  obtain ⟨hEparams, -, -, -⟩ :=
    client_nextBase_honest args.pcall0.second args.crypto
    (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
    (AbstractProtocol2OptionalBroadcast.state2 args.st) _ dest _ l2 hT2 hd2
  rw [← child_extra_c] at hEparams
  have hNext := next_local args _ _ _ hb
  have hcp : (next args).extra.second =
      (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).extra' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args)).second := by
    rw [hNext]
  have hlen : (next args).nodes.length = args.st.nodes.length :=
      (next_node args 0).1
  have hsome : ∀ i : Nat, (next args).nodes[i]!.isSome =
      args.st.nodes[i]!.isSome := by
    intro i
    rcases (next_node args i).2 with h | h <;> rw [h]
    cases args.st.nodes[i]! <;> rfl
  have hok' : ClientOk (next args) ↔ ClientOk args.st := by
    have : (next args).extra.second.params =
        args.st.extra.second.params := by rw [hcp, hEparams]; rfl
    simp only [ClientOk, this, hlen, hsome]
  have hcsend : args.st.extra.second.send.isSome = true →
      (next args).extra.second.send = args.st.extra.second.send :=
        (recvreq_monotone args).2.1
  obtain ⟨hsend, -⟩ :=
      client_queryValid_at args.pcall0 args.crypto args.codec args.st dest _
      q.second hd hqv2
  have hnode : ∀ i : Nat, (next args).nodes[i]! = (args.st.nodes[i]!).map
      (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).node' args.crypto args.codec args.pcall0) args.st
          (restrictedTransition args) i) := by
    intro i; rw [hNext]; exact ap_nextNodes_getElem!   _ _ _ i
  have hother : ∀ (i : Nat) (n : Node), i ≠ dest →
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).node' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args) i n = n := by
    intro i n hi
    have ev : (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).node' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args) i n).first = n.first := by
      rw [child_node_v]; simp only [AbstractLogMultiview.nextNode, hT1,
          hi, ↓reduceIte]
    have ec : (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).node' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args) i n).second = n.second := by
      rw [child_node_c]; simp
          only [AbstractClient.nextNode, hT2, hi, ↓reduceIte]
    exact congrArg₂ (fun a b => ({ first := a, second := b } : Node)) ev ec
  have hdc : ∀ n : Node,
      (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).node' args.crypto args.codec args.pcall0) args.st
          (restrictedTransition args) dest n).second =
      AbstractClient.nextNodeLocal (args.pcall0.second
        (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
        args.crypto (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
        (AbstractClient.proxy (args.pcall0.second
          (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
          args.crypto (AbstractProtocol2OptionalBroadcast.state2 args.st))
        (AbstractProtocol2OptionalBroadcast.transition2 args.codec
          (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
              (Nonce := Nonce)).ctx0
          args.st (restrictedTransition args)) n.second := by
    intro n
    rw [child_node_c]; simp only [AbstractClient.nextNode, hT2, ↓reduceIte]
  have hNodes : NodesInvar (next args) := by
    intro id hid
    obtain ⟨hl, hs⟩ := hid
    rw [hlen] at hl
    rw [hsome] at hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have old := h1 id
    simp only [NodeInvarAt, hn, Option.get!_some] at old
    have old := old ⟨hl, rfl⟩
    obtain ⟨o1, o2, o3, o5⟩ := old
    rw [hnode, hn, Option.map_some, Option.get!_some]
    have hkeep : n.second.sendresp.isSome = true →
        (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).node' args.crypto args.codec args.pcall0) args.st
          (restrictedTransition args) id n).second.sendresp =
          n.second.sendresp := by
      intro h; rw [child_node_c]; exact (client_nextNode_mono _ _ _ _ _ _ _).1 h
    have o2' : ClientOk (next args) ∧ n.second.sendresp.isSome = true →
        (next args).extra.second.send.isSome = true ∧
        n.second.sendresp.get! = some (next args).extra.second.send.get! := by
      rintro ⟨hco', hsr⟩
      obtain ⟨e1, e2⟩ := o2 ⟨hok'.1 hco', hsr⟩
      rw [hcsend e1]; exact ⟨e1, e2⟩
    by_cases hid : id = dest
    · subst hid
      have p3 :
          (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
              (Nonce := Nonce)).node' args.crypto args.codec args.pcall0)
              args.st
              (restrictedTransition args) id n).first.committed = true →
          (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
              (Nonce := Nonce)).node' args.crypto args.codec args.pcall0)
              args.st (restrictedTransition args) id n).second.sendresp.isSome =
            true := by
        intro hc1
        by_cases hsr : n.second.sendresp.isSome = true
        · rw [hkeep hsr]; exact hsr
        by_cases hold : n.first.committed = true
        · exact absurd (o3 hold) hsr
        rw [child_node_v] at hc1
        simp only [AbstractLogMultiview.nextNode, hT1, ↓reduceIte, hold,
          Bool.false_or, decide_eq_true_eq] at hc1
        have hsr' : args.st.nodes[id]!.get!.second.sendresp.isNone = true := by
          rw [hn]; simpa using hsr
        have hold' : ¬ (args.st.nodes[id]!.get!.first.committed = true) := by
          rw [hn]; exact hold
        have := commit_receive_answers_aux args id h3 hd hsr' hold' (by
          dsimp only
          rw [hT1]
          rcases l1 with _ | _ | _
          · exact hc1.elim
          · exact hc1.elim
          · exact ⟨rfl, hc1⟩)
        obtain ⟨-, -, hh⟩ := this
        rw [hnode, hn, Option.map_some, Option.get!_some] at hh
        exact hh
      have p5 : (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).node' args.crypto args.codec args.pcall0) args.st
          (restrictedTransition args) id n).second.recvreq.isSome = true →
          (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
              (Nonce := Nonce)).node' args.crypto args.codec args.pcall0)
              args.st (restrictedTransition args) id n).first.vcproof.isSome =
            true := by
        intro hrq
        by_cases hvc : n.first.vcproof.isSome = true
        · rw [child_node_v]
          simp only [AbstractLogMultiview.nextNode, hT1, ↓reduceIte, hvc]
        have hrn : ¬ n.second.recvreq.isSome = true := fun h => hvc (o5 h)
        rw [hdc] at hrq
        rcases client_nextNodeLocal_cases (args.pcall0.second
          (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
          args.crypto (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
          (AbstractClient.proxy (args.pcall0.second
            (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
            args.crypto (AbstractProtocol2OptionalBroadcast.state2 args.st))
          (AbstractProtocol2OptionalBroadcast.transition2 args.codec
            (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
                (Nonce := Nonce)).ctx0
            args.st (restrictedTransition args)) n.second with
          he
              | ⟨d', c', l', msg, sigs, hb', hrro, hev, he⟩ | ⟨d', c', o, hb', -, -, -, he⟩
        · rw [he] at hrq; exact absurd hrq hrn
        · rw [hT2] at hb' hev hrro
          simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
          obtain ⟨rfl, -, rfl⟩ := hb'
          rcases
              hrel with ⟨-, -, rfl⟩ | ⟨t, rfl, -, rfl⟩ | ⟨cr, s, m, p, rfl, hm⟩
          · simp [EnumeratedNetwork.transitionEvent] at hev
          · simp [EnumeratedNetwork.transitionEvent] at hev
          rcases hm with ⟨-, -, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, rfl⟩
          · simp [EnumeratedNetwork.transitionEvent] at hev
          · rw [transitionEvent_local _ _ id _ trctx] at hrro
            have hrro' : AbstractClient.RequestReceiveOk
                (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
                (args.pcall0.second
                    (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
                (AbstractClient.proxy (args.pcall0.second
                  (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
                  args.crypto
                    (AbstractProtocol2OptionalBroadcast.state2 args.st)) id
                (EnumeratedNetwork.transitionEvent args.crypto
                    (.local_ id trctx (.message cr s m p)))
                args.st.nodes[id]!.get!.second := by
                  rw [hn, Option.get!_some]; exact hrro
            have hres := hsend.1.2 hrro'
            rw [child_node_v]
            simp only [AbstractLogMultiview.nextNode, hT1, ↓reduceIte, hvc,
                Bool.false_eq_true]
            simp only [BroadcastImplementation.context,
              BroadcastImplementation.viewContext,
              BroadcastImplementation.preprepareInterrupt, hres, ↓reduceIte,
                Option.isSome_some]
            simp
          · simp [EnumeratedNetwork.transitionEvent] at hev
        · rw [he] at hrq; exact absurd hrq hrn
      refine ⟨?_, ?_, p3, p5⟩ <;> rw [hdc] <;>
      rcases client_nextNodeLocal_cases (args.pcall0.second
          (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
          args.crypto (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
          (AbstractClient.proxy (args.pcall0.second
            (AbstractProtocol2OptionalBroadcast.codec2 args.codec))
            args.crypto (AbstractProtocol2OptionalBroadcast.state2 args.st))
          (AbstractProtocol2OptionalBroadcast.transition2 args.codec
            (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
                (Nonce := Nonce)).ctx0
            args.st (restrictedTransition args)) n.second with
          he
              | ⟨d', c', l', msg, sigs, -, -, -, he⟩ | ⟨d', c', o, hb', -, -, hio, he⟩ <;> rw [he]
      · exact o1
      · exact o1
      · rw [hT2] at hb'
        simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
        obtain ⟨-, rfl, -⟩ := hb'
        simp only [BroadcastImplementation.context,
          BroadcastImplementation.clientContext,
          BroadcastImplementation.clientInterrupt] at hio
        split_ifs at hio with hcm
        · cases hio
          intro _
          simp only [Bool.and_eq_true] at hcm
          simpa using hcm.2
        · split at hio <;> cases hio
      · exact o2'
      · exact o2'
      · rw [hT2] at hb'
        simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
        obtain ⟨-, rfl, -⟩ := hb'
        simp only [BroadcastImplementation.context,
          BroadcastImplementation.clientContext,
          BroadcastImplementation.clientInterrupt] at hio
        split_ifs at hio with hcm
        · cases hio
          rintro ⟨hco', -⟩
          have hco := hok'.1 hco'
          simp only [Bool.and_eq_true] at hcm
          obtain ⟨e1, e2⟩ :=
            response_is_clientValue args.pcall0 args.crypto args.codec
            args.st id _ q _ h2 hco hd hqv1 hqv2 rfl hcm
          rw [hcsend e1]
          refine ⟨e1, ?_⟩
          simpa using e2
        · split at hio <;> cases hio
    · rw [hother _ _ hid]
      refine ⟨o1, o2', o3, o5⟩
  exact hNodes

theorem local_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : NodesInvar args.st) (h2 : UnsealInvar args.pcall0 args.codec args.st)
    (h3 : ProofBuilder.QueryValidity args.crypto args.codec
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).Qyp args.crypto args.codec args.pcall0)
      args.st args.tr.base args.qy)
    (dest : Nat) (trctx : BroadcastAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest trctx l)
    (hd : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    NodesInvar (next args) ∧
    UnsealInvar args.pcall0 args.codec (next args) ∧
    interpretExtra args.codec (next args) = AbstractBroadcast.nextBase
        ((interpretPrivateCall args.pcall0) args.codec) args.crypto args.codec
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st)
        ({ base := args.tr.base,
           abs := interpretTransition args.pcall0 args.cparams args.crypto
             args.codec args.st args.tr args.qy } : AbstractBroadcast.Transition
               (Private P1 P2) Nonce) := by
  exact ⟨local_step_nodes args h1 h2 h3 dest trctx l hb hd,
    local_step_unseal args h2 h3 dest trctx l hb hd,
    local_step_extra args h1 h2 h3 dest trctx l hb hd⟩

theorem local_halves {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (trctx : BroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest trctx l) :
    ∃ c1 c2 l1 l2, (AbstractProtocol2OptionalBroadcast.transition1 args.codec
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).ctx0
        args.st (restrictedTransition args)).base = .local_ dest c1 l1 ∧
      (AbstractProtocol2OptionalBroadcast.transition2 args.codec
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).ctx0
        args.st (restrictedTransition args)).base = .local_ dest c2 l2 := by
  obtain ⟨c, hc⟩ : ∃ c, (restrictedTransition args).base =
      .local_ dest c l := by
    simp only [restrictedTransition, ProofBuilder.restrictTransition, hb]
    exact ⟨_, rfl⟩
  obtain ⟨c', hw⟩ : ∃ c', AbstractProtocol2OptionalBroadcast.wrapTransition
      (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).ctx0 args.st
      (restrictedTransition args).base = .local_ dest c' l := by
    rw [hc]; unfold AbstractProtocol2OptionalBroadcast.wrapTransition
    dsimp only
    split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨l1, l2, h1, h2, -⟩ := lockstep_labels args.codec dest c' l
  refine ⟨c'.first, c'.second, l1, l2, ?_, ?_⟩
  · simp only [AbstractProtocol2OptionalBroadcast.transition1]; rw [hw, h1]
  · simp only [AbstractProtocol2OptionalBroadcast.transition2]; rw [hw, h2]

theorem next_byz {M1 M2 P1 P2 Nonce : Type} (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (trctx : BroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest trctx l)
    (hd :
        ¬ (dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)) :
    next args = args.st := by
  obtain ⟨c1, c2, l1, l2, hT1, hT2⟩ := local_halves args dest trctx l hb
  rw [next_local args _ _ _ hb]
  have hx :
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).extra' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args) =
      args.st.extra := by
    have ev : (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).extra' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args)).first = args.st.extra.first := by
      rw [child_extra_v]
      have hd1 : ¬ (dest <
          (AbstractProtocol2OptionalBroadcast.state1 args.st).nodes.length ∧
          (AbstractProtocol2OptionalBroadcast.state1
              args.st).nodes[dest]!.isSome = true) := by
        simp only [AbstractProtocol2OptionalBroadcast.state1,
          AbstractProtocol2OptionalBroadcast.nodes1_length,
          AbstractProtocol2OptionalBroadcast.nodes1_getElem!, Option.isSome_map]
        exact hd
      simp only [AbstractLogMultiview.nextBase_old, hT1, hd1,
          not_false_eq_true, ↓reduceIte]
      rfl
    have ec : (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)).extra' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args)).second = args.st.extra.second := by
      rw [child_extra_c]
      have hd2 : ¬ (dest <
          (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes.length ∧
          (AbstractProtocol2OptionalBroadcast.state2
              args.st).nodes[dest]!.isSome = true) := by
        simp only [AbstractProtocol2OptionalBroadcast.state2,
          AbstractProtocol2OptionalBroadcast.nodes2_length,
          AbstractProtocol2OptionalBroadcast.nodes2_getElem!, Option.isSome_map]
        exact hd
      simp only [AbstractClient.nextBase_old, hT2, hd2,
          not_false_eq_true, ↓reduceIte]
      rfl
    exact congrArg₂
        (fun a b => ({ first := a, second := b } : ExtraState P1 P2)) ev ec
  have hn : ProofBuilder.nextNodes
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).node' args.crypto args.codec args.pcall0)
      args.st (restrictedTransition args) = args.st.nodes := by
    apply List.ext_getElem (ProofBuilder.nextNodes_spec _ _ _)
    intro i h1 h2
    have := ap_nextNodes_getElem!
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).node' args.crypto args.codec args.pcall0)
      args.st (restrictedTransition args) i
    rw [getElem!_pos _ i h1, getElem!_pos _ i h2] at this
    rw [this]
    by_cases hi : i = dest
    · subst hi
      have : args.st.nodes[i] = none := by
        cases h : args.st.nodes[i] with
        | none => rfl
        | some _ => exact absurd ⟨h2, by rw [getElem!_pos _ i h2, h]; rfl⟩ hd
      rw [this]; rfl
    · cases h : args.st.nodes[i] with
      | none => rfl
      | some n =>
        simp only [Option.map_some, Option.some.injEq]
        have ev :
            (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
                (Nonce := Nonce)).node' args.crypto args.codec args.pcall0)
                args.st
            (restrictedTransition args) i n).first = n.first := by
          rw [child_node_v]; simp only [AbstractLogMultiview.nextNode, hT1,
              hi, ↓reduceIte]
        have ec :
            (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
                (Nonce := Nonce)).node' args.crypto args.codec args.pcall0)
                args.st
            (restrictedTransition args) i n).second = n.second := by
          rw [child_node_c]; simp
              only [AbstractClient.nextNode, hT2, hi, ↓reduceIte]
        exact congrArg₂ (fun a b => ({ first := a, second := b } : Node)) ev ec
  rw [hx, hn]

theorem invar_transfer {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st st' : State P1 P2)
    (hn : st'.nodes = st.nodes) (hc : st'.extra.second = st.extra.second)
    (hr : st'.extra.first.reqs = st.extra.first.reqs)
    (hp : st'.extra.first.proofs = st.extra.first.proofs)
    (h1 : NodesInvar st) (h2 : UnsealInvar pcall0 codec st) :
    NodesInvar st' ∧ UnsealInvar pcall0 codec st' := by
  have hco : ClientOk st' ↔ ClientOk st := by simp only [ClientOk, hn, hc]
  obtain ⟨u1, u2, u3, u4⟩ := h2
  refine ⟨fun id => ?_, fun id => ?_, fun id => ?_, fun r => ?_, fun q => ?_⟩
  · have := h1 id
    simp only [NodeInvarAt, hn, hc, hco] at this ⊢
    exact this
  · have := u1 id
    simp only [NodeUnsealAt, hn, hc] at this ⊢
    exact this
  · have := u2 id
    simp only [NodeRequestAt, hn, hc] at this ⊢
    exact this
  · have := u3 r
    simp only [ExtraReqsAt, hr, hc] at this ⊢
    exact this
  · have := u4 q
    simp only [ExtraProofsAt, hp, hc] at this ⊢
    exact this

theorem global_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : NodesInvar args.st) (h2 : UnsealInvar args.pcall0 args.codec args.st)
    (g : EnumeratedNetwork.GlobalTransition) (hb : args.tr.base = .global g) :
    NodesInvar (next args) ∧ UnsealInvar args.pcall0 args.codec (next args) ∧
    interpretExtra args.codec (next args) = AbstractBroadcast.nextBase
        ((interpretPrivateCall args.pcall0) args.codec) args.crypto args.codec
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st)
        ({ base := args.tr.base,
           abs := interpretTransition args.pcall0 args.cparams args.crypto
             args.codec args.st args.tr args.qy } : AbstractBroadcast.Transition
               (Private P1 P2) Nonce) := by
  have hR : (restrictedTransition args).base = .global g := by
    simp [restrictedTransition, ProofBuilder.restrictTransition, hb]
  have hT1 : (AbstractProtocol2OptionalBroadcast.transition1 args.codec
      (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).ctx0
      args.st (restrictedTransition args)).base = .global g := by
    simp only [AbstractProtocol2OptionalBroadcast.transition1]; rw [hR]; rfl
  have hT2 : (AbstractProtocol2OptionalBroadcast.transition2 args.codec
      (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).ctx0
      args.st (restrictedTransition args)).base = .global g := by
    simp only [AbstractProtocol2OptionalBroadcast.transition2]; rw [hR]; rfl
  have hXc : (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
      (Nonce := Nonce)).extra' args.crypto args.codec args.pcall0) args.st
      (restrictedTransition args)).second = args.st.extra.second := by
    rw [child_extra_c]; simp only [AbstractClient.nextBase_old, hT2]; rfl
  have hXv : (((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
      (Nonce := Nonce)).extra' args.crypto args.codec args.pcall0) args.st
      (restrictedTransition args)).first = AbstractLogMultiview.nextExtra
        (args.pcall0.first
        (AbstractProtocol2OptionalBroadcast.codec1 args.codec)) args.crypto
        (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
        (AbstractProtocol2OptionalBroadcast.state1 args.st)
        (AbstractProtocol2OptionalBroadcast.transition1 args.codec
          (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
              (Nonce := Nonce)).ctx0
          args.st (restrictedTransition args)) := by
    rw [child_extra_v]; simp only [AbstractLogMultiview.nextBase_old, hT1]
  have hE : ∀ X : ExtraState P1 P2, X.second = args.st.extra.second →
        X.first = AbstractLogMultiview.nextExtra (args.pcall0.first
        (AbstractProtocol2OptionalBroadcast.codec1 args.codec)) args.crypto
        (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
        (AbstractProtocol2OptionalBroadcast.state1 args.st)
        (AbstractProtocol2OptionalBroadcast.transition1 args.codec
          (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
              (Nonce := Nonce)).ctx0
          args.st (restrictedTransition args)) →
      X.first.reqs = args.st.extra.first.reqs ∧
      X.first.proofs = args.st.extra.first.proofs := by
    intro X _ hv
    rw [hv]
    simp only [AbstractLogMultiview.nextExtra]
    rw [hT1]
    simp only [AbstractProtocol2OptionalBroadcast.state1]
    exact ⟨trivial, trivial⟩
  have hA : AbstractBroadcast.nextBase
        ((interpretPrivateCall args.pcall0) args.codec) args.crypto args.codec
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st)
        ({ base := args.tr.base,
           abs := interpretTransition args.pcall0 args.cparams args.crypto
             args.codec args.st args.tr args.qy } : AbstractBroadcast.Transition
               (Private P1 P2) Nonce) =
      if g = .noop then interpretExtra args.codec args.st
      else
                         { interpretExtra args.codec
                            args.st with priv := interpretPrivate
                                          (next args) } := by
    simp only [AbstractBroadcast.nextBase, hb]
    cases g <;> rfl
  have hfin : ∀ st' : State P1 P2, next args = st' → st'.nodes = args.st.nodes →
      st'.extra =
        ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).extra' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args) →
      g ≠ .noop →
      NodesInvar (next args) ∧
      UnsealInvar args.pcall0 args.codec (next args) ∧
      interpretExtra args.codec (next args) = AbstractBroadcast.nextBase
          ((interpretPrivateCall args.pcall0) args.codec) args.crypto args.codec
          (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st)
          ({ base := args.tr.base,
             abs := interpretTransition args.pcall0 args.cparams args.crypto
               args.codec args.st
               args.tr args.qy } : AbstractBroadcast.Transition
                 (Private P1 P2) Nonce) := by
    intro st' hst' hn hx hg
    have hc : st'.extra.second = args.st.extra.second := by rw [hx, hXc]
    obtain ⟨er, ep⟩ := hE st'.extra hc (by rw [hx, hXv])
    obtain ⟨i1, i2⟩ :=
        invar_transfer args.pcall0 args.codec args.st st' hn hc er ep h1 h2
    rw [hA, ite_eq_right_of_eq_false _ _ (eq_false hg), hst']
    refine ⟨i1, i2, ?_⟩
    simp only [interpretExtra, hc]
  cases g with
  | noop =>
    have : next args = args.st := by
      simp only [next, ProofBuilder.next]
      rw [hR]
      simp
    rw [this, hA]
    exact ⟨h1, h2, rfl⟩
  | stabilize =>
    refine hfin _ rfl ?_ ?_ (by simp)
    · simp only [next, ProofBuilder.next]; rw [hR]; simp
    · simp only [next, ProofBuilder.next]; rw [hR]; simp
  | tick =>
    by_cases htk :
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).Tickp args.st
    · refine hfin _ rfl ?_ ?_ (by simp)
      · simp only [next, ProofBuilder.next]; rw [hR]; simp [htk]
      · simp only [next, ProofBuilder.next]; rw [hR]; simp [htk]
    · have : next args = args.st := by
        simp only [next, ProofBuilder.next]
        rw [hR]
        simp [htk]
      rw [hA, ite_eq_right_of_eq_false _ _ (eq_false (by simp)), this]
      exact ⟨h1, h2, rfl⟩

theorem transition_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : NodesInvar args.st) (h2 : UnsealInvar args.pcall0 args.codec args.st)
    (h3 : ProofBuilder.QueryValidity args.crypto args.codec
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).Qyp args.crypto args.codec args.pcall0)
      args.st args.tr.base args.qy) :
    NodesInvar (next args) ∧
    UnsealInvar args.pcall0 args.codec (next args) ∧
    interpretExtra args.codec (next args) = AbstractBroadcast.nextBase
        ((interpretPrivateCall args.pcall0) args.codec) args.crypto args.codec
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st)
        ({ base := args.tr.base,
           abs := interpretTransition args.pcall0 args.cparams args.crypto
             args.codec args.st args.tr args.qy } : AbstractBroadcast.Transition
               (Private P1 P2) Nonce) := by
  obtain ⟨g, hb⟩ | ⟨dest, trctx, l, hb⟩ :
      (∃ g, args.tr.base = .global g) ∨
                    (∃ d c l, args.tr.base = .local_ d c l) := by
    cases args.tr.base <;> simp
  · exact global_step args h1 h2 g hb
  · by_cases hd : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · exact local_step args h1 h2 h3 dest trctx l hb hd
    · rw [next_byz args dest trctx l hb hd]
      refine ⟨h1, h2, ?_⟩
      have hdA : ¬ (dest <
          (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
          interpretNode args.st).nodes.length ∧
            (ProofBuilder.semiInterpretStateExtra args.codec
          interpretExtra interpretNode args.st).nodes[dest]!.isSome =
            true) := by
        simp only [ProofBuilder.semiInterpretStateExtra,
                   ProofBuilder.semiInterpretNodes_spec,
          semiInterpretNodes_getElem!, Option.isSome_map]
        exact hd
      simp only [AbstractBroadcast.nextBase, hb, ifHonest_eq_ite_get!,
          hdA, ↓reduceIte]
      rfl

theorem terminateOk_agree {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (id : NodeID) (evt : Event) (h1 : NodesInvar st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let pcall := applyCodec pcall0 codec
    let apcall := interpretPrivateCall pcall0
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    let asp := AbstractBroadcast.proxy (apcall codec) crypto ast
    let st2 := AbstractClient.proxy pcall.second crypto
      (AbstractProtocol2OptionalBroadcast.state2 st)
    (AbstractBroadcast.TerminateOk codec (apcall codec) asp id evt ↔
      AbstractClient.TerminateOk
        (AbstractProtocol2OptionalBroadcast.codec2 codec) pcall.second st2 id
        evt) ∧
    (match evt with
     | .message msg sigs =>
       AbstractBroadcast.TerminateOk codec (apcall codec) asp id evt →
         (apcall codec).recv asp.extra.priv id msg sigs =
           pcall.second.response st.extra.second.priv id msg sigs
     | _ => True) :=
  terminateOk_agree_aux pcall0 crypto codec st id evt h1 h2

theorem unseal_bridge (qy qy' : Query)
    (h : AbstractClient.CheckReceivedMessageEquivalence
      qy.second.checkReceivedMessage
      qy'.second.checkReceivedMessage) : AbstractLogMultiview.UnsealEquivalent
      (BroadcastImplementation.preprepareUnseal qy.second.checkReceivedMessage)
      (BroadcastImplementation.preprepareUnseal
          qy'.second.checkReceivedMessage) := by
  intro pf
  simp only [AbstractLogMultiview.UnsealEquivalentAt,
    BroadcastImplementation.preprepareUnseal, h pf]

theorem commit_receive_answers {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h1 : ProofBuilder.QueryValidity args.crypto args.codec
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).Qyp args.crypto args.codec args.pcall0)
      args.st args.tr.base args.qy)
    (h2 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (h3 : args.st.nodes[id]!.get!.second.sendresp.isNone = true)
    (h4 : ¬ (args.st.nodes[id]!.get!.first.committed = true))
    (h6 :
      let codec1 := AbstractProtocol2OptionalBroadcast.codec1 args.codec
      let vx1 := childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
        (Nonce := Nonce)
      let tr1 := AbstractProtocol2OptionalBroadcast.transition1 args.codec
        vx1.ctx0 args.st (restrictedTransition args)
      match tr1.base with
      | .local_ dest ctx (.message _ _ _ _) =>
        dest = id ∧
        AbstractLogMultiview.CommitReceiveTransitionOk codec1
          (args.pcall0.first codec1)
          args.st.extra.first id (EnumeratedNetwork.transitionEvent args.crypto tr1.base)
            ctx.unseal_
      | _ => False) :
    (next args).nodes.length = args.st.nodes.length ∧
    (next args).nodes[id]!.isSome = true ∧
    (next args).nodes[id]!.get!.second.sendresp.isSome = true :=
  commit_receive_answers_aux args id h1 h2 h3 h4 h6

theorem nodesNotStarted_getElem! (nodes : List (Option Node)) (i : Nat)
    (hi : i < nodes.length) : (nodesNotStarted nodes)[i]! =
      ((nodes[i]!).isSome && (nodes[i]!).get!.second.recvreq.isNone) := by
  rw [getElem!_pos _ i (by simpa [nodesNotStarted] using hi),
      getElem!_pos nodes i hi]
  simp [nodesNotStarted]

theorem allNodesStarted_recvreq (nodes : List (Option Node))
    (h : AllNodesStarted nodes)
    (i : Nat) (n : Node) (hi : i < nodes.length) (hn : nodes[i]! = some n) :
    n.second.recvreq.isSome = true := by
  have hl : (nodesNotStarted nodes).length =
      nodes.length := by simp [nodesNotStarted]
  have :=
      find_at! (nodesNotStarted nodes) i (by unfold AllNodesStarted at h; omega)
  rw [nodesNotStarted_getElem! nodes i hi, hn] at this
  simpa using this

theorem child_task_unfair {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (cparams : List (Option BroadcastImplementation.Parameters2))
    (st : State P1 P2) (tr : Transition P1 P2 Nonce) (qy : Option Query)
    (id : NodeID)
    (h1 : NodesInvar st) (h3 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (h5 : st.stable = true)
    (h6 : st.extra.second.send.isSome = true)
    (h7 : st.extra.second.recv.isNone = true)
    (h8 : AllNodesStarted st.nodes)
    (h9 : id = SeqUtil.find (remainingResponsePartition st.nodes))
    (h10 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h11 : st.nodes[id]!.get!.second.sendresp.isNone = true)
    (h12 :
      let args : NextArgs M1 M2 P1 P2 Nonce :=
        { crypto := crypto, cparams := cparams, codec := codec, pcall0 :=
            pcall0, st := st,
          tr := tr, qy := qy }
      SeqUtil.find (remainingResponsePartition (next args).nodes) = id) :
    let spec1 := AbstractLogMultiview.spec (Private := P1) (Message := M1)
      (Nonce := Nonce)
    let spec2 :=
      AbstractClient.spec (PrivParams := ClientImplementation.PrivateParameters)
      (Private := P2) (Message := M2) (Nonce := Nonce)
    let ctx0 : Context := { first := spec1.ctx0, second := spec2.ctx0 }
    let brtr :=
      ProofBuilder.restrictTransition BroadcastImplementation.context crypto
      codec ctx0 qy tr.base
    let rtr : AbstractNetwork.Transition Context Nonce
      (ExtraTransition P1 P2) := { base := brtr, abs := tr.abs }
    let codec1 := AbstractProtocol2OptionalBroadcast.codec1 codec
    ¬ AbstractLogMultiview.FairHelper (pcall0.first codec1) crypto codec1
      (AbstractLogMultiview.Task.terminationF id)
      (AbstractProtocol2OptionalBroadcast.state1 st)
      (AbstractProtocol2OptionalBroadcast.transition1 codec ctx0 st rtr) := by
  let args : NextArgs M1 M2 P1 P2 Nonce :=
    { crypto := crypto, cparams := cparams, codec := codec, pcall0 :=
        pcall0, st := st,
      tr := tr, qy := qy }
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h10.2
  have hni := h1 id
  simp only [NodeInvarAt, hn, Option.get!_some] at hni
  have hni := hni ⟨h10.1, rfl⟩
  have hsr : n.second.sendresp.isNone = true := by rw [hn] at h11; exact h11
  have hcc : ¬ (n.first.committed = true) := by
    intro hc
    have := hni.2.2.1 hc
    rw [Option.isNone_iff_eq_none] at hsr
    rw [hsr] at this; simp at this
  have hcc' :
      ¬ (st.nodes[id]!.get!.first.committed = true) := by rw [hn]; exact hcc
  intro spec1 spec2 ctx0 brtr rtr codec1 hfair
  have htr1 : AbstractProtocol2OptionalBroadcast.transition1 codec ctx0 st rtr =
      AbstractProtocol2OptionalBroadcast.transition1 args.codec
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args) := rfl
  rw [htr1] at hfair
  have hst1 : AbstractProtocol2OptionalBroadcast.state1 st =
      AbstractProtocol2OptionalBroadcast.state1 args.st := rfl
  rw [hst1] at hfair
  have hTE : AbstractLogMultiview.TerminationEnabled
      (AbstractProtocol2OptionalBroadcast.state1 args.st)
      (AbstractLogMultiview.Task.terminationF id) := by
    simp only [AbstractLogMultiview.terminationEnabled_old,
        AbstractProtocol2OptionalBroadcast.state1]
    refine ⟨by simpa using h10.1, ?_, ?_, ?_, h5⟩
    · rw [AbstractProtocol2OptionalBroadcast.nodes1_getElem!, hn]; rfl
    · rw [AbstractProtocol2OptionalBroadcast.nodes1_getElem!, hn]; exact hcc
    · rw [AbstractLogMultiview.allNodesStarted_iff]
      rintro i ⟨hi, hs⟩
      rw [AbstractProtocol2OptionalBroadcast.nodes1_length] at hi
      rw [AbstractProtocol2OptionalBroadcast.nodes1_getElem!, Option.isSome_map]
          at hs
      rw [AbstractProtocol2OptionalBroadcast.nodes1_getElem!]
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hs
      rw [hm]
      have hm' : st.nodes[i]! = some m := hm
      have := h1 i
      simp only [NodeInvarAt, hm', Option.get!_some] at this
      exact (this ⟨hi, rfl⟩).2.2.2
          (allNodesStarted_recvreq st.nodes h8 i m hi hm')
  have hno :
      ∀ c cr s m p, (AbstractProtocol2OptionalBroadcast.transition1 args.codec
      (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).ctx0 args.st
      (restrictedTransition args)).base = .local_ id c (.message cr s m p) →
      ¬ AbstractLogMultiview.CommitReceiveTransitionOk codec1
        (pcall0.first codec1) st.extra.first id
        (EnumeratedNetwork.transitionEvent crypto (.local_ id c (.message cr s m p)))
          c.unseal_ := by
    intro c cr s m p hT hcr
    have := commit_receive_answers args id h3 h10 h11 hcc' (by
      dsimp only
      rw [hT]
      exact ⟨rfl, hcr⟩)
    obtain ⟨hl, -, hs⟩ := this
    have hlt : SeqUtil.find (remainingResponsePartition (next args).nodes) <
        (remainingResponsePartition (next args).nodes).length := by
      rw [remainingResponsePartition_length, hl, h12]; exact h10.1
    have := find_true! _ hlt
    rw [h12, remainingResponsePartition_getElem!] at this
    obtain ⟨-, n', hn', hn's⟩ := this
    rw [hn'] at hs
    simp [hn's] at hs
  rw [AbstractLogMultiview.fairHelper_old] at hfair
  generalize hT : (AbstractProtocol2OptionalBroadcast.transition1 args.codec
      (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).ctx0 args.st
      (restrictedTransition args)).base = b at hfair hno
  rcases b with ⟨g⟩ | ⟨d, c, l'⟩
  · exact hfair ⟨hTE, trivial⟩
  by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome = true
  · obtain ⟨ctx, l, hw, rfl, hl'⟩ := lockstep1_local _ _ _ _ _ hT
    obtain ⟨c', hr, hcc2⟩ := wrapTransition_local _ _ _ _ _ _ hw
    have hcc2 := hcc2 hd
    subst hcc2
    obtain ⟨trctx, hb, hctx⟩ := restrictTransition_local _ _ _ _ _ _ _ _ _ hr
    obtain ⟨q, hq, hqv1, hqv2⟩ := queryValidity_local args h3 _ _ _ hb hd
    have hctx := hctx q hq
    rw [hb] at hctx
    subst hctx
    obtain ⟨-, -, -, hout⟩ :=
        client_queryValid_at pcall0 crypto codec st d _ q.second hd hqv2
    have hc := hfair ⟨hTE, fun _ => by
      show (q.second.outstandingRequest ()).isSome = true
      rw [hout]
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hd.2
      rw [hm]
      exact allNodesStarted_recvreq st.nodes h8 d m hd.1 hm⟩
    rcases l' with _ | _ | ⟨cr, s, m, p⟩
    · exact hc
    · exact hc
    · obtain ⟨rfl, -, hcr⟩ := hc
      exact hno _ cr s m p rfl hcr
  · have hc := hfair ⟨hTE, fun hd' => absurd ⟨by
        have := hd'.1
        simp only [AbstractProtocol2OptionalBroadcast.state1,
          AbstractProtocol2OptionalBroadcast.nodes1_length] at this
        exact this, by
        have := hd'.2
        simp only [AbstractProtocol2OptionalBroadcast.state1] at this
        rw [AbstractProtocol2OptionalBroadcast.nodes1_getElem!,
            Option.isSome_map] at this
        exact this⟩ hd⟩
    rcases l' with _ | _ | ⟨cr, s, m, p⟩
    · exact hc
    · exact hc
    · obtain ⟨rfl, -⟩ := hc
      exact hd h10

noncomputable def Traverses {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (aparams : List (Option BroadcastImplementation.ImplParameters)) : Prop :=
  let spec1 := AbstractLogMultiview.spec (Private := P1) (Message := M1)
    (Nonce := Nonce)
  let spec2 := AbstractClient.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)
  let cparams := ProofBuilder.mapParams BroadcastImplementation.pp aparams

  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall0 aparams crypto)
    BroadcastImplementation.context BroadcastImplementation.interface
      cparams aparams
    (AbstractProtocol2OptionalBroadcast.spec spec1 spec2) pcall0
    (AbstractBroadcast.spec
        (PrivParams := BroadcastImplementation.PrivateParameters))
      (interpretPrivateCall pcall0)
    (AbstractProtocol2Sum.contextStep spec1 spec2
      AbstractLogMultiview.contextStep none)
    none

theorem child_context_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h2 : UnsealInvar args.pcall0 args.codec args.st)
    (h3 : ProofBuilder.QueryValidity args.crypto args.codec
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).Qyp args.crypto args.codec args.pcall0)
      args.st args.tr.base args.qy) :
    AbstractLogMultiview.HonestContextStep
      (AbstractProtocol2OptionalBroadcast.state1 args.st)
      (AbstractProtocol2OptionalBroadcast.transition1 args.codec
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)) := by
  unfold AbstractLogMultiview.HonestContextStep AbstractLogMultiview.ContextStep
  rcases hT : (AbstractProtocol2OptionalBroadcast.transition1 args.codec
      (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).ctx0 args.st
      (restrictedTransition args)).base with ⟨g⟩ | ⟨d, c, l'⟩
  · trivial
  intro hnode
  have hd : d < args.st.nodes.length ∧ args.st.nodes[d]!.isSome = true := by
    obtain ⟨a, b⟩ := honestNode_iff_guard.1 hnode
    simp only [AbstractProtocol2OptionalBroadcast.state1,
      AbstractProtocol2OptionalBroadcast.nodes1_length,
      AbstractProtocol2OptionalBroadcast.nodes1_getElem!,
      Option.isSome_map] at a b
    exact ⟨a, b⟩
  obtain ⟨ctx, l, hw, rfl, -⟩ := lockstep1_local _ _ _ _ _ hT
  obtain ⟨c', hr, hcc2⟩ := wrapTransition_local _ _ _ _ _ _ hw
  have hcc2 := hcc2 hd
  subst hcc2
  obtain ⟨trctx, hb, hctx⟩ := restrictTransition_local _ _ _ _ _ _ _ _ _ hr
  obtain ⟨q, hq, -, hqv2⟩ := queryValidity_local args h3 _ _ _ hb hd
  have hctx := hctx q hq
  rw [hb] at hctx
  subst hctx
  obtain ⟨hVN, hVE, hVR⟩ := contextValid_at args.pcall0 args.crypto args.codec
    args.st d _ q h2 hd hqv2
  exact ⟨hVN, hVE, valid_interrupt_at args d trctx l hb q hq hd hqv2, hVR⟩

theorem find_mono (p q : Partition.T) (hl : q.length = p.length)
    (h : ∀ i : Nat, q[i]! = true → p[i]! = true) : SeqUtil.find p ≤
      SeqUtil.find q := by
  by_contra hc
  have hq := (SeqUtil.find_spec q).1
  have hp := (SeqUtil.find_spec p).1
  have hlt : SeqUtil.find q < q.length := by omega
  have := h _ (find_true! q hlt)
  rw [find_at! p _ (by omega)] at this
  exact absurd this (by simp)

theorem transition2_message {Nonce M1 M2 P1 P2 : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (ctx0 : Context)
    (st : State P1 P2)
    (rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2))
    (d : Nat) (c : ClientAPI.Context) (l2 : EnumeratedNetwork.LocalTransition Nonce)
    (h : (AbstractProtocol2OptionalBroadcast.transition2 codec ctx0 st
        rtr).base = .local_ d c l2)
    (msg : Runtime.Message) (sigs : List Signature)
    (he : EnumeratedNetwork.transitionEvent crypto (.local_ d c l2) = .message msg sigs) :
    ∃ c', rtr.base = .local_ d c' l2 := by
  simp only [AbstractProtocol2OptionalBroadcast.transition2] at h
  rcases hb : rtr.base with g | ⟨d', c', l⟩
  · rw [hb] at h; simp [AbstractProtocol2OptionalBroadcast.wrapTransition,
      AbstractProtocol2OptionalBroadcast.lockstep2] at h
  rw [hb] at h
  have hw : ∃ c'', AbstractProtocol2OptionalBroadcast.wrapTransition ctx0 st
      (.local_ d' c' l) = .local_ d' c'' l := by
    simp only [AbstractProtocol2OptionalBroadcast.wrapTransition]
    split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨c'', hc''⟩ := hw
  rw [hc''] at h
  rcases l with _ | t | ⟨cr, s, m, p⟩
  · simp only [AbstractProtocol2OptionalBroadcast.lockstep2,
        EnumeratedNetwork.Transition.local_.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    simp [EnumeratedNetwork.transitionEvent] at he
  · simp only [AbstractProtocol2OptionalBroadcast.lockstep2,
        EnumeratedNetwork.Transition.local_.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    simp [EnumeratedNetwork.transitionEvent] at he
  · simp only [AbstractProtocol2OptionalBroadcast.lockstep2] at h
    split at h
    · simp only [EnumeratedNetwork.Transition.local_.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      exact ⟨c', rfl⟩
    · simp only [EnumeratedNetwork.Transition.local_.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      simp [EnumeratedNetwork.transitionEvent] at he
theorem transition2_local {Nonce M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (ctx0 : Context)
    (st : State P1 P2)
    (rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2))
    (d : Nat) (c : ClientAPI.Context) (l2 : EnumeratedNetwork.LocalTransition Nonce)
    (h : (AbstractProtocol2OptionalBroadcast.transition2 codec ctx0 st
        rtr).base = .local_ d c l2) : ∃ c' l, rtr.base = .local_ d c' l := by
  simp only [AbstractProtocol2OptionalBroadcast.transition2] at h
  rcases hb : rtr.base with g | ⟨d', c', l⟩
  · rw [hb] at h; simp [AbstractProtocol2OptionalBroadcast.wrapTransition,
      AbstractProtocol2OptionalBroadcast.lockstep2] at h
  rw [hb] at h
  have hw : ∃ c'', AbstractProtocol2OptionalBroadcast.wrapTransition ctx0 st
      (.local_ d' c' l) = .local_ d' c'' l := by
    simp only [AbstractProtocol2OptionalBroadcast.wrapTransition]
    split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨c'', hc''⟩ := hw
  rw [hc''] at h
  obtain ⟨l1, l2', -, h2, -⟩ := lockstep_labels codec d' c'' l
  rw [h2] at h
  simp only [EnumeratedNetwork.Transition.local_.injEq] at h
  obtain ⟨rfl, -, -⟩ := h
  exact ⟨c', l, rfl⟩

theorem task_step {M1 M2 P1 P2 Nonce : Type} (args : NextArgs M1 M2 P1 P2 Nonce)
    (atask : AbstractBroadcast.Task) (h1 : NodesInvar args.st)
    (h3 : ProofBuilder.QueryValidity args.crypto args.codec
      ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
          (Nonce := Nonce)).Qyp args.crypto args.codec args.pcall0)
      args.st args.tr.base args.qy) :
    AbstractBroadcast.Fair
      ((interpretPrivateCall args.pcall0) args.codec) args.crypto
      args.codec atask
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
          interpretNode args.st)
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy } ∨
    (measure_ args.codec atask (next args)).1 <
      (measure_ args.codec atask args.st).1 ∨
    (¬ ProofBuilder.Fair
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).Tickp
        ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).Fair args.crypto args.codec args.pcall0)
        (measure_ args.codec atask args.st).2 args.st
          (restrictedTransition args) ∧
      (measure_ args.codec atask args.st).1 =
        (measure_ args.codec atask (next args)).1 ∧
      (measure_ args.codec atask args.st).2 =
        (measure_ args.codec atask (next args)).2) := by
  obtain ⟨hl', hsend', hrr⟩ := recvreq_monotone args
  obtain ⟨-, hsr⟩ := sendresp_monotone args
  have hlA : (ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode
      args.st).nodes.length = args.st.nodes.length := by
    simp [ProofBuilder.semiInterpretStateExtra, ProofBuilder.semiInterpretNodes]
  by_cases hpre : args.st.extra.second.send.isSome = true ∧
      args.st.extra.second.recv.isNone = true ∧
      ClientOk args.st ∧ args.st.stable = true
  swap
  · left
    rintro ⟨f1, f2, f3, f4⟩
    exfalso; apply hpre
    refine ⟨f1, ?_, ?_, f4⟩
    · simp
        only [AbstractBroadcast.proxy_old, ProofBuilder.semiInterpretStateExtra,
        interpretExtra] at f2
      simpa using f2
    · simp only [AbstractBroadcast.proxy_old, Bool.and_eq_true,
          decide_eq_true_eq] at f3
      obtain ⟨c1, c2⟩ := f3
      simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
        semiInterpretNodes_getElem!, Option.isSome_map] at c1 c2
      exact ⟨by simpa [ProofBuilder.semiInterpretNodes] using c1, c2⟩
  obtain ⟨hs, hr, hc, hst⟩ := hpre
  have hsend'' := hsend' hs
  have hs' : (next args).extra.second.send.isSome =
      true := by rw [hsend'']; exact hs
  have hlnv := remainingResponsePartition_length args.st.nodes
  have hlnv' := remainingResponsePartition_length (next args).nodes
  have hlns : (nodesNotStarted args.st.nodes).length =
      args.st.nodes.length := by simp [nodesNotStarted]
  have hlns' : (nodesNotStarted (next args).nodes).length =
      args.st.nodes.length := by simp [nodesNotStarted, hl']
  have hnv : ∀ i :
      Nat, (remainingResponsePartition (next args).nodes)[i]! = true →
      (remainingResponsePartition args.st.nodes)[i]! = true := by
    intro i hi
    rw [remainingResponsePartition_getElem!] at hi ⊢
    obtain ⟨hil, n', hn', hsn'⟩ := hi
    rw [hl'] at hil
    obtain ⟨hsome, hkeep⟩ := hsr i hil
    rw [hn'] at hsome
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsome.symm
    refine ⟨hil, n, hn, ?_⟩
    by_contra hne
    have := hkeep
        ⟨by rw [hn]; rfl, by rw [hn, Option.get!_some]; exact
                              Option.isSome_iff_ne_none.mpr hne⟩
    rw [hn', hn, Option.get!_some, Option.get!_some, hsn'] at this
    exact hne this.symm
  have hns : ∀ i : Nat, (nodesNotStarted (next args).nodes)[i]! = true →
      (nodesNotStarted args.st.nodes)[i]! = true := by
    intro i hi
    by_cases hil : i < args.st.nodes.length
    swap
    · rw [getElem!_neg _ i (by rw [hlns']; exact hil)]
          at hi; exact absurd hi (by decide)
    rw [nodesNotStarted_getElem! _ i (by rw [hl']; exact hil)] at hi
    rw [nodesNotStarted_getElem! _ i hil]
    obtain ⟨hsome, hkeep⟩ := hrr i hil
    simp only [Bool.and_eq_true] at hi ⊢
    refine ⟨by rw [← hsome]; exact hi.1, ?_⟩
    by_contra hne
    simp only [Option.isNone_iff_eq_none] at hi hne ⊢
    have :=
        hkeep ⟨by rw [← hsome]; exact hi.1, Option.isSome_iff_ne_none.mpr hne⟩
    rw [hi.2] at this
    exact hne this.symm
  have hfnv := find_mono _ _ (by rw [hlnv, hlnv', hl']) hnv
  have hfns := find_mono _ _ (by rw [hlns, hlns']) hns
  have hfnvle :=
      (SeqUtil.find_spec (remainingResponsePartition (next args).nodes)).1
  have hfnsle := (SeqUtil.find_spec (nodesNotStarted (next args).nodes)).1
  have hfnvle0 :=
      (SeqUtil.find_spec (remainingResponsePartition args.st.nodes)).1
  have hfnsle0 := (SeqUtil.find_spec (nodesNotStarted args.st.nodes)).1
  rw [hlnv'] at hfnvle
  rw [hlnv] at hfnvle0
  rw [hlns'] at hfnsle
  rw [hlns] at hfnsle0
  rw [hl'] at hfnvle
  have hm0 : ∀ s : State P1 P2, s.extra.second.send.isSome = true →
      measure_ args.codec atask s =
        if SeqUtil.find (remainingResponsePartition s.nodes) <
          s.nodes.length then
          (if AllNodesStarted s.nodes then
            (s.nodes.length - SeqUtil.find (remainingResponsePartition s.nodes),
              .extraF (.view (AbstractLogMultiview.Task.terminationF
                (SeqUtil.find (remainingResponsePartition s.nodes)))))
          else
            (s.nodes.length + 1 + s.nodes.length - SeqUtil.find
              (nodesNotStarted s.nodes), .extraF
                (.client (.requestF (SeqUtil.find (nodesNotStarted s.nodes))))))
        else (0, .extraF (.client .responseF)) := by
    intro s hss
    simp only [measure_, hss, ↓reduceIte, remainingResponsePartition_length,
      ← nodesNotStarted_spec]
  rw [hm0 _ hs, hm0 _ hs', hl']
  by_cases hB : SeqUtil.find (remainingResponsePartition args.st.nodes) =
      args.st.nodes.length
  · have hB2 : SeqUtil.find (remainingResponsePartition (next args).nodes) =
        args.st.nodes.length := by (clear * - hB hfnv hfnvle; omega)
    simp only [hB, hB2, lt_irrefl, ↓reduceIte]
    by_cases hf : ProofBuilder.Fair
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).Tickp
        ((childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).Fair args.crypto args.codec args.pcall0)
        (.extraF (.client .responseF)) args.st (restrictedTransition args)
    swap
    · exact Or.inr (Or.inr ⟨hf, by simp, by simp⟩)
    left
    intro _
    simp only [ProofBuilder.Fair, childVertex,
      AbstractProtocol2OptionalBroadcast.spec,
      AbstractProtocol2OptionalBroadcast.Fair, AbstractClient.spec,
        AbstractClient.Fair,
      AbstractClient.FairHelper, AbstractClient.ifHonest_some_eq] at hf
    have hcl : (AbstractProtocol2OptionalBroadcast.state2
        args.st).extra.params.client <
        (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes.length ∧
        (AbstractProtocol2OptionalBroadcast.state2
          args.st).nodes[(AbstractProtocol2OptionalBroadcast.state2
          args.st).extra.params.client]!.isSome = true := by
      simp only [AbstractProtocol2OptionalBroadcast.state2,
        ← AbstractProtocol2OptionalBroadcast.nodes2_spec,
        AbstractProtocol2OptionalBroadcast.nodes2_getElem!, Option.isSome_map]
      exact hc
    have hf' := hf ⟨by
        simp only [AbstractClient.proxy_old, AbstractClient.summarize,
            decide_eq_true_eq]
        exact all_answered_unanimous args.st h1 hc hs hB, hs, hr, by
        simp only [hcl, and_self, ↓reduceIte]⟩
    clear hf
    rcases h2b : (AbstractProtocol2OptionalBroadcast.transition2 args.codec
          { first := AbstractLogMultiview.spec.ctx0, second :=
              ProofBuilder.Sig.ctx0
              (AbstractClient.sig
                (PrivParams := ClientImplementation.PrivateParameters)
                (Codec.Bytes M2 → AbstractClient.PrivateCall P2) P2 M2) }
          args.st (restrictedTransition args)).base with g | ⟨d, c, l2⟩
    · rw [h2b] at hf'; exact hf'.elim
    rw [h2b] at hf'
    simp only at hf'
    rcases he : EnumeratedNetwork.transitionEvent args.crypto
        (.local_ d c l2) with _ | _ | ⟨msg, sigs⟩
    · rw [he] at hf'; exact hf'.elim
    · rw [he] at hf'; exact hf'.elim
    obtain ⟨c', hc'⟩ :=
      transition2_message args.crypto args.codec _ args.st _ d c l2 h2b msg
      sigs he
    obtain ⟨trctx, htr, -⟩ := restrictTransition_local _ _ _ _ _ _ d c' l2 hc'
    have hevt : EnumeratedNetwork.transitionEvent args.crypto (.local_ d trctx l2) =
        .message msg sigs :=
      (transitionEvent_local args.crypto d d trctx c l2).trans he
    rw [he] at hf'
    have hdc : d = args.st.extra.second.params.client := hf'.2.1
    have hdv : d < args.st.nodes.length ∧ args.st.nodes[d]!.isSome =
        true := by rw [hdc]; exact hc
    have hag := (terminateOk_agree args.pcall0 args.crypto args.codec args.st d
      (.message msg sigs) h1 hdv).1
    simp only [htr]
    rcases l2 with _ | _ | ⟨cr, s, m, p⟩
    · simp [EnumeratedNetwork.transitionEvent] at hevt
    · simp [EnumeratedNetwork.transitionEvent] at hevt
    · simp only
      rw [hevt]
      exact ⟨hdc, hag.2 hf'⟩
  have hB' : SeqUtil.find (remainingResponsePartition args.st.nodes) <
      args.st.nodes.length := by (clear * - hB hfnvle0; omega)
  simp only [hB', ↓reduceIte]
  have hid := find_true! _ (by rw [hlnv]; exact hB')
  rw [remainingResponsePartition_getElem!] at hid
  obtain ⟨-, nid, hnid, hnidr⟩ := hid
  by_cases hC : AllNodesStarted args.st.nodes
  · have hC' : AllNodesStarted (next args).nodes := by
      unfold AllNodesStarted at hC ⊢
      rw [hlns] at hC
      rw [hlns']
      (clear * - hC hfns hfnsle; omega)
    simp only [hC, hC', ↓reduceIte]
    by_cases hd' : SeqUtil.find (remainingResponsePartition (next args).nodes) <
        args.st.nodes.length
    · simp only [hd', ↓reduceIte]
      by_cases hlt : SeqUtil.find (remainingResponsePartition args.st.nodes) <
          SeqUtil.find (remainingResponsePartition (next args).nodes)
      · right; left; (clear * - hlt hd'; omega)
      have heq : SeqUtil.find (remainingResponsePartition (next args).nodes) =
          SeqUtil.find (remainingResponsePartition args.st.nodes) := by
            (clear * - hlt hfnv; omega)
      rw [heq]
      right; right
      refine ⟨?_, rfl, rfl⟩
      have := child_task_unfair args.pcall0 args.crypto args.codec args.cparams
        args.st args.tr
        args.qy _ h1 h3 hst hs hr hC rfl ⟨hB', by rw [hnid]; rfl⟩
        (by rw [hnid, Option.get!_some, hnidr]; rfl) heq
      exact this
    · simp only [hd', ↓reduceIte]
      right; left; (clear * - hB'; omega)
  · have hC0 : SeqUtil.find (nodesNotStarted args.st.nodes) <
        args.st.nodes.length := by
      unfold AllNodesStarted
          at hC; rw [hlns] at hC; (clear * - hC hfnsle0; omega)
    simp only [hC, ↓reduceIte]
    by_cases hd' : SeqUtil.find (remainingResponsePartition (next args).nodes) <
        args.st.nodes.length
    swap
    · simp only [hd', ↓reduceIte]; right; left; (clear * - hC0; omega)
    simp only [hd', ↓reduceIte]
    by_cases hC' : AllNodesStarted (next args).nodes
    · simp only [hC', ↓reduceIte]; right; left; (clear * - hC0; omega)
    simp only [hC', ↓reduceIte]
    by_cases hlt : SeqUtil.find (nodesNotStarted args.st.nodes) <
        SeqUtil.find (nodesNotStarted (next args).nodes)
    · right; left; (clear * - hlt hfnsle hC0; omega)
    have heq : SeqUtil.find (nodesNotStarted (next args).nodes) =
        SeqUtil.find (nodesNotStarted args.st.nodes) := by
          (clear * - hlt hfns; omega)
    rw [heq]
    right; right
    refine ⟨?_, rfl, rfl⟩
    intro hf
    have hnsT :=
        find_true! (nodesNotStarted args.st.nodes) (by rw [hlns]; exact hC0)
    rw [nodesNotStarted_getElem! _ _ hC0] at hnsT
    simp only [Bool.and_eq_true] at hnsT
    obtain ⟨n1, hn1⟩ := Option.isSome_iff_exists.mp hnsT.1
    have hrq : n1.second.recvreq.isNone = true := by
      have := hnsT.2; rw [hn1, Option.get!_some] at this; exact this
    have hnsT' := find_true! (nodesNotStarted (next args).nodes)
        (by rw [hlns', heq]; exact hC0)
    rw [heq, nodesNotStarted_getElem! _ _ (by rw [hl']; exact hC0)] at hnsT'
    simp only [ProofBuilder.Fair, childVertex,
      AbstractProtocol2OptionalBroadcast.spec,
      AbstractProtocol2OptionalBroadcast.Fair, AbstractClient.spec,
        AbstractClient.Fair,
      AbstractClient.FairHelper, AbstractClient.ifHonest_some_eq] at hf
    have hcl : (AbstractProtocol2OptionalBroadcast.state2
        args.st).extra.params.client <
        (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes.length ∧
        (AbstractProtocol2OptionalBroadcast.state2
          args.st).nodes[(AbstractProtocol2OptionalBroadcast.state2
          args.st).extra.params.client]!.isSome = true := by
      simp only [AbstractProtocol2OptionalBroadcast.state2,
        ← AbstractProtocol2OptionalBroadcast.nodes2_spec,
        AbstractProtocol2OptionalBroadcast.nodes2_getElem!, Option.isSome_map]
      exact hc
    have hdl : SeqUtil.find (nodesNotStarted args.st.nodes) <
        (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes.length ∧
        (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes[SeqUtil.find
          (nodesNotStarted args.st.nodes)]!.isSome = true := by
      simp only [AbstractProtocol2OptionalBroadcast.state2,
        ← AbstractProtocol2OptionalBroadcast.nodes2_spec,
        AbstractProtocol2OptionalBroadcast.nodes2_getElem!, Option.isSome_map]
      exact ⟨hC0, hnsT.1⟩
    have hd2 :
        (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes[SeqUtil.find
        (nodesNotStarted args.st.nodes)]! = some n1.second := by
      simp only [AbstractProtocol2OptionalBroadcast.state2,
        AbstractProtocol2OptionalBroadcast.nodes2_getElem!, hn1,
          Option.map_some]
    simp only [hcl, hdl, and_self, ↓reduceIte, hd2, Option.isSome_some,
      Option.get!_some] at hf
    have hf' := hf ⟨hs, hr, trivial, trivial, hrq⟩
    clear hf
    rcases h2b : (AbstractProtocol2OptionalBroadcast.transition2 args.codec
          { first := AbstractLogMultiview.spec.ctx0, second :=
              ProofBuilder.Sig.ctx0
              (AbstractClient.sig
                (PrivParams := ClientImplementation.PrivateParameters)
                (Codec.Bytes M2 → AbstractClient.PrivateCall P2) P2 M2) }
          args.st (restrictedTransition args)).base with g | ⟨d, c, l2⟩
    · rw [h2b] at hf'; exact hf'.elim
    rw [h2b] at hf'
    simp only at hf'
    obtain ⟨hd1, hrro⟩ := hf'
    obtain ⟨c', l, hrb⟩ := transition2_local args.codec _ args.st _ d c l2 h2b
    obtain ⟨trctx, htr, -⟩ := restrictTransition_local _ _ _ _ _ _ d c' l hrb
    rw [next_local args d trctx l htr] at hnsT'
    simp only [ap_nextNodes_getElem!, hn1, Option.map_some, Option.isSome_some,
      Option.get!_some, Bool.true_and] at hnsT'
    have h2b' : (AbstractProtocol2OptionalBroadcast.transition2 args.codec
        (childVertex (P1 := P1) (P2 := P2) (M1 := M1) (M2 := M2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)).base = .local_ d c l2 := h2b
    rw [child_node_c] at hnsT'
    simp only [AbstractClient.nextNode, h2b', hd1, ↓reduceIte] at hnsT'
    unfold AbstractClient.nextNodeLocal at hnsT'
    simp only [h2b', hrro, ↓reduceIte] at hnsT'
    have hrq2 := hrro.2
    rcases he : EnumeratedNetwork.transitionEvent args.crypto
        (EnumeratedNetwork.Transition.local_ d c l2) with
      _ | _ | ⟨msg, sigs⟩
    · rw [he] at hrq2; exact hrq2.elim
    · rw [he] at hrq2; exact hrq2.elim
    · rw [he] at hrq2 hnsT'
      simp only at hrq2 hnsT'
      rw [Option.isNone_iff_eq_none] at hnsT'
      rw [hnsT'] at hrq2
      simp at hrq2

theorem param_refinement_maps
    (aparams : List (Option BroadcastImplementation.ImplParameters)) :
    let cparams := ProofBuilder.mapParams BroadcastImplementation.pp aparams
    JoinNetwork2.computeParams0 cparams =
      aparams.map (Option.map fun p => (BroadcastImplementation.pp p).1) ∧
    JoinNetwork2.computeParams1 cparams =
      aparams.map (Option.map fun p => (BroadcastImplementation.pp p).2) := by
  refine ⟨?_, ?_⟩ <;>
  · apply List.ext_getElem
    · simp [JoinNetwork2.computeParams0, JoinNetwork2.computeParams1,
          ProofBuilder.mapParams]
    · intro i h1 h2
      simp only [JoinNetwork2.computeParams0, JoinNetwork2.computeParams1,
        ProofBuilder.mapParams, Dafny.Seq.gen, List.getElem_ofFn,
          List.getElem_map]
      have hi : i < aparams.length := by simpa using h2
      cases hx : aparams[i]'hi <;> simp [hx]

theorem traversal {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (aparams : List (Option BroadcastImplementation.ImplParameters)) :
    Traverses pcall0 crypto codec aparams := by
  refine ⟨?wf, ?rel, ?qcc, ?qep, ?cep, ?qvc, ?st, ?qy, ?tr, ?nd, ?tk, ?ctx⟩
  case wf => exact Orders.nat_spec
  case ctx =>
    intro st tr qy ⟨hI, hq, _⟩
    refine ⟨?_, trivial⟩
    simp only [ProofBuilder.ContextStepAt, AbstractLogMultiview.contextStep]
    exact child_context_step
      (⟨crypto, ProofBuilder.mapParams BroadcastImplementation.pp aparams,
      codec, pcall0, st, tr, qy⟩ : NextArgs M1 M2 P1 P2 Nonce) hI.2 hq
  case rel => exact ProofBuilder.relation_eq
  case qcc =>
    intro evt ctx qy qy' h
    obtain ⟨h1, h2⟩ := h
    have hu := unseal_bridge qy qy' h2.2.2.1
    have e1 : BroadcastImplementation.preprepareInterrupt
        qy.second.nowSendableMessage =
        BroadcastImplementation.preprepareInterrupt
          qy'.second.nowSendableMessage := by
      funext u
      cases u
      simp only [BroadcastImplementation.preprepareInterrupt, h2.1]
    have e2 : BroadcastImplementation.preprepareUnseal
        qy.second.checkReceivedMessage =
        BroadcastImplementation.preprepareUnseal
          qy'.second.checkReceivedMessage :=
      funext fun pay => RuntimeLibrary.FutureOption.ext <| funext fun u => by cases u; exact hu pay
    have e3 : qy.second.outstandingRequest = qy'.second.outstandingRequest :=
      funext fun u => by cases u; exact h2.2.2.2
    have e4 : BroadcastImplementation.clientInterrupt evt qy ctx =
        BroadcastImplementation.clientInterrupt evt qy' ctx := by
      funext u
      cases u
      simp only [BroadcastImplementation.clientInterrupt, (h1 _ _ hu).1]
    have e5 : BroadcastImplementation.nowCommitViewImpl evt qy ctx =
        BroadcastImplementation.nowCommitViewImpl evt qy' ctx :=
      funext fun view => (h1 _ _ hu).2 view
    refine ⟨?_, ?_⟩
    · simp only [BroadcastImplementation.context,
          BroadcastImplementation.viewContext, e1, e2, e3]
      exact rfl
    · simp only [BroadcastImplementation.context,
          BroadcastImplementation.clientContext, e4, e5]
      exact rfl
  case qep =>
    intro evt qy qy' h
    have e : qy.second.nowTerminate = qy'.second.nowTerminate :=
      RuntimeLibrary.FutureOption.ext <| funext fun u => by cases u; exact h.2.2.1
    show (⟨qy.second.nowTerminate⟩ : BroadcastAPI.Query) =
        ⟨qy'.second.nowTerminate⟩
    rw [e]
  case cep =>
    intro evt qy ctx ctx' h
    obtain ⟨-, h⟩ := h
    subst h
    exact ⟨rfl, rfl⟩
  case qvc => exact ProofBuilder.queryValidCompatible_eq _
  case nd =>
    intro st tr qy id h
    split <;> rfl
  case tr =>
    intro st tr qy ⟨hI, hq, _⟩
    have := transition_step
      (⟨crypto, ProofBuilder.mapParams BroadcastImplementation.pp aparams,
      codec, pcall0, st, tr, qy⟩ : NextArgs M1 M2 P1 P2 Nonce) hI.1 hI.2 hq
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  case qy =>
    intro st id evt qy ⟨hI, hq⟩
    simp only [AbstractBroadcast.spec, AbstractBroadcast.QueryValid,
        ifHonest_eq_ite_get!]
    split
    swap
    · trivial
    next hid =>
    have hl :
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st).nodes.length = st.nodes.length := by
      simp [ProofBuilder.semiInterpretStateExtra,
          ProofBuilder.semiInterpretNodes]
    have hid' : id < st.nodes.length ∧ st.nodes[id]!.isSome = true := by
      refine ⟨by rw [← hl]; exact hid.1, ?_⟩
      have := hid.2
      simp only [ProofBuilder.semiInterpretStateExtra,
        semiInterpretNodes_getElem!, Option.isSome_map] at this
      exact this
    obtain ⟨ha, hb⟩ := terminateOk_agree pcall0 crypto codec st id evt hI.1 hid'
    have hq2 := hq.2
    simp only [AbstractClient.spec, AbstractClient.queryValid_old] at hq2
    have hid2 :
        id < (AbstractProtocol2OptionalBroadcast.state2 st).nodes.length ∧
        (AbstractProtocol2OptionalBroadcast.state2 st).nodes[id]!.isSome =
          true := by
      simp only [AbstractProtocol2OptionalBroadcast.state2,
        ← AbstractProtocol2OptionalBroadcast.nodes2_spec,
        AbstractProtocol2OptionalBroadcast.nodes2_getElem!, Option.isSome_map]
      exact hid'
    simp only [hid2, and_self, ↓reduceIte] at hq2
    obtain ⟨-, ⟨t1, t2⟩, -, -⟩ := hq2
    simp only [AbstractBroadcast.QueryValidHelper,
      AbstractBroadcast.NowTerminateOk, BroadcastImplementation.interface]
    refine ⟨t1.trans ha.symm, fun hs => ?_⟩
    have t2' := t2 hs
    cases evt with
    | message msg sigs =>
      rw [t2']
      exact (hb (ha.2 (t1.1 hs))).symm
    | _ => exact t2'
  case st =>
    intro st
    refine ⟨fun hinit => ?_, fun _ => trivial⟩
    obtain ⟨hpat, -, ⟨-, i1, i1r, i1p⟩, ⟨hpin2, i2, i2s, i2r, -⟩⟩ := hinit
    replace i1 := (AbstractLogMultiview.initNodes_iff _).1 i1
    have hn1 : ∀ id, id < st.nodes.length → st.nodes[id]!.isSome = true →
        st.nodes[id]!.get!.first = AbstractLogMultiview.initNode := by
      intro id hi hs
      have := i1 id ⟨by
        simp only [AbstractProtocol2OptionalBroadcast.state1,
          ← AbstractProtocol2OptionalBroadcast.nodes1_spec]; exact hi, by
        simp only [AbstractProtocol2OptionalBroadcast.state1,
          AbstractProtocol2OptionalBroadcast.nodes1_getElem!,
            Option.isSome_map]; exact hs⟩
      simp only [AbstractProtocol2OptionalBroadcast.state1,
        AbstractProtocol2OptionalBroadcast.nodes1_getElem!] at this
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
      rw [hn] at this ⊢
      simpa using this
    replace i2 := (AbstractClient.initNodes_iff _).1 i2
    have hn2 : ∀ id, id < st.nodes.length → st.nodes[id]!.isSome = true →
        st.nodes[id]!.get!.second.recvreq.isNone = true ∧
        st.nodes[id]!.get!.second.sendresp.isNone = true := by
      intro id hi hs
      have := i2 id ⟨by
        simp only [AbstractProtocol2OptionalBroadcast.state2,
          ← AbstractProtocol2OptionalBroadcast.nodes2_spec]; exact hi, by
        simp only [AbstractProtocol2OptionalBroadcast.state2,
          AbstractProtocol2OptionalBroadcast.nodes2_getElem!,
            Option.isSome_map]; exact hs⟩
      simp only [AbstractProtocol2OptionalBroadcast.state2,
        AbstractProtocol2OptionalBroadcast.nodes2_getElem!] at this
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
      rw [hn] at this ⊢
      simpa using this
    simp only [AbstractProtocol2OptionalBroadcast.state1] at i1r i1p
    simp only [AbstractProtocol2OptionalBroadcast.state2] at i2s i2r
    simp only [Option.isNone_iff_eq_none] at i2s i2r
    refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_⟩
    · intro id ⟨hi, hs⟩
      have a := hn1 id hi hs
      have b := hn2 id hi hs
      simp only [Option.isNone_iff_eq_none] at b
      dsimp only
      simp only [b.1, b.2, a, AbstractLogMultiview.initNode, Option.isSome_none,
        Bool.false_eq_true, false_implies, and_false, and_self]
    · intro id ⟨hi, hs, hv⟩
      rw [hn1 id hi hs] at hv; simp [AbstractLogMultiview.initNode] at hv
    · intro id ⟨hi, hs, hv⟩
      have := (hn2 id hi hs).1
      simp only [Option.isNone_iff_eq_none] at this
      rw [this] at hv; simp at hv
    · intro r hr; simp [i1r] at hr
    · intro q hq; simp [i1p] at hq
    ·
      change ProofBuilder.Params.PublicAt
        (fun p : ClientImplementation.ImplParameters => p.toPublicParameters)
        st.extra.second.params
        (JoinNetwork2.computeParams1
          (ProofBuilder.mapParams BroadcastImplementation.pp
          aparams)) at hpin2
      rw [(param_refinement_maps aparams).2] at hpin2
      intro i p hp
      have e' := congrArg (·.client) (hpin2 i _ (honestNode_map.2 ⟨p, hp, rfl⟩))
      simp only [BroadcastImplementation.pp] at e'
      show _ = ({ client := st.extra.second.params.client } :
          BroadcastAPI.PublicParameters)
      rw [← e']
    · show st.extra.second.send.isNone = true ∧
          ¬ st.extra.second.recv.isSome = true
      exact ⟨by simp [i2s], by simp [i2r]⟩
  case tk =>
    intro atask st tr qy ⟨hI, hq, _⟩
    exact task_step
      (⟨crypto, ProofBuilder.mapParams BroadcastImplementation.pp aparams,
      codec, pcall0, st, tr, qy⟩ : NextArgs M1 M2 P1 P2 Nonce) atask hI.1 hq

theorem param_refinement {M1 M2 P1 P2 Nonce : Type} {dir : Runtime.Directory}
    (aparams : List (Option BroadcastImplementation.ImplParameters))
    (h : (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).aspec.ParamsOk aparams)
    (himp : (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).ImplParamsOk dir aparams) :
    (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).cspec.ParamsOk (ProofBuilder.mapParams
        (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).prog.pp aparams) := by
  obtain ⟨e0, e1⟩ := param_refinement_maps aparams
  obtain ⟨-, b, -, hinit⟩ :=
    ProofBuilder.Params.exists_paramInit himp.2.1 h himp.2.2
  simp only [proof, ProofBuilder.TreeFrom2ParamsOk,
      BroadcastImplementation.edge]
  rw [e0, e1]
  refine ⟨?_, ?_⟩
  · refine ⟨(BroadcastImplementation.pp b).1.toPublicParameters,
        fun k q hq => ?_⟩
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    obtain ⟨hpub, hpriv⟩ := hinit k a ha
    exact LogMultiviewAPI.PublicParameters.ext
      (congrArg BroadcastImplementation.PrivateParameters.leader hpriv)
      (congrArg BroadcastImplementation.PrivateParameters.vduration hpriv)
  · refine ⟨(BroadcastImplementation.pp b).2.toPublicParameters,
        fun k q hq => ?_⟩
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    obtain ⟨hpub, hpriv⟩ := hinit k a ha
    exact ClientAPI.PublicParameters.ext
      (congrArg BroadcastAPI.PublicParameters.client hpub)
      (congrArg BroadcastImplementation.PrivateParameters.cduration hpriv)

theorem proof_ok {M1 M2 P1 P2 Nonce : Type} [DecidableEq (Message M1 M2)] :
    ProofBuilder.EdgeOk
      (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)) := by
  intro pcall crypto addr codec params himp
  exact ⟨fun h => param_refinement params h himp,
      traversal pcall crypto codec params⟩

theorem proof_from {M1 M2 P1 P2 Nonce : Type} [DecidableEq (Message M1 M2)] :
    ProofBuilderImplementation.EdgeFrom
      (fun dir p => BroadcastImplementation.implParamsOk p ∧
        ProofBuilder.Params.HonestQuorum p ∧
        ProofBuilder.Params.DirectoryAt BroadcastAPI.Parameters.dir dir p ∧
        BroadcastImplementation.NamedNodes p)
      (fun dir => ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UI dir)
        (fun p => ProofBuilder.Params.UI dir p ∧ ProofBuilder.Params.Agree
            ClientAPI.Parameters.priv p ∧ ClientImplementation.NamedNodes p))
      (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ h => h.1,
    fun _ _ h => BroadcastImplementation.pp_implParamsOk h.1 h.2.1 h.2.2.1
        h.2.2.2⟩

end BroadcastRestriction
