import Framework.Pbftaux.Spec.AbstractProtocol2Sum
import Framework.Pbftaux.Spec.SpecLibrary
import Lib4.Client.Guards
import Lib4.Multiview.Guards
import Lib4.OptionalBroadcast.Guards
import Lib4.Pbft3.JoinToExample
import Lib4.Pbft3.OptionalBroadcastImplementation
import Lib4.OptionalBroadcast.AbstractProtocol2OptionalBroadcast

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace OptionalBroadcastRestriction

abbrev ExtraState (P1 P2 : Type) :=
  JoinToExample.X2 (AbstractMultiview.ExtraState P1)
    (AbstractClient.ExtraState P2)

abbrev Node := JoinToExample.X2 AbstractMultiview.Node AbstractClient.Node

abbrev State (P1 P2 : Type) :=
    ProofBuilder.AbstractState (ExtraState P1 P2) Node

abbrev ExtraTransition (P1 P2 : Type) :=
  JoinToExample.X2 (AbstractMultiview.ExtraTransition P1)
    (AbstractClient.ExtraTransition P2)

abbrev Context := JoinToExample.X2 MultiviewAPI.Context ClientAPI.Context

abbrev Transition (P1 P2 Nonce : Type) :=
  AbstractNetwork.Transition OptionalBroadcastAPI.Context Nonce
    (ExtraTransition P1 P2)

abbrev Query := JoinToExample.X2 MultiviewAPI.Query ClientAPI.Query

abbrev Task := JoinToExample.U2 AbstractMultiview.Task AbstractClient.Task

abbrev Message (M1 M2 : Type) := JoinToExample.U2 M1 M2

abbrev sig (PC P1 P2 M : Type) :
    ProofBuilder.Sig OptionalBroadcastImplementation.Parameters2 PC M :=
  .mk (ExtraState P1 P2) (ExtraTransition P1 P2) Node Context Query Task

abbrev Vertex (PC P1 P2 M Nonce : Type) :=
  ProofBuilder.Vertex (sig PC P1 P2 M) Nonce

abbrev PrePrivateCall (M1 M2 P1 P2 : Type) := JoinToExample.X2
  (Codec.Bytes M1 → AbstractMultiview.PrivateCall P1)
  (Codec.Bytes M2 → AbstractClient.PrivateCall P2)

abbrev PrivateCall (P1 P2 : Type) := JoinToExample.X2
  (AbstractMultiview.PrivateCall P1)
  (AbstractClient.PrivateCall P2)

structure Private (P1 P2 : Type) where
  extra : ExtraState P1 P2
  nodes : List (Option Node)

abbrev Edge (P1 P2 Message Nonce : Type) := ProofBuilder.AbstractEdge
  (ExtraState P1 P2)
  (AbstractOptionalBroadcast.ExtraState (Private P1 P2))
  (ExtraTransition P1 P2)
  (AbstractOptionalBroadcast.ExtraTransition (Private P1 P2))
  Node
  AbstractOptionalBroadcast.Node
  Message
  Query
  OptionalBroadcastAPI.Context
  Nonce
  Task
  AbstractOptionalBroadcast.Task
  Nat

def applyCodec {M1 M2 P1 P2 : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) : PrivateCall P1 P2 :=
  { first := pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec),
    second := pcall0.second (AbstractProtocol2OptionalBroadcast.codec2 codec) }

def interpretPrivate {P1 P2 : Type} (st : State P1 P2) : Private P1 P2 :=
  { extra := st.extra, nodes := st.nodes }

def NodeTickOk (nodes : List (Option Node)) (time : Time)
    (delay : Time) (id : NodeID) : Prop :=
  id < nodes.length ∧
  nodes[id]!.isSome = true
  →
  time ≤ nodes[id]!.get!.first.time + delay

def NodesTickOk (nodes : List (Option Node)) (time : Time)
    (delay : Time) : Prop :=
  ∀ id : NodeID, NodeTickOk nodes time delay id

def InterpretSync {P1 P2 : Type} (st : State P1 P2) : Prop :=
  NodesTickOk st.nodes st.time (st.delay + 1) ∧
  st.extra.second.send.isSome = true ∧
  (st.extra.second.ctimer.isSome = true ∧ st.extra.second.send.isSome = true →
    st.time ≤ st.extra.second.ctimer.get!.time + st.delay + 1)

def InterpretTickSync {P1 P2 : Type} (st : State P1 P2) : Prop :=
  NodesTickOk st.nodes st.time st.delay ∧
  st.extra.second.send.isSome = true ∧
  (st.extra.second.ctimer.isSome = true ∧ st.extra.second.send.isSome = true →
    st.time ≤ st.extra.second.ctimer.get!.time + st.delay)

def MultiviewSufficientlySynchronizedNode (nodes : List (Option Node))
    (time : Time) (delay : Time) (id : NodeID) : Prop :=
  id < nodes.length ∧
  nodes[id]!.isSome = true
  →
  if nodes[id]!.get!.first.vproof.isSome = true then
    time ≤ nodes[id]!.get!.first.start +
        AbstractMultiview.synchronizationTolerance delay
  else
    time ≤ nodes[id]!.get!.first.time +
        AbstractMultiview.synchronizationTolerance delay

def MultiviewSufficientlySynchronized (nodes : List (Option Node))
    (time : Time) (delay : Time) : Prop :=
  ∀ id : NodeID, MultiviewSufficientlySynchronizedNode nodes time delay id

def SufficientlyDelayedNode {P1 P2 : Type} (extra : ExtraState P1 P2)
    (nodes : List (Option Node)) (delay : Time) (id : NodeID) : Prop :=
  id < nodes.length ∧
  nodes[id]!.isSome = true
  →
  let anchor :=
    if nodes[id]!.get!.first.vproof.isSome = true then nodes[id]!.get!.first.start
    else nodes[id]!.get!.first.time
  extra.second.ctimer.isSome = true ∧
  extra.second.send.isSome = true ∧
  extra.second.ctimer.get!.sent + extra.second.params.duration + delay +
    delay + 1 + 1 ≤ anchor + AbstractMultiview.synchronizationTolerance delay

def SufficientlyDelayed {P1 P2 : Type} (extra : ExtraState P1 P2)
    (nodes : List (Option Node)) (delay : Time) : Prop :=
  ∀ id : NodeID, SufficientlyDelayedNode extra nodes delay id

def nodeResponseValues (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun id : Fin nodes.length =>
    if nodes[id].isSome then nodes[id].get!.second.sendresp else none)

theorem nodeResponseValues_spec (nodes : List (Option Node)) :
    (nodeResponseValues nodes).length = nodes.length := by
  simp [nodeResponseValues]

def committableViewValue {P1 P2 : Type} (extra : ExtraState P1 P2) :
    Option ViewValue :=
  let com := extra.first.committable
  if com.isSome = true then
    if com.get! = true ∧ extra.first.send.isSome = true then
      some (some extra.first.send.get!.1)
    else
      some none
  else
    none

noncomputable def remainingResponsePartition {P1 P2 : Type}
    (extra : ExtraState P1 P2) (nodes : List (Option Node)) : Partition.T :=
  let respvals := nodeResponseValues nodes
  let hpart := AbstractClient.seqHonest nodes
  let vpart := SpecLibrary.seqMatch respvals none
  Partition.and_ hpart vpart

noncomputable def InterpretCommitting0 {P1 P2 : Type} (st : State P1 P2) :
    Prop :=
  let duration :=
    ProtocolDefinitions.duration (duration0 := st.extra.first.params.duration0)
    (size := st.nodes.length) (view := 0)
  let leader := AbstractMultiview.leader st.extra.first.params st.nodes.length
  let leaderok : Prop := leader < st.nodes.length ∧
    st.nodes[leader]!.isSome = true
  let nvpart := remainingResponsePartition st.extra st.nodes
  let id := SeqUtil.find nvpart

  if st.extra.second.recv.isSome = true then
    st.extra.first.committing = true
  else if id = nvpart.length then
    leaderok ∧
    st.extra.second.send.isSome = true ∧
    st.extra.first.committing = true
  else if st.extra.first.send.isNone = true then
    if st.extra.second.sdeadline.isSome = true then
      leaderok ∧
      st.extra.second.send.isSome = true ∧
      st.extra.second.sdeadline.isSome = true ∧
      st.extra.first.pstable = true ∧
      st.extra.first.committable.isNone = true ∧
      MultiviewSufficientlySynchronized st.nodes st.extra.second.sdeadline.get!
          st.delay ∧
      AbstractMultiview.DelayOk st.delay duration ∧
      InterpretSync st
    else
      leaderok ∧
      st.extra.second.send.isSome = true ∧
      st.extra.second.recv.isNone = true ∧
      st.extra.second.ctimer.isSome = true ∧
      st.extra.first.pstable = true ∧
      st.extra.first.committable.isNone = true ∧
      SufficientlyDelayed st.extra st.nodes st.delay ∧
      AbstractMultiview.DelayOk st.delay duration ∧
      InterpretSync st
  else
    leaderok ∧
    st.extra.second.send.isSome = true ∧
    st.extra.first.committing = true ∧
    st.extra.first.pstable = true ∧
    InterpretSync st

noncomputable def InterpretCommitting {P1 P2 : Type} (st : State P1 P2) :
    Prop :=
  InterpretCommitting0 st ∧
  (st.extra.first.committing = true ∧ st.extra.first.committable.isSome = true →
    st.extra.first.committable.get! = true)

noncomputable def interpretExtra {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2) :
    AbstractOptionalBroadcast.ExtraState (Private P1 P2) :=
  let params : AbstractOptionalBroadcast.Parameters :=
    { client := st.extra.second.params.client, interval :=
        st.extra.second.params.duration,
      leader0 := st.extra.first.params.leader0, duration0 :=
        st.extra.first.params.duration0 }
  let priv := interpretPrivate st
  { params := params, priv := priv, send := st.extra.second.send, recv :=
      st.extra.second.recv.isSome,
    tsync := decide (InterpretTickSync st), sync := decide (InterpretSync st),
    committing := decide (InterpretCommitting st) }

def interpretNode {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (id : NodeID) (node : Node) : AbstractOptionalBroadcast.Node :=
  {}

structure NextArgs (M1 M2 P1 P2 Nonce : Type) where
  crypto : Cryptosystem Nonce
  cparams : List (Option OptionalBroadcastImplementation.Parameters2)
  codec : Codec.Bytes (JoinToExample.U2 M1 M2)
  ctx0 : Context
  pcall0 : PrePrivateCall M1 M2 P1 P2
  st : State P1 P2
  tr : Transition P1 P2 Nonce
  qy : Option Query

noncomputable def QueryValidityHelper {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Prop :=
  let spec1 := AbstractMultiview.spec (Private := P1) (Message := M1)
    (Nonce := Nonce)
  let spec2 :=
    AbstractClient.spec (PrivParams := ClientImplementation.PrivateParameters)
    (Private := P2) (Message := M2) (Nonce := Nonce)
  let qyp := AbstractProtocol2OptionalBroadcast.QueryOk (spec1.Qyp args.crypto
      (AbstractProtocol2OptionalBroadcast.codec1 args.codec) args.pcall0.first)
    (spec2.Qyp args.crypto
      (AbstractProtocol2OptionalBroadcast.codec2 args.codec) args.pcall0.second)
  let evt := EnumeratedNetwork.transitionEvent args.crypto args.tr.base
  match args.qy, args.tr.base with
  | some qy, .local_ dest _ _ => qyp args.st dest evt qy
  | _, _ => True

noncomputable def QueryValidity {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Prop :=
  ((match args.tr.base with
    | .local_ dest _ _ => dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    | .global _ => False) ↔ args.qy.isSome = true) ∧
  QueryValidityHelper args

def base1 {M1 M2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (tr : EnumeratedNetwork.Transition OptionalBroadcastAPI.Context Nonce)
    (ctx0 : Context) (qy : Option Query) :
    EnumeratedNetwork.Transition MultiviewAPI.Context Nonce :=
  match tr with
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr
    let ctx := match qy with
      | some q => OptionalBroadcastImplementation.context codec evt q trctx
      | none => ctx0
    let wtr : EnumeratedNetwork.Transition Context Nonce := .local_ dest ctx l
    AbstractProtocol2OptionalBroadcast.lockstep1 codec wtr
  | .global g => .global g

def transition1 {M1 M2 P1 P2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (tr : Transition P1 P2 Nonce)
    (ctx0 : Context) (qy : Option Query) :
    AbstractMultiview.Transition P1 Nonce :=
  { base := base1 crypto codec tr.base ctx0 qy, abs := tr.abs.first }

def base2 {M1 M2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (tr : EnumeratedNetwork.Transition OptionalBroadcastAPI.Context Nonce)
    (ctx0 : Context) (qy : Option Query) :
    EnumeratedNetwork.Transition ClientAPI.Context Nonce :=
  match tr with
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr
    let ctx := match qy with
      | some q => OptionalBroadcastImplementation.context codec evt q trctx
      | none => ctx0
    let wtr : EnumeratedNetwork.Transition Context Nonce := .local_ dest ctx l
    AbstractProtocol2OptionalBroadcast.lockstep2 codec wtr
  | .global g => .global g

def transition2 {M1 M2 P1 P2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (tr : Transition P1 P2 Nonce)
    (ctx0 : Context) (qy : Option Query) : AbstractClient.Transition P2 Nonce :=
  { base := base2 crypto codec tr.base ctx0 qy, abs := tr.abs.second }

def AllSendsDelivered (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
    ¬ (nodes[id]!.get!.second.recvreq.isNone = true)

def ValidContextNodeAt (node : Node) (unseal_ : MultiviewAPI.UnsealQ) : Prop :=
  node.first.vproof.isSome = true →
    (unseal_ node.first.vproof.get! ()).isSome = true ∧
    (unseal_ node.first.vproof.get! ()).get!.isSome = true

def ValidContextNodes (nodes : List (Option Node))
    (unseal_ : MultiviewAPI.UnsealQ) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
    ValidContextNodeAt nodes[id]!.get! unseal_

def NodeTimedOut {Private : Type} (time : Time)
    (extra : AbstractMultiview.ExtraState Private) (nodes : List (Option Node))
    (id : NodeID) : Prop :=
  let duration := ProtocolDefinitions.duration
    (duration0 := extra.params.duration0)
    (size := nodes.length)
    (view := 0)

  id < nodes.length ∧
  nodes[id]!.isSome = true ∧
  nodes[id]!.get!.first.vproof.isSome = true ∧
  nodes[id]!.get!.first.start + duration < time

def NoNodesTimedOut {Private : Type} (time : Time)
    (extra : AbstractMultiview.ExtraState Private)
    (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, ¬ NodeTimedOut time extra nodes id

def NodeSynchronizedAt (time : Time) (delay : Time)
    (nodes : List (Option Node)) (id : NodeID) : Prop :=
  id < nodes.length ∧
  nodes[id]!.isSome = true
  →
  if nodes[id]!.get!.first.vproof.isSome = true then
    time ≤ nodes[id]!.get!.first.start +
        AbstractMultiview.synchronizationTolerance delay
  else
    time ≤ nodes[id]!.get!.first.time +
        AbstractMultiview.synchronizationTolerance delay

def NodesSynchronized (time : Time) (delay : Time)
    (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, NodeSynchronizedAt time delay nodes id

def ClockSyncAt (time : Time) (delay : Time)
    (nodes : List (Option Node)) (id : NodeID) : Prop :=
  id < nodes.length ∧
  nodes[id]!.isSome = true
  →
  time ≤ nodes[id]!.get!.first.time + delay + 1

def ClockSync (time : Time) (delay : Time)
    (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, ClockSyncAt time delay nodes id

def NodeCommitted (nodes : List (Option Node)) (id : NodeID) : Prop :=
  id < nodes.length ∧
  nodes[id]!.isSome = true
  →
  nodes[id]!.get!.first.ccert.isSome = true

def AllNodesCommitted (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, NodeCommitted nodes id

def SomeNodeStarted (nodes : List (Option Node)) : Prop :=
  ∃ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true ∧
    nodes[id]!.get!.first.vproof.isSome = true

noncomputable def summarize1 {Private : Type} (time : Time) (delay : Time)
    (extra : AbstractMultiview.ExtraState Private) (nodes : List (Option Node))
    (unseal_ : MultiviewAPI.UnsealQ) : AbstractMultiview.Summary :=
  { sync := decide (NodesSynchronized time delay nodes),
    csync := decide (ClockSync time delay nodes),
    started := decide (SomeNodeStarted nodes),
    active := decide (NoNodesTimedOut time extra nodes),
    committed := decide (AllNodesCommitted nodes) }

noncomputable def proxy1 {P1 P2 Nonce : Type} (unseal_ : MultiviewAPI.UnsealQ)
    (pcall : PrivateCall P1 P2) (crypto : Cryptosystem Nonce) (st : State P1 P2)
    (node : Node) : AbstractMultiview.StateProxy P1 :=
  let leader := AbstractMultiview.leader st.extra.first.params st.nodes.length
  let leaderok := decide (leader < st.nodes.length) && st.nodes[leader]!.isSome
  { extra := st.extra.first, stable := st.stable, delay := st.delay,
      time := st.time,
    size := st.nodes.length, node := node.first, leaderok := leaderok,
    xz := summarize1 st.time st.delay st.extra.first st.nodes unseal_ }

def AllNodesResponseMatch (nodes : List (Option Node))
    (val : ViewValue) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
    nodes[id]!.get!.second.sendresp = some val

def NodesUnanimousResponse (nodes : List (Option Node)) : Prop :=
  ∃ id0 : NodeID, id0 < nodes.length ∧ nodes[id0]!.isSome = true ∧
    nodes[id0]!.get!.second.sendresp.isSome = true ∧
    AllNodesResponseMatch nodes nodes[id0]!.get!.second.sendresp.get!

noncomputable def summarize2 (nodes : List (Option Node)) :
    AbstractClient.Summary :=
  { respvals := nodeResponseValues nodes,
    sdelivered := decide (AllSendsDelivered nodes),
    unanimous := decide (NodesUnanimousResponse nodes) }

noncomputable def proxy2 {P1 P2 Nonce : Type} (pcall : PrivateCall P1 P2)
    (crypto : Cryptosystem Nonce) (st : State P1 P2) :
    AbstractClient.StateProxy P2 :=
  let client := st.extra.second.params.client
  let clientok := decide (client < st.nodes.length) && st.nodes[client]!.isSome
  { extra := st.extra.second, clientok := clientok, time := st.time,
      stable := st.stable,
    delay := st.delay, xz := summarize2 st.nodes }

noncomputable def nextNodes {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : List (Option Node) :=
  let pcall := applyCodec args.pcall0 args.codec
  match args.tr.base, args.qy with
  | .local_ dest _ _, some qy =>
    if dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true then
      let unseal_ := OptionalBroadcastImplementation.preprepareUnseal
          qy.second.checkReceivedMessage
      let codec1 := AbstractProtocol2OptionalBroadcast.codec1 args.codec
      let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy
      let st1 :=
          proxy1 unseal_ pcall args.crypto args.st args.st.nodes[dest]!.get!
      let vnode :=
          AbstractMultiview.nextNodeLocal pcall.first args.crypto codec1 st1 tr1

      let codec2 := AbstractProtocol2OptionalBroadcast.codec2 args.codec
      let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy
      let st2 := proxy2 pcall args.crypto args.st
      let cnode :=
        AbstractClient.nextNodeLocal pcall.second args.crypto codec2 st2 tr2
        args.st.nodes[dest]!.get!.second

      args.st.nodes.set dest (some { first := vnode, second := cnode })
    else
      args.st.nodes
  | _, _ => args.st.nodes

noncomputable def nextExtra {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (nodes' : List (Option Node)) : ExtraState P1 P2 :=
  let pcall := applyCodec args.pcall0 args.codec
  match args.tr.base, args.qy with
  | .local_ dest _ _, some qy =>
    if dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true then
      let unseal_ := OptionalBroadcastImplementation.preprepareUnseal
          qy.second.checkReceivedMessage
      let codec1 := AbstractProtocol2OptionalBroadcast.codec1 args.codec
      let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy
      let st1 :=
          proxy1 unseal_ pcall args.crypto args.st args.st.nodes[dest]!.get!
      let ebextra :=
          AbstractMultiview.nextExtra pcall.first args.crypto codec1 st1 tr1

      let codec2 := AbstractProtocol2OptionalBroadcast.codec2 args.codec
      let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy
      let st2 := proxy2 pcall args.crypto args.st
      let xz2' := summarize2 nodes'
      let vcextra :=
          AbstractClient.nextExtra pcall.second args.crypto codec2 st2 tr2 xz2'

      { first := ebextra, second := vcextra }
    else
      args.st.extra
  | _, _ => args.st.extra

def TickOk {P1 P2 : Type} (st : State P1 P2) : Prop :=
  (st.extra.second.sdeadline.isSome = true →
      st.time < st.extra.second.sdeadline.get!) ∧
  (st.stable = true ∧ st.extra.second.ctimer.isSome = true ∧
    st.extra.second.send.isSome = true →
    st.time ≤ st.extra.second.ctimer.get!.time + st.delay) ∧
  (st.stable = true → NodesTickOk st.nodes st.time st.delay)

noncomputable def next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : State P1 P2 :=
  if (match args.tr.base with | .global .tick => True | _ => False) ∧
    ¬ TickOk args.st then
    args.st
  else
    match args.tr.base with
    | .global g =>
      let committing := (args.st.stable && args.st.extra.first.committing) ||
          args.tr.abs.first.committing

      let extra := { args.st.extra with
        first := { args.st.extra.first with committing := committing } }
      let inter := { args.st with extra := extra }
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
    (cparams : List (Option OptionalBroadcastImplementation.Parameters2))
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (tr : Transition P1 P2 Nonce) (qy : Option Query) :
    AbstractOptionalBroadcast.ExtraTransition (Private P1 P2) :=
  let spec1 :=
      AbstractMultiview.spec (Private := P1) (Message := M1) (Nonce := Nonce)
  let spec2 := AbstractClient.spec
      (PrivParams := ClientImplementation.PrivateParameters) (Private := P2)
      (Message := M2) (Nonce := Nonce)
  let ctx0 : Context := { first := spec1.ctx0, second := spec2.ctx0 }
  let args : NextArgs M1 M2 P1 P2 Nonce :=
    { crypto := crypto, cparams := cparams, codec := codec, ctx0 := ctx0,
        pcall0 := pcall0,
      st := st, tr := tr, qy := qy }
  let st' := next args
  { priv := interpretPrivate st', tsync := decide (InterpretTickSync st'),
    sync := decide (InterpretSync st'), committing :=
      decide (InterpretCommitting st') }

def AllNodesStarted (nodes : List (Option Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
    nodes[id]!.get!.first.vproof.isSome = true

def nodesNotStarted (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun id : Fin nodes.length =>
    nodes[id].isSome && nodes[id].get!.first.vproof.isNone)

theorem nodesNotStarted_spec (nodes : List (Option Node)) :
    nodes.length = (nodesNotStarted nodes).length := by
  simp [nodesNotStarted]

noncomputable def measure_ {P1 P2 Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractOptionalBroadcast.Task) (st : State P1 P2) :
    Nat × ProofBuilder.AbstractTask Task :=
  if st.extra.second.send.isSome = true then
    let nvpart := remainingResponsePartition st.extra st.nodes
    let id := SeqUtil.find nvpart
    if id < nvpart.length then
      if AllNodesStarted st.nodes then
        (nvpart.length - id, .extraF (.view (.terminationF id)))
      else
        let nspart := nodesNotStarted st.nodes
        let id1 := SeqUtil.find nspart
        (nvpart.length + 1 + nspart.length - id1,
            .extraF (.client (.requestF id1)))
    else
      (0, .extraF (.client .responseF))
  else
    (0, .tickF)

def NodeInvarAt {M1 M2 P1 P2 : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2)
    (id : NodeID) : Prop :=
  let pcall := applyCodec pcall0 codec
  let client := st.extra.second.params.client
  let clientok : Prop := client < st.nodes.length ∧
    st.nodes[client]!.isSome = true
  id < st.nodes.length ∧
  st.nodes[id]!.isSome = true
  →
  let node := st.nodes[id]!.get!
  let vproof := node.first.vproof

  node.first.start ≤ node.first.time ∧
  node.first.time ≤ st.time ∧

  (node.second.recvreq.isSome = true → node.first.vproof.isSome = true) ∧

  (node.first.vproof.isNone = true → node.first.start = 0) ∧

  (clientok ∧ st.extra.second.send.isNone = true →
    node.first.vproof.isNone = true ∧
    node.first.start = 0) ∧

  node.second.sendresp.isSome = node.first.ccert.isSome ∧

  (node.second.sendresp.isSome = true → node.first.ccert.isSome = true ∧
    node.first.ccert.get! = node.second.sendresp.get!) ∧

  (node.first.ccert.isSome = true → st.extra.first.committable.isSome = true ∧
    node.first.ccert = committableViewValue st.extra) ∧

  (vproof.isSome = true →
    (pcall.second.unseal_ st.extra.second.priv vproof.get!).isSome = true ∧
    (clientok → st.extra.second.send.isSome = true ∧
      pcall.second.unseal_ st.extra.second.priv vproof.get! =
        st.extra.second.send))

def NodesInvar {M1 M2 P1 P2 : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2) : Prop :=
  ∀ id : NodeID, NodeInvarAt pcall0 codec st id

def MatchingResponse (nodes : List (Option Node))
    (resp : Option ViewValue) : Prop :=
  ∃ sid : NodeID, sid < nodes.length ∧ nodes[sid]!.isSome = true ∧
    nodes[sid]!.get!.second.sendresp = resp

def InvarHelper {M1 M2 P1 P2 Nonce : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2) : Prop :=
  let pcall := applyCodec pcall0 codec
  let leader :=
    ProtocolDefinitions.leader (leader0 := st.extra.first.params.leader0)
    (size := st.nodes.length) (view := 0)
  let leaderok : Prop := leader < st.nodes.length ∧
    st.nodes[leader]!.isSome = true
  let client := st.extra.second.params.client
  let clientok : Prop := client < st.nodes.length ∧
    st.nodes[client]!.isSome = true

  Partition.count (AbstractClient.seqHonest st.nodes) > 0 ∧

  (st.extra.second.send.isSome = true → clientok) ∧
  (st.extra.first.send.isSome = true ∧ st.extra.first.send.get!.2.isSome =
      true → leaderok) ∧

  (st.extra.first.committable.isSome = true → SomeNodeStarted st.nodes) ∧
  (st.extra.first.committable.isSome = true ∧
    st.extra.first.committable.get! = true →
    st.extra.first.send.isSome = true) ∧

  (leaderok ∧ st.nodes[leader]!.get!.second.recvreq.isSome = true →
      st.extra.first.send.isSome = true) ∧

  (leaderok ∧ clientok ∧ st.extra.second.send.isNone = true →
      st.extra.first.pstable = true) ∧

  (clientok ↔ st.extra.second.ctimer.isSome = true) ∧

  (st.extra.second.sdeadline.isSome = true →
    st.extra.second.send.isSome = true ∧
    st.time ≤ st.extra.second.sdeadline.get!) ∧

  (st.extra.first.send.isSome = true ∧ leaderok →
    st.nodes[leader]!.get!.second.recvreq.isSome = true ∧
    st.extra.first.send.get!.2.isSome = true ∧
    st.nodes[leader]!.get!.second.recvreq.get!.1 = st.extra.first.send.get!.1 ∧
    pcall.second.unseal_ st.extra.second.priv st.extra.first.send.get!.2.get! =
      some st.extra.first.send.get!.1) ∧

  (st.extra.first.send.isSome = true ∧ clientok →
    st.extra.second.send.isSome = true ∧
    st.extra.first.send.get!.1 = st.extra.second.send.get!) ∧

  (st.extra.second.recv.isSome = true → MatchingResponse st.nodes
      st.extra.second.recv) ∧

  (st.extra.second.recv.isNone = true ∧ st.extra.second.ctimer.isSome = true →
    st.extra.second.ctimer.get!.time ≤ st.time) ∧

  (st.extra.second.send.isSome = true ∧ st.extra.second.recv.isNone = true ∧
      st.extra.second.ctimer.isSome = true →
    st.extra.second.ctimer.get!.sent ≤ st.extra.second.ctimer.get!.time ∧
    st.extra.second.ctimer.get!.time ≤ st.extra.second.ctimer.get!.sent +
      st.extra.second.params.duration) ∧

  NodesInvar pcall0 codec st

def Invar {M1 M2 P1 P2 Nonce : Type} (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (st : State P1 P2) : Prop :=
  InvarHelper pcall0 crypto codec st

noncomputable def refinement {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (aparams : List (Option OptionalBroadcastImplementation.ImplParameters))
    (crypto : Cryptosystem Nonce) :
    Edge P1 P2 (Message M1 M2) Nonce :=
  let cparams :=
    ProofBuilder.mapParams OptionalBroadcastImplementation.pp aparams
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition pcall0 cparams,
    measure := measure_,
    Invar := Invar pcall0 }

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
    AbstractOptionalBroadcast.PrivateCall (Private P1 P2) :=
  let pcall := applyCodec pcall0 codec
  { recv := interpretReceive codec pcall }

end OptionalBroadcastRestriction
