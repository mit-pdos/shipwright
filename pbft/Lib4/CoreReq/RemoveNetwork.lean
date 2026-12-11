import Mathlib.Data.Finset.Prod
import Lib4.CoreReq.Spec
import Lib4.CoreReq.Program
import Framework.Netaux.SimpleNetwork
import Framework.Netaux.NodeDirectory
import Lib4.Core.Timer

noncomputable section

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (SeqNum ViewProof)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace CoreReqRemoveNetwork

abbrev Key := CoreAPI.Key
abbrev Message := CoreReqImplementation.Message

abbrev State := EnumeratedNetwork.State CoreReqImplementation.Node

abbrev Transition (Nonce : Type) :=
  EnumeratedNetwork.Transition CoreReqAPI.Context Nonce

def interpretParams (nodes : List (Option CoreReqImplementation.Node)) :
    CoreAPI.PublicParameters :=
  let honest := EnumeratedNetwork.honestNodes nodes
  let id := SeqUtil.find honest
  if id < nodes.length ∧ nodes[id]!.isSome = true then
    let node := nodes[id]!.get!
    { duration := node.params.duration, capacity := node.params.capacity,
      allotment := node.params.allotment, vduration := node.params.vduration,
      leader0 := node.params.leader0, period := node.params.period,
      window := node.params.window, issuers := node.params.issuers }
  else
    { duration := 0, capacity := 0, allotment := 0, vduration := 0, leader0 :=
        0, period := 0,
      window := 0, issuers := 0 }

def privateCall {Nonce : Type} (_crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) : AbstractCoreReq.PrivateCall :=
  { relay := AbstractCoreReq.relayOf codec,
    epochcert := AbstractCoreReq.epochCertOf codec }

def HonestAt (nodes : List (Option CoreReqImplementation.Node))
    (id : NodeID) : Prop :=
  id < nodes.length ∧ nodes[id]!.isSome = true

noncomputable def clocksOf (st : State) : Dafny.Map NodeID Time :=
  st.sched.donet.filter (fun id => decide (HonestAt st.nodes id))

noncomputable def learnCreated (codec : Codec.Bytes Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (d : NodeID) (e : Nat)
    (c : ViewProof) : Finset Nat :=
  (pendingm.filter (fun ev =>
    ev.dest = d ∧ AbstractCoreReq.epochCertOf codec ev.msg =
        some (e, c))).image
    (fun ev => ev.created)

noncomputable def deadlineOf (created : Finset Nat) (delay : Time) : Time :=
  Set_.min_ created + delay

noncomputable def learnOf (codec : Codec.Bytes Message)
    (st : State) : NodeID × Nat × ViewProof → Option Time :=
  Dafny.IMap.ofPred (fun k : NodeID × Nat × ViewProof =>
      HonestAt st.nodes k.1 ∧
          (learnCreated codec st.sched.pendingm k.1 k.2.1 k.2.2).card > 0)
    (fun k => deadlineOf (learnCreated codec st.sched.pendingm k.1 k.2.1 k.2.2)
        st.sched.delay)

noncomputable def interpretExtra (codec : Codec.Bytes Message)
    (params : List (Option CoreAPI.Parameters))
    (st : State) : AbstractCoreReq.ExtraState :=
  { params := interpretParams st.nodes,
    clocks := clocksOf st,
    learn := learnOf codec st }

def interpretNodeHelper (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) :
    AbstractCoreReq.Node :=
  { time := node.time,
    sent := node.sent,
    held := node.held.toMap,
    arrivals := node.arrivals,
    inflight := node.inflight.toMap,
    load := node.load,
    allocation := node.allocation.toMap,
    since := node.since.toMap,
    proposed := node.proposed,
    epoch := node.epoch,
    ecert := node.ecert,
    suspected := node.suspected,
    top := node.top,
    slots := node.slots,
    awake := node.awake,
    wm := node.wm,
    wmcert := node.wmcert }

def interpretNode (codec : Codec.Bytes Message)
    (params : List (Option CoreAPI.Parameters))
    (st : State) (id : NodeID)
    (node : CoreReqImplementation.Node) : AbstractCoreReq.Node :=
  interpretNodeHelper codec node

noncomputable def nextSt {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes Message) (st : State)
    (tr : Transition Nonce) : State :=
  EnumeratedNetwork.nextState crypto
    addr ((CoreReqImplementation.program (Env := Buffer)
      (LazySig := LazySignature)).handle codec) st tr

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce) : AbstractCoreReq.ExtraTransition :=
  { learn := learnOf codec (nextSt crypto addr codec st tr) }

structure Tx where
  dest : NodeID
  msg : Runtime.Message
  sigs : List LazySignature
  deriving DecidableEq, Repr, Inhabited

abbrev TxBuf := Finset Tx

def lift (d : Runtime.Directory.Indexed) (S : TxBuf) : EnumeratedNetwork.Buffer :=
  (S.filter (fun t => t.dest < d.size)).image
    (fun t => ({ dest := d.address! t.dest, msg := t.msg, sigs := t.sigs } :
      EnumeratedNetwork.Transmission))

def stepTime (st : State) (dest : Nat) : Time :=
  if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0

def timerMeasure (st : State) (src : NodeID)
    (snode : CoreReqImplementation.Node) (base : Nat) : (Nat × Nat) ×
      EnumeratedNetwork.Task :=
  CoreTimer.measure st src (snode.params.duration + snode.sent) base

def gossipMsg (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) : Runtime.Message :=
  codec.enc (.epochCert (epoch := node.epoch) (cert := node.ecert))

def relayLeader (node : CoreReqImplementation.Node) : NodeID :=
  ProtocolDefinitions.leader (leader0 := node.params.leader0)
    (size := node.params.size) (view := node.epoch)

def relayMsg (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (key : Key) : Runtime.Message :=
  codec.enc (.relay (proof := (node.held.get! key).2))

noncomputable def evCreated (pendingm : Finset EnumeratedNetwork.MessageEvent)
    (dest : NodeID) (src : NodeID) (msg : Runtime.Message) : Finset Nat :=
  (pendingm.filter (fun e => e.dest = dest ∧ e.src = src ∧ e.msg = msg ∧
    e.sigs = [])).image (fun e => e.created)

def ev (created : Nat) (dest : NodeID) (src : NodeID)
    (msg : Runtime.Message) : EnumeratedNetwork.MessageEvent :=
  { created := created, dest := dest, src := src, msg := msg, sigs := [] }

def GossipActive (st : State) (src : NodeID) (dest : NodeID) (epoch : Nat) :
    Prop :=
  st.sched.stable = true ∧
  src < st.nodes.length ∧ st.nodes[src]!.isSome = true ∧
  dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
  st.nodes[src]!.get!.epoch = epoch ∧
  st.nodes[dest]!.get!.epoch < epoch

noncomputable def gossipMeasure (codec : Codec.Bytes Message)
    (st : State) (src : NodeID)
    (dest : NodeID) (epoch : Nat) : (Nat × Nat) × EnumeratedNetwork.Task :=
  if ¬ GossipActive st src dest epoch then
    ((0, 0), .stabilizeF)
  else
    let sn := st.nodes[src]!.get!
    let msg := gossipMsg codec sn
    let created := evCreated st.sched.pendingm dest src msg
    if created.card > 0 then
      ((0, 1), .messageF (ev (Set_.min_ created) dest src msg))
    else
      timerMeasure st src sn 0

def SuspectActive (st : State) (id : NodeID) (key : Key) (epoch : Nat) : Prop :=
  st.sched.stable = true ∧
  id < st.nodes.length ∧
  st.nodes[id]!.isSome = true ∧
  let n := st.nodes[id]!.get!
  n.epoch = epoch ∧
  n.suspected ≤ n.epoch ∧
  key ∈ n.held ∧
  key ∈ n.since

def suspectDeadline (n : CoreReqImplementation.Node) (key : Key) : Nat :=
  n.since.get! key + CoreReqImplementation.bound n + 1

noncomputable def suspectMeasure (st : State)
    (id : NodeID) (key : Key) (epoch : Nat) :
    (Nat × Nat) × EnumeratedNetwork.Task :=
  if ¬ SuspectActive st id key epoch then
    ((0, 0), .stabilizeF)
  else
    let n := st.nodes[id]!.get!
    let T := suspectDeadline n key
    if st.sched.time < T then
      ((1, T - st.sched.time), .tickF)
    else if id ∉ st.sched.donet then
      ((0, T + 3), .timeoutF id)
    else if st.sched.donet.get! id < T then
      ((0, T - st.sched.donet.get! id + 2), .timeoutF id)
    else if st.sched.donet.get! id < st.sched.time then
      ((0, 1), .timeoutF id)
    else
      ((0, 2), .tickF)

noncomputable def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (params : List (Option CoreAPI.Parameters))
    (task : AbstractCoreReq.Task) (st : State) :
    (Nat × Nat) × EnumeratedNetwork.Task :=
  match task with
  | .gossipF src dest epoch => gossipMeasure codec st src dest epoch
  | .suspectF id key epoch => suspectMeasure st id key epoch

def ReplicaOk (node : CoreReqImplementation.Node) : Prop :=
  ∀ key, key ∈ node.held → key ∈ node.arrivals ∧ key ∈ node.since ∧
    key.1 < node.params.issuers

structure NodeInvar (st : State) (node : CoreReqImplementation.Node)
    (id : Nat) : Prop where
  size : node.params.size = st.nodes.length
  nodeId : node.params.id = id
  duration : node.params.duration = (interpretParams st.nodes).duration
  capacity : node.params.capacity = (interpretParams st.nodes).capacity
  allotment : node.params.allotment = (interpretParams st.nodes).allotment
  vduration : node.params.vduration = (interpretParams st.nodes).vduration
  leader0 : node.params.leader0 = (interpretParams st.nodes).leader0
  time : node.time ≤ stepTime st id
  replica : ReplicaOk node
  period : node.params.period = (interpretParams st.nodes).period
  window : node.params.window = (interpretParams st.nodes).window
  issuers : node.params.issuers = (interpretParams st.nodes).issuers
  asleep : node.awake = false → node = CoreReqImplementation.init node.params

def NodesInvar (st : State) : Prop :=
  ∀ id : Nat, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    NodeInvar st st.nodes[id]!.get! id

structure NetInvar (st : State) : Prop where
  donet : ∀ id, id ∈ st.sched.donet → st.sched.donet.get! id ≤ st.sched.time
  created : ∀ e, e ∈ st.sched.pendingm → e.created ≤ st.sched.time

structure PendInvar (st : State) : Prop where
  fresh : ∀ e, e ∈ st.sched.pendingm ∧ e.dest < st.nodes.length →
    st.sched.time ≤ e.created + st.sched.delay + 1
  honest : ∀ e, e ∈ st.sched.pendingm → HonestAt st.nodes e.src

abbrev NodesAtDir {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (st : State) : Prop :=
  EnumeratedNetwork.NodesAtDirectory
    (fun n : CoreReqImplementation.Node => n.params.dir) crypto addr st

structure Invar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes Message)
    (params : List (Option CoreAPI.Parameters))
    (st : State) : Prop where
  nodes : NodesInvar st
  net : NetInvar st
  dir : NodesAtDir crypto addr st
  pend : PendInvar st

abbrev Route (Nonce : Type) := ProofBuilder.Route
  CoreAPI.Parameters CoreReqImplementation.Node
  AbstractCoreReq.ExtraState AbstractCoreReq.ExtraTransition
  AbstractCoreReq.Node Message CoreReqAPI.Context Nonce
  AbstractCoreReq.Task (Nat × Nat)

noncomputable def refinement {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) : Route Nonce :=
  { pfx0 := (0, 0),
    Less := Orders.NatNat,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := fun _ => interpretTransition crypto addr,
    measure := measure_,
    Invar := Invar crypto addr }

end CoreReqRemoveNetwork
