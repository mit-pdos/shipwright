import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.OptionalBroadcastAPI
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractOptionalBroadcast

variable {Private Message Nonce : Type}

variable {PrivParams : Type}

structure Parameters where
  client : NodeID
  interval : Time
  leader0 : NodeID
  duration0 : NodeID
  deriving DecidableEq, Repr, Inhabited

def leader (params : Parameters) (size : NodeID) : NodeID :=
  ProtocolDefinitions.leader (leader0 := params.leader0)
    (size := size) (view := 0)

structure Node where
  deriving DecidableEq, Repr, Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  send : Option ProtocolDefinitions.Value
  recv : Bool
  tsync : Bool
  sync : Bool
  committing : Bool

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure ExtraTransition (Private : Type) where
  priv : Private
  tsync : Bool
  sync : Bool
  committing : Bool

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition OptionalBroadcastAPI.Context Nonce
    (ExtraTransition Private)

set_option linter.dupNamespace false in
inductive Task where
  | task
  deriving DecidableEq, Repr, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig (OptionalBroadcastAPI.Parameters PrivParams) PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := OptionalBroadcastAPI.Context
  Query := OptionalBroadcastAPI.Query
  Task := Task
  Pub := OptionalBroadcastAPI.PublicParameters
  toPublic := OptionalBroadcastAPI.Parameters.toPublicParameters
  paramsOf := fun e => { client := e.params.client }

abbrev Vertex (PC PrivParams Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig (PrivParams := PrivParams) PC Private Message) Nonce

def Init (st : State Private) : Prop :=
  st.extra.send.isNone = true ∧
  ¬ st.extra.recv = true

def TickOk (st : State Private) : Prop :=
  st.stable = true ∧ st.extra.send.isSome = true → st.extra.tsync = true ∧
    st.extra.sync = true

structure StateProxy (Private : Type) where
  extra : ExtraState Private
  size : NodeID
  clientok : Bool
  leaderok : Bool
  stable : Bool
  delay : Time

structure PrivateCall (Private : Type) where
  recv : Private → NodeID → Runtime.Message → List Signature → Option ViewValue

noncomputable def proxy (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private) : StateProxy Private :=
  let client := st.extra.params.client
  let leader := AbstractOptionalBroadcast.leader st.extra.params st.nodes.length
  let clientok := decide (∃ node : Node, HonestNode st.nodes client node)
  let leaderok := decide (∃ node : Node, HonestNode st.nodes leader node)
  { extra := st.extra, size := st.nodes.length, clientok := clientok,
      leaderok := leaderok,
    stable := st.stable, delay := st.delay }

def nextNode (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) (id : NodeID) (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if id = dest then
      node
    else
      node
  | .global _ => node

def RequestSendOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx .interrupt =>
    st.clientok = true ∧
    dest = st.extra.params.client ∧
    st.extra.send.isNone = true ∧
    (match ctx.interrupt () with | .send _ _ => True | .noop => False)
  | _ => False

def intervalBound (delay : Time) : Time :=
  delay

def delayBound (delay : Time) : Time :=
  (delay + delay + delay + delay + delay + delay + delay + delay +
      intervalBound delay) + 10

def SetCommitting (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (tr : Transition Private Nonce) : Prop :=
  let duration :=
    ProtocolDefinitions.duration (duration0 := st.extra.params.duration0)
    (size := st.size) (view := 0)
  let _evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let newsend := RequestSendOk st tr
  st.stable = true ∧
  st.extra.sync = true ∧
  st.leaderok = true ∧
  st.extra.params.interval ≤ intervalBound st.delay ∧
  delayBound st.delay < duration ∧
  newsend

def TerminateOk (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (st : StateProxy Private) (id : NodeID) (evt : Event) : Prop :=
  match evt with
  | .message msg sigs =>
    (codec.dec msg).isSome = true ∧
    id = st.extra.params.client ∧
    (let resp := pcall.recv st.extra.priv id msg sigs
     resp.isSome = true ∧
     (st.extra.committing = true ∧ resp.isSome = true →
         resp.get!.isSome = true) ∧
     (resp.get!.isSome = true →
       (st.extra.send.isSome = true ∧ resp.get! = some st.extra.send.get!)))
  | _ => False

noncomputable def nextExtra (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (tr : Transition Private Nonce)
    (nodes' : List (Option Node)) : ExtraState Private :=
  match tr.base with
  | .local_ dest ctx _ =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let ctrl := ctx.interrupt ()
    let newsend := RequestSendOk st tr
    let send :=
      if newsend then
        (match ctrl with
         | .send val _ => some val
         | .noop => st.extra.send)
      else st.extra.send
    let recv := st.extra.recv || decide (TerminateOk codec pcall st dest evt)
    let sync := st.extra.sync || tr.abs.sync
    let committing := (st.stable && st.extra.committing) ||
      decide (SetCommitting pcall crypto codec st tr) || tr.abs.committing
    { st.extra with priv := tr.abs.priv, send := send, recv := recv,
                     tsync := tr.abs.tsync,
                    sync := sync, committing := committing }
  | .global _ =>
    st.extra

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global g =>
    match g with
    | .noop => st.extra
    | _ =>
      let sync := (st.stable && st.extra.sync) || tr.abs.sync
      let committing := (st.stable && st.extra.committing) || tr.abs.committing
      { st.extra with priv := tr.abs.priv, sync := sync, tsync := tr.abs.tsync,
                      committing := committing }
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun node =>
        let node' := node
        let nodes' := st.nodes.set dest (some node')
        nextExtra pcall crypto codec (proxy pcall crypto st) tr nodes')
      st.extra

def FairHelper (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (st : StateProxy Private) (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  (st.extra.send.isSome = true ∧ ¬ st.extra.recv = true ∧ st.clientok = true ∧
   st.stable = true)
  →
  (match tr.base with
   | .local_ dest _ (.message _ _ _ _) =>
     dest = st.extra.params.client ∧
     TerminateOk codec pcall st dest evt
   | _ => False)

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (_task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  FairHelper crypto codec pcall (proxy pcall crypto st) tr

def NowTerminateOk (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (id : NodeID) (evt : Event)
    (node : Node) (terminate : Option ViewValue) : Prop :=
  (terminate.isSome = true ↔ TerminateOk codec pcall st id evt) ∧
  (terminate.isSome = true →
    match evt with
    | .message msg sigs => terminate = pcall.recv st.extra.priv id msg sigs
    | _ => False)

def QueryValidHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (id : NodeID) (evt : Event)
    (query : OptionalBroadcastAPI.Query) (node : Node) : Prop :=
  NowTerminateOk pcall crypto codec st id evt node (query.nowTerminate.get ())

def QueryValid (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : OptionalBroadcastAPI.Query) : Prop :=
  ifHonest st.nodes id
    (QueryValidHelper pcall crypto codec (proxy pcall crypto st) id evt query)
    True

noncomputable abbrev behavior :
    ProofBuilder.Behavior (sig (PrivParams := PrivParams)
      (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Behavior.build
    { Init := fun _ _ => Init,
      Tickp := TickOk,
      Qyp := fun crypto codec pcall0 => QueryValid (pcall0 codec) crypto codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) PrivParams Private
      Message Nonce :=
  ProofBuilder.Vertex.ofBehavior behavior

noncomputable def proofSpec : ProofBuilder.Spec (sig (PrivParams := PrivParams)
        (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractOptionalBroadcast
