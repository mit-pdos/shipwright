import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.BroadcastAPI
import Framework.Link.Spec

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem)

open Classical

namespace AbstractBroadcast

variable {Private Message Nonce : Type}

variable {PrivParams : Type}

abbrev Parameters := BroadcastAPI.PublicParameters

structure Node where
  deriving DecidableEq, Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  send : Option ProtocolDefinitions.Value
  recv : Bool

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure ExtraTransition (Private : Type) where
  priv : Private

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition BroadcastAPI.Context Nonce
    (ExtraTransition Private)

set_option linter.dupNamespace false in
inductive Task where
  | task
  deriving DecidableEq, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig (BroadcastAPI.Parameters PrivParams) PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := BroadcastAPI.Context
  Query := BroadcastAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := BroadcastAPI.Parameters.toPublicParameters
  paramsOf := (·.params)

abbrev Vertex (PC PrivParams Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig (PrivParams := PrivParams) PC Private Message) Nonce

def Init (st : State Private) : Prop :=
  st.extra.send.isNone = true ∧
  ¬ st.extra.recv = true

structure StateProxy (Private : Type) where
  extra : ExtraState Private
  clientok : Bool
  stable : Bool

structure PrivateCall (Private : Type) where
  recv : Private → NodeID → Runtime.Message → List Signature → Option ViewValue

noncomputable def proxy (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private) : StateProxy Private :=
  let client := st.extra.params.client
  let clientok := decide (∃ node : Node, HonestNode st.nodes client node)
  { extra := st.extra, clientok := clientok, stable := st.stable }

def RequestSendOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx .interrupt =>
    st.clientok = true ∧
    dest = st.extra.params.client ∧
    st.extra.send.isNone = true ∧
    (match ctx.interrupt () with | .send _ => True | .noop => False)
  | _ => False

def TerminateOk (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (st : StateProxy Private) (id : NodeID) (evt : Event) : Prop :=
  match evt with
  | .message msg sigs =>
    (codec.dec msg).isSome = true ∧
    id = st.extra.params.client ∧
    (let resp := pcall.recv st.extra.priv id msg sigs
     resp.isSome = true ∧
     (st.clientok = true → resp.get!.isSome = true) ∧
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
         | .send val => some val
         | .noop => st.extra.send)
      else st.extra.send
    let recv := st.extra.recv || decide (TerminateOk codec pcall st dest evt)
    { st.extra with priv := tr.abs.priv, send := send, recv := recv }
  | .global _ =>
    st.extra

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global g =>
    match g with
    | .noop => st.extra
    | _ => { st.extra with priv := tr.abs.priv }
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun node =>
        let nodes' := st.nodes.set dest (some node)
        nextExtra pcall crypto codec (proxy pcall crypto st) tr nodes')
      st.extra

def FairHelper (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (st : StateProxy Private) (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  st.extra.send.isSome = true ∧
  ¬ st.extra.recv = true ∧
  st.clientok = true ∧
  st.stable = true
  →
  match tr.base with
  | .local_ dest _ (.message _ _ _ _) =>
    dest = st.extra.params.client ∧
    TerminateOk codec pcall st dest evt
  | _ => False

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
    (query : BroadcastAPI.Query) (node : Node) : Prop :=
  NowTerminateOk pcall crypto codec st id evt node (query.nowTerminate.get ())

def QueryValid (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : BroadcastAPI.Query) : Prop :=
  ifHonest st.nodes id
    (QueryValidHelper pcall crypto codec (proxy pcall crypto st) id evt query)
    True

noncomputable abbrev behavior :
    ProofBuilder.Behavior (sig (PrivParams := PrivParams)
      (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Behavior.build
    { Init := fun _ _ => Init,
      Qyp := fun crypto codec pcall0 => QueryValid (pcall0 codec) crypto codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) PrivParams Private
      Message Nonce :=
  ProofBuilder.Vertex.ofBehavior behavior

noncomputable def proofSpec : ProofBuilder.Spec (sig (PrivParams := PrivParams)
        (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractBroadcast
