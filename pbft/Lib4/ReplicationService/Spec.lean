import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.ReplicationServiceAPI
import Framework.Link.Spec

open Runtime (NodeID PublicKey Event Signature)
open ProtocolDefinitions (Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractReplicationService

variable {Private Message Nonce : Type} {T : ReplicationServiceAPI.ServiceType}

variable {PrivParams : Type}

abbrev Parameters (T : ReplicationServiceAPI.ServiceType) :=
  ReplicationServiceAPI.PublicParameters T.Machine

structure ExtraState (Private : Type) (T : ReplicationServiceAPI.ServiceType)
    where
  params : Parameters T
  priv : Private

  lmach : ReplicationServiceAPI.Logged T

structure Node (T : ReplicationServiceAPI.ServiceType) where
  issued : List T.Operation
  notified : Counter

abbrev State (Private : Type) (T : ReplicationServiceAPI.ServiceType) :=
  ProofBuilder.AbstractState (ExtraState Private T) (Node T)

def InitNodes (nodes : List (Option (Node T))) : Prop :=
  ∀ (id : Nat) (node : Node T), HonestNode nodes id node →
    node.issued = [] ∧ node.notified = 0

def NodeOfKey (crypto : Cryptosystem Nonce) (st : State Private T)
    (k : PublicKey) (node : Node T) : Prop :=
  ∃ i, crypto.members.rank? k = some i ∧ HonestNode st.nodes i node

def Init (st : State Private T) : Prop :=
  st.extra.lmach.mach = st.extra.params.init ∧
  st.extra.lmach.done = Dafny.Seq.gen st.nodes.length (fun _ => []) ∧
  InitNodes st.nodes

structure ExtraTransition (Private : Type)
    (T : ReplicationServiceAPI.ServiceType) where
  priv : Private
  ops : List (PublicKey × T.Operation)

abbrev Transition (Private : Type) (T : ReplicationServiceAPI.ServiceType)
    (Nonce : Type) :=
  AbstractNetwork.Transition (ReplicationServiceAPI.Context T.Operation) Nonce
    (ExtraTransition Private T)

structure Task where
  notifyF ::
  src : PublicKey
  cnt : Counter

structure PrivateCall (Private : Type) where
  notify : Private → PublicKey → Runtime.Message → List Signature → Counter

def execAll (S : ReplicationServiceAPI.Service) (crypto : Cryptosystem Nonce)
    (st : State Private S.toServiceType) :
    List (PublicKey × S.Operation) → ReplicationServiceAPI.Logged S.toServiceType →
      Option (ReplicationServiceAPI.Logged S.toServiceType)
  | [], lmach => some lmach
  | (src, op) :: ops, lmach =>
    match crypto.members.rank? src with
    | some i =>
      if i < st.nodes.length ∧ i < lmach.done.length then
        let cnt := (lmach.done[i]!).length
        let op? := match st.nodes[i]! with
          | some node => node.issued[cnt]?
          | none => some op
        match op? with
        | some op =>
          let (mach, result) :=
              S.update crypto.members lmach.mach
                { src := src, op := op, cnt := cnt }
          execAll S crypto st ops
            { mach := mach, done := lmach.done.set i
                (lmach.done[i]! ++ [result]) }
        | none => none
      else
        none
    | none => none

abbrev sig (PC Private : Type) (T : ReplicationServiceAPI.ServiceType)
    (M : Type) :
    ProofBuilder.Sig (ReplicationServiceAPI.Parameters PrivParams T.Machine) PC
      M
      where
  ExtraState := ExtraState Private T
  ExtraTransition := ExtraTransition Private T
  Node := Node T
  Context := ReplicationServiceAPI.Context T.Operation
  Query := ReplicationServiceAPI.Query T.Operation T.Result
  Task := Task
  Pub := Parameters T
  toPublic := ReplicationServiceAPI.Parameters.toPublicParameters
  paramsOf := (·.params)

abbrev Vertex (PC PrivParams Private : Type)
    (T : ReplicationServiceAPI.ServiceType) (Message Nonce : Type) :=
  ProofBuilder.Vertex (sig (PrivParams := PrivParams) PC Private T Message)
    Nonce

def nextBase (S : ReplicationServiceAPI.Service) (crypto : Cryptosystem Nonce)
    (st : State Private S.toServiceType)
    (tr : Transition Private S.toServiceType Nonce) :
    ExtraState Private S.toServiceType :=
  match tr.base with
  | .global _ => { st.extra with priv := tr.abs.priv }
  | .local_ _ _ _ =>
    match execAll S crypto st tr.abs.ops st.extra.lmach with
    | some lmach => { st.extra with priv := tr.abs.priv, lmach := lmach }
    | none => { st.extra with priv := tr.abs.priv }

def notifiedAfter (pcall : PrivateCall Private) (st : State Private T)
    (k : PublicKey) (msg : Runtime.Message)
    (sigs : List Signature) (node : Node T) : Counter :=
  node.notified + pcall.notify st.extra.priv k msg sigs

def Deliverable (crypto : Cryptosystem Nonce) (st : State Private T)
    (k : PublicKey) (node : Node T) (cnt' : Counter) : Prop :=
  cnt' ≤ node.issued.length ∧
  ∃ i, crypto.members.rank? k = some i ∧ i < st.extra.lmach.done.length ∧
    cnt' ≤ (st.extra.lmach.done[i]!).length

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private T)
    (tr : Transition Private T Nonce) (id : NodeID) (node : Node T) : Node T :=
  match tr.base with
  | .global _ => node
  | .local_ dest ctx l =>
    if ¬ dest = id then
      node
    else
      match l with
      | .interrupt =>
        let op := ctx.issue ()
        match op with
        | some v => { node with issued := node.issued ++ [v] }
        | none => node
      | .message _ _ _ _ =>
        let evt := EnumeratedNetwork.transitionEvent crypto tr.base
        match evt, crypto.members.key? id with
        | .message msg sigs, some k =>
          let cnt' := notifiedAfter pcall st k msg sigs node
          if Deliverable crypto st k node
              cnt' then { node with notified := cnt' } else node
        | _, _ => node
      | .timeout _ => node

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (task : Task) (st : State Private T) (tr : Transition Private T Nonce) :
    Prop :=
  ∀ node : Node T, NodeOfKey crypto st task.src node →
    node.notified ≤ task.cnt ∧
    task.cnt < node.issued.length ∧
    st.stable = true
    →
    match tr.base with
    | .local_ dest _ (.message _ _ _ _) =>
      crypto.members.rank? task.src = some dest ∧
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      match evt with
      | .message msg sigs =>
        let cnt' := notifiedAfter pcall st task.src msg sigs node
        task.cnt < cnt' ∧ Deliverable crypto st task.src node cnt'
      | _ => False
    | _ => False

noncomputable def notifications (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private T) (id : NodeID)
    (evt : Event) (node : Node T) : List T.Result :=
  match evt, crypto.members.key? id with
  | .message msg sigs, some k =>
    let cnt' := notifiedAfter pcall st k msg sigs node
    if Deliverable crypto st k node cnt' then
      Dafny.Seq.slice (st.extra.lmach.done[id]!) node.notified cnt'
    else
      []
  | _, _ => []

def QueryValid (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private T) (id : NodeID) (evt : Event)
    (query : ReplicationServiceAPI.Query T.Operation T.Result) : Prop :=
  ifHonest st.nodes id (fun node =>
    query.unused () = node.issued.length ∧
    query.notifications () = notifications pcall crypto st id evt node) True

noncomputable abbrev behavior (S : ReplicationServiceAPI.Service) :
    ProofBuilder.Behavior (sig (PrivParams := PrivParams)
      (Codec.Bytes Message → PrivateCall Private) Private S.toServiceType
      Message) Nonce :=
  ProofBuilder.Behavior.build
    { Init := fun _ _ => Init,
      Qyp := fun crypto codec pcall0 => QueryValid (pcall0 codec) crypto,
      extra' := fun crypto _ _ => nextBase S crypto,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto }

noncomputable def spec (S : ReplicationServiceAPI.Service) :
    Vertex (Codec.Bytes Message → PrivateCall Private) PrivParams Private
      S.toServiceType Message Nonce :=
  ProofBuilder.Vertex.ofBehavior (behavior S)

noncomputable def proofSpec (S : ReplicationServiceAPI.Service) :
    ProofBuilder.Spec (sig (PrivParams := PrivParams)
        (Codec.Bytes Message → PrivateCall Private) Private S.toServiceType
        Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec S }

end AbstractReplicationService
