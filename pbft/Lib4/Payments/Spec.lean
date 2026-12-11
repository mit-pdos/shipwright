import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.PaymentsAPI
import Framework.Link.Spec

open Runtime (NodeID PublicKey Event Signature)
open ProtocolDefinitions (Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractPayments

variable {Private Message Nonce : Type}

variable {PrivParams : Type}

abbrev Parameters := ReplicationServiceAPI.PublicParameters PaymentsAPI.Balances

structure Ledger where
  balances : PaymentsAPI.Balances
  receipts : List (List PaymentsAPI.Receipt)

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  ledger : Ledger

structure Node where
  issued : List PaymentsAPI.Transaction
  notified : Counter

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node →
    node.issued = [] ∧ node.notified = 0

def NodeOfKey (crypto : Cryptosystem Nonce) (st : State Private)
    (k : PublicKey) (node : Node) : Prop :=
  ∃ i, crypto.members.rank? k = some i ∧ HonestNode st.nodes i node

def Init (st : State Private) : Prop :=
  st.extra.ledger.balances = st.extra.params.init ∧
  st.extra.ledger.receipts = Dafny.Seq.gen st.nodes.length (fun _ => []) ∧
  InitNodes st.nodes

structure ExtraTransition (Private : Type) where
  priv : Private
  batch : List (PublicKey × PaymentsAPI.Transaction)

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition PaymentsAPI.Context Nonce (ExtraTransition Private)

structure Task where
  notifyF ::
  src : PublicKey
  cnt : Counter

structure PrivateCall (Private : Type) where
  notify : Private → PublicKey → Runtime.Message → List Signature → Counter

noncomputable def apply (dir : Runtime.Members) (st : State Private)
    (ledger : Ledger) (src : PublicKey) (txn : PaymentsAPI.Transaction) :
    Option Ledger :=
  match dir.rank? src with
  | some i =>
    if i < st.nodes.length ∧ i < ledger.receipts.length then
      let cnt := (ledger.receipts[i]!).length
      if st.nodes[i]!.isNone = true ∨
          ∃ node : Node, HonestNode st.nodes i node ∧
            cnt < node.issued.length then
        let txn := match st.nodes[i]! with
          | some node => node.issued[cnt]!
          | none => txn
        let (balances, receipt) := PaymentsAPI.execute dir ledger.balances
            { src := src, op := txn, cnt := cnt }
        some { balances := balances,
               receipts :=
                 ledger.receipts.set i (ledger.receipts[i]! ++ [receipt]) }
      else
        none
    else
      none
  | none => none

noncomputable def applyBatch (dir : Runtime.Members) (st : State Private)
    (ledger : Ledger) (batch : List (PublicKey × PaymentsAPI.Transaction)) :
    Option Ledger :=
  if h : batch.length = 0 then
    some ledger
  else
    let next :=
      apply dir st ledger (batch[0]'(by omega)).1 (batch[0]'(by omega)).2
    match next with
    | some v => applyBatch dir st v (batch.drop 1)
    | none => none
termination_by batch.length
decreasing_by simp only [List.length_drop]; omega

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig (PaymentsAPI.Parameters PrivParams) PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := PaymentsAPI.Context
  Query := PaymentsAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := ReplicationServiceAPI.Parameters.toPublicParameters
  paramsOf := (·.params)

abbrev Vertex (PC PrivParams Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig (PrivParams := PrivParams) PC Private Message) Nonce

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => { st.extra with priv := tr.abs.priv }
  | .local_ _ _ _ =>
    let ledger := applyBatch crypto.members st st.extra.ledger tr.abs.batch
    match ledger with
    | some v => { st.extra with priv := tr.abs.priv, ledger := v }
    | none => { st.extra with priv := tr.abs.priv }

def NotifyOk (crypto : Cryptosystem Nonce) (st : State Private) (k : PublicKey)
    (node : Node) (cnt' : Counter) : Prop :=
  cnt' ≤ node.issued.length ∧
  ∃ i, crypto.members.rank? k = some i ∧
    i < st.extra.ledger.receipts.length ∧
    cnt' ≤ (st.extra.ledger.receipts[i]!).length

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (id : NodeID) (node : Node) : Node :=
  match tr.base with
  | .global _ => node
  | .local_ dest ctx l =>
    if ¬ dest = id then
      node
    else
      match l with
      | .interrupt =>
        let txn := ctx.issue ()
        match txn with
        | some v => { node with issued := node.issued ++ [v] }
        | none => node
      | .message _ _ _ _ =>
        let evt := EnumeratedNetwork.transitionEvent crypto tr.base
        match evt, crypto.members.key? id with
        | .message msg sigs, some k =>
          let cnt' := node.notified + pcall.notify st.extra.priv k msg sigs
          if NotifyOk crypto st k node
              cnt' then { node with notified := cnt' } else node
        | _, _ => node
      | .timeout _ => node

def FairNotifyHelper (crypto : Cryptosystem Nonce)
    (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) (src : PublicKey) (cnt : Counter) : Prop :=
  ∀ node : Node, NodeOfKey crypto st src node → node.notified ≤ cnt ∧
    cnt < node.issued.length ∧
    st.stable = true
    →
    match tr.base with
    | .local_ dest _ (.message _ _ _ _) =>
      crypto.members.rank? src = some dest ∧
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      match evt with
      | .message msg sigs =>
        let cnt' := node.notified + pcall.notify st.extra.priv src msg sigs
        cnt < cnt' ∧
        NotifyOk crypto st src node cnt'
      | _ => False
    | _ => False

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  FairNotifyHelper crypto pcall st tr task.src task.cnt

noncomputable def receipts (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private) (id : NodeID)
    (evt : Event) (node : Node) : List PaymentsAPI.Receipt :=
  match evt, crypto.members.key? id with
  | .message msg sigs, some k =>
    let delta := pcall.notify st.extra.priv k msg sigs
    if NotifyOk crypto st k node (node.notified + delta) then
      Dafny.Seq.slice (st.extra.ledger.receipts[id]!) node.notified
          (node.notified + delta)
    else
      []
  | _, _ => []

def QueryValid (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : PaymentsAPI.Query) : Prop :=
  ifHonest st.nodes id
    (fun node => query.receipts () = receipts pcall crypto st id evt node) True

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) PrivParams Private
      Message Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ _ => Init,
      Qyp := fun crypto codec pcall0 => QueryValid (pcall0 codec) crypto,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto }

noncomputable def proofSpec : ProofBuilder.Spec (sig (PrivParams := PrivParams)
        (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractPayments
