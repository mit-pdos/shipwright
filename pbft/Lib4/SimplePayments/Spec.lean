import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.SimplePaymentsAPI
import Framework.Link.Abstract

open Runtime (NodeID PublicKey Event Signature)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractSimplePayments

variable {Private Message Nonce : Type}

variable {PrivParams : Type}

structure Parameters where
  init : SimplePaymentsAPI.Amount
  user : PublicKey
  balances : PaymentsAPI.Balances

inductive Status where
  | idle
  | pending (dest : PublicKey) (amt : SimplePaymentsAPI.Amount)
  | completed (ok : Bool)

def Status.idle? : Status → Bool
  | .idle => true
  | _ => false

def Status.pending? : Status → Bool
  | .pending _ _ => true
  | _ => false

def Status.completed? : Status → Bool
  | .completed _ => true
  | _ => false

def Status.amt : Status → SimplePaymentsAPI.Amount
  | .pending _ amt => amt
  | _ => 0

def Status.ok : Status → Bool
  | .completed ok => ok
  | _ => false

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  paystat : Status
  balance : SimplePaymentsAPI.Amount

abbrev Node := Unit

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

def UserNode (crypto : Cryptosystem Nonce) (st : State Private) (id : NodeID) :
    Prop :=
  crypto.members.key? id = some st.extra.params.user

def UserRecord (p : SimplePaymentsAPI.Parameters PrivParams) (user : PublicKey)
    (i : NodeID) : Prop :=
  p.pay.dir.dir.key? i = some user

def Init (params : List (Option (SimplePaymentsAPI.Parameters PrivParams)))
    (st : State Private) : Prop :=
  st.extra.paystat = .idle ∧
  st.extra.balance = st.extra.params.init ∧
  (∀ i p, HonestNode params i p → UserRecord p st.extra.params.user i →
    st.extra.params.init = PaymentsAPI.lookup st.extra.params.balances
      st.extra.params.user)

structure PrivateCall (Private : Type) where
  notify : Private → NodeID → Runtime.Message → List Signature → Option Bool

def QueryValidHelper (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : SimplePaymentsAPI.Query) : Prop :=
  match evt with
  | .message msg sigs =>
    if UserNode crypto st id then
      (query.check () = pcall.notify st.extra.priv id msg sigs) ∧
      (∀ h : (query.check ()).isSome = true,
        st.extra.paystat = .completed ((query.check ()).get h))
    else
      (query.check ()).isNone = true
  | _ => (query.check ()).isNone = true

structure ExtraTransition (Private : Type) where
  priv : Private
  deposit : SimplePaymentsAPI.Amount
  withdraw : Bool
  ok : Bool

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition SimplePaymentsAPI.Context Nonce
    (ExtraTransition Private)

inductive Task (Operation : Type) where
  | notifyF

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig (SimplePaymentsAPI.Parameters PrivParams) PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := SimplePaymentsAPI.Context
  Query := SimplePaymentsAPI.Query
  Task := Task Private
  Pub := PublicKey × PaymentsAPI.Balances
  toPublic := fun p => (p.user, p.pay.init)
  paramsOf := fun e => (e.params.user, e.params.balances)

abbrev Vertex (PC PrivParams Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig (PrivParams := PrivParams) PC Private Message) Nonce

def QueryValid (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : SimplePaymentsAPI.Query) : Prop :=
  ifHonest st.nodes id
    (fun _ => QueryValidHelper pcall crypto st id evt query) True

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => { st.extra with priv := tr.abs.priv }
  | .local_ dest ctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let bal := st.extra.balance + tr.abs.deposit
    if st.extra.paystat.completed? = true ∧
        (match evt with
         | .message msg sigs =>
           UserNode crypto st dest ∧
           (pcall.notify st.extra.priv dest msg sigs).isSome = true
         | _ => False) then
      { st.extra with priv := tr.abs.priv, balance := bal, paystat := .idle }
    else if st.extra.paystat.pending? = true ∧ tr.abs.withdraw = true then
      let amt := st.extra.paystat.amt
      let ok :=
          if amt ≤ st.extra.balance then
        true else if amt > bal then false else tr.abs.ok
      let paystat := Status.completed ok
      let bal' := if paystat.ok then bal - amt else bal
      { st.extra with priv := tr.abs.priv, balance := bal', paystat := paystat }
    else if st.extra.paystat.idle? = true ∧
          (match l with | .interrupt => True | _ => False) ∧
        UserNode crypto st dest ∧ ∃ node, HonestNode st.nodes dest node then
      let pay := ctx.pay ()
      let paystat :=
        if h : pay.isSome = true ∧ st.extra.paystat.idle? = true then
          Status.pending (pay.get h.1).1 (pay.get h.1).2
        else
          st.extra.paystat
      { st.extra with priv := tr.abs.priv, balance := bal, paystat := paystat }
    else
      { st.extra with priv := tr.abs.priv, balance := bal }

def FairNotifyHelper (crypto : Cryptosystem Nonce)
    (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  let _evt := EnumeratedNetwork.transitionEvent crypto tr.base
  (∃ i node, UserNode crypto st i ∧ HonestNode st.nodes i node) ∧
  ¬ st.extra.paystat.idle? = true ∧
  st.stable = true
  →
  match tr.base with
  | .local_ dest _ (.message _ _ _ _) =>
    UserNode crypto st dest ∧
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    match evt with
    | .message msg sigs =>
      (pcall.notify st.extra.priv dest msg sigs).isSome = true
    | _ => False
  | _ => False

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (task : (Task Private)) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  FairNotifyHelper crypto pcall st tr

noncomputable abbrev behavior :
    ProofBuilder.Behavior (sig (PrivParams := PrivParams)
      (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Behavior.build
    { Init := fun _ params => Init params,
      Qyp := fun crypto codec pcall0 => QueryValid (pcall0 codec) crypto,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto }

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) PrivParams Private
      Message Nonce :=
  ProofBuilder.Vertex.ofBehavior behavior

noncomputable def proofSpec : ProofBuilder.Spec (sig (PrivParams := PrivParams)
        (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractSimplePayments
