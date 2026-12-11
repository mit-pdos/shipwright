import FrameworkTest.PayAPI
import Framework.Link.Abstract

open Runtime (NodeID Event Signature)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractPay

structure Parameters where
  size : NodeID
  capacity : ServiceAPI.SeqNum
  allotment : ServiceAPI.SeqNum
  period : ServiceAPI.SeqNum
  window : ServiceAPI.SeqNum
  init : PayAPI.Balances

structure Ledger where
  balances : PayAPI.Balances
  receipts : List (List PayAPI.Receipt)

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  ledger : Ledger

structure Node where
  issued : List PayAPI.Transaction
  notified : ServiceAPI.Counter

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id : Nat, ∀ h : id < nodes.length ∧ nodes[id]!.isSome = true,
    ((nodes[id]!.get h.2).issued = []) ∧
    ((nodes[id]!.get h.2).notified = 0)

def Init {Private : Type} (params : List (Option PayAPI.Parameters))
    (st : State Private) : Prop :=
  st.extra.ledger.balances = st.extra.params.init ∧
  st.extra.ledger.receipts = Dafny.Seq.gen st.extra.params.size (fun _ => []) ∧
  InitNodes st.nodes

structure ExtraTransition (Private : Type) where
  priv : Private
  batch : List (NodeID × PayAPI.Transaction)

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition PayAPI.Context Nonce (ExtraTransition Private)

structure Task where
  notifyF ::
  src : NodeID
  cnt : ServiceAPI.Counter

structure PrivateCall (Private : Type) where
  notify : Private → NodeID → Runtime.Message → List Signature →
    ServiceAPI.Counter

def apply {Private : Type} (st : State Private) (ledger : Ledger)
    (src : NodeID) (txn : PayAPI.Transaction) : Option Ledger :=
  if src < st.nodes.length ∧ src < ledger.receipts.length then
    let cnt := (ledger.receipts[src]!).length
    if st.nodes[src]!.isNone = true ∨
        ∃ h : st.nodes[src]!.isSome = true, cnt <
          (st.nodes[src]!.get h).issued.length then
      let txn := match st.nodes[src]! with
        | some node => node.issued[cnt]!
        | none => txn
      let (balances, receipt) :=
        PayAPI.execute ledger.balances { src := src, op := txn, cnt := cnt }
      some { balances := balances,
             receipts :=
               ledger.receipts.set src (ledger.receipts[src]! ++ [receipt]) }
    else
      none
  else
    none

def applyBatch {Private : Type} (st : State Private) (ledger : Ledger)
    (batch : List (NodeID × PayAPI.Transaction)) : Option Ledger :=
  if h : batch.length = 0 then
    some ledger
  else
    let next := apply st ledger (batch[0]'(by omega)).1 (batch[0]'(by omega)).2
    match next with
    | some v => applyBatch st v (batch.drop 1)
    | none => none
termination_by batch.length
decreasing_by simp only [List.length_drop]; omega

def nextBase {Private Nonce : Type} (pcall : PrivateCall Private)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => { st.extra with priv := tr.abs.priv }
  | .local_ _ _ _ =>
    let ledger := applyBatch st st.extra.ledger tr.abs.batch
    match ledger with
    | some v => { st.extra with priv := tr.abs.priv, ledger := v }
    | none => { st.extra with priv := tr.abs.priv }

def NotifyOk {Private : Type} (st : State Private)
    (id : NodeID) (node : Node) (cnt' : ServiceAPI.Counter) : Prop :=
  cnt' ≤ node.issued.length ∧
  id < st.extra.ledger.receipts.length ∧
  cnt' ≤ (st.extra.ledger.receipts[id]!).length

noncomputable def nextNode {Private Nonce : Type} (pcall : PrivateCall Private)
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
        match evt with
        | .message msg sigs =>
          let cnt' := node.notified + pcall.notify st.extra.priv id msg sigs
          if NotifyOk st id node
              cnt' then { node with notified := cnt' } else node
        | _ => node
      | .timeout _ => node

def ServiceConfigured (params : Parameters) : Prop :=
  params.capacity > 0 ∧
  params.allotment > 0 ∧
  params.allotment * params.size < params.capacity ∧
  0 < params.period ∧
  params.period < params.window

def FairNotifyHelper {Private Nonce : Type}
    (crypto : Cryptosystem Nonce) (pcall : PrivateCall Private)
    (st : State Private) (tr : Transition Private Nonce) (src : NodeID)
    (cnt : ServiceAPI.Counter) : Prop :=
  ∀ h : src < st.nodes.length ∧ st.nodes[src]!.isSome = true,
    (st.nodes[src]!.get h.2).notified ≤ cnt ∧
    cnt < (st.nodes[src]!.get h.2).issued.length ∧
    ServiceConfigured st.extra.params ∧
    st.stable = true
    →
    match tr.base with
    | .local_ dest _ (.message _ _ _ _) =>
      dest = src ∧
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      match evt with
      | .message msg sigs =>
        let cnt' := (st.nodes[src]!.get h.2).notified +
            pcall.notify st.extra.priv src msg sigs
        cnt < cnt' ∧
        NotifyOk st src (st.nodes[src]!.get h.2) cnt'
      | _ => False
    | _ => False

def Fair {Private Nonce : Type} (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  FairNotifyHelper crypto pcall st tr task.src task.cnt

noncomputable def receipts {Private : Type} (pcall : PrivateCall Private)
    (st : State Private) (id : NodeID) (evt : Event)
    (node : Node) : List PayAPI.Receipt :=
  match evt with
  | .message msg sigs =>
    let delta := pcall.notify st.extra.priv id msg sigs
    if NotifyOk st id node (node.notified + delta) then
      Dafny.Seq.slice (st.extra.ledger.receipts[id]!) node.notified
          (node.notified + delta)
    else
      []
  | _ => []

def QueryValid {Private : Type} (pcall : PrivateCall Private)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : PayAPI.Query) : Prop :=
  if h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true then
    query.receipts () = receipts pcall st id evt (st.nodes[id]!.get h.2)
  else
    True

abbrev sig (PC Private M : Type) : ProofBuilder.Sig PayAPI.Parameters PC M :=
  .mk (ExtraState Private) (ExtraTransition Private) Node PayAPI.Context
    PayAPI.Query Task

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

noncomputable def spec {Private Message Nonce : Type} :
    Vertex (Codec.Bytes Message → PrivateCall Private) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ params => Init params,
      Qyp := fun _ codec pcall0 => QueryValid (pcall0 codec),
      extra' := fun _ codec pcall0 => nextBase (pcall0 codec),
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto }

def ParamInit (params0 : PayAPI.Parameters) (params1 : PayAPI.Parameters) :
    Prop :=
  params0.leader = params1.leader ∧
  params0.cduration = params1.cduration ∧
  params0.vduration = params1.vduration ∧
  params0.capacity = params1.capacity ∧
  params0.allotment = params1.allotment ∧
  params0.period = params1.period ∧
  params0.window = params1.window ∧
  params0.init = params1.init

def ParamsInit (params : List (Option PayAPI.Parameters))
    (pp : PayAPI.Parameters) : Prop :=
  ∀ id : Nat, ∀ h : id < params.length ∧ params[id]!.isSome = true,
    ParamInit (params[id]!.get h.2) pp ∧
    (params[id]!.get h.2).size = params.length ∧
    (params[id]!.get h.2).id = id

def honestParams (params : List (Option PayAPI.Parameters)) : Partition.T :=
  Dafny.Seq.gen params.length (fun i : Fin params.length => params[i].isSome)

def ParamsOk (params : List (Option PayAPI.Parameters)) : Prop :=
  let honest := honestParams params
  (∃ id : Nat, ∃ h : id < params.length ∧ params[id]!.isSome = true,
    ParamsInit params (params[id]!.get h.2)) ∧
  Quorum.supermajority honest.length (Partition.count honest) = true

theorem apply_conserves {Private : Type} (st : State Private) (ledger : Ledger)
    (src : NodeID) (txn : PayAPI.Transaction)
    (h : (apply st ledger src txn).isSome = true) :
    PayAPI.total ((apply st ledger src txn).get h).balances =
      PayAPI.total ledger.balances := by
  have key : ∀ l, apply st ledger src txn = some l →
      PayAPI.total l.balances = PayAPI.total ledger.balances := by
    intro l hl
    unfold apply at hl
    split_ifs at hl
    dsimp only at hl
    split_ifs at hl
    all_goals
      split at hl
      all_goals
        cases hl
        exact (PayAPI.total_stable _ _).symm
  exact key _ (Option.some_get h).symm

theorem batch_conserves {Private : Type} (st : State Private) (ledger : Ledger)
    (batch : List (NodeID × PayAPI.Transaction))
    (h : (applyBatch st ledger batch).isSome = true) :
    PayAPI.total ((applyBatch st ledger batch).get h).balances =
      PayAPI.total ledger.balances := by
  have key : ∀ (n : Nat) (ledger : Ledger)
      (batch : List (NodeID × PayAPI.Transaction)),
      batch.length = n → ∀ l, applyBatch st ledger batch = some l →
      PayAPI.total l.balances = PayAPI.total ledger.balances := by
    intro n
    induction n with
    | zero =>
      intro ledger batch hn l hl
      rw [applyBatch] at hl
      simp only [hn, ↓reduceDIte, Option.some.injEq] at hl
      subst hl
      rfl
    | succ n ih =>
      intro ledger batch hn l hl
      rw [applyBatch] at hl
      simp only [hn, Nat.add_one_ne_zero, ↓reduceDIte] at hl
      split at hl
      next v hv =>
        have e1 := apply_conserves st ledger _ _ (by rw [hv]; rfl)
        simp only [hv, Option.get_some] at e1
        rw [ih v (batch.drop 1) (by simp [hn]) l hl, e1]
      · simp at hl
  exact key _ ledger batch rfl _ (Option.some_get h).symm

theorem nextBase_conserves {Private Nonce : Type} (pcall : PrivateCall Private)
    (st : State Private) (tr : Transition Private Nonce) :
    PayAPI.total (nextBase pcall st tr).ledger.balances =
      PayAPI.total st.extra.ledger.balances := by
  unfold nextBase
  split
  · rfl
  · dsimp only
    split
    next v hv =>
      have e :=
          batch_conserves st st.extra.ledger tr.abs.batch (by rw [hv]; rfl)
      simp only [hv, Option.get_some] at e
      exact e
    · rfl

end AbstractPay
