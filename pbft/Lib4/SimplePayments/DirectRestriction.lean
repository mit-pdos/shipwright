import Lib4.PaymentLatch.Spec
import Lib4.Pbft3.ParamsQuorum
import Framework.HonestNodeProof
import Framework.Link.ParamsProof
import Lib4.OptionalBroadcast.Simplify
import Lib4.ReplicationService.Spec
import Lib4.Pbft3.SimplePaymentsDirectImplementation
import Lib4.SimplePayments.Spec
import Framework.Std.Lemmas
import Framework.Link.AbstractProof

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace SimplePaymentsDirectRestriction

def Transaction.pay? : PaymentsAPI.Transaction → Bool
  | .pay _ _ => true
  | .read_ => false

def Transaction.dest : PaymentsAPI.Transaction → Runtime.PublicKey
  | .pay dest _ => dest
  | .read_ => default

def Transaction.amt : PaymentsAPI.Transaction → PaymentsAPI.Amount
  | .pay _ amt => amt
  | .read_ => 0

def Receipt.processed? : PaymentsAPI.Receipt → Bool
  | .processed _ => true
  | .status _ => false

def Receipt.ok : PaymentsAPI.Receipt → Bool
  | .processed ok => ok
  | .status _ => false

abbrev SExtraState (P : Type) :=
  AbstractReplicationService.ExtraState P PaymentsAPI.serviceType

abbrev SExtraTransition (P : Type) :=
  AbstractReplicationService.ExtraTransition P PaymentsAPI.serviceType

abbrev SNode := AbstractReplicationService.Node PaymentsAPI.serviceType

abbrev SState (P : Type) :=
  AbstractReplicationService.State P PaymentsAPI.serviceType

abbrev STransition (P Nonce : Type) :=
  AbstractReplicationService.Transition P PaymentsAPI.serviceType Nonce

abbrev Ledger := ReplicationServiceAPI.Logged PaymentsAPI.serviceType

abbrev Message (M : Type) :=
    JoinToExample.U2 M PaymentLatchImplementation.Message

abbrev ExtraState (P : Type) :=
  JoinToExample.X2 (SExtraState P) AbstractPaymentLatch.ExtraState

abbrev Node := JoinToExample.X2 SNode AbstractPaymentLatch.Node

abbrev State (P : Type) := ProofBuilder.AbstractState (ExtraState P) Node

abbrev ExtraTransition (P : Type) :=
  JoinToExample.X2 (SExtraTransition P) AbstractPaymentLatch.ExtraTransition

abbrev Context :=
    JoinToExample.X2 SimplePaymentsDirectImplementation.ServiceContext
    PaymentLatchAPI.Context

abbrev Query :=
  JoinToExample.X2 SimplePaymentsDirectImplementation.ServiceQuery
    PaymentLatchAPI.Query

abbrev Task :=
  JoinToExample.U2 AbstractReplicationService.Task AbstractPaymentLatch.Task

abbrev Parameters2 := SimplePaymentsDirectImplementation.Parameters2

abbrev Transition (P Nonce : Type) :=
  AbstractNetwork.Transition SimplePaymentsAPI.Context Nonce (ExtraTransition P)

abbrev PrePrivateCall (M P : Type) :=
  JoinToExample.X2 (Codec.Bytes M → AbstractReplicationService.PrivateCall P)
    AbstractPaymentLatch.PrivateCall

structure Private (P : Type) where
  extra : ExtraState P
  nodes : List (Option Node)
  dir : Runtime.Members

abbrev AState (P : Type) := AbstractSimplePayments.State (Private P)

abbrev sig (PC P M : Type) : ProofBuilder.Sig Parameters2 PC M :=
  .mk (ExtraState P) (ExtraTransition P) Node Context Query Task

abbrev Vertex (PC P M Nonce : Type) :=
  ProofBuilder.Vertex (sig PC P M) Nonce

noncomputable def cSpec {P M Nonce : Type} :
    Vertex (PrePrivateCall M P) P (Message M) Nonce :=
  AbstractProtocol2OptionalBroadcast.spec
    (AbstractReplicationService.proofSpec PaymentsAPI.service (Private := P)
        (Message := M) (Nonce := Nonce)).vx
    (AbstractPaymentLatch.spec (Message := PaymentLatchImplementation.Message)
        (Nonce := Nonce))

def user {P : Type} (st : State P) : NodeID :=
  st.extra.second.user

def HonestUser {P : Type} (st : State P) : Prop :=
  user st < st.nodes.length ∧ st.nodes[user st]!.isSome = true

def userKey {P : Type} (dir : Runtime.Members) (st : State P) :
    Runtime.PublicKey :=
  (dir.key? (user st)).getD default

def dirCrypto (dir : Runtime.Members) : Cryptosystem Unit :=
  ⟨dir, fun _ => default, id, id, fun _ => rfl⟩

def userReceipts {P : Type} (st : State P) : List PaymentsAPI.Receipt :=
  let receipts := st.extra.first.lmach.done
  if user st < receipts.length then receipts[user st]! else []

noncomputable def balance {P : Type} (dir : Runtime.Members) (st : State P) :
    PaymentsAPI.Amount :=
  if HonestUser st then PaymentsAPI.lookup st.extra.first.lmach.mach
                         (userKey dir st) else 0

def receiptOk (r : PaymentsAPI.Receipt) : Bool :=
  Receipt.processed? r && Receipt.ok r

noncomputable def payStatus {P : Type} (st : State P) :
    AbstractSimplePayments.Status :=
  if h : ¬ HonestUser st then
    .idle
  else
    let node := st.nodes[user st]!.get (not_not.mp h).2
    let n := node.first.notified
    let rs := userReceipts st
    if !node.second.busy then
      .idle
    else if n < node.first.issued.length ∧
          Transaction.pay? node.first.issued[n]! = true ∧
        rs.length ≤ n then
      .pending (Transaction.dest node.first.issued[n]!)
          (Transaction.amt node.first.issued[n]!)
    else if n < rs.length then
      .completed (receiptOk rs[n]!)
    else
      .idle

noncomputable def interpretParams {P : Type} (dir : Runtime.Members)
    (st : State P) : AbstractSimplePayments.Parameters :=
  let pp := st.extra.first.params
  let init := if HonestUser st then PaymentsAPI.lookup pp.init (userKey dir st) else 0
  { init := init, user := userKey dir st, balances := pp.init }

noncomputable def interpretExtra {M P : Type} (dir : Runtime.Members)
    (codec : Codec.Bytes (Message M))
    (st : State P) : AbstractSimplePayments.ExtraState (Private P) :=
  { params := interpretParams dir st,
    priv := { extra := st.extra, nodes := st.nodes, dir := dir },
    paystat := payStatus st,
    balance := SimplePaymentsDirectRestriction.balance dir st }

def interpretNode {M P : Type} (codec : Codec.Bytes (Message M)) (st : State P)
    (id : NodeID) (node : Node) : AbstractSimplePayments.Node :=
  ()

def privState {P : Type} (priv : Private P) : SState P :=
  { stable := false, delay := 0, time := 0, extra := priv.extra.first,
    nodes := AbstractProtocol2OptionalBroadcast.nodes1 priv.nodes }

noncomputable def outcome {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P) (id : NodeID)
    (evt : Event) : Option Bool :=
  if h : SimplePaymentsDirectImplementation.paymentsEvent codec evt = true ∧
      id < priv.nodes.length ∧ priv.nodes[id]!.isSome = true then
    if (priv.nodes[id]!.get h.2.2).second.owner then
      let rs := AbstractReplicationService.notifications
        (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec))
          (dirCrypto priv.dir) (privState priv) id evt
        (priv.nodes[id]!.get h.2.2).first
      if rs.length > 0 then some (receiptOk rs[0]!) else none
    else
      none
  else
    none

noncomputable def notify {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Option Bool :=
  outcome pcall0 codec priv id (Runtime.Event.message msg sigs)

noncomputable def interpretPrivateCall {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (Message M)) :
    AbstractSimplePayments.PrivateCall (Private P) :=
  { notify := SimplePaymentsDirectRestriction.notify pcall0 codec }

noncomputable def rTransition {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (tr : Transition P Nonce)
    (qy : Option Query) :
    AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
  let cvx := cSpec (P := P) (M := M) (Nonce := Nonce)
  { base := ProofBuilder.restrictTransition
      SimplePaymentsDirectImplementation.context
      crypto codec cvx.ctx0 qy tr.base,
    abs := tr.abs }

noncomputable def nextState {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) : State P :=
  let cvx := cSpec (P := P) (M := M) (Nonce := Nonce)
  ProofBuilder.next cvx.Tickp (cvx.extra' crypto codec pcall0)
    (cvx.node' crypto codec pcall0) st
    (rTransition pcall0 cparams crypto codec tr qy)

def Executed {P : Type} (st : State P) (st' : State P) : Prop :=
  HonestUser st ∧ (userReceipts st).length < (userReceipts st').length

noncomputable def outcome' {P : Type} (st : State P) (st' : State P) : Bool :=
  decide (Executed st st') &&
    receiptOk (userReceipts st')[(userReceipts st).length]!

noncomputable def deposit {P : Type} (dir : Runtime.Members) (st : State P)
    (st' : State P) : PaymentsAPI.Amount :=
  let paid := if outcome' st st' = true ∧ (payStatus st).pending? = true then (payStatus st).amt
    else 0
  if balance dir st' + paid ≥ balance dir
          st then balance dir st' + paid - balance dir st else 0

noncomputable def interpretTransition {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (cparams : List (Option Parameters2))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    AbstractSimplePayments.ExtraTransition (Private P) :=
  let st' := nextState pcall0 cparams crypto codec st tr qy
  { priv := { extra := st'.extra, nodes := st'.nodes, dir := crypto.members },
    deposit := SimplePaymentsDirectRestriction.deposit crypto.members st st',
    withdraw := decide (Executed st st'),
    ok := outcome' st st' }

noncomputable def userCounter {P : Type} (st : State P) : Nat :=
  if h : HonestUser st then (st.nodes[user st]!.get h.2).first.notified else 0

noncomputable def measure_ {M P : Type} (dir : Runtime.Members)
    (codec : Codec.Bytes (Message M))
    (task : AbstractSimplePayments.Task (Private P)) (st : State P) :
    Nat × ProofBuilder.AbstractTask Task :=
  (0, .extraF (.view (AbstractReplicationService.Task.notifyF (userKey dir st)
          (userCounter st))))

def OwnersOk {P : Type} (st : State P) : Prop :=
  ∀ id : Nat, ∀ h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true,
    (st.nodes[id]!.get h.2).second.owner = decide (id = user st)

def UserOk {P : Type} (st : State P) : Prop :=
  ∀ h : HonestUser st,
    let node := st.nodes[SimplePaymentsDirectRestriction.user st]!.get h.2
    let issued := node.first.issued
    let n := node.first.notified
    let rs := userReceipts st
    (∀ i : Nat, i < issued.length → Transaction.pay? issued[i]! = true) ∧
    rs.length ≤ issued.length ∧
    n ≤ rs.length ∧
    issued.length ≤ n + 1 ∧
    (node.second.busy = true ↔ n < issued.length)

def InvarHelper {P : Type} (st : State P) : Prop :=
  OwnersOk st ∧
  UserOk st

def UserKeyed {P : Type} (dir : Runtime.Members) (st : State P) : Prop :=
  ∀ i n, HonestNode st.nodes i n → user st < dir.size

def Invar {M P Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) : Prop :=
  InvarHelper st ∧ UserKeyed crypto.members st

theorem key_user {P : Type} {dir : Runtime.Members} {st : State P}
    (h : user st < dir.size) : dir.key? (user st) = some (userKey dir st) := by
  have h' : user st < dir.ranked.length := by
    rw [Runtime.Members.length_ranked]; exact h
  unfold userKey Runtime.Members.key?
  rw [List.getElem?_eq_getElem h']
  rfl

theorem rank_user {P : Type} {dir : Runtime.Members} {st : State P}
    (h : user st < dir.size) : dir.rank? (userKey dir st) = some (user st) :=
  Runtime.Members.rank?_key? (key_user h)

theorem userNode_iff {P : Type} {dir : Runtime.Members} {st : State P}
    (h : user st < dir.size) (i : Nat) :
    dir.key? i = some (userKey dir st) ↔ i = user st :=
  ⟨fun hk => Option.some.inj
      ((Runtime.Members.rank?_key? hk).symm.trans (rank_user h)),
    fun e => e ▸ key_user h⟩

theorem notifyOk_at {Pr N : Type} (crypto : Cryptosystem N)
    (s : SState Pr) (id : NodeID) (k : Runtime.PublicKey)
    (hk : crypto.members.key? id = some k) (node : SNode) (cnt : Nat) :
    AbstractReplicationService.Deliverable crypto s k node cnt ↔
      cnt ≤ node.issued.length ∧ id < s.extra.lmach.done.length ∧
        cnt ≤ (s.extra.lmach.done[id]!).length := by
  have hr := Runtime.Members.rank?_key? hk
  unfold AbstractReplicationService.Deliverable
  constructor
  · rintro ⟨a, i, hi, b, c⟩
    rw [hr] at hi
    cases hi
    exact ⟨a, b, c⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a, id, hr, b, c⟩

abbrev Edge (P M Nonce : Type) :=
  ProofBuilder.AbstractEdge (ExtraState P)
    (AbstractSimplePayments.ExtraState (Private P))
    (ExtraTransition P) (AbstractSimplePayments.ExtraTransition (Private P))
      Node
    AbstractSimplePayments.Node (Message M) Query
      SimplePaymentsAPI.Context Nonce Task
    (AbstractSimplePayments.Task (Private P)) Nat

noncomputable def refinement {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option SimplePaymentsDirectImplementation.ImplParameters))
    (crypto : Cryptosystem Nonce) : Edge P M Nonce :=
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra crypto.members,
    refn := interpretNode,
    reftr := interpretTransition pcall0
      (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp aparams),
    measure := measure_ crypto.members,
    Invar := Invar }

def payParams {PrivParams : Type}
    (params : List (Option (SimplePaymentsAPI.Parameters PrivParams))) :
    List (Option (PaymentsAPI.Parameters PrivParams)) :=
  Dafny.Seq.gen params.length (fun i : Fin params.length =>
    match params[i] with
    | some p => some p.pay
    | none => none)

def UserKnown
    (params : List (Option SimplePaymentsDirectImplementation.ImplParameters)) :
    Prop :=
  ∀ i p, HonestNode params i p → (p.pay.dir.idOfKey? p.user).isSome = true

noncomputable def proof {M P Nonce : Type} :
    ProofBuilder.Edge Nonce Nat (sig (PrePrivateCall M P) P (Message M))
        (AbstractSimplePayments.sig
        (PrivParams := RSMImplementation.PrivateParameters)
        (Codec.Bytes (Message M) → AbstractSimplePayments.PrivateCall
            (Private P)) (Private P) (Message M)) :=
  { ref := refinement,
    cspec :=
      { ParamsOk := ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.Agree
              ReplicationServiceAPI.Parameters.toPublicParameters)
          (ProofBuilder.Params.Agree PaymentLatchAPI.Parameters.user),
        vx := AbstractProtocol2OptionalBroadcast.spec
          (AbstractReplicationService.proofSpec PaymentsAPI.service
              (Private := P) (Message := M) (Nonce := Nonce)).vx
          (AbstractPaymentLatch.spec
              (Message := PaymentLatchImplementation.Message)
              (Nonce := Nonce)) },
    aspec := AbstractSimplePayments.proofSpec,
    apcall := interpretPrivateCall,
    prog := SimplePaymentsDirectImplementation.edge,
    ImplParamsOk :=
      fun dir p => SimplePaymentsDirectImplementation.implParamsOk p ∧
      ProofBuilder.Params.DirectoryAt
        (fun q : SimplePaymentsDirectImplementation.ImplParameters => q.pay.dir)
        dir p ∧ UserKnown p }

theorem payParams_eq
    (params : List (Option SimplePaymentsDirectImplementation.ImplParameters)) :
    payParams params = params.map (Option.map (·.pay)) := by
  apply List.ext_getElem
  · simp [payParams]
  · intro i h1 h2
    simp only [payParams, Dafny.Seq.getElem_gen, List.getElem_map,
      Fin.getElem_fin]
    split <;> simp_all

theorem mapParams_pp_eq (aparams : List
        (Option SimplePaymentsDirectImplementation.ImplParameters)) :
    ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp aparams =
      aparams.map (Option.map SimplePaymentsDirectImplementation.pp) := by
  apply List.ext_getElem
  · simp [ProofBuilder.mapParams]
  · intro i h1 h2
    simp only [ProofBuilder.mapParams, Dafny.Seq.getElem_gen, List.getElem_map,
        Fin.getElem_fin]
    split <;> simp_all

theorem computeParams0_pp (aparams : List
        (Option SimplePaymentsDirectImplementation.ImplParameters)) :
    JoinNetwork2.computeParams0
      (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp aparams) =
        payParams aparams := by
  rw [ProofBuilder.Params.computeParams0_map, mapParams_pp_eq,
      payParams_eq, List.map_map]
  congr 1
  funext o
  cases o <;> rfl

theorem param_refinement
    (aparams : List (Option SimplePaymentsDirectImplementation.ImplParameters))
    (h : ProofBuilder.Params.Agree
      (fun p : SimplePaymentsDirectImplementation.ImplParameters =>
          (p.user, p.pay.init)) aparams) (dir : Runtime.Directory)
    (hD : ProofBuilder.Params.DirectoryAt
      (fun q : SimplePaymentsDirectImplementation.ImplParameters => q.pay.dir)
      dir aparams) :
    ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.Agree
          ReplicationServiceAPI.Parameters.toPublicParameters)
      (ProofBuilder.Params.Agree PaymentLatchAPI.Parameters.user)
      (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp
          aparams) := by
  obtain ⟨⟨u, b⟩, hpub⟩ := h
  refine ⟨⟨{ init := b }, ?_⟩, ⟨if hex : ∃ i a, HonestNode aparams i a then
    (SimplePaymentsDirectImplementation.pp
      (Classical.choose (Classical.choose_spec hex))).2.user else 0, ?_⟩⟩
  · rw [computeParams0_pp, payParams_eq]
    intro i p hp
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hp
    have e := hpub i a ha
    simp only [Prod.mk.injEq] at e
    show a.pay.toPublicParameters = _
    rw [← e.2]
  · rw [ProofBuilder.Params.computeParams1_map, mapParams_pp_eq]
    intro i p hp
    obtain ⟨m, hm, rfl⟩ := honestNode_map.1 hp
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hm
    have hex : ∃ i a, HonestNode aparams i a := ⟨i, a, ha⟩
    rw [dite_eq_left hex]
    have ha0 := Classical.choose_spec (Classical.choose_spec hex)
    generalize Classical.choose (Classical.choose_spec hex) = a0 at ha0 ⊢
    have e := hpub i a ha
    have e0 := hpub _ a0 ha0
    simp only [Prod.mk.injEq] at e e0
    have hd : a.pay.dir = a0.pay.dir :=
      Runtime.Directory.Indexed.ext_dir ((hD i a ha).trans (hD _ a0 ha0).symm)
    show (SimplePaymentsDirectImplementation.pp a).2.user =
      (SimplePaymentsDirectImplementation.pp a0).2.user
    simp only [SimplePaymentsDirectImplementation.pp,
      ReplicationServiceAPI.Parameters.size, hd, e.1, e0.1]

theorem query_eq (q q' : Query) (h1 : q.first = q'.first)
    (h2 : q.second = q'.second) : q = q' := by
  obtain ⟨a, b⟩ := q
  obtain ⟨a', b'⟩ := q'
  simp only at h1 h2
  subst h1 h2
  rfl

theorem side_conditions {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List
        (Option SimplePaymentsDirectImplementation.ImplParameters)) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx := AbstractSimplePayments.spec
      (PrivParams := RSMImplementation.PrivateParameters) (Private := Private P)
      (Message := Message M) (Nonce := Nonce)
    Equivalence_.Relation avx.Eqvqy ∧
    ProofBuilder.QueryContextCompatible codec
      SimplePaymentsDirectImplementation.context vx.Eqvqy vx.Eqvctx ∧
    ProofBuilder.QueryEquivalencePreserved codec vx.Eqvqy avx.Eqvqy
      SimplePaymentsDirectImplementation.interface ∧
    ProofBuilder.ContextEquivalencePreserved codec
      SimplePaymentsDirectImplementation.context vx.Eqvqy vx.Eqvctx avx.Eqvctx ∧
    ProofBuilder.QueryValidCompatible avx.Eqvqy
      (avx.Qyp crypto codec (interpretPrivateCall pcall0)) := by
  refine ⟨ProofBuilder.relation_eq, ?_, ?_, ?_,
      ProofBuilder.queryValidCompatible_eq _⟩
  · intro evt ctx qy qy' h
    simp only [cSpec, AbstractProtocol2OptionalBroadcast.spec,
      AbstractProtocol2OptionalBroadcast.Equivalence,
        AbstractReplicationService.spec,
        AbstractReplicationService.proofSpec, AbstractPaymentLatch.spec] at h
    rw [query_eq qy qy' h.1 h.2]
    simp [cSpec, AbstractProtocol2OptionalBroadcast.spec,
      AbstractProtocol2OptionalBroadcast.Equivalence,
        AbstractReplicationService.spec,
        AbstractReplicationService.proofSpec, AbstractPaymentLatch.spec]
  · intro evt qy qy' h
    simp only [cSpec, AbstractProtocol2OptionalBroadcast.spec,
      AbstractProtocol2OptionalBroadcast.Equivalence,
        AbstractReplicationService.spec,
        AbstractReplicationService.proofSpec, AbstractPaymentLatch.spec] at h
    rw [query_eq qy qy' h.1 h.2]
    exact rfl
  · intro evt qy ctx ctx' h
    obtain ⟨-, h⟩ := h
    simp only [AbstractSimplePayments.spec] at h
    subst h
    simp [cSpec, AbstractProtocol2OptionalBroadcast.spec,
      AbstractProtocol2OptionalBroadcast.Equivalence,
        AbstractReplicationService.spec,
        AbstractReplicationService.proofSpec, AbstractPaymentLatch.spec]

theorem option_map_get {α β : Type} (o : Option α) (f : α → β)
    (h : o.isSome = true) : o.map f = some (f (o.get h)) := by
  cases o
  · cases h
  · rfl

theorem nodes1_get {P : Type} (st : State P) (i : Nat)
    (h : st.nodes[i]!.isSome = true) :
    (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes)[i]! =
      some (st.nodes[i]!.get h).first := by
  rw [AbstractProtocol2OptionalBroadcast.nodes1_getElem!]
  exact option_map_get _ _ _

theorem nodes2_get {P : Type} (st : State P) (i : Nat)
    (h : st.nodes[i]!.isSome = true) :
    (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes)[i]! =
      some (st.nodes[i]!.get h).second := by
  rw [AbstractProtocol2OptionalBroadcast.nodes2_getElem!]
  exact option_map_get _ _ _

theorem nodes1_honest {P : Type} {st : State P} {i : Nat} {n : _}
    (h : HonestNode st.nodes i n) :
    HonestNode (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes)
      i n.first := by
  rw [honestNode_iff_getElem!,
    AbstractProtocol2OptionalBroadcast.nodes1_getElem!,
    honestNode_iff_getElem!.1 h]
  rfl

theorem nodes2_honest {P : Type} {st : State P} {i : Nat} {n : _}
    (h : HonestNode st.nodes i n) :
    HonestNode (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes)
      i n.second := by
  rw [honestNode_iff_getElem!,
    AbstractProtocol2OptionalBroadcast.nodes2_getElem!,
    honestNode_iff_getElem!.1 h]
  rfl

theorem state1_honest {P : Type} {st : State P} {i : Nat} {n : _}
    (h : HonestNode st.nodes i n) :
    HonestNode (AbstractProtocol2OptionalBroadcast.state1 st).nodes i n.first :=
  nodes1_honest h

theorem state2_honest {P : Type} {st : State P} {i : Nat} {n : _}
    (h : HonestNode st.nodes i n) :
    HonestNode (AbstractProtocol2OptionalBroadcast.state2 st).nodes i
      n.second :=
  nodes2_honest h

theorem opt_get_eq {α : Type} (o : Option α) (a : α) (e : o = some a)
    (h : o.isSome = true) : o.get h = a := by
  subst e; rfl

theorem idOfKey?_some (d : Runtime.Directory.Indexed) (k : Runtime.PublicKey)
    (r : Nat) (h : d.idOfKey? k = some r) :
    r < d.dir.size ∧ d.dir.rank? k = some r := by
  unfold Runtime.Directory.Indexed.idOfKey? at h
  obtain ⟨hr, hrk, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
  simp only [beq_iff_eq] at hrk
  refine ⟨?_, ?_⟩
  · rw [← Runtime.Directory.Indexed.size_eq]; exact hr
  · rw [← hrk]; exact d.rank?_fst r hr

theorem state_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option SimplePaymentsDirectImplementation.ImplParameters))
    (hD : ProofBuilder.Params.DirectoryAt
      (fun q : SimplePaymentsDirectImplementation.ImplParameters => q.pay.dir)
      (crypto.directory addr) aparams) (hU : UserKnown aparams) (st : State P) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx := AbstractSimplePayments.spec
      (PrivParams := RSMImplementation.PrivateParameters) (Private := Private P)
      (Message := Message M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto
      codec (interpretExtra crypto.members) interpretNode Invar
      (ProofBuilder.InitAt
          (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp aparams)
          (vx.Init pcall0
              (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp
                  aparams)))
      (ProofBuilder.PublicInit aparams
          (avx.Init (interpretPrivateCall pcall0) aparams)) vx.Tickp
        avx.Tickp st := by
  intro vx avx
  refine ⟨fun hinit => ?_, fun _ => trivial⟩
  obtain ⟨hpat, -, hinit⟩ := hinit
  simp only [vx, cSpec, AbstractProtocol2OptionalBroadcast.spec,
             AbstractProtocol2OptionalBroadcast.And, ProofBuilder.PublicInit,
    AbstractReplicationService.spec, AbstractReplicationService.proofSpec,
      AbstractPaymentLatch.spec, AbstractReplicationService.Init,
    AbstractPaymentLatch.Init, AbstractProtocol2OptionalBroadcast.state1,
    AbstractProtocol2OptionalBroadcast.state2] at hinit
  obtain ⟨⟨hp, hb, hr, hn1⟩, hu, hn2⟩ := hinit
  rw [ProofBuilder.Params.computeParams0_map, mapParams_pp_eq, List.map_map,
    Option.map_comp_map, ProofBuilder.Params.PublicAt.map] at hp
  rw [ProofBuilder.Params.computeParams1_map, mapParams_pp_eq, List.map_map,
    Option.map_comp_map, ProofBuilder.Params.PublicAt.map] at hu
  have hpat' : ProofBuilder.honestNodes st.nodes =
      ProofBuilder.honestNodes aparams :=
    hpat.trans (ProofBuilder.honestNodes_mapParams _ _)
  have hrec : ∀ i n, HonestNode st.nodes i n → ∃ a, HonestNode aparams i a ∧
      a.pay.toPublicParameters = st.extra.first.params := by
    intro i n h
    obtain ⟨a, ha⟩ :=
        (ProofBuilder.Params.honestNode_iff_of_honestNodes_eq hpat' i).1 ⟨n, h⟩
    exact ⟨a, ha, hp i a ha⟩
  have hUK : ∀ i a, HonestNode aparams i a → user st < crypto.members.size ∧
        userKey crypto.members st = a.user := by
    intro i a ha
    have e : (SimplePaymentsDirectImplementation.pp a).2.user = user st :=
        hu i a ha
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hU i a ha)
    obtain ⟨hlt, hrk⟩ := idOfKey?_some _ _ _ hr
    simp only [SimplePaymentsDirectImplementation.pp, hr, Option.getD_some] at e
    rw [hD i a ha, EnumeratedNetwork.Cryptosystem.directory_toMembers]
        at hlt hrk
    subst e
    refine ⟨hlt, ?_⟩
    simp only [userKey, Runtime.Members.key?_rank? hrk, Option.getD_some]
  have key : ∀ id n, HonestNode st.nodes id n →
      n.second = { owner := decide (id = user st), busy := false } ∧
      n.first.issued = [] ∧ n.first.notified = 0 := fun id n h =>
    ⟨hn2 id _ (nodes2_honest h), hn1 id _ (nodes1_honest h)⟩
  have hrs : userReceipts st = [] := by
    simp only [userReceipts, hr]
    split
    next hlt =>
      rw [getElem!_pos (Dafny.Seq.gen _ _) (user st : Nat) hlt]
      simp
    · rfl
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro id h
    rw [(key id _ (honestNode_of_guard h)).1]
  · intro hh
    have k := key (user st) _ (honestNode_of_guard hh)
    simp only [k.2.1, k.2.2, hrs, (key (user st) _ (honestNode_of_guard hh)).1]
    simp
  · intro i n hn
    obtain ⟨a, ha, -⟩ := hrec i n hn
    exact (hUK i a ha).1
  ·
    intro i a ha
    obtain ⟨n, hn⟩ :=
        (ProofBuilder.Params.honestNode_iff_of_honestNodes_eq hpat' i).2 ⟨a, ha⟩
    obtain ⟨a', ha', e1⟩ := hrec i n hn
    obtain rfl := ha.unique ha'
    simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
        interpretParams, ← e1, (hUK i a ha).2]
  · simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra, payStatus]
    split
    · rfl
    next hh =>
      simp only [(key (user st) _ (honestNode_of_guard (not_not.mp hh))).1]
      rfl
  · simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
      interpretParams, balance, hb]
  ·
    intro i a ha hur
    simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
        interpretParams, AbstractSimplePayments.UserRecord] at hur ⊢
    obtain ⟨n, hn⟩ :=
        (ProofBuilder.Params.honestNode_iff_of_honestNodes_eq hpat' i).2 ⟨a, ha⟩
    rw [hD i a ha, EnumeratedNetwork.Cryptosystem.directory_toMembers,
      userNode_iff (hUK i a ha).1] at hur
    subst hur
    have hu' : HonestUser st := hn.guard
    simp only [hu', ↓reduceIte]

theorem query_facts {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (id : NodeID)
    (evt : Event) (q : Query)
    (hq : ((cSpec (P := P) (M := M) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt q)
    (h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    q.first.notifications () = AbstractReplicationService.notifications
      (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec)) crypto
      (AbstractProtocol2OptionalBroadcast.state1 st) id evt
        (st.nodes[id]!.get h.2).first ∧
    q.second.owner () = (st.nodes[id]!.get h.2).second.owner ∧
    q.second.busy () = (st.nodes[id]!.get h.2).second.busy := by
  simp only [cSpec, AbstractProtocol2OptionalBroadcast.spec,
    AbstractProtocol2OptionalBroadcast.QueryOk, AbstractReplicationService.spec,
      AbstractReplicationService.proofSpec,
      AbstractReplicationService.QueryValid, AbstractPaymentLatch.spec,
        AbstractPaymentLatch.QueryValid] at hq
  obtain ⟨h1, h2⟩ := hq
  rw [ifHonest_of_honestNode (state1_honest (honestNode_of_guard h))] at h1
  rw [ifHonest_of_honestNode (state2_honest (honestNode_of_guard h))] at h2
  exact ⟨h1.2, h2⟩

theorem receipts_priv {P Nonce : Type}
    (pcall : AbstractReplicationService.PrivateCall P)
    (crypto : Cryptosystem Nonce)
    (st : State P) (id : NodeID) (evt : Event) (n : SNode) :
    AbstractReplicationService.notifications pcall crypto
      (AbstractProtocol2OptionalBroadcast.state1 st) id evt n =
      AbstractReplicationService.notifications pcall (dirCrypto crypto.members)
        (privState ⟨st.extra, st.nodes, crypto.members⟩) id evt n :=
  rfl

theorem match_receiptOk (r : PaymentsAPI.Receipt) :
    (match r with | .processed ok => ok | _ => false) = receiptOk r := by
  cases r <;> rfl

theorem outcome_eq {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (id : NodeID)
    (evt : Event) (q : Query)
    (hq : ((cSpec (P := P) (M := M) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st id evt q)
    (h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    SimplePaymentsDirectImplementation.outcome codec evt q =
      outcome pcall0 codec ⟨st.extra, st.nodes, crypto.members⟩ id evt := by
  obtain ⟨hr, ho, -⟩ := query_facts pcall0 cparams crypto codec st id evt q hq h
  unfold SimplePaymentsDirectImplementation.outcome outcome
  by_cases hp : SimplePaymentsDirectImplementation.paymentsEvent codec evt =
      true
  · rw [dite_eq_left_of_eq_true (eq_true ⟨hp, h⟩)]
    simp only [hp, ho, hr, Bool.true_and]
    rw [receipts_priv]
    by_cases hw : (st.nodes[id]!.get h.2).second.owner = true
    · simp only [hw, Bool.true_and, ↓reduceIte, decide_eq_true_eq]
      split_ifs
      · exact congrArg some (match_receiptOk _)
      · rfl
    · simp only [Bool.not_eq_true] at hw
      simp only [hw, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · rw [dite_eq_right_of_eq_false (eq_false (fun hh => hp hh.1))]
    simp [hp]

theorem semi_nodes_length {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := by
  simp [ProofBuilder.semiInterpretNodes]

theorem semi_nodes_isSome {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (i : Nat) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]!.isSome =
      st.nodes[i]!.isSome := by
  by_cases h : i < st.nodes.length
  · rw [getElem!_pos _ i (by rw [semi_nodes_length]; exact h),
        getElem!_pos st.nodes i h]
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    split <;> simp_all
  · rw [getElem!_neg _ i (by rw [semi_nodes_length]; exact h),
        getElem!_neg st.nodes i h]
    rfl

theorem semi_nodes_guard {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (i : Nat) :
    (i < (ProofBuilder.semiInterpretNodes interpretNode codec st).length ∧
      (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]!.isSome =
        true) ↔ (i < st.nodes.length ∧ st.nodes[i]!.isSome = true) := by
  rw [semi_nodes_length, semi_nodes_isSome]

theorem semi_nodes_honest {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) {i : Nat} {n : Node} (h : HonestNode st.nodes i n) :
    HonestNode (ProofBuilder.semiInterpretNodes interpretNode codec st) i
      (interpretNode codec st i n) := by
  rw [honestNode_iff_getElem!, getElem!_pos _ i
      (by rw [semi_nodes_length]; exact h.lt)]
  simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
      Fin.getElem_fin]
  rw [← getElem!_pos st.nodes i h.lt, honestNode_iff_getElem!.1 h]

theorem slice_getElem!_zero {α : Type} [Inhabited α] (s : List α)
    (a b : Nat) (h : a < b)
    (hb : a < s.length) : (Dafny.Seq.slice s a b)[0]! = s[a]! := by
  simp only [Dafny.Seq.slice]
  rw [getElem!_pos s a hb, getElem!_pos _ 0 (by simp; omega)]
  simp

theorem receipts_nonempty {P N : Type}
    (pcall : AbstractReplicationService.PrivateCall P)
    (crypto : Cryptosystem N) (st : SState P) (id : NodeID) (evt : Event)
    (node : SNode)
    (h : 0 < (AbstractReplicationService.notifications pcall crypto st id evt
        node).length) :
    node.notified < node.issued.length ∧ id < st.extra.lmach.done.length ∧
    node.notified < (st.extra.lmach.done[id]!).length ∧
    (AbstractReplicationService.notifications pcall crypto st id evt node)[0]! =
      (st.extra.lmach.done[id]!)[node.notified]! := by
  unfold AbstractReplicationService.notifications at h ⊢
  cases evt with
  | message msg sigs =>
    cases hk : crypto.members.key? id with
    | none => simp [hk] at h
    | some k =>
    simp only [hk] at h ⊢
    split at h
    next hok =>
      have ⟨k1, k2, k3⟩ := (notifyOk_at crypto st id k hk _ _).mp hok
      simp only [hok, ↓reduceIte]
      have hl := h
      simp only [Dafny.Seq.slice, List.length_take, List.length_drop] at hl
      unfold Counter at *
      refine
          ⟨by omega,
               k2, by omega, slice_getElem!_zero _ _ _ (by omega) (by omega)⟩
    · simp at h
  | interrupt => simp at h
  | timeout t => simp at h

theorem outcome_some {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M))
    (st : State P) (msg : Runtime.Message) (sigs : List Signature)
    (b : Bool) (hu : UserOk st) (dir : Runtime.Members)
    (h : outcome pcall0 codec ⟨st.extra, st.nodes, dir⟩ (user st)
        (.message msg sigs) = some b) : payStatus st = .completed b := by
  unfold outcome at h
  split at h
  swap
  · cases h
  rename_i hc
  have hh : HonestUser st := ⟨hc.2.1, hc.2.2⟩
  split at h
  swap
  · cases h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hlen
  obtain ⟨n1, n2, n3, n4⟩ := receipts_nonempty _ _ _ _ _ _ hlen
  simp only [privState] at n2 n3
  have hb : b = receiptOk ((st.extra.first.lmach.done[user st]!)[
      (st.nodes[user st]!.get hc.2.2).first.notified]!) := by
    rw [← Option.some.inj h, n4]
    rfl
  subst hb
  obtain ⟨-, -, -, -, hbusy⟩ := hu hh
  have hbusy' := hbusy.mpr n1
  have hur : userReceipts st = st.extra.first.lmach.done[user st]! := by
    simp only [userReceipts, n2, ↓reduceIte]
  unfold payStatus
  simp only [hh, not_true_eq_false, ↓reduceDIte]
  simp only [hbusy', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hur]
  split_ifs with c1
  · exact absurd c1.2.2 (not_le.mpr n3)
  · rfl

theorem query_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option SimplePaymentsDirectImplementation.ImplParameters))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx := AbstractSimplePayments.spec
      (PrivParams := RSMImplementation.PrivateParameters) (Private := Private P)
      (Message := Message M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec
      Invar (vx.Qyp crypto codec pcall0)
        (avx.Qyp crypto codec (interpretPrivateCall pcall0))
      (interpretExtra crypto.members) interpretNode
      SimplePaymentsDirectImplementation.interface st id evt qy := by
  intro vx avx
  rintro ⟨⟨⟨hown, huser⟩, hK⟩, hq⟩
  simp only [avx, AbstractSimplePayments.spec,
      AbstractSimplePayments.QueryValid]
  rw [ifHonest_eq_dite]
  split
  swap
  · trivial
  rename_i hid'
  have hid : id < st.nodes.length ∧ st.nodes[id]!.isSome = true := by
    simp only [ProofBuilder.semiInterpretStateExtra, semi_nodes_length,
               semi_nodes_isSome] at hid'
    exact hid'
  have heq := outcome_eq pcall0
    (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp aparams)
      crypto codec st id evt qy hq hid
  obtain ⟨hr, ho, -⟩ := query_facts pcall0
    (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp aparams)
      crypto codec st id evt qy hq hid
  simp only [ProofBuilder.semiInterpretStateExtra, interpretExtra,
    interpretPrivateCall, SimplePaymentsDirectImplementation.interface, heq]
  have hlt : user st < crypto.members.size := hK id _ (honestNode_of_guard hid)
  cases evt with
  | message msg sigs =>
    simp only [AbstractSimplePayments.QueryValidHelper]
    split
    next hu =>
      refine ⟨rfl, fun h => ?_⟩
      have hu' : id = user st := (userNode_iff hlt id).mp hu
      subst hu'
      exact outcome_some pcall0 codec st msg sigs _ huser _
          (Option.some_get h).symm
    next hu =>
      have hu : ¬ id = user st := fun e => hu ((userNode_iff hlt id).mpr e)
      have hw := hown id hid
      simp only [outcome]
      split
      next hc =>
        have hw' : (st.nodes[id]!.get hc.2.2).second.owner = false := by
          rw [hw]; exact decide_eq_false hu
        simp only [hw', Bool.false_eq_true, ↓reduceIte, Option.isNone_none]
      · rfl
  | interrupt =>
    simp [AbstractSimplePayments.QueryValidHelper, outcome,
          SimplePaymentsDirectImplementation.paymentsEvent]
  | timeout t =>
    simp [AbstractSimplePayments.QueryValidHelper, outcome,
          SimplePaymentsDirectImplementation.paymentsEvent]

def apply {P : Type} (dir : Runtime.Members) (st : SState P) (ledger : Ledger)
    (src : Runtime.PublicKey) (txn : PaymentsAPI.Transaction) : Option Ledger :=
  match dir.rank? src with
  | some i =>
    if i < st.nodes.length ∧ i < ledger.done.length then
      let cnt := (ledger.done[i]!).length
      let op? := match st.nodes[i]! with
        | some node => node.issued[cnt]?
        | none => some txn
      match op? with
      | some op =>
        some { mach := (PaymentsAPI.execute dir ledger.mach
                  { src := src, op := op, cnt := cnt }).1,
               done := ledger.done.set i (ledger.done[i]! ++
                 [(PaymentsAPI.execute dir ledger.mach
                   { src := src, op := op, cnt := cnt }).2]) }
      | none => none
    else
      none
  | none => none

def applyBatch {P : Type} (dir : Runtime.Members) (st : SState P)
    (ledger : Ledger)
    (batch : List (Runtime.PublicKey × PaymentsAPI.Transaction)) :
    Option Ledger :=
  AbstractReplicationService.execAll PaymentsAPI.service
    (dirCrypto dir) st batch ledger

theorem execAll_members {P N : Type} (crypto : Cryptosystem N) (st : SState P)
    (batch : List (Runtime.PublicKey × PaymentsAPI.Transaction))
    (ledger : Ledger) :
    AbstractReplicationService.execAll PaymentsAPI.service crypto
      st batch ledger = applyBatch crypto.members st ledger batch := by
  unfold applyBatch
  induction batch generalizing ledger with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨src, op⟩ := x
    simp only [AbstractReplicationService.execAll, dirCrypto]
    split
    · split
      · split
        · exact ih _
        · rfl
      · rfl
    · rfl

noncomputable def batchResult {P : Type} (dir : Runtime.Members) (st : State P)
    (batch : List (Runtime.PublicKey × PaymentsAPI.Transaction)) : Ledger :=
  let ledger := applyBatch dir (AbstractProtocol2OptionalBroadcast.state1 st)
    st.extra.first.lmach batch
  match ledger with
  | some v => v
  | none => st.extra.first.lmach

theorem next_global {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P)
    (g : EnumeratedNetwork.GlobalTransition)
    (abs : ExtraTransition P) (qy : Option Query) :
    let st' := nextState pcall0 cparams crypto codec st ⟨.global g, abs⟩ qy
    st'.nodes = st.nodes ∧ st'.extra.second = st.extra.second ∧
      st'.extra.first.params = st.extra.first.params ∧
      st'.extra.first.lmach = st.extra.first.lmach := by
  cases g <;> simp [nextState, ProofBuilder.next, rTransition,
      ProofBuilder.restrictTransition, cSpec,
      AbstractProtocol2OptionalBroadcast.spec,
        AbstractProtocol2OptionalBroadcast.extra,
      AbstractProtocol2OptionalBroadcast.And, AbstractReplicationService.spec,
        AbstractReplicationService.proofSpec,
      AbstractPaymentLatch.spec,
      AbstractReplicationService.nextBase, execAll_members,
      AbstractProtocol2OptionalBroadcast.transition1,
        AbstractProtocol2OptionalBroadcast.wrapTransition,
      AbstractProtocol2OptionalBroadcast.lockstep1,
        AbstractProtocol2OptionalBroadcast.state1,
      AbstractProtocol2OptionalBroadcast.state2]

theorem transition1_local {M P Nonce : Type} (codec : Codec.Bytes (Message M))
    (ctx0 : Context) (st : State P) (dest : Nat) (c : Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P) :
    ∃ c' l', (AbstractProtocol2OptionalBroadcast.transition1 codec ctx0 st
      ⟨.local_ dest c l, abs⟩).base = .local_ dest c' l' := by
  simp only [AbstractProtocol2OptionalBroadcast.transition1,
    AbstractProtocol2OptionalBroadcast.wrapTransition]
  split <;> cases l <;>
    simp only [AbstractProtocol2OptionalBroadcast.lockstep1] <;>
    (try split) <;> exact ⟨_, _, rfl⟩

theorem transition2_local {M P Nonce : Type} (codec : Codec.Bytes (Message M))
    (ctx0 : Context) (st : State P) (dest : Nat) (c : Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P) :
    ∃ c' l', (AbstractProtocol2OptionalBroadcast.transition2 codec ctx0 st
      ⟨.local_ dest c l, abs⟩).base = .local_ dest c' l' := by
  simp only [AbstractProtocol2OptionalBroadcast.transition2,
    AbstractProtocol2OptionalBroadcast.wrapTransition]
  split <;> cases l <;>
    simp only [AbstractProtocol2OptionalBroadcast.lockstep2] <;>
    (try split) <;> exact ⟨_, _, rfl⟩

theorem pay_nextBase_local {Pr N : Type} (crypto : Cryptosystem N)
    (s : SState Pr) (tr : STransition Pr N) (d : Nat)
    (c : SimplePaymentsDirectImplementation.ServiceContext)
    (l : EnumeratedNetwork.LocalTransition N) (h : tr.base = .local_ d c l) :
    AbstractReplicationService.nextBase PaymentsAPI.service crypto s tr =
      AbstractReplicationService.ExtraState.mk s.extra.params tr.abs.priv
        (match applyBatch crypto.members s s.extra.lmach tr.abs.ops with
          | some v => v
          | none => s.extra.lmach) := by
  simp only [AbstractReplicationService.nextBase, h, execAll_members]
  cases applyBatch crypto.members s s.extra.lmach tr.abs.ops <;> rfl

theorem extra_local {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (dest : Nat) (c : Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P) :
    let x :=
      ((cSpec (P := P) (M := M) (Nonce := Nonce)).extra' crypto codec pcall0) st
      ⟨.local_ dest c l, abs⟩
    x.second = st.extra.second ∧ x.first.params = st.extra.first.params ∧
      x.first.lmach = batchResult crypto.members st abs.first.ops := by
  obtain ⟨c', l', e⟩ := transition1_local codec
    (cSpec (P := P) (M := M) (Nonce := Nonce)).ctx0 st dest c l abs
  simp only [cSpec, AbstractProtocol2OptionalBroadcast.spec,
             AbstractProtocol2OptionalBroadcast.extra,
    AbstractPaymentLatch.spec, AbstractReplicationService.spec,
      AbstractReplicationService.proofSpec]
  simp only [cSpec, AbstractProtocol2OptionalBroadcast.spec,
    AbstractPaymentLatch.spec,
    AbstractReplicationService.spec, AbstractReplicationService.proofSpec] at e
  rw [pay_nextBase_local _ _ _ dest c' l' e]
  refine ⟨rfl, rfl, ?_⟩
  rfl

theorem next_local {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (dest : Nat)
    (ctx : SimplePaymentsAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P) (qy : Option Query) :
    let st' :=
      nextState pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy
    st'.extra.second = st.extra.second ∧ st'.extra.first.params =
      st.extra.first.params ∧
      st'.extra.first.lmach = batchResult crypto.members st abs.first.ops ∧
      st'.nodes = ProofBuilder.nextNodes
        ((cSpec (P := P) (M := M) (Nonce := Nonce)).node' crypto codec pcall0)
          st
        (rTransition pcall0 cparams crypto codec
            ⟨.local_ dest ctx l, abs⟩ qy) := by
  simp only [nextState, ProofBuilder.next, rTransition,
      ProofBuilder.restrictTransition]
  simp only [Bool.false_eq_true, false_and, ↓reduceIte, and_true]
  exact extra_local pcall0 cparams crypto codec st dest _ l abs

theorem nextNodes_get {S T N C Nonce : Type}
    (f : ProofBuilder.AbstractState S N →
      AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (st : ProofBuilder.AbstractState S N)
    (tr : AbstractNetwork.Transition C Nonce T) (i : Nat) :
    (ProofBuilder.nextNodes f st tr)[i]! = (st.nodes[i]!).map (f st tr i) := by
  by_cases h : i < st.nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.nextNodes] using h),
        getElem!_pos st.nodes i h]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.nextNodes] using h),
        getElem!_neg st.nodes i h]
    rfl

theorem node_owner {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (st : State P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : AbstractNetwork.Transition Context Nonce (ExtraTransition P))
    (i : Nat) (n : Node) :
    (((cSpec (P := P) (M := M) (Nonce := Nonce)).node' crypto codec pcall0) st
        tr i n).second.owner = n.second.owner := by
  simp only [cSpec, AbstractProtocol2OptionalBroadcast.spec,
             AbstractProtocol2OptionalBroadcast.node,
    AbstractPaymentLatch.spec, AbstractPaymentLatch.nextNode]
  split
  · split_ifs <;> rfl
  · rfl

theorem node_other {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (dest : Nat) (c : Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P)
    (i : Nat) (n : Node) (hi : dest ≠ i) :
    ((cSpec (P := P) (M := M) (Nonce := Nonce)).node' crypto codec pcall0) st
      ⟨.local_ dest c l, abs⟩ i n = n := by
  obtain ⟨c1, l1, e1⟩ := transition1_local codec
    (cSpec (P := P) (M := M) (Nonce := Nonce)).ctx0 st dest c l abs
  obtain ⟨c2, l2, e2⟩ := transition2_local codec
    (cSpec (P := P) (M := M) (Nonce := Nonce)).ctx0 st dest c l abs
  simp only [cSpec, AbstractProtocol2OptionalBroadcast.spec,
    AbstractPaymentLatch.spec,
    AbstractReplicationService.spec,
      AbstractReplicationService.proofSpec] at e1 e2
  simp only [cSpec, AbstractProtocol2OptionalBroadcast.spec,
             AbstractProtocol2OptionalBroadcast.node,
    AbstractPaymentLatch.spec, AbstractPaymentLatch.nextNode,
      AbstractReplicationService.spec, AbstractReplicationService.proofSpec,
      AbstractReplicationService.nextNode,
        AbstractReplicationService.notifiedAfter, e1, e2, hi,
        not_false_eq_true, ↓reduceIte, false_and, ↓reduceDIte]

theorem opt_get_congr {α : Type} (o1 o2 : Option α) (e : o1 = o2)
    (h1 : o1.isSome = true)
    (h2 : o2.isSome = true) : o1.get h1 = o2.get h2 := by
  subst e; rfl

theorem nextNode_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (dest : Nat)
    (ctx : SimplePaymentsAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P) (qy : Option Query) (i : Nat) :
    (nextState pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).nodes[i]! = (st.nodes[i]!).map
        (((cSpec (P := P) (M := M) (Nonce := Nonce)).node' crypto codec pcall0)
            st
        (rTransition pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩ qy)
          i) := by
  rw [(next_local pcall0 cparams crypto codec st dest ctx l abs qy).2.2.2,
      nextNodes_get]

theorem next_other {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (dest : Nat)
    (ctx : SimplePaymentsAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P) (qy : Option Query) (i : Nat) (hi : dest ≠ i) :
    (nextState pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).nodes[i]! = st.nodes[i]! := by
  rw [nextNode_at]
  cases st.nodes[i]! with
  | none => rfl
  | some n =>
    simp only [Option.map_some]
    exact congrArg some
        (node_other pcall0 cparams crypto codec st dest _ l abs i n hi)

theorem next_facts {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) :
    let st' := nextState pcall0 cparams crypto codec st tr qy
    st'.extra.second = st.extra.second ∧
    st'.extra.first.params = st.extra.first.params ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ i : Nat, ∀ h : i < st.nodes.length ∧ st.nodes[i]!.isSome = true,
      ∀ h' : st'.nodes[i]!.isSome = true, (st'.nodes[i]!.get h').second.owner =
          (st.nodes[i]!.get h.2).second.owner) ∧
    ((match tr.base with | .global _ => True | .local_ .. => False) →
      st'.nodes = st.nodes ∧ st'.extra.first.lmach = st.extra.first.lmach) ∧
    ((match tr.base with | .local_ .. => True | .global _ => False) →
      st'.extra.first.lmach = batchResult crypto.members st tr.abs.first.ops) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true ∧
      ¬ (match tr.base with | .local_ dest _ _ => dest =
                             i | .global _ => False) →
      st'.nodes[i]! = st.nodes[i]!) := by
  intro st'
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · obtain ⟨e1, e2, e3, e4⟩ :=
        next_global pcall0 cparams crypto codec st g abs qy
    refine ⟨e2, e3, by rw [e1], fun i _ => by rw [e1], fun i h h' => ?_,
                                               fun _ => ⟨e1, e4⟩,
      fun h => h.elim, fun i _ => by rw [e1]⟩
    rw [opt_get_congr _ _ (by rw [e1]) h' h.2]
  · obtain ⟨c1, c2, c3, c4⟩ :=
        next_local pcall0 cparams crypto codec st dest ctx l abs qy
    refine ⟨c1, c2, by rw [c4, ProofBuilder.nextNodes_spec], fun i _ => ?_,
      fun i h h' => ?_, fun h => h.elim, fun _ => c3, fun i h => ?_⟩
    · rw [nextNode_at, Option.isSome_map]
    · rw [opt_get_congr _ _
        (nextNode_at pcall0 cparams crypto codec st dest ctx l abs qy i) h'
        (by rw [Option.isSome_map]; exact h.2), Option.get_map]
      exact node_owner _ cparams _ _ _ _ _ _
    · exact next_other pcall0 cparams crypto codec st dest ctx l abs qy i h.2.2

noncomputable def notifyTo {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (st : State P) (k : Runtime.PublicKey)
    (evt : Event) (node : SNode) : Nat :=
  match evt with
  | .message msg sigs =>
    node.notified +
      (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec)).notify
      st.extra.first.priv k msg sigs
  | _ => node.notified

theorem destNode_interrupt {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (dest : Nat)
    (ctx : SimplePaymentsAPI.Context) (abs : ExtraTransition P) (q : Query)
    (h : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) (n : Node) :
    let n' :=
      ((cSpec (P := P) (M := M) (Nonce := Nonce)).node' crypto codec pcall0) st
      (rTransition pcall0 cparams crypto codec
          ⟨.local_ dest ctx .interrupt, abs⟩ (some q)) dest n
    let start := SimplePaymentsDirectImplementation.start .interrupt q ctx
    n'.first.notified = n.first.notified ∧
    n'.first.issued = n.first.issued ++
      (match start with
       | some s => [PaymentsAPI.Transaction.pay s.1 s.2]
       | none => []) ∧
    n'.second.busy = (if start.isSome then true else n.second.busy) := by
  intro n' start
  simp only [n', rTransition, ProofBuilder.restrictTransition, cSpec,
    AbstractProtocol2OptionalBroadcast.spec,
      AbstractProtocol2OptionalBroadcast.node,
    AbstractProtocol2OptionalBroadcast.transition1,
      AbstractProtocol2OptionalBroadcast.transition2,
    AbstractProtocol2OptionalBroadcast.wrapTransition, h, and_self, ↓reduceIte,
    AbstractProtocol2OptionalBroadcast.lockstep1,
      AbstractProtocol2OptionalBroadcast.lockstep2,
    AbstractReplicationService.spec, AbstractReplicationService.proofSpec,
      AbstractReplicationService.nextNode,
        AbstractReplicationService.notifiedAfter, AbstractPaymentLatch.spec,
    AbstractPaymentLatch.nextNode, EnumeratedNetwork.transitionEvent,
      SimplePaymentsDirectImplementation.context,
    not_true_eq_false]
  simp only [start, SimplePaymentsDirectImplementation.issue,
    SimplePaymentsDirectImplementation.write,
      SimplePaymentsDirectImplementation.outcome,
      SimplePaymentsDirectImplementation.paymentsEvent]
  rcases Option.eq_none_or_eq_some
      (SimplePaymentsDirectImplementation.start .interrupt q ctx) with
    hS | ⟨s, hS⟩ <;> simp [hS]

theorem destNode_timeout {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (dest : Nat)
    (ctx : SimplePaymentsAPI.Context) (abs : ExtraTransition P) (q : Query)
    (t : Time)
    (h : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) (n : Node) :
    ((cSpec (P := P) (M := M) (Nonce := Nonce)).node' crypto codec pcall0) st
      (rTransition pcall0 cparams crypto codec
          ⟨.local_ dest ctx (.timeout t), abs⟩ (some q)) dest n
      = n := by
  simp only [rTransition, ProofBuilder.restrictTransition, cSpec,
    AbstractProtocol2OptionalBroadcast.spec,
      AbstractProtocol2OptionalBroadcast.node,
    AbstractProtocol2OptionalBroadcast.transition1,
      AbstractProtocol2OptionalBroadcast.transition2,
    AbstractProtocol2OptionalBroadcast.wrapTransition, h, and_self, ↓reduceIte,
    AbstractProtocol2OptionalBroadcast.lockstep1,
      AbstractProtocol2OptionalBroadcast.lockstep2,
    AbstractReplicationService.spec, AbstractReplicationService.proofSpec,
      AbstractReplicationService.nextNode,
        AbstractReplicationService.notifiedAfter, AbstractPaymentLatch.spec,
    AbstractPaymentLatch.nextNode, EnumeratedNetwork.transitionEvent,
      SimplePaymentsDirectImplementation.context,
    not_true_eq_false]
  simp

theorem state1_extra {P : Type} (st : State P) :
    (AbstractProtocol2OptionalBroadcast.state1 st).extra = st.extra.first := rfl

theorem destNode_message_quiet {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (dest : Nat)
    (ctx : SimplePaymentsAPI.Context) (abs : ExtraTransition P) (q : Query)
    (created : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (presigs : List (EnumeratedNetwork.Message × Nonce))
    (h : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) (n : Node) :
    let tr : Transition P Nonce :=
      ⟨.local_ dest ctx (.message created src msg presigs), abs⟩
    let n' :=
      ((cSpec (P := P) (M := M) (Nonce := Nonce)).node' crypto codec pcall0) st
      (rTransition pcall0 cparams crypto codec tr (some q)) dest n
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    SimplePaymentsDirectImplementation.paymentsEvent codec evt = false →
      n' = n := by
  intro tr n' evt
  simp only [n', tr, evt, rTransition, ProofBuilder.restrictTransition, cSpec,
    AbstractProtocol2OptionalBroadcast.spec,
      AbstractProtocol2OptionalBroadcast.node,
    AbstractProtocol2OptionalBroadcast.transition1,
      AbstractProtocol2OptionalBroadcast.transition2,
    AbstractProtocol2OptionalBroadcast.wrapTransition, h, and_self, ↓reduceIte,
    AbstractProtocol2OptionalBroadcast.lockstep1,
      AbstractProtocol2OptionalBroadcast.lockstep2,
    AbstractReplicationService.spec, AbstractReplicationService.proofSpec,
      AbstractReplicationService.nextNode,
        AbstractReplicationService.notifiedAfter, AbstractPaymentLatch.spec,
    AbstractPaymentLatch.nextNode, EnumeratedNetwork.transitionEvent,
      SimplePaymentsDirectImplementation.context,
    SimplePaymentsDirectImplementation.paymentsEvent]
  rcases hd : codec.dec msg with _ | (v | c)
  all_goals simp
    [hd, SimplePaymentsDirectImplementation.write,
        SimplePaymentsDirectImplementation.issue,
    SimplePaymentsDirectImplementation.start,
      SimplePaymentsDirectImplementation.outcome,
    SimplePaymentsDirectImplementation.paymentsEvent, state1_extra]

theorem destNode_message {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (dest : Nat)
    (ctx : SimplePaymentsAPI.Context) (abs : ExtraTransition P) (q : Query)
    (created : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (presigs : List (EnumeratedNetwork.Message × Nonce))
    (h : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) (n : Node)
    (k : Runtime.PublicKey) (hk : crypto.members.key? dest = some k) :
    let tr : Transition P Nonce :=
      ⟨.local_ dest ctx (.message created src msg presigs), abs⟩
    let n' :=
      ((cSpec (P := P) (M := M) (Nonce := Nonce)).node' crypto codec pcall0) st
      (rTransition pcall0 cparams crypto codec tr (some q)) dest n
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    (SimplePaymentsDirectImplementation.paymentsEvent codec evt =
        false → n' = n) ∧
    (SimplePaymentsDirectImplementation.paymentsEvent codec evt = true →
      let cnt' := notifyTo pcall0 codec st k evt n.first
      n'.first.issued = n.first.issued ∧
      n'.first.notified = (if AbstractReplicationService.Deliverable crypto
          (AbstractProtocol2OptionalBroadcast.state1 st) k n.first
          cnt' then cnt' else n.first.notified) ∧
      n'.second.busy =
        (if (SimplePaymentsDirectImplementation.outcome codec evt q).isSome then false
         else n.second.busy)) := by
  intro tr n' evt
  by_cases hn : AbstractReplicationService.Deliverable crypto
      (AbstractProtocol2OptionalBroadcast.state1 st)
      k n.first (n.first.notified +
        (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec)).notify
        st.extra.first.priv k msg
          (EnumeratedNetwork.signMessages crypto presigs src))
  all_goals simp
    only [n', tr, evt, rTransition, ProofBuilder.restrictTransition, cSpec,
    AbstractProtocol2OptionalBroadcast.spec,
      AbstractProtocol2OptionalBroadcast.node,
    AbstractProtocol2OptionalBroadcast.transition1,
      AbstractProtocol2OptionalBroadcast.transition2,
    AbstractProtocol2OptionalBroadcast.wrapTransition, h, and_self, ↓reduceIte,
    AbstractProtocol2OptionalBroadcast.lockstep1,
      AbstractProtocol2OptionalBroadcast.lockstep2,
    AbstractReplicationService.spec, AbstractReplicationService.proofSpec,
      AbstractReplicationService.nextNode,
        AbstractReplicationService.notifiedAfter, AbstractPaymentLatch.spec,
    AbstractPaymentLatch.nextNode, EnumeratedNetwork.transitionEvent,
      SimplePaymentsDirectImplementation.context,
    SimplePaymentsDirectImplementation.paymentsEvent, notifyTo, hk]
  all_goals rcases hd : codec.dec msg with _ | (v | c)
  all_goals simp
    [hd, SimplePaymentsDirectImplementation.write,
        SimplePaymentsDirectImplementation.issue,
    SimplePaymentsDirectImplementation.start,
      SimplePaymentsDirectImplementation.outcome,
    SimplePaymentsDirectImplementation.paymentsEvent, state1_extra, hn]
  all_goals (split <;> simp_all)
  all_goals (intro _; cases hw : q.second.owner () <;> simp_all)

theorem dest_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) (h1 : ProofBuilder.QueryValidity crypto codec
      ((cSpec (P := P) (M := M) (Nonce := Nonce)).Qyp crypto codec pcall0) st
        tr.base qy)
    (h2 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    (let st' := nextState pcall0 cparams crypto codec st tr qy
     match tr.base with
     | .local_ dest _ _ => dest < st'.nodes.length ∧
         st'.nodes[dest]!.isSome = true
     | .global _ => True) ∧
    (let st' := nextState pcall0 cparams crypto codec st tr qy
     match tr.base, qy with
     | .local_ id ctx _, some q =>
       ∀ h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true,
       ∀ h' : id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true,
         let node := st.nodes[id]!.get h.2
         let node' := st'.nodes[id]!.get h'.2
         let evt := EnumeratedNetwork.transitionEvent crypto tr.base
         let start := SimplePaymentsDirectImplementation.start evt q ctx
         q.second.owner () = node.second.owner ∧
         q.second.busy () = node.second.busy ∧
         q.first.notifications () = AbstractReplicationService.notifications
             (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec))
             crypto (AbstractProtocol2OptionalBroadcast.state1 st) id evt
             node.first ∧
         node'.second.owner = node.second.owner ∧
         ((match evt with | .interrupt => True | _ => False) →
           node'.first.notified = node.first.notified ∧
           node'.first.issued = node.first.issued ++
             (match start with
              | some s => [PaymentsAPI.Transaction.pay s.1 s.2]
              | none => []) ∧
           node'.second.busy =
               (if start.isSome then true else node.second.busy)) ∧
         ((match evt with | .timeout _ => True | _ => False) → node' = node) ∧
         ((match evt with | .message .. => True | _ => False) ∧
           SimplePaymentsDirectImplementation.paymentsEvent codec evt = false →
             node' = node) ∧
         (∀ k, crypto.members.key? id = some k →
           (match evt with | .message .. => True | _ => False) ∧
           SimplePaymentsDirectImplementation.paymentsEvent codec evt = true →
           let cnt' := notifyTo pcall0 codec st k evt node.first
           node'.first.issued = node.first.issued ∧
           node'.first.notified =
               (if AbstractReplicationService.Deliverable crypto
               (AbstractProtocol2OptionalBroadcast.state1 st) k node.first
               cnt' then cnt' else node.first.notified) ∧
           node'.second.busy =
             (if (SimplePaymentsDirectImplementation.outcome codec evt q).isSome then false
              else node.second.busy))
     | _, _ => True) := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h2.elim
  obtain ⟨-, -, f3, f4, -, -, -, -⟩ :=
      next_facts pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy
  refine ⟨⟨by rw [f3]; exact h2.1, by rw [f4 dest h2.1]; exact h2.2⟩, ?_⟩
  cases qy with
  | none => trivial
  | some q =>
    intro st' h h'
    have hq :
        ((cSpec (P := P) (M := M) (Nonce := Nonce)).Qyp crypto codec pcall0) st
        dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q :=
          h1.2 q rfl
    obtain ⟨r1, r2, r3⟩ :=
        query_facts pcall0 cparams crypto codec st dest _ q hq h
    have en :
        (nextState pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        (some q)).nodes[dest]!.get
        h'.2 =
          ((cSpec (P := P) (M := M) (Nonce := Nonce)).node' crypto codec pcall0)
          st
          (rTransition pcall0 cparams crypto codec
              ⟨.local_ dest ctx l, abs⟩ (some q)) dest
          (st.nodes[dest]!.get h.2) :=
      opt_get_eq _ _ (by rw [nextNode_at]; exact option_map_get _ _ h.2) _
    dsimp only
    rw [en]
    refine ⟨r2, r3, r1, node_owner _ cparams _ _ _ _ _ _, ?_, ?_, ?_, ?_⟩
    · cases l with
      | interrupt =>
        intro _
        exact destNode_interrupt pcall0 cparams crypto codec st
            dest ctx abs q h _
      | timeout t => intro hf; exact hf.elim
      | message created src msg presigs => intro hf; exact hf.elim
    · cases l with
      | timeout t =>
        intro _
        exact destNode_timeout pcall0 cparams crypto codec st dest
            ctx abs q t h _
      | interrupt => intro hf; exact hf.elim
      | message created src msg presigs => intro hf; exact hf.elim
    · cases l with
      | message created src msg presigs =>
        intro hm
        exact destNode_message_quiet pcall0 cparams crypto codec st dest ctx abs
          q created src msg presigs h _ hm.2
      | interrupt => intro hf; exact hf.1.elim
      | timeout t => intro hf; exact hf.1.elim
    · intro k hk
      cases l with
      | message created src msg presigs =>
        intro hm
        exact (destNode_message pcall0 cparams crypto codec st dest ctx abs q
          created src msg presigs h _ k hk).2 hm.2
      | interrupt => intro hf; exact hf.1.elim
      | timeout t => intro hf; exact hf.1.elim

theorem lookup_eq (bal : PaymentsAPI.Balances) (k : Runtime.PublicKey) :
    PaymentsAPI.lookup bal k = (bal.get? k).getD 0 := by
  unfold PaymentsAPI.lookup
  split
  next h =>
    rw [Dafny.Map.get_eq_get? bal k h]
    rfl
  next h =>
    rw [(Dafny.Map.get?_eq_none_iff bal k).2 h]
    rfl

theorem lookup_insert (bal : PaymentsAPI.Balances) (k j : Runtime.PublicKey)
    (v : PaymentsAPI.Amount) : PaymentsAPI.lookup (bal.insert k v) j = if j =
      k then v else PaymentsAPI.lookup bal j := by
  rw [lookup_eq, lookup_eq, Dafny.Map.get?_insert_eq]
  split <;> rfl

theorem execute_other (dir : Runtime.Members) (bal : PaymentsAPI.Balances)
    (req : ReplicationServiceAPI.Request PaymentsAPI.Transaction)
    (u : Runtime.PublicKey) (h : req.src ≠ u) :
    PaymentsAPI.lookup (PaymentsAPI.execute dir bal req).1 u ≥
      PaymentsAPI.lookup bal u := by
  unfold PaymentsAPI.execute
  cases hop : req.op with
  | read_ => exact le_refl _
  | pay dest amt =>
    dsimp only
    split
    · have hne : u ≠ req.src := fun e => h e.symm
      simp only [lookup_insert]
      split_ifs <;> subst_vars <;> first | omega | simp_all
    · exact le_refl _

theorem execute_user (dir : Runtime.Members) (bal : PaymentsAPI.Balances)
    (req : ReplicationServiceAPI.Request PaymentsAPI.Transaction)
    (u : Runtime.PublicKey) (h : req.src = u ∧ Transaction.pay? req.op = true) :
    let (bal', r) := PaymentsAPI.execute dir bal req
    let a := Transaction.amt req.op
    r = PaymentsAPI.Receipt.processed (decide (a ≤ PaymentsAPI.lookup bal u)) ∧
    (Receipt.ok r = true → PaymentsAPI.lookup bal' u + a =
        PaymentsAPI.lookup bal u +
          (if Transaction.dest req.op = u then a else 0)) ∧
    (¬ Receipt.ok r = true → bal' = bal) := by
  obtain ⟨hsrc, hpay⟩ := h
  subst hsrc
  cases hop : req.op with
  | read_ => rw [hop] at hpay; cases hpay
  | pay dest amt =>
    simp only [PaymentsAPI.execute, hop, Transaction.amt, Transaction.dest]
    by_cases hle : amt ≤ PaymentsAPI.lookup bal req.src
    · simp only [hle, ↓reduceIte, decide_true, Receipt.ok, true_implies,
        not_true_eq_false, false_implies, and_true, true_and]
      simp only [lookup_insert]
      split_ifs <;> subst_vars <;> first | omega | simp_all
    · simp [hle, Receipt.ok]

theorem rcpt_set {α : Type} [Inhabited α] (L : List α) (i j : Nat) (x : α)
    (hi : i < L.length) : (L.set i x)[j]! = if j = i then x else L[j]! := by
  by_cases hj : j < L.length
  · rw [getElem!_pos _ j (by simpa using hj), getElem!_pos L j hj,
        List.getElem_set]
    by_cases e : j = i
    · subst e; simp
    · simp [e, Ne.symm e]
  · rw [getElem!_neg _ j (by simpa using hj), getElem!_neg L j hj]
    have : j ≠ i := by omega
    simp [this]

theorem apply_some {P : Type} (dir : Runtime.Members) (st : SState P)
    (ledger : Ledger) (src : Runtime.PublicKey) (txn : PaymentsAPI.Transaction)
    (l : Ledger) (h : apply dir st ledger src txn = some l) :
    ∃ i, dir.rank? src = some i ∧ i < st.nodes.length ∧ i < ledger.done.length ∧
    (∀ n, st.nodes[i]! = some n → (ledger.done[i]!).length < n.issued.length) ∧
    ∃ op : PaymentsAPI.Transaction, (∀ n, st.nodes[i]! = some n →
          op = n.issued[(ledger.done[i]!).length]!) ∧
      l = { mach := (PaymentsAPI.execute dir ledger.mach
              { src := src, op := op, cnt := (ledger.done[i]!).length }).1,
            done := ledger.done.set i (ledger.done[i]! ++
              [(PaymentsAPI.execute dir ledger.mach
                { src := src, op := op, cnt :=
                    (ledger.done[i]!).length }).2]) } := by
  unfold apply at h
  cases hr : dir.rank? src with
  | none => simp [hr] at h
  | some i =>
  simp only [hr] at h
  refine ⟨i, rfl, ?_⟩
  by_cases h1 : i < st.nodes.length ∧ i < ledger.done.length
  · simp only [h1, and_self, ↓reduceIte] at h
    refine ⟨h1.1, h1.2, ?_, ?_⟩
    · intro n hn
      rw [hn] at h
      simp only at h
      cases hg : n.issued[(ledger.done[i]!).length]? with
      | none => rw [hg] at h; cases h
      | some _ => exact (List.getElem?_eq_some_iff.1 hg).1
    · cases hn : st.nodes[i]! with
      | none =>
        rw [hn] at h
        exact ⟨txn, fun n e => (by cases e), (Option.some.inj h).symm⟩
      | some n =>
        rw [hn] at h
        simp only at h
        cases hg : n.issued[(ledger.done[i]!).length]? with
        | none => rw [hg] at h; cases h
        | some op =>
          rw [hg] at h
          obtain ⟨hlt, hop⟩ := List.getElem?_eq_some_iff.1 hg
          refine ⟨op, fun n' e => ?_, (Option.some.inj h).symm⟩
          cases e
          rw [getElem!_pos n.issued _ hlt]
          exact hop.symm
  · simp only [h1, ↓reduceIte, reduceCtorEq] at h

theorem applyBatch_nil {P : Type} (dir : Runtime.Members) (st : SState P)
    (ledger : Ledger) : applyBatch dir st ledger [] = some ledger := rfl

theorem applyBatch_cons {P : Type} (dir : Runtime.Members) (st : SState P)
    (ledger : Ledger) (x : Runtime.PublicKey × PaymentsAPI.Transaction)
    (rest : List (Runtime.PublicKey × PaymentsAPI.Transaction)) (l : Ledger)
    (h : applyBatch dir st ledger (x :: rest) = some l) :
    ∃ v, apply dir st ledger x.1 x.2 = some v ∧
      applyBatch dir st v rest = some l := by
  obtain ⟨src, op⟩ := x
  revert h
  unfold applyBatch apply
  simp only [AbstractReplicationService.execAll, dirCrypto]
  cases dir.rank? src with
  | none => intro h; cases h
  | some i =>
    simp only
    by_cases hb : i < st.nodes.length ∧ i < ledger.done.length
    · simp only [hb, and_self, ↓reduceIte]
      cases st.nodes[i]! with
      | none => intro h; exact ⟨_, rfl, h⟩
      | some node =>
        simp only
        cases node.issued[(ledger.done[i]!).length]? with
        | none => intro h; cases h
        | some _ => intro h; exact ⟨_, rfl, h⟩
    · simp only [hb, ↓reduceIte]
      intro h; cases h

theorem key_eq_of_rank {dir : Runtime.Members} {k k' : Runtime.PublicKey}
    {i : Nat} (h : dir.rank? k = some i) (h' : dir.rank? k' = some i) :
    k = k' :=
  Option.some.inj ((Runtime.Members.key?_rank? h).symm.trans
    (Runtime.Members.key?_rank? h'))

theorem batch_mono_aux {P : Type} (dir : Runtime.Members)
    (s1 : SState P) (u : NodeID) (K : Runtime.PublicKey)
    (hK : dir.rank? K = some u)
    (batch : List (Runtime.PublicKey × PaymentsAPI.Transaction)) :
    ∀ (ledger l : Ledger), applyBatch dir s1 ledger batch = some l →
    l.done.length = ledger.done.length ∧
    (u < ledger.done.length → ledger.done[u]! <+: l.done[u]!) ∧
    (∀ n, s1.nodes[u]! = some n → (ledger.done[u]!).length ≤
      n.issued.length → (l.done[u]!).length ≤ n.issued.length) ∧
    (∀ n, s1.nodes[u]! = some n → (ledger.done[u]!).length ≥ n.issued.length →
      (l.done[u]!).length = (ledger.done[u]!).length) ∧
    (u ≥ ledger.done.length ∨ (l.done[u]!).length = (ledger.done[u]!).length →
      PaymentsAPI.lookup l.mach K ≥ PaymentsAPI.lookup ledger.mach K) := by
  induction batch with
  | nil =>
    intro ledger l h
    rw [applyBatch_nil] at h
    cases h
    exact ⟨rfl, fun _ => List.prefix_refl _, fun _ _ h => h, fun _ _ _ => rfl,
        fun _ => le_refl _⟩
  | cons x rest ih =>
    intro ledger l h
    obtain ⟨v, hv, hr⟩ := applyBatch_cons dir s1 ledger x rest l h
    obtain ⟨j, hj, hs1, hs2, hs3, op, hop, rfl⟩ :=
      apply_some dir s1 ledger x.1 x.2 v hv
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih _ l hr
    simp only [List.length_set] at i1 i2 i5
    by_cases hsu : j = u
    · subst hsu
      have e : (ledger.done.set j (ledger.done[j]! ++
          [(PaymentsAPI.execute dir ledger.mach
            { src := x.1, op := op, cnt :=
                (ledger.done[j]!).length }).2]))[j]! =
          ledger.done[j]! ++ [(PaymentsAPI.execute dir ledger.mach
            { src := x.1, op := op, cnt := (ledger.done[j]!).length }).2] := by
        rw [rcpt_set _ _ _ _ hs2]; simp
      rw [e] at i2 i3 i4 i5
      have p := i2 hs2
      have pl := p.length_le
      simp only [List.length_append, List.length_cons, List.length_nil]
          at pl i3 i4 i5
      refine ⟨i1, fun _ => (List.prefix_append _ _).trans p, ?_, ?_, ?_⟩
      · intro n hn _
        exact i3 n hn (hs3 n hn)
      · intro n hn hge
        have := hs3 n hn
        omega
      · intro hd
        rcases hd with hd | hd
        · exact absurd hs2 (not_lt.mpr hd)
        · exfalso
          rw [hd] at pl
          omega
    · have hne : x.1 ≠ K := fun e => hsu (Option.some.inj
        (hj.symm.trans (e ▸ hK)))
      have e : ∀ X, (ledger.done.set j X)[u]! = ledger.done[u]! := by
        intro X
        rw [rcpt_set _ _ _ _ hs2]
        simp [Ne.symm hsu]
      rw [e] at i2 i3 i4 i5
      refine ⟨i1, i2, i3, i4, fun hd => ?_⟩
      exact le_trans (execute_other dir ledger.mach _ K hne) (i5 hd)

theorem getElem!_append_last {α : Type} [Inhabited α] (L : List α) (r : α) :
    (L ++ [r])[L.length]! = r := by
  rw [getElem!_pos _ _ (by simp)]
  simp

theorem batch_user_aux {P : Type} (dir : Runtime.Members)
    (s1 : SState P) (u : NodeID) (K : Runtime.PublicKey)
    (hK : dir.rank? K = some u) (n : SNode) (hn : s1.nodes[u]! = some n)
    (batch : List (Runtime.PublicKey × PaymentsAPI.Transaction)) :
    ∀ (ledger l : Ledger), applyBatch dir s1 ledger batch = some l →
    u < ledger.done.length → n.issued.length = (ledger.done[u]!).length + 1 →
    Transaction.pay? (n.issued[(ledger.done[u]!).length]!) = true →
    (l.done[u]!).length > (ledger.done[u]!).length →
    (l.done[u]!)[(ledger.done[u]!).length]! = PaymentsAPI.Receipt.processed
        (receiptOk (l.done[u]!)[(ledger.done[u]!).length]!) ∧
    PaymentsAPI.lookup l.mach K +
        (if receiptOk (l.done[u]!)[(ledger.done[u]!).length]! = true
         then Transaction.amt (n.issued[(ledger.done[u]!).length]!) else 0) ≥
      PaymentsAPI.lookup ledger.mach K ∧
    (Transaction.amt (n.issued[(ledger.done[u]!).length]!) ≤
        PaymentsAPI.lookup ledger.mach K →
      receiptOk (l.done[u]!)[(ledger.done[u]!).length]! = true) := by
  induction batch with
  | nil =>
    intro ledger l h _ _ _ hgt
    rw [applyBatch_nil] at h
    cases h
    omega
  | cons x rest ih =>
    intro ledger l h hu hlen hpay hgt
    obtain ⟨v, hv, hr⟩ := applyBatch_cons dir s1 ledger x rest l h
    obtain ⟨j, hj, hs1, hs2, hs3, op, hop, rfl⟩ :=
      apply_some dir s1 ledger x.1 x.2 v hv
    by_cases hsu : j = u
    · subst hsu
      have hxK : x.1 = K := key_eq_of_rank hj hK
      have hop' := hop n hn
      subst hop'
      set k0 := (ledger.done[j]!).length with hk0
      set req : ReplicationServiceAPI.Request PaymentsAPI.Transaction :=
        { src := x.1, op := n.issued[k0]!, cnt := k0 } with hreq
      have e : (ledger.done.set j (ledger.done[j]! ++
          [(PaymentsAPI.execute dir ledger.mach req).2]))[j]! =
          ledger.done[j]! ++ [(PaymentsAPI.execute dir ledger.mach req).2] := by
        rw [rcpt_set _ _ _ _ hs2]; simp
      obtain ⟨-, a2, -, a4, a5⟩ := batch_mono_aux dir s1 j K hK rest _ l hr
      rw [e] at a2 a4 a5
      simp only [List.length_set] at a2 a5
      have hl4 := a4 n hn
          (by simp only [List.length_append, List.length_singleton]; omega)
      have hpre := a2 hs2
      have heq : l.done[j]! = ledger.done[j]! ++
          [(PaymentsAPI.execute dir ledger.mach req).2] :=
        (List.IsPrefix.eq_of_length hpre hl4.symm).symm
      have hb := a5 (Or.inr hl4)
      have eu := execute_user dir ledger.mach req K ⟨hxK, hpay⟩
      rw [heq, hk0, getElem!_append_last]
      rw [← hk0]
      have ha : Transaction.amt req.op = Transaction.amt n.issued[k0]! := rfl
      rw [ha] at eu
      generalize PaymentsAPI.execute dir ledger.mach req = E at eu hb ⊢
      obtain ⟨bal', r⟩ := E
      obtain ⟨er, eok, enok⟩ := eu
      subst er
      simp only [receiptOk, Receipt.processed?, Receipt.ok, Bool.true_and,
        decide_eq_true_eq, true_and] at eok enok hb ⊢
      by_cases hle : Transaction.amt n.issued[k0]! ≤
          PaymentsAPI.lookup ledger.mach K
      · simp only [hle, ↓reduceIte, forall_const, and_true] at eok ⊢
        have h2 : PaymentsAPI.lookup bal' K ≤ PaymentsAPI.lookup l.mach K := hb
        split_ifs at eok <;> (unfold PaymentsAPI.Amount at *; omega)
      · simp only [hle, not_false_eq_true, forall_const,
          ↓reduceIte, add_zero, false_implies, and_true] at enok ⊢
        subst enok
        exact hb
    · have hne : x.1 ≠ K := fun e => hsu (Option.some.inj
        (hj.symm.trans (e ▸ hK)))
      have e : ∀ X, (ledger.done.set j X)[u]! = ledger.done[u]! := by
        intro X
        rw [rcpt_set _ _ _ _ hs2]
        simp [Ne.symm hsu]
      have := ih _ l hr (by simpa using hu) (by rw [e]; exact hlen)
        (by rw [e]; exact hpay) (by rw [e]; exact hgt)
      rw [e] at this
      have mono := execute_other dir ledger.mach
        { src := x.1, op := op, cnt := (ledger.done[j]!).length } K hne
      obtain ⟨t1, t2, t3⟩ := this
      refine ⟨t1, le_trans mono t2, fun ha => t3 (le_trans ha mono)⟩

noncomputable def absState {M P : Type} (dir : Runtime.Members)
    (codec : Codec.Bytes (Message M)) (st : State P) : AState P :=
  ProofBuilder.semiInterpretStateExtra codec (interpretExtra dir) interpretNode
    st

noncomputable def aTransition {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) : AbstractSimplePayments.Transition (Private P) Nonce :=
  { base := tr.base, abs := interpretTransition pcall0 cparams crypto
      codec st tr qy }

def StepOk {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) : Prop :=
  let st' := nextState pcall0 cparams crypto codec st tr qy
  InvarHelper st' ∧
  interpretExtra crypto.members codec st' = AbstractSimplePayments.nextBase
      (interpretPrivateCall pcall0 codec) crypto
        (absState crypto.members codec st)
      (aTransition pcall0 cparams crypto codec st tr qy)

theorem applyBatch_length {P : Type} (dir : Runtime.Members) (s1 : SState P)
    (batch : List (Runtime.PublicKey × PaymentsAPI.Transaction)) :
    ∀ (ledger l : Ledger), applyBatch dir s1 ledger batch = some l →
    l.done.length = ledger.done.length := by
  induction batch with
  | nil =>
    intro ledger l h
    rw [applyBatch_nil] at h
    cases h
    rfl
  | cons x rest ih =>
    intro ledger l h
    obtain ⟨v, hv, hr⟩ := applyBatch_cons dir s1 ledger x rest l h
    obtain ⟨j, -, -, -, -, op, -, rfl⟩ := apply_some dir s1 ledger x.1 x.2 v hv
    rw [ih _ l hr, List.length_set]

theorem batchResult_length {P : Type} (dir : Runtime.Members) (st : State P)
    (batch : List (Runtime.PublicKey × PaymentsAPI.Transaction)) :
    (batchResult dir st batch).done.length =
      st.extra.first.lmach.done.length := by
  unfold batchResult
  cases hl : applyBatch dir (AbstractProtocol2OptionalBroadcast.state1 st)
      st.extra.first.lmach batch with
  | some l => exact applyBatch_length _ _ batch _ l hl
  | none => rfl

theorem common_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) (h : InvarHelper st) :
    let st' := nextState pcall0 cparams crypto codec st tr qy
    SimplePaymentsDirectRestriction.user st' =
      SimplePaymentsDirectRestriction.user st ∧
    (HonestUser st' ↔ HonestUser st) ∧
    interpretParams crypto.members st' = interpretParams crypto.members st ∧
    OwnersOk st' ∧
    st'.extra.first.lmach.done.length = st.extra.first.lmach.done.length ∧
    ((match tr.base with | .global _ => True | .local_ .. => False) →
      st'.nodes = st.nodes ∧ st'.extra.first.lmach = st.extra.first.lmach) ∧
    (HonestUser st ∧ ¬
      (match tr.base with | .local_ dest _ _ => dest =
                           SimplePaymentsDirectRestriction.user st
                           | .global _ => False) →
      st'.nodes[SimplePaymentsDirectRestriction.user st]! =
        st.nodes[SimplePaymentsDirectRestriction.user st]!) ∧
    ((match tr.base with | .local_ .. => True | .global _ => False) →
      st'.extra.first.lmach = batchResult crypto.members st tr.abs.first.ops) ∧
    (absState crypto.members codec st).nodes =
      ProofBuilder.semiInterpretNodes interpretNode codec st ∧
    (absState crypto.members codec st).nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length →
      (absState crypto.members codec st).nodes[i]!.isSome =
        st.nodes[i]!.isSome) := by
  intro st'
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
      next_facts pcall0 cparams crypto codec st tr qy
  have hu : SimplePaymentsDirectRestriction.user st' =
      SimplePaymentsDirectRestriction.user st := by
    simp only [SimplePaymentsDirectRestriction.user]; rw [f1]
  have hh : HonestUser st' ↔ HonestUser st := by
    simp only [HonestUser, hu]
    constructor
    · rintro ⟨a, b⟩
      have a' : SimplePaymentsDirectRestriction.user st <
          st.nodes.length := by rw [← f3]; exact a
      exact ⟨a', by rw [← f4 _ a']; exact b⟩
    · rintro ⟨a, b⟩
      exact ⟨by rw [f3]; exact a, by rw [f4 _ a]; exact b⟩
  refine ⟨hu, hh, ?_, ?_, ?_, f6, ?_, f7, rfl, semi_nodes_length codec st,
    fun i _ => semi_nodes_isSome codec st i⟩
  · have f2' : st'.extra.first.params = st.extra.first.params := f2
    simp only [interpretParams, userKey, f2', hu]
    by_cases hs : HonestUser st
    · simp only [hs, hh.mpr hs, ↓reduceIte]
    · simp only [hs, (not_congr hh).mpr hs, ↓reduceIte]
  · intro i hi
    have hi0 : i < st.nodes.length := by rw [← f3]; exact hi.1
    have hs : st.nodes[i]!.isSome = true := by rw [← f4 i hi0]; exact hi.2
    rw [f5 i ⟨hi0, hs⟩ hi.2, h.1 i ⟨hi0, hs⟩, hu]
  · rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
    · rw [(f6 trivial).2]
    · rw [f7 trivial, batchResult_length]
  · intro hc
    exact f8 _ ⟨hc.1.1, hc.1.2, hc.2⟩

theorem view_congr {P : Type} (dir : Runtime.Members) (s1 s2 : State P)
    (hn : s1.nodes = s2.nodes) (hu : user s1 = user s2)
    (hl : s1.extra.first.lmach = s2.extra.first.lmach) :
    payStatus s1 = payStatus s2 ∧ balance dir s1 = balance dir s2 ∧
      userReceipts s1 = userReceipts s2 ∧
      (UserOk s1 ↔ UserOk s2) ∧ userCounter s1 = userCounter s2 ∧
        (HonestUser s1 ↔ HonestUser s2) := by
  obtain ⟨b1, d1, t1, ⟨⟨p1, r1, l1⟩, ⟨u1⟩⟩, n1⟩ := s1
  obtain ⟨b2, d2, t2, ⟨⟨p2, r2, l2⟩, ⟨u2⟩⟩, n2⟩ := s2
  simp only [user] at hu hn hl
  subst hu hn hl
  exact ⟨rfl, rfl, rfl, Iff.rfl, rfl, Iff.rfl⟩

theorem dishonest_user_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) (h1 : InvarHelper st) (hK : UserKeyed crypto.members st)
    (h2 : ¬ HonestUser st ∨
        (match tr.base with | .global _ => True | .local_ .. => False)) :
    StepOk pcall0 cparams crypto codec st tr qy := by
  obtain ⟨c1, c2, c3, c4, -, c6, -, -, -, -, -⟩ :=
    common_step pcall0 cparams crypto codec st tr qy h1
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · obtain ⟨e1, e2⟩ := c6 trivial
    obtain ⟨v1, v2, -, v4, -, -⟩ := view_congr crypto.members _ st e1 c1 e2
    refine ⟨⟨c4, v4.mpr h1.2⟩, ?_⟩
    simp only [interpretExtra, AbstractSimplePayments.nextBase,
      absState, aTransition,
      ProofBuilder.semiInterpretStateExtra, interpretTransition, c3, v1, v2]
  · have hs : ¬ HonestUser st := by simpa using h2
    have hs' : ¬ HonestUser (nextState pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy) := (not_congr c2).mpr hs
    refine ⟨⟨c4, fun hh => absurd hh hs'⟩, ?_⟩
    have p1 : payStatus st = .idle := by simp [payStatus, hs]
    have p2 : payStatus (nextState pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy) = .idle := by simp [payStatus, hs']
    have b1 : balance crypto.members st = 0 := by simp [balance, hs]
    have b2 : balance crypto.members (nextState pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy) = 0 := by simp [balance, hs']
    simp only [interpretExtra, AbstractSimplePayments.nextBase,
      absState, aTransition,
      ProofBuilder.semiInterpretStateExtra, interpretTransition, c3,
        p1, p2, b1, b2,
      deposit, AbstractSimplePayments.Status.completed?,
        AbstractSimplePayments.Status.pending?,
      AbstractSimplePayments.Status.idle?, AbstractSimplePayments.Status.amt,]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, and_false, add_zero,
      ge_iff_le, le_refl, Nat.sub_self, true_and]
    split_ifs with hc
    all_goals first
      | rfl
      | (obtain ⟨-, e, a, b⟩ := hc
         have hg :=
           (semi_nodes_guard codec st _).1 (honestNode_iff_guard.1 ⟨a, b⟩)
         have e' := (userNode_iff (hK _ _ (honestNode_of_guard hg)) dest).mp e
         subst e'
         exact absurd hg hs)

theorem quiet_batch {P : Type} (dir : Runtime.Members) (st : State P)
    (st' : State P) (batch : List (Runtime.PublicKey × PaymentsAPI.Transaction))
    (h1 : HonestUser st ∧ user st' = user st ∧ HonestUser st')
    (hK : user st < dir.size)
    (h2 : (userReceipts st).length ≥
        (st.nodes[user st]!.get h1.1.2).first.issued.length)
    (h3 : st'.extra.first.lmach = batchResult dir st batch) :
    userReceipts st' = userReceipts st ∧ balance dir st' ≥ balance dir st := by
  obtain ⟨hh, hu, hh'⟩ := h1
  have hku : userKey dir st' = userKey dir st := by simp only [userKey, hu]
  have hn : (AbstractProtocol2OptionalBroadcast.state1 st).nodes[user st]! =
      some (st.nodes[user st]!.get hh.2).first := by
    simp only [AbstractProtocol2OptionalBroadcast.state1,
      AbstractProtocol2OptionalBroadcast.nodes1_getElem!]
    exact option_map_get _ _ _
  simp only [userReceipts, balance, hu, hku, hh, hh', ↓reduceIte] at h2 ⊢
  rw [h3]
  unfold batchResult
  cases hl : applyBatch dir (AbstractProtocol2OptionalBroadcast.state1 st)
      st.extra.first.lmach batch with
  | some l =>
    obtain ⟨a1, a2, -, a4, a5⟩ :=
      batch_mono_aux dir _ (user st) _ (rank_user hK) batch _ l hl
    by_cases hlt : user st < st.extra.first.lmach.done.length
    · simp only [hlt, ↓reduceIte] at h2
      have e4 := a4 _ hn h2
      have e := List.IsPrefix.eq_of_length (a2 hlt) e4.symm
      simp only [a1, hlt, ↓reduceIte]
      exact ⟨e.symm, a5 (Or.inr e4)⟩
    · simp only [a1, hlt, ↓reduceIte]
      exact ⟨trivial, a5 (Or.inl (not_lt.mp hlt))⟩
  | none => simp

noncomputable def ps (node : Node) (rs : List PaymentsAPI.Receipt) :
    AbstractSimplePayments.Status :=
  if !node.second.busy then
    .idle
  else if node.first.notified < node.first.issued.length ∧
      Transaction.pay? node.first.issued[node.first.notified]! = true ∧
        rs.length ≤ node.first.notified then
    .pending (Transaction.dest node.first.issued[node.first.notified]!)
      (Transaction.amt node.first.issued[node.first.notified]!)
  else if node.first.notified < rs.length then
    .completed (receiptOk rs[node.first.notified]!)
  else
    .idle

def UO (node : Node) (rs : List PaymentsAPI.Receipt) : Prop :=
  (∀ i : Nat, i < node.first.issued.length →
      Transaction.pay? node.first.issued[i]! = true) ∧
  rs.length ≤ node.first.issued.length ∧
  node.first.notified ≤ rs.length ∧
  node.first.issued.length ≤ node.first.notified + 1 ∧
  (node.second.busy = true ↔ node.first.notified < node.first.issued.length)

theorem user_view {P : Type} (st : State P) (node : Node)
    (hn : st.nodes[user st]! = some node) (hl : user st < st.nodes.length) :
    HonestUser st ∧ payStatus st = ps node (userReceipts st) ∧
      (UserOk st ↔ UO node (userReceipts st)) ∧
        userCounter st = node.first.notified := by
  have hh : HonestUser st := ⟨hl, by rw [hn]; rfl⟩
  have hg : st.nodes[user st]!.get hh.2 = node := opt_get_eq _ _ hn _
  refine ⟨hh, ?_, ?_, ?_⟩
  · simp only [payStatus, hh, not_true_eq_false, ↓reduceDIte, hg, ps]
  · simp only [UserOk, UO, hg]
    exact ⟨fun f => f hh, fun f _ => f⟩
  · simp only [userCounter, hh, ↓reduceDIte, hg]

theorem dest_facts {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (cparams : List (Option Parameters2))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (dest : Nat) (ctx : SimplePaymentsAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P) (qy : Option Query)
    (h1 : ProofBuilder.QueryValidity crypto codec
      ((cSpec (P := P) (M := M) (Nonce := Nonce)).Qyp crypto codec pcall0)
      st (.local_ dest ctx l) qy)
    (n : Node) (hn : st.nodes[dest]! = some n) (hl : dest < st.nodes.length) :
    ∃ q, qy = some q ∧ ∃ n',
      (nextState pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
          qy).nodes[dest]! = some n' ∧
      let evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)
      let start := SimplePaymentsDirectImplementation.start evt q ctx
      q.second.owner () = n.second.owner ∧
      q.second.busy () = n.second.busy ∧
      q.first.notifications () = AbstractReplicationService.notifications
          (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec))
          crypto (AbstractProtocol2OptionalBroadcast.state1 st) dest evt
          n.first ∧
      n'.second.owner = n.second.owner ∧
      ((match evt with | .interrupt => True | _ => False) →
        n'.first.notified = n.first.notified ∧
        n'.first.issued = n.first.issued ++
          (match start with
           | some s => [PaymentsAPI.Transaction.pay s.1 s.2]
           | none => []) ∧
        n'.second.busy = (if start.isSome then true else n.second.busy)) ∧
      ((match evt with | .timeout _ => True | _ => False) → n' = n) ∧
      ((match evt with | .message .. => True | _ => False) ∧
        SimplePaymentsDirectImplementation.paymentsEvent codec evt = false →
          n' = n) ∧
      (∀ k, crypto.members.key? dest = some k →
        (match evt with | .message .. => True | _ => False) ∧
        SimplePaymentsDirectImplementation.paymentsEvent codec evt = true →
        let cnt' := notifyTo pcall0 codec st k evt n.first
        n'.first.issued = n.first.issued ∧
        n'.first.notified = (if AbstractReplicationService.Deliverable crypto
            (AbstractProtocol2OptionalBroadcast.state1 st) k n.first
            cnt' then cnt' else n.first.notified) ∧
        n'.second.busy =
          (if (SimplePaymentsDirectImplementation.outcome codec evt q).isSome then false
           else n.second.busy)) := by
  have hp : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true :=
      ⟨hl, by rw [hn]; rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q, qy = some q := Option.isSome_iff_exists.mp (h1.1.mp hp)
  obtain ⟨d1, d2⟩ := dest_step pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q) h1 hp
  have := d2 hp d1
  refine ⟨q, rfl, _, (Option.some_get d1.2).symm, ?_⟩
  rw [opt_get_eq _ _ hn hp.2] at this
  exact this

theorem idle_facts (node : Node) (rs : List PaymentsAPI.Receipt)
    (uo : UO node rs) (h : (ps node rs).idle? = true) :
    node.second.busy = false ∧ node.first.issued.length = node.first.notified ∧
      rs.length = node.first.notified := by
  obtain ⟨u1, u2, u3, u4, u5⟩ := uo
  have a2 : @LE.le Nat _ rs.length node.first.issued.length := u2
  have a3 : @LE.le Nat _ node.first.notified rs.length := u3
  have a4 : @LE.le Nat _ node.first.issued.length (node.first.notified + 1) :=
      u4
  cases hb : node.second.busy
  · have : ¬ @LT.lt Nat _ node.first.notified node.first.issued.length :=
        fun hc => by
      have := u5.mpr hc; rw [hb] at this; cases this
    exact ⟨rfl, by omega, by omega⟩
  · exfalso
    have hlt := u5.mp hb
    simp only [ps, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with c1 c2
    · simp [AbstractSimplePayments.Status.idle?] at h
    · simp [AbstractSimplePayments.Status.idle?] at h
    · exact c1 ⟨hlt, u1 _ hlt, Nat.le_of_not_lt c2⟩

theorem idle_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) (h1 : InvarHelper st) (hK : UserKeyed crypto.members st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cSpec (P := P) (M := M) (Nonce := Nonce)).Qyp crypto codec pcall0) st
        tr.base qy)
    (h3 : (match tr.base with | .local_ .. => True | .global _ => False) ∧
        HonestUser st)
    (h4 : (payStatus st).idle? = true) :
    StepOk pcall0 cparams crypto codec st tr qy := by
  obtain ⟨c1, c2, c3, c4, -, -, c7, c8, -, -, -⟩ :=
    common_step pcall0 cparams crypto codec st tr qy h1
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h3.1.elim
  simp only [StepOk]
  set st' := nextState pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy with hst'
  have hh := h3.2
  have hh' : HonestUser st' := c2.mpr hh
  have hlt : user st < crypto.members.size := hK _ _ (honestNode_of_guard hh)
  set node :=
      st.nodes[SimplePaymentsDirectRestriction.user st]!.get hh.2 with hnode
  have hn : st.nodes[SimplePaymentsDirectRestriction.user st]! = some node :=
      (Option.some_get _).symm
  obtain ⟨-, hps, huo, -⟩ := user_view st node hn hh.1
  have uo := huo.mp h1.2
  rw [hps] at h4
  obtain ⟨i1, i2, i3⟩ := idle_facts node _ uo h4
  obtain ⟨q1, q2⟩ := quiet_batch crypto.members st st' abs.first.ops
    ⟨hh, c1, hh'⟩ hlt
      (show (userReceipts st).length ≥ node.first.issued.length by omega)
      (c8 trivial)
  have hdep : balance crypto.members st + deposit crypto.members st st' =
      balance crypto.members st' := by
    simp only [deposit, hps, ps, i1, Bool.not_false, ↓reduceIte,
      AbstractSimplePayments.Status.pending?, Bool.false_eq_true,
        and_false, add_zero]
    split_ifs
    unfold PaymentsAPI.Amount at *
    omega
  obtain ⟨node', hn', e1, e2, e3⟩ :
      ∃ node', st'.nodes[SimplePaymentsDirectRestriction.user st]! =
        some node' ∧
      node'.first.notified = node.first.notified ∧
      node'.first.issued = node.first.issued ++
        (match (if l = .interrupt ∧ dest = SimplePaymentsDirectRestriction.user
            st then ctx.pay () else none) with
         | some s => [PaymentsAPI.Transaction.pay s.1 s.2]
         | none => []) ∧
      node'.second.busy =
          (if l = .interrupt ∧ dest = SimplePaymentsDirectRestriction.user
          st then (ctx.pay ()).isSome else false) := by
    by_cases hd : dest = SimplePaymentsDirectRestriction.user st
    · subst hd
      have hown : node.second.owner = true := by
        have := h1.1 (SimplePaymentsDirectRestriction.user st) hh
        rw [this]; simp
      obtain ⟨q, rfl, n', hn', d1, d2, -, -, d5, d6, d7, d8⟩ :=
        dest_facts pcall0 cparams crypto codec st
          (SimplePaymentsDirectRestriction.user st) ctx l abs qy h2 node hn hh.1
      refine ⟨n', hn', ?_⟩
      cases l with
      | interrupt =>
        obtain ⟨g1, g2, g3⟩ := d5 trivial
        have hs : SimplePaymentsDirectImplementation.start .interrupt q ctx =
            ctx.pay () := by
          simp only [SimplePaymentsDirectImplementation.start, d1, d2, hown, i1]
          cases ctx.pay () <;> rfl
        simp only [EnumeratedNetwork.transitionEvent, hs] at g2 g3
        refine ⟨g1, ?_, ?_⟩
        · simp only [true_and, ↓reduceIte]; exact g2
        · simp only [true_and, ↓reduceIte, g3, i1]
          cases ctx.pay () <;> rfl
      | timeout t =>
        have := d6 trivial
        subst this
        simp [i1]
      | message created src msg presigs =>
        cases hp : SimplePaymentsDirectImplementation.paymentsEvent codec
            (EnumeratedNetwork.transitionEvent crypto
                (.local_ (SimplePaymentsDirectRestriction.user st) ctx
                (.message created src msg presigs)))
        · have := d7 ⟨trivial, hp⟩
          subst this
          simp [i1]
        · obtain ⟨g1, g2, g3⟩ := d8 _ (key_user hlt) ⟨trivial, hp⟩
          refine ⟨?_, by simp [g1], ?_⟩
          · rw [g2]
            split_ifs with hok
            · have := hok.1
              simp only [notifyTo, EnumeratedNetwork.transitionEvent] at this ⊢
              unfold Counter at *
              omega
            · rfl
          · simp only [g3, i1]
            simp
    · refine ⟨node, by rw [c7 ⟨hh, hd⟩]; exact hn, rfl, ?_, ?_⟩
      · simp [hd]
      · simp [hd, i1]
  obtain ⟨-, hps', huo', -⟩ := user_view st' node' (by rw [c1]; exact hn') hh'.1
  rw [q1] at hps' huo'
  have hidle : payStatus st = .idle := by
    rw [hps]; revert h4; cases ps node (userReceipts st) <;>
        simp [AbstractSimplePayments.Status.idle?]
  have hpay : ∀ i, i < node.first.issued.length →
      Transaction.pay? node.first.issued[i]! = true := uo.1
  by_cases hc : l = .interrupt ∧ dest = SimplePaymentsDirectRestriction.user st
  · obtain ⟨hl, hd⟩ := hc
    subst hl hd
    simp only [and_self, ↓reduceIte] at e2 e3
    rcases Option.eq_none_or_eq_some (ctx.pay ()) with hp | ⟨s, hp⟩
    · simp only [hp, List.append_nil, Option.isSome_none] at e2 e3
      have hps2 : payStatus st' = .idle := by rw [hps']; simp [ps, e3]
      refine ⟨⟨c4, huo'.mpr ⟨by rw [e2]; exact hpay, by rw [e2, i2, i3], by rw
                                                                             [e1, i3],
        by rw [e2, e1, i2]; exact Nat.le_succ _, by rw [e3, e2, e1, i2]; simp⟩⟩,
                                                                             ?_⟩
      simp only [interpretExtra, AbstractSimplePayments.nextBase,
        absState, aTransition,
        ProofBuilder.semiInterpretStateExtra, interpretTransition,
          c3, hidle, hps2,
        AbstractSimplePayments.Status.completed?,
          AbstractSimplePayments.Status.pending?,
        AbstractSimplePayments.Status.idle?]
      simp [hp, interpretParams, ← hst', hdep, AbstractSimplePayments.UserNode,
        key_user hlt]
    · simp only [hp, Option.isSome_some] at e2 e3
      have hlast : node'.first.issued[node'.first.notified]! =
          PaymentsAPI.Transaction.pay s.1 s.2 := by
        rw [e2, e1, ← i2, getElem!_append_last]
      have hps2 : payStatus st' = .pending s.1 s.2 := by
        rw [hps']
        have c1' : node'.first.notified < node'.first.issued.length := by
          rw [e2, e1, List.length_append, i2]; simp
        simp only [ps, e3, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlast,
          Transaction.pay?, Transaction.dest, Transaction.amt, c1', true_and]
        split_ifs with hx
        all_goals first
          | rfl
          | exact absurd (by rw [e1, i3] : (userReceipts st).length ≤ node'.first.notified) hx
      have hpay' : ∀ i, i < node'.first.issued.length →
          Transaction.pay? node'.first.issued[i]! = true := by
        intro i hi
        rw [e2] at hi ⊢
        simp only [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · rw [getElem!_pos _ i (by simp; omega), List.getElem_append_left hi]
          have := hpay i hi
          rwa [getElem!_pos _ i hi] at this
        · subst hi
          rw [getElem!_append_last]
          rfl
      refine ⟨⟨c4, huo'.mpr ⟨hpay', by rw [e2, i3]; simp [i2], by rw [e1, i3],
        by rw [e2, e1]; simp [i2], by rw [e3, e2, e1]; simp [i2]⟩⟩, ?_⟩
      simp only [interpretExtra, AbstractSimplePayments.nextBase,
        absState, aTransition,
        ProofBuilder.semiInterpretStateExtra, interpretTransition,
          c3, hidle, hps2,
        AbstractSimplePayments.Status.completed?,
          AbstractSimplePayments.Status.pending?,
        AbstractSimplePayments.Status.idle?]
      simp [hp, interpretParams, ← hst', hdep, AbstractSimplePayments.UserNode,
        key_user hlt]
      exact ⟨_, semi_nodes_honest codec st (honestNode_of_guard hh)⟩
  · have hc' :
        (l = .interrupt ∧ dest = SimplePaymentsDirectRestriction.user st) =
        False := eq_false hc
    simp only [hc', ↓reduceIte, List.append_nil] at e2 e3
    have hps2 : payStatus st' = .idle := by rw [hps']; simp [ps, e3]
    refine ⟨⟨c4, huo'.mpr ⟨by rw [e2]; exact hpay, by rw [e2, i2, i3], by rw
                                                                           [e1,
                                                                           i3],
      by rw [e2, e1, i2]; exact Nat.le_succ _, by rw [e3, e2, e1, i2]; simp⟩⟩,
                                                                           ?_⟩
    simp only [interpretExtra, AbstractSimplePayments.nextBase,
      absState, aTransition,
      ProofBuilder.semiInterpretStateExtra, interpretTransition,
        c3, hidle, hps2,
      AbstractSimplePayments.Status.completed?,
        AbstractSimplePayments.Status.pending?,
      AbstractSimplePayments.Status.idle?]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, true_and]
    split_ifs with hc3
    · exfalso
      apply hc
      refine ⟨?_, (userNode_iff hlt dest).mp hc3.2.1⟩
      cases l with
      | interrupt => rfl
      | timeout t => exact hc3.1.elim
      | message created src msg presigs => exact hc3.1.elim
    all_goals rw [← hst', hdep]

theorem node_ext (a b : Node) (h1 : a.first.issued = b.first.issued)
    (h2 : a.first.notified = b.first.notified)
    (h3 : a.second.owner = b.second.owner)
    (h4 : a.second.busy = b.second.busy) : a = b := by
  obtain ⟨⟨ai, an⟩, ⟨ao, ab⟩⟩ := a
  obtain ⟨⟨bi, bn⟩, ⟨bo, bb⟩⟩ := b
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem pending_facts (node : Node) (rs : List PaymentsAPI.Receipt)
    (uo : UO node rs) (h : (ps node rs).pending? = true) :
    node.second.busy = true ∧ node.first.issued.length =
      node.first.notified + 1 ∧ rs.length = node.first.notified := by
  obtain ⟨u1, u2, u3, u4, u5⟩ := uo
  have a2 : @LE.le Nat _ rs.length node.first.issued.length := u2
  have a3 : @LE.le Nat _ node.first.notified rs.length := u3
  have a4 : @LE.le Nat _ node.first.issued.length (node.first.notified + 1) :=
      u4
  cases hb : node.second.busy
  · simp [ps, hb, AbstractSimplePayments.Status.pending?] at h
  · have hlt : @LT.lt Nat _ node.first.notified node.first.issued.length :=
        u5.mp hb
    simp only [ps, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with c1 c2
    · exact ⟨rfl, by omega, by have := c1.2.2; omega⟩
    · simp [AbstractSimplePayments.Status.pending?] at h
    · simp [AbstractSimplePayments.Status.pending?] at h

theorem pending_node {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (cparams : List (Option Parameters2))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (dest : Nat) (ctx : SimplePaymentsAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P) (qy : Option Query) (h1 : InvarHelper st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cSpec (P := P) (M := M) (Nonce := Nonce)).Qyp crypto codec pcall0)
      st (.local_ dest ctx l) qy)
    (node : Node) (hn : st.nodes[user st]! = some node)
      (hl : user st < st.nodes.length) (hK : user st < crypto.members.size)
    (hb : node.second.busy = true)
      (hrs : (userReceipts st).length = node.first.notified) :
    (nextState pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).nodes[user st]! = st.nodes[user st]! := by
  have hh : HonestUser st := ⟨hl, by rw [hn]; rfl⟩
  by_cases hd : dest = user st
  · subst hd
    have hown : node.second.owner = true := by
      have := h1.1 (user st) hh
      rw [opt_get_eq _ _ hn] at this
      rw [this]; simp
    obtain ⟨q, rfl, n', hn', d1, d2, d3, d4, d5, d6, d7, d8⟩ :=
      dest_facts pcall0 cparams crypto codec st (user st) ctx l abs
        qy h2 node hn hl
    rw [hn', hn]
    congr 1
    cases l with
    | interrupt =>
      obtain ⟨g1, g2, g3⟩ := d5 trivial
      have hs : SimplePaymentsDirectImplementation.start .interrupt q ctx =
          none := by simp [SimplePaymentsDirectImplementation.start, d2, hb]
      simp only [EnumeratedNetwork.transitionEvent, hs] at g2 g3
      exact node_ext _ _ (by rw [g2]; simp) g1 d4 (by rw [g3, hb]; rfl)
    | timeout t => exact d6 trivial
    | message created src msg presigs =>
      cases hp : SimplePaymentsDirectImplementation.paymentsEvent codec
          (EnumeratedNetwork.transitionEvent crypto
              (.local_ (user st) ctx (.message created src msg presigs)))
      · exact d7 ⟨trivial, hp⟩
      · obtain ⟨g1, g2, g3⟩ := d8 _ (key_user hK) ⟨trivial, hp⟩
        have hcnt : ∀ hok : AbstractReplicationService.Deliverable crypto
            (AbstractProtocol2OptionalBroadcast.state1 st)
            (userKey crypto.members st) node.first
              (notifyTo pcall0 codec st (userKey crypto.members st)
              (EnumeratedNetwork.transitionEvent crypto
                  (.local_ (user st) ctx (.message created src msg presigs)))
              node.first),
            notifyTo pcall0 codec st (userKey crypto.members st)
              (EnumeratedNetwork.transitionEvent crypto
                  (.local_ (user st) ctx (.message created src msg presigs)))
              node.first = node.first.notified := by
          intro hok
          rw [notifyOk_at _ _ _ _ (key_user hK)] at hok
          have k3 := hok.2.2
          have hut : user st < st.extra.first.lmach.done.length := hok.2.1
          simp only [userReceipts, hut, ↓reduceIte] at hrs
          simp only [AbstractProtocol2OptionalBroadcast.state1, notifyTo,
            EnumeratedNetwork.transitionEvent] at k3 ⊢
          unfold Counter at *
          omega
        have hout : (SimplePaymentsDirectImplementation.outcome codec
            (EnumeratedNetwork.transitionEvent crypto
                (.local_ (user st) ctx (.message created src msg presigs)))
            q).isSome = false := by
          have hrec : AbstractReplicationService.notifications
              (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec))
              crypto (AbstractProtocol2OptionalBroadcast.state1 st) (user st)
              (EnumeratedNetwork.transitionEvent crypto
                  (.local_ (user st) ctx (.message created src msg presigs)))
              node.first = [] := by
            simp only [EnumeratedNetwork.transitionEvent,
              AbstractReplicationService.notifications, key_user hK]
            split_ifs with hok
            · have e := hcnt hok
              simp only [notifyTo, EnumeratedNetwork.transitionEvent] at e
              simp only [state1_extra] at e ⊢
              rw [show AbstractReplicationService.notifiedAfter
                (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec))
                (AbstractProtocol2OptionalBroadcast.state1 st)
                (userKey crypto.members st) msg
                (EnumeratedNetwork.signMessages crypto presigs src) node.first =
                  node.first.notified from e]
              simp [Dafny.Seq.slice]
            · rfl
          simp only [SimplePaymentsDirectImplementation.outcome, d3, hrec]
          simp
        refine node_ext _ _ g1 ?_ d4 (by rw [g3, hout]; simp [hb])
        rw [g2]
        split_ifs with hok
        · exact hcnt hok
        · rfl
  · rw [next_other pcall0 cparams crypto codec st dest ctx l abs
        qy (user st) hd]

theorem still_batch {P : Type} (dir : Runtime.Members) (st : State P)
    (st' : State P) (batch : List (Runtime.PublicKey × PaymentsAPI.Transaction))
    (h1 : HonestUser st ∧ user st' = user st ∧ HonestUser st')
    (hK : user st < dir.size)
    (h3 : st'.extra.first.lmach = batchResult dir st batch)
    (hne : ¬ (userReceipts st).length < (userReceipts st').length) :
    userReceipts st' = userReceipts st ∧ balance dir st' ≥ balance dir st := by
  obtain ⟨hh, hu, hh'⟩ := h1
  have hku : userKey dir st' = userKey dir st := by simp only [userKey, hu]
  simp only [userReceipts, balance, hu, hku, hh, hh', ↓reduceIte] at hne ⊢
  rw [h3] at hne ⊢
  unfold batchResult at hne ⊢
  cases hl : applyBatch dir (AbstractProtocol2OptionalBroadcast.state1 st)
      st.extra.first.lmach batch with
  | some l =>
    rw [hl] at hne
    obtain ⟨a1, a2, -, -, a5⟩ :=
      batch_mono_aux dir _ (user st) _ (rank_user hK) batch _ l hl
    by_cases hlt : user st < st.extra.first.lmach.done.length
    · simp only [a1, hlt, ↓reduceIte] at hne ⊢
      have p := a2 hlt
      have e4 : (l.done[user st]!).length =
          (st.extra.first.lmach.done[user st]!).length :=
        le_antisymm (not_lt.mp hne) p.length_le
      exact ⟨(List.IsPrefix.eq_of_length p e4.symm).symm, a5 (Or.inr e4)⟩
    · simp only [a1, hlt, ↓reduceIte]
      exact ⟨trivial, a5 (Or.inl (not_lt.mp hlt))⟩
  | none => simp

theorem executed_batch {P : Type} (dir : Runtime.Members) (st : State P)
    (st' : State P) (batch : List (Runtime.PublicKey × PaymentsAPI.Transaction))
    (h1 : HonestUser st ∧ user st' = user st ∧ HonestUser st')
    (hK : user st < dir.size)
    (h3 : st'.extra.first.lmach = batchResult dir st batch)
    (node : Node) (hn : st.nodes[user st]! = some node)
    (hI : node.first.issued.length = (userReceipts st).length + 1)
    (hp : Transaction.pay? node.first.issued[(userReceipts st).length]! = true)
    (hex : (userReceipts st).length < (userReceipts st').length) :
    (userReceipts st').length = (userReceipts st).length + 1 ∧ balance dir st' +
      (if receiptOk (userReceipts st')[(userReceipts st).length]! = true
      then Transaction.amt node.first.issued[(userReceipts st).length]! else
            0) ≥ balance dir st ∧
    (Transaction.amt node.first.issued[(userReceipts st).length]! ≤
        balance dir st →
      receiptOk (userReceipts st')[(userReceipts st).length]! = true) := by
  obtain ⟨hh, hu, hh'⟩ := h1
  have hku : userKey dir st' = userKey dir st := by simp only [userKey, hu]
  have hn1 : (AbstractProtocol2OptionalBroadcast.state1 st).nodes[user st]! =
      some node.first := by
    simp only [AbstractProtocol2OptionalBroadcast.state1,
      AbstractProtocol2OptionalBroadcast.nodes1_getElem!, hn, Option.map_some]
  simp only [userReceipts, balance, hu, hku, hh, hh', ↓reduceIte] at hI hp hex ⊢
  rw [h3] at hex ⊢
  unfold batchResult at hex ⊢
  cases hl : applyBatch dir (AbstractProtocol2OptionalBroadcast.state1 st)
      st.extra.first.lmach batch with
  | none => rw [hl] at hex; exact absurd hex (lt_irrefl _)
  | some l =>
    rw [hl] at hex
    obtain ⟨a1, -, a3, -, -⟩ :=
      batch_mono_aux dir _ (user st) _ (rank_user hK) batch _ l hl
    by_cases hlt : user st < st.extra.first.lmach.done.length
    · simp only [a1, hlt, ↓reduceIte] at hI hp hex ⊢
      obtain ⟨b1, b2, b3⟩ :=
          batch_user_aux dir _ (user st) _ (rank_user hK) node.first hn1 batch _
            l hl hlt hI hp hex
      have := a3 node.first hn1 (by omega)
      exact ⟨by omega, b2, b3⟩
    · simp only [a1, hlt, ↓reduceIte] at hex
      exact absurd hex (lt_irrefl _)

theorem pending_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) (h1 : InvarHelper st) (hK : UserKeyed crypto.members st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cSpec (P := P) (M := M) (Nonce := Nonce)).Qyp crypto codec pcall0) st
        tr.base qy)
    (h3 : (match tr.base with | .local_ .. => True | .global _ => False) ∧
        HonestUser st)
    (h4 : (payStatus st).pending? = true) :
    StepOk pcall0 cparams crypto codec st tr qy ∧
    userCounter (nextState pcall0 cparams crypto codec st tr qy) =
      userCounter st := by
  obtain ⟨c1, c2, c3, c4, -, -, -, c8, -, -, -⟩ :=
    common_step pcall0 cparams crypto codec st tr qy h1
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h3.1.elim
  simp only [StepOk]
  set st' := nextState pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy with hst'
  have hh := h3.2
  have hh' : HonestUser st' := c2.mpr hh
  have hlt0 : user st < crypto.members.size := hK _ _ (honestNode_of_guard hh)
  set node := st.nodes[user st]!.get hh.2 with hnode
  have hn : st.nodes[user st]! = some node := (Option.some_get _).symm
  obtain ⟨-, hps, huo, hcnt⟩ := user_view st node hn hh.1
  have uo := huo.mp h1.2
  rw [hps] at h4
  obtain ⟨p1, p2, p3⟩ := pending_facts node _ uo h4
  have hnode' : st'.nodes[user st']! = some node := by
    rw [c1, hst', pending_node pcall0 cparams crypto codec st dest ctx l abs qy
      h1 h2 node hn hh.1 hlt0 p1 p3]
    exact hn
  obtain ⟨-, hps', huo', hcnt'⟩ := user_view st' node hnode' hh'.1
  refine ⟨?_, by rw [hcnt', hcnt]⟩
  have hlt : node.first.notified < node.first.issued.length := by
    rw [p2]; exact Nat.lt_succ_self _
  have hpay := uo.1 node.first.notified hlt
  have hpend : payStatus st =
      .pending (Transaction.dest node.first.issued[node.first.notified]!)
      (Transaction.amt node.first.issued[node.first.notified]!) := by
    rw [hps]
    simp only [ps, p1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hpay, true_and, hlt,
      show (userReceipts st).length ≤ node.first.notified from le_of_eq p3]
  by_cases hex : (userReceipts st).length < (userReceipts st').length
  · obtain ⟨x1, x2, x3⟩ :=
      executed_batch crypto.members st st' abs.first.ops ⟨hh, c1, hh'⟩ hlt0
        (c8 trivial) node hn
      (by rw [p2, p3]) (by rw [p3]; exact hpay) hex
    rw [p3] at x1 x2 x3
    have hEx : Executed st st' := ⟨hh, hex⟩
    have hO : outcome' st st' =
        receiptOk (userReceipts st')[node.first.notified]! := by
      simp [outcome', hEx, p3]
    have hps2 : payStatus st' =
        .completed (receiptOk (userReceipts st')[node.first.notified]!) := by
      rw [hps']
      simp only [ps, p1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hpay, true_and, hlt, x1, Nat.not_succ_le_self,
        show node.first.notified < node.first.notified +
          1 from Nat.lt_succ_self _]
    refine ⟨⟨c4, huo'.mpr ⟨uo.1, by rw [x1, p2], by rw [x1]; exact
                                                     Nat.le_succ _, uo.2.2.2.1,
      uo.2.2.2.2⟩⟩, ?_⟩
    simp only [interpretExtra, AbstractSimplePayments.nextBase,
      absState, aTransition,
      ProofBuilder.semiInterpretStateExtra, interpretTransition,
        c3, hpend, hps2,
      AbstractSimplePayments.Status.completed?,
        AbstractSimplePayments.Status.pending?,
      AbstractSimplePayments.Status.idle?, AbstractSimplePayments.Status.amt,
      AbstractSimplePayments.Status.ok, hO, hEx, decide_true, deposit, ← hst']
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, and_self, and_true]
    generalize receiptOk (userReceipts st')[node.first.notified]! =
        okc at x2 x3 ⊢
    generalize Transaction.amt node.first.issued[node.first.notified]! =
        a at x2 x3 ⊢
    generalize balance crypto.members st = B at x2 x3 ⊢
    generalize balance crypto.members st' = B' at x2 x3 ⊢
    unfold PaymentsAPI.Amount SimplePaymentsAPI.Amount at *
    cases okc
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at x2 x3 ⊢
    all_goals (try simp only [imp_false] at x3)
    all_goals
      (split_ifs <;> simp only [AbstractSimplePayments.ExtraState.mk.injEq,
      AbstractSimplePayments.Status.completed.injEq, true_and,
                Bool.false_eq_true,
      Bool.true_eq_false, false_and, and_false] <;>
      (try simp only [PaymentsAPI.Amount, SimplePaymentsAPI.Amount] at *) <;>
      first | omega | contradiction)
  · obtain ⟨q1, q2⟩ :=
        still_batch crypto.members st st' abs.first.ops ⟨hh, c1, hh'⟩ hlt0
          (c8 trivial) hex
    have hnEx : ¬ Executed st st' := fun h => hex h.2
    have hO : outcome' st st' = false := by simp [outcome', hnEx]
    have hps2 : payStatus st' = payStatus st := by rw [hps', q1, ← hps]
    refine ⟨⟨c4, huo'.mpr (q1 ▸ uo)⟩, ?_⟩
    simp only [interpretExtra, AbstractSimplePayments.nextBase,
      absState, aTransition,
      ProofBuilder.semiInterpretStateExtra, interpretTransition,
        c3, hps2, hpend,
      AbstractSimplePayments.Status.completed?,
        AbstractSimplePayments.Status.pending?,
      AbstractSimplePayments.Status.idle?, hO, hnEx, decide_false,
        deposit, ← hst']
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, and_false, add_zero,
      AbstractSimplePayments.ExtraState.mk.injEq, true_and]
    split_ifs
    simp only [PaymentsAPI.Amount, SimplePaymentsAPI.Amount] at *
    omega

theorem completed_facts (node : Node) (rs : List PaymentsAPI.Receipt)
    (uo : UO node rs) (h : (ps node rs).completed? = true) :
    node.second.busy = true ∧ node.first.issued.length =
      node.first.notified + 1 ∧ rs.length = node.first.notified + 1 := by
  obtain ⟨u1, u2, u3, u4, u5⟩ := uo
  have a2 : @LE.le Nat _ rs.length node.first.issued.length := u2
  have a3 : @LE.le Nat _ node.first.notified rs.length := u3
  have a4 : @LE.le Nat _ node.first.issued.length (node.first.notified + 1) :=
      u4
  cases hb : node.second.busy
  · simp [ps, hb, AbstractSimplePayments.Status.completed?] at h
  · have hlt : @LT.lt Nat _ node.first.notified node.first.issued.length :=
        u5.mp hb
    simp only [ps, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with c1 c2
    · simp [AbstractSimplePayments.Status.completed?] at h
    · have : ¬ (@LE.le Nat _ rs.length node.first.notified) :=
          fun hc => c1 ⟨hlt, u1 _ hlt, hc⟩
      exact ⟨rfl, by omega, by omega⟩
    · simp [AbstractSimplePayments.Status.completed?] at h

theorem receipts_pos {P N : Type}
    (pcall : AbstractReplicationService.PrivateCall P) (crypto : Cryptosystem N)
    (s : SState P) (id : NodeID) (k : Runtime.PublicKey)
    (hk : crypto.members.key? id = some k) (msg : Runtime.Message)
    (sigs : List Signature) (node : SNode)
    (h : 0 < (AbstractReplicationService.notifications pcall crypto s id
        (.message msg sigs)
        node).length) : AbstractReplicationService.Deliverable crypto s k node
      (node.notified + pcall.notify s.extra.priv k msg sigs) ∧
    0 < pcall.notify s.extra.priv k msg sigs := by
  simp only [AbstractReplicationService.notifications, hk] at h
  split_ifs at h with hok
  · simp only [AbstractReplicationService.notifiedAfter] at h hok
    refine ⟨hok, ?_⟩
    have k3 :
        @LE.le Nat _ (node.notified + pcall.notify s.extra.priv k msg sigs)
        (s.extra.lmach.done[id]!).length :=
      ((notifyOk_at crypto s id k hk _ _).mp hok).2.2
    rw [Dafny.Seq.length_slice _ _ _ k3 (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at h
    exact h
  · simp at h

theorem receipts_zero {P N : Type}
    (pcall : AbstractReplicationService.PrivateCall P) (crypto : Cryptosystem N)
    (s : SState P) (id : NodeID) (k : Runtime.PublicKey)
    (hk : crypto.members.key? id = some k) (msg : Runtime.Message)
    (sigs : List Signature) (node : SNode)
    (h : ¬ 0 < (AbstractReplicationService.notifications pcall crypto s id
        (.message msg sigs)
        node).length) : AbstractReplicationService.Deliverable crypto s k node
      (node.notified + pcall.notify s.extra.priv k msg sigs) →
    pcall.notify s.extra.priv k msg sigs = 0 := by
  intro hok
  have hok' : AbstractReplicationService.Deliverable crypto s k node
      (AbstractReplicationService.notifiedAfter pcall s k msg sigs node) := hok
  simp only [AbstractReplicationService.notifications, hk, hok', ↓reduceIte]
      at h
  simp only [AbstractReplicationService.notifiedAfter] at h
  have k3 : @LE.le Nat _ (node.notified + pcall.notify s.extra.priv k msg sigs)
      (s.extra.lmach.done[id]!).length :=
    ((notifyOk_at crypto s id k hk _ _).mp hok).2.2
  rw [Dafny.Seq.length_slice _ _ _ k3 (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left] at h
  exact Nat.eq_zero_of_not_pos h

theorem completed_node {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (cparams : List (Option Parameters2))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (dest : Nat) (ctx : SimplePaymentsAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition P) (qy : Option Query) (h1 : InvarHelper st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cSpec (P := P) (M := M) (Nonce := Nonce)).Qyp crypto codec pcall0)
      st (.local_ dest ctx l) qy)
    (node : Node) (hn : st.nodes[user st]! = some node)
      (hl : user st < st.nodes.length) (hK : user st < crypto.members.size)
    (hb : node.second.busy = true)
      (hI : node.first.issued.length = node.first.notified + 1) :
    let F := dest = user st ∧
      ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto
        (.local_ dest ctx l) =
      .message msg sigs ∧
      (outcome pcall0 codec
        { extra := st.extra, nodes := st.nodes, dir := crypto.members }
        (user st) (.message msg sigs)).isSome = true
    ∃ node', (nextState pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy).nodes[user st]! = some node' ∧
      (F → node'.first.issued = node.first.issued ∧ node'.first.notified =
        node.first.notified + 1 ∧
        node'.second.owner = node.second.owner ∧ node'.second.busy = false) ∧
      (¬ F → node' = node) := by
  intro F
  have hh : HonestUser st := ⟨hl, by rw [hn]; rfl⟩
  by_cases hd : dest = user st
  · subst hd
    have hown : node.second.owner = true := by
      have := h1.1 (user st) hh
      rw [opt_get_eq _ _ hn] at this
      rw [this]; simp
    obtain ⟨q, rfl, n', hn', d1, d2, d3, d4, d5, d6, d7, d8⟩ :=
      dest_facts pcall0 cparams crypto codec st (user st) ctx l abs
        qy h2 node hn hl
    refine ⟨n', hn', ?_⟩
    cases l with
    | interrupt =>
      have hF : ¬ F := by
        rintro ⟨-, msg, sigs, he, -⟩
        simp [EnumeratedNetwork.transitionEvent] at he
      refine ⟨fun h => absurd h hF, fun _ => ?_⟩
      obtain ⟨g1, g2, g3⟩ := d5 trivial
      have hs : SimplePaymentsDirectImplementation.start .interrupt q ctx =
          none := by simp [SimplePaymentsDirectImplementation.start, d2, hb]
      simp only [EnumeratedNetwork.transitionEvent, hs] at g2 g3
      exact node_ext _ _ (by rw [g2]; simp) g1 d4 (by rw [g3, hb]; rfl)
    | timeout t =>
      have hF : ¬ F := by
        rintro ⟨-, msg, sigs, he, -⟩
        simp [EnumeratedNetwork.transitionEvent] at he
      exact ⟨fun h => absurd h hF, fun _ => d6 trivial⟩
    | message created src msg presigs =>
      have hev : EnumeratedNetwork.transitionEvent crypto
          (.local_ (user st) ctx (.message created src msg presigs))
          = .message msg (EnumeratedNetwork.signMessages crypto presigs src) :=
            rfl
      have hq := h2.2 q rfl
      have hoe := outcome_eq pcall0 cparams crypto codec st (user st) _ q hq
          ⟨hl, by rw [hn]; rfl⟩
      have hF : F ↔ (SimplePaymentsDirectImplementation.outcome codec
          (EnumeratedNetwork.transitionEvent crypto
              (.local_ (user st) ctx (.message created src msg presigs)))
          q).isSome = true := by
        rw [hoe, hev]
        constructor
        · rintro ⟨-, m, s, he, hs⟩
          rw [hev] at he
          cases he
          exact hs
        · intro hs
          exact ⟨rfl, _, _, rfl, hs⟩
      cases hp : SimplePaymentsDirectImplementation.paymentsEvent codec
          (EnumeratedNetwork.transitionEvent crypto
              (.local_ (user st) ctx (.message created src msg presigs)))
      · have hno : ¬ F := by
          rw [hF]
          simp [SimplePaymentsDirectImplementation.outcome, hp]
        exact ⟨fun h => absurd h hno, fun _ => d7 ⟨trivial, hp⟩⟩
      · obtain ⟨g1, g2, g3⟩ := d8 _ (key_user hK) ⟨trivial, hp⟩
        have hout : (SimplePaymentsDirectImplementation.outcome codec
            (EnumeratedNetwork.transitionEvent crypto
                (.local_ (user st) ctx (.message created src msg presigs)))
            q).isSome = true ↔ 0 < (AbstractReplicationService.notifications
              (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec))
              crypto (AbstractProtocol2OptionalBroadcast.state1 st) (user st)
              (EnumeratedNetwork.transitionEvent crypto
                  (.local_ (user st) ctx (.message created src msg presigs)))
              node.first).length := by
          rw [← d3]
          simp only [SimplePaymentsDirectImplementation.outcome, hp, d1,
              hown, Bool.true_and]
          split_ifs with hc <;> simp_all
        rw [hev] at g2 hout
        simp only [notifyTo] at g2
        refine ⟨fun hf => ?_, fun hf => ?_⟩
        · have ho := hF.mp hf
          have hr := hout.mp ho
          obtain ⟨k1, k2⟩ := receipts_pos _ _ _ _ _ (key_user hK) _ _ _ hr
          rw [g3, ho]
          refine ⟨g1, ?_, d4, rfl⟩
          rw [g2]
          rw [state1_extra] at k1 k2
          simp only [k1, ↓reduceIte]
          have := k1.1
          unfold Counter at *
          omega
        · have ho : ¬ (SimplePaymentsDirectImplementation.outcome codec
              (EnumeratedNetwork.transitionEvent crypto
                  (.local_ (user st) ctx (.message created src msg presigs)))
              q).isSome = true := fun h => hf (hF.mpr h)
          have hr : ¬ 0 < _ := fun h => ho (hout.mpr h)
          refine node_ext _ _ g1 ?_ d4 (by rw [g3]; simp [ho, hb])
          rw [g2]
          by_cases hok : AbstractReplicationService.Deliverable crypto
              (AbstractProtocol2OptionalBroadcast.state1 st)
              (userKey crypto.members st) node.first
                (node.first.notified + (pcall0.first
                (AbstractProtocol2OptionalBroadcast.codec1 codec)).notify
                  st.extra.first.priv (userKey crypto.members st) msg
                (EnumeratedNetwork.signMessages crypto presigs src))
          · have := receipts_zero _ _ _ _ _ (key_user hK) _ _ _ hr hok
            rw [state1_extra] at this
            simp only [this, Nat.add_zero, ite_self]
          · simp only [hok, ↓reduceIte]
  · refine ⟨node, ?_, fun h => absurd h.1 hd, fun _ => rfl⟩
    rw [next_other pcall0 cparams crypto codec st dest ctx l abs
        qy (user st) hd]
    exact hn

theorem completed_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) (h1 : InvarHelper st) (hK : UserKeyed crypto.members st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cSpec (P := P) (M := M) (Nonce := Nonce)).Qyp crypto codec pcall0) st
        tr.base qy)
    (h3 : (match tr.base with | .local_ .. => True | .global _ => False) ∧
        HonestUser st)
    (h4 : (payStatus st).completed? = true) :
    StepOk pcall0 cparams crypto codec st tr qy := by
  obtain ⟨c1, c2, c3, c4, -, -, -, c8, -, -, -⟩ :=
    common_step pcall0 cparams crypto codec st tr qy h1
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h3.1.elim
  simp only [StepOk]
  set st' := nextState pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy with hst'
  have hh := h3.2
  have hh' : HonestUser st' := c2.mpr hh
  have hlt0 : user st < crypto.members.size := hK _ _ (honestNode_of_guard hh)
  set node := st.nodes[user st]!.get hh.2 with hnode
  have hn : st.nodes[user st]! = some node := (Option.some_get _).symm
  obtain ⟨-, hps, huo, -⟩ := user_view st node hn hh.1
  have uo := huo.mp h1.2
  rw [hps] at h4
  obtain ⟨p1, p2, p3⟩ := completed_facts node _ uo h4
  have hlt : node.first.notified < (userReceipts st).length := by
    rw [p3]; exact Nat.lt_succ_self _
  have hcomp : payStatus st =
      .completed (receiptOk (userReceipts st)[node.first.notified]!) := by
    rw [hps]
    simp only [ps, p1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt,
      show ¬ (userReceipts st).length ≤ node.first.notified from by rw
                                                                     [p3]; exact
                                                                     Nat.not_succ_le_self _,
      and_false]
  obtain ⟨q1, q2⟩ := quiet_batch crypto.members st st' abs.first.ops
    ⟨hh, c1, hh'⟩ hlt0
      (show (userReceipts st).length ≥ node.first.issued.length by rw [p2, p3])
      (c8 trivial)
  have hdep : balance crypto.members st + deposit crypto.members st st' =
      balance crypto.members st' := by
    simp only [deposit, hcomp, AbstractSimplePayments.Status.pending?,
      Bool.false_eq_true, and_false, ↓reduceIte, add_zero]
    split_ifs
    simp only [PaymentsAPI.Amount] at *
    omega
  obtain ⟨node', hn', f1, f2⟩ :=
    completed_node pcall0 cparams crypto codec st dest ctx l abs qy h1
    h2 node hn hh.1 hlt0 p1 p2
  obtain ⟨-, hps', huo', -⟩ := user_view st' node' (by rw [c1]; exact hn') hh'.1
  rw [q1] at hps' huo'
  by_cases hF : dest = user st ∧
      ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto
        (.local_ dest ctx l) =
      .message msg sigs ∧
      (outcome pcall0 codec
        { extra := st.extra, nodes := st.nodes, dir := crypto.members }
        (user st) (.message msg sigs)).isSome = true
  · obtain ⟨g1, g2, g3, g4⟩ := f1 hF
    have hps2 : payStatus st' = .idle := by rw [hps']; simp [ps, g4]
    refine ⟨⟨c4, huo'.mpr ⟨by rw [g1]; exact uo.1, by rw [g1, p2, p3], by rw
                                                                           [g2,
                                                                           p3],
      by rw [g1, g2, p2]; exact Nat.le_succ _, by rw [g4, g1, g2, p2]; simp⟩⟩,
                                                                           ?_⟩
    obtain ⟨hd, msg, sigs, he, ho⟩ := hF
    simp only [interpretExtra, AbstractSimplePayments.nextBase,
      absState, aTransition,
      ProofBuilder.semiInterpretStateExtra, interpretTransition,
        c3, hcomp, hps2,
      AbstractSimplePayments.Status.completed?, he, ← hst']
    subst hd
    simp only [interpretPrivateCall, notify, interpretParams, ho,
      AbstractSimplePayments.UserNode, key_user hlt0,
      and_self, ↓reduceIte, hdep]
  · have g := f2 hF
    subst g
    have hps2 : payStatus st' = payStatus st := by rw [hps', ← hps]
    refine ⟨⟨c4, huo'.mpr uo⟩, ?_⟩
    simp only [interpretExtra, AbstractSimplePayments.nextBase,
      absState, aTransition,
      ProofBuilder.semiInterpretStateExtra, interpretTransition,
        c3, hps2, hcomp,
      AbstractSimplePayments.Status.completed?,
        AbstractSimplePayments.Status.pending?,
      AbstractSimplePayments.Status.idle?, ← hst', true_and,
        Bool.false_eq_true, false_and,
      ↓reduceIte]
    split_ifs with hc
    · exfalso
      apply hF
      revert hc
      cases he :
          EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) with
      | message msg sigs =>
        intro hc
        obtain ⟨hd, ho⟩ := hc
        simp only [interpretPrivateCall, notify] at ho
        have hd' := (userNode_iff hlt0 dest).mp hd
        subst hd'
        exact ⟨rfl, msg, sigs, rfl, ho⟩
      | interrupt => intro hc; exact hc.elim
      | timeout t => intro hc; exact hc.elim
    · rw [hdep]

theorem userKeyed_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) (h : UserKeyed crypto.members st) :
    UserKeyed crypto.members (nextState pcall0 cparams crypto codec st tr qy)
    := by
  obtain ⟨f1, -, f3, f4, -⟩ := next_facts pcall0 cparams crypto codec st tr qy
  intro i n hn
  have hu :
      user (nextState pcall0 cparams crypto codec st tr qy) = user st := by
    simp only [user]; rw [f1]
  rw [hu]
  have hg := hn.guard
  have hi : i < st.nodes.length := by rw [← f3]; exact hg.1
  have hs : st.nodes[i]!.isSome = true := by rw [← f4 i hi]; exact hg.2
  exact h i _ (honestNode_of_guard ⟨hi, hs⟩)

theorem transition_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option SimplePaymentsDirectImplementation.ImplParameters))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx := AbstractSimplePayments.spec
      (PrivParams := RSMImplementation.PrivateParameters) (Private := Private P)
      (Message := Message M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt
      crypto codec vx.ctx0
      SimplePaymentsDirectImplementation.context Invar
      (interpretExtra crypto.members) interpretNode
      (interpretTransition pcall0
          (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp
              aparams))
      (vx.extra' crypto codec pcall0)
        (avx.extra' crypto codec (interpretPrivateCall pcall0))
        (vx.node' crypto codec pcall0) vx.Tickp
        (vx.Qyp crypto codec pcall0) (fun _ _ => True)
      st tr qy := by
  intro vx avx
  rintro ⟨⟨hinv, hK⟩, hq, -⟩
  have h1 : InvarHelper st := hinv
  suffices h : StepOk pcall0
      (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp aparams)
      crypto codec st tr qy by
    intro brtr rtr ast atr st'
    exact ⟨⟨h.1, userKeyed_next pcall0
      (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp aparams)
        crypto
      codec st tr qy hK⟩, h.2⟩
  by_cases hd : ¬ HonestUser st ∨
      (match tr.base with | .global _ => True | .local_ .. => False)
  · exact dishonest_user_step _ _ _ _ st tr qy h1 hK hd
  · have h3 : (match tr.base with | .local_ .. => True | .global _ => False) ∧
        HonestUser st := by
      rw [not_or, not_not] at hd
      refine ⟨?_, hd.1⟩
      have := hd.2
      revert this
      cases tr.base <;> simp
    cases hps : payStatus st with
    | idle =>
      exact idle_step _ _ _ _ st tr qy h1 hK hq h3
        (by simp [hps, AbstractSimplePayments.Status.idle?])
    | pending d a =>
      exact (pending_step _ _ _ _ st tr qy h1 hK hq h3
        (by simp [hps, AbstractSimplePayments.Status.pending?])).1
    | completed ok =>
      exact completed_step _ _ _ _ st tr qy h1 hK hq h3
        (by simp [hps, AbstractSimplePayments.Status.completed?])

theorem transition_node_condition_at {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option SimplePaymentsDirectImplementation.ImplParameters))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (id : NodeID) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx := AbstractSimplePayments.spec
      (PrivParams := RSMImplementation.PrivateParameters) (Private := Private P)
      (Message := Message M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx.ctx0
      SimplePaymentsDirectImplementation.context Invar
      (interpretExtra crypto.members) interpretNode
      (interpretTransition pcall0
          (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp
              aparams))
      (vx.extra' crypto codec pcall0)
        (avx.extra' crypto codec (interpretPrivateCall pcall0))
        (vx.node' crypto codec pcall0)
        (avx.node' crypto codec (interpretPrivateCall pcall0)) vx.Tickp
        (vx.Qyp crypto codec pcall0) (fun _ _ => True)
      st tr qy id := by
  intro vx avx h
  cases tr.base <;> rfl

theorem transition1_message {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (dest : Nat)
    (ctx : SimplePaymentsAPI.Context) (created : Time) (src : NodeID)
    (msg : EnumeratedNetwork.Message)
    (presigs : List (EnumeratedNetwork.Message × Nonce))
    (abs : ExtraTransition P) (qy : Option Query) :
    ∃ c', (AbstractProtocol2OptionalBroadcast.transition1 codec
      (cSpec (P := P) (M := M) (Nonce := Nonce)).ctx0 st
      (rTransition pcall0 cparams crypto codec
        ⟨.local_ dest ctx (.message created src msg presigs), abs⟩ qy)).base =
      (match codec.dec msg with
       | some (.view _) => .local_ dest c' (.message created src msg presigs)
       | _ => .local_ dest c' .interrupt) := by
  simp only [AbstractProtocol2OptionalBroadcast.transition1, rTransition,
    ProofBuilder.restrictTransition,
      AbstractProtocol2OptionalBroadcast.wrapTransition]
  split_ifs <;> simp only [AbstractProtocol2OptionalBroadcast.lockstep1] <;>
    rcases codec.dec msg with _ | (v | c) <;> exact ⟨_, rfl⟩

theorem transition1_interrupt {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (dest : Nat)
    (ctx : SimplePaymentsAPI.Context) (abs : ExtraTransition P)
    (qy : Option Query) :
    ∃ c', (AbstractProtocol2OptionalBroadcast.transition1 codec
      (cSpec (P := P) (M := M) (Nonce := Nonce)).ctx0 st
      (rTransition pcall0 cparams crypto codec
          ⟨.local_ dest ctx .interrupt, abs⟩ qy)).base =
      .local_ dest c' .interrupt := by
  simp only [AbstractProtocol2OptionalBroadcast.transition1, rTransition,
    ProofBuilder.restrictTransition,
      AbstractProtocol2OptionalBroadcast.wrapTransition]
  split_ifs <;> exact ⟨_, rfl⟩

theorem transition1_timeout {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (dest : Nat)
    (ctx : SimplePaymentsAPI.Context) (t : Time)
    (abs : ExtraTransition P) (qy : Option Query) :
    ∃ c', (AbstractProtocol2OptionalBroadcast.transition1 codec
      (cSpec (P := P) (M := M) (Nonce := Nonce)).ctx0 st
      (rTransition pcall0 cparams crypto codec
          ⟨.local_ dest ctx (.timeout t), abs⟩ qy)).base =
      .local_ dest c' (.timeout t) := by
  simp only [AbstractProtocol2OptionalBroadcast.transition1, rTransition,
    ProofBuilder.restrictTransition,
      AbstractProtocol2OptionalBroadcast.wrapTransition]
  split_ifs <;> exact ⟨_, rfl⟩

theorem receipts_len_pos {P N : Type}
    (pcall : AbstractReplicationService.PrivateCall P) (crypto : Cryptosystem N)
    (s : SState P) (id : NodeID) (k : Runtime.PublicKey)
    (hk : crypto.members.key? id = some k) (msg : Runtime.Message)
    (sigs : List Signature) (node : SNode)
    (hok : AbstractReplicationService.Deliverable crypto s k node
        (node.notified + pcall.notify s.extra.priv k msg sigs))
    (hd : 0 < pcall.notify s.extra.priv k msg sigs) :
    0 < (AbstractReplicationService.notifications pcall crypto s id
        (.message msg sigs) node).length := by
  have hok' : AbstractReplicationService.Deliverable crypto s k node
      (AbstractReplicationService.notifiedAfter pcall s k msg sigs node) := hok
  simp only [AbstractReplicationService.notifications, hk, hok', ↓reduceIte]
  simp only [AbstractReplicationService.notifiedAfter]
  have k3 : @LE.le Nat _ (node.notified + pcall.notify s.extra.priv k msg sigs)
      (s.extra.lmach.done[id]!).length :=
    ((notifyOk_at crypto s id k hk _ _).mp hok).2.2
  rw [Dafny.Seq.length_slice _ _ _ k3 (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  exact hd

theorem outcome_is_some {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (dir : Runtime.Members) (st : State P)
    (evt : Event) (node : Node) (hn : st.nodes[user st]! = some node)
    (hl : user st < st.nodes.length) (hown : node.second.owner = true) :
    (outcome pcall0 codec { extra := st.extra, nodes := st.nodes, dir := dir }
      (user st) evt).isSome = true ↔
      SimplePaymentsDirectImplementation.paymentsEvent codec evt = true ∧
      0 < (AbstractReplicationService.notifications
        (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec))
        (dirCrypto dir)
        (privState { extra := st.extra, nodes := st.nodes, dir := dir })
        (user st) evt node.first).length := by
  have hs : st.nodes[user st]!.isSome = true := by rw [hn]; rfl
  unfold outcome
  by_cases hp : SimplePaymentsDirectImplementation.paymentsEvent codec evt =
      true
  · rw [dite_eq_left_of_eq_true (eq_true ⟨hp, hl, hs⟩)]
    simp only [opt_get_eq _ _ hn, hown, ↓reduceIte, hp, true_and]
    split_ifs with hc <;> simp [hc]
  · rw [dite_eq_right_of_eq_false (eq_false (fun hh => hp hh.1))]
    simp [hp]

theorem completed_task {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option Parameters2)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) (h1 : InvarHelper st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cSpec (P := P) (M := M) (Nonce := Nonce)).Qyp crypto codec pcall0) st
        tr.base qy)
    (h3 : HonestUser st ∧ (payStatus st).completed? = true)
    (hK : user st < crypto.members.size)
    (h4 : st.stable = true) :
    let cvx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let u := SimplePaymentsDirectRestriction.user st
    let fair1 := AbstractReplicationService.Fair
      (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec)) crypto
      ⟨userKey crypto.members st, userCounter st⟩
      (AbstractProtocol2OptionalBroadcast.state1 st)
      (AbstractProtocol2OptionalBroadcast.transition1 codec cvx.ctx0 st
        (rTransition pcall0 cparams crypto codec tr qy))
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    (fair1 →
      match tr.base with
      | .local_ dest _ (.message ..) =>
        dest = u ∧
        (match evt with
         | .message msg sigs =>
           ((interpretPrivateCall pcall0 codec).notify
             { extra := st.extra, nodes := st.nodes, dir := crypto.members }
             u msg sigs).isSome = true
         | _ => False)
      | _ => False) ∧
    (¬ fair1 → userCounter (nextState pcall0 cparams crypto codec st tr qy) =
        userCounter st) := by
  intro cvx u fair1 evt
  have hh := h3.1
  set node :=
      st.nodes[SimplePaymentsDirectRestriction.user st]!.get hh.2 with hnode
  have hn : st.nodes[SimplePaymentsDirectRestriction.user st]! = some node :=
      (Option.some_get _).symm
  obtain ⟨-, hps, huo, hcnt⟩ := user_view st node hn hh.1
  have uo := huo.mp h1.2
  have h4' := h3.2
  rw [hps] at h4'
  obtain ⟨p1, p2, p3⟩ := completed_facts node _ uo h4'
  have hown : node.second.owner = true := by
    have := h1.1 (SimplePaymentsDirectRestriction.user st) hh
    rw [opt_get_eq _ _ hn] at this
    rw [this]; simp
  have hH1 : HonestNode (AbstractProtocol2OptionalBroadcast.state1 st).nodes
      (SimplePaymentsDirectRestriction.user st) node.first :=
    state1_honest (honestNode_iff_getElem!.2 hn)
  have hpre : node.first.notified ≤ userCounter st ∧
      userCounter st < node.first.issued.length ∧
      (AbstractProtocol2OptionalBroadcast.state1 st).stable = true := by
    rw [hcnt, p2]
    exact ⟨le_refl _, Nat.lt_succ_self _, h4⟩
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · refine ⟨fun hf => ?_, fun _ => ?_⟩
    · have := hf _ ⟨_, rank_user hK, hH1⟩ hpre
      simp [AbstractProtocol2OptionalBroadcast.transition1, rTransition,
        ProofBuilder.restrictTransition,
          AbstractProtocol2OptionalBroadcast.wrapTransition,
        AbstractProtocol2OptionalBroadcast.lockstep1] at this
    · obtain ⟨e1, -, -, -⟩ :=
          next_global pcall0 cparams crypto codec st g abs qy
      have hc := next_facts pcall0 cparams crypto codec st ⟨.global g, abs⟩ qy
      exact (view_congr crypto.members _ st e1
          (by simp only [SimplePaymentsDirectRestriction.user]; rw [hc.1])
          (hc.2.2.2.2.2.1 trivial).2).2.2.2.2.1
  · refine ⟨fun hf => ?_, fun hnf => ?_⟩
    · have := hf _ ⟨_, rank_user hK, hH1⟩ hpre
      cases l with
      | interrupt =>
        obtain ⟨c', hc'⟩ :=
            transition1_interrupt pcall0 cparams crypto codec st dest ctx abs qy
        rw [hc'] at this
        exact this.elim
      | timeout t =>
        obtain ⟨c', hc'⟩ :=
            transition1_timeout pcall0 cparams crypto codec st dest ctx t abs qy
        rw [hc'] at this
        exact this.elim
      | message created src msg presigs =>
        obtain ⟨c', hc'⟩ :=
          transition1_message pcall0 cparams crypto codec st dest
          ctx created src msg presigs abs qy
        rw [hc'] at this
        rcases hd : codec.dec msg with _ | (v | c)
        · simp only [hd] at this
        · simp only [hd, EnumeratedNetwork.transitionEvent] at this
          obtain ⟨hdu, hlt, hok⟩ := this
          refine ⟨Option.some.inj (hdu.symm.trans (rank_user hK)), ?_⟩
          simp only [interpretPrivateCall, notify]
          refine (outcome_is_some pcall0 codec crypto.members st _ node hn
            hh.1 hown).mpr
            ⟨by simp [SimplePaymentsDirectImplementation.paymentsEvent, hd], ?_⟩
          exact receipts_len_pos _ _ _ _ _ (key_user hK) _ _ _ hok
            (Nat.lt_add_right_iff_pos.mp (by rw [hcnt] at hlt; exact hlt))
        · simp only [hd] at this
    · obtain ⟨node', hn', f1, f2⟩ :=
        completed_node pcall0 cparams crypto codec st dest ctx l abs qy
        h1 h2 node hn hh.1 hK p1 p2
      by_cases hF : dest = SimplePaymentsDirectRestriction.user st ∧
          ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto
            (.local_ dest ctx l)
          = .message msg sigs ∧
          (SimplePaymentsDirectRestriction.outcome pcall0 codec
            { extra := st.extra, nodes := st.nodes, dir := crypto.members }
            (SimplePaymentsDirectRestriction.user st)
            (.message msg sigs)).isSome = true
      · exfalso
        apply hnf
        intro nd hnd hpre'
        obtain ⟨i, hi, hnd⟩ := hnd
        rw [Option.some.inj (hi.symm.trans (rank_user hK))] at hnd
        obtain rfl : nd = node.first := hnd.unique hH1
        obtain ⟨hdu, msg, sigs, he, ho⟩ := hF
        obtain ⟨hpe, hpos⟩ :=
            (outcome_is_some pcall0 codec crypto.members st _ node hn hh.1
              hown).mp ho
        obtain ⟨hok, hdp⟩ := receipts_pos _ _ _ _ _ (key_user hK) _ _ _ hpos
        cases l with
        | interrupt => simp [EnumeratedNetwork.transitionEvent] at he
        | timeout t => simp [EnumeratedNetwork.transitionEvent] at he
        | message created src msg' presigs =>
          simp only [EnumeratedNetwork.transitionEvent,
              Runtime.Event.message.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨c', hc'⟩ :=
            transition1_message pcall0 cparams crypto codec st dest
            ctx created src msg' presigs abs qy
          rcases hd : codec.dec msg' with _ | (v | c)
          · simp [SimplePaymentsDirectImplementation.paymentsEvent, hd] at hpe
          · rw [hc']
            simp only [hd, EnumeratedNetwork.transitionEvent]
            rw [hcnt]
            exact ⟨by rw [hdu]; exact rank_user hK,
              Nat.lt_add_right_iff_pos.mpr hdp, hok⟩
          · simp [SimplePaymentsDirectImplementation.paymentsEvent, hd] at hpe
      · have := f2 hF
        subst this
        have hc := next_facts pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ qy
        obtain ⟨-, -, -, h'⟩ := user_view _ node
          (by simp only [SimplePaymentsDirectRestriction.user]; rw
               [hc.1]; exact hn')
          (by simp only [SimplePaymentsDirectRestriction.user]; rw
               [hc.1, hc.2.2.1]; exact hh.1)
        rw [h', hcnt]

theorem transition_task_condition_at {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option SimplePaymentsDirectImplementation.ImplParameters))
    (atask : AbstractSimplePayments.Task (Private P)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) :
    let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
    let avx := AbstractSimplePayments.spec
      (PrivParams := RSMImplementation.PrivateParameters) (Private := Private P)
      (Message := Message M) (Nonce := Nonce)
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      crypto codec vx.ctx0
      SimplePaymentsDirectImplementation.context Invar Orders.Nat_
        (interpretExtra crypto.members) interpretNode
      (interpretTransition pcall0
          (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp
              aparams))
      (measure_ crypto.members) (vx.extra' crypto codec pcall0)
        (vx.node' crypto codec pcall0)
        vx.Tickp (vx.Qyp crypto codec pcall0) (vx.Fair crypto codec pcall0)
        (avx.Fair crypto codec (interpretPrivateCall pcall0))
        (fun _ _ => True) atask st tr qy := by
  intro vx avx
  rintro ⟨⟨hinv, hK⟩, hq, -⟩
  have h1 : InvarHelper st := hinv
  simp only [measure_]
  have hnext : ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall0)
      (vx.node' crypto codec pcall0) st
      { base := ProofBuilder.restrictTransition
          SimplePaymentsDirectImplementation.context crypto codec
          vx.ctx0 qy tr.base, abs := tr.abs } =
      nextState pcall0
        (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp aparams)
          crypto
        codec st tr qy := rfl
  rw [hnext]
  by_cases hf2 : (avx.Fair crypto codec (interpretPrivateCall pcall0)) atask
      (ProofBuilder.semiInterpretStateExtra codec
          (interpretExtra crypto.members) interpretNode st)
      { base := tr.base,
        abs := interpretTransition pcall0
          (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp
          aparams) crypto codec st tr qy }
  · exact Or.inl hf2
  right; right
  simp only [avx, AbstractSimplePayments.spec, AbstractSimplePayments.Fair,
      AbstractSimplePayments.FairNotifyHelper, not_imp] at hf2
  obtain ⟨⟨⟨i0, nd0, hun, hnd0⟩, pidle, pstab⟩, hconc⟩ := hf2
  have hg0 :=
      (semi_nodes_guard codec st _).1 (honestNode_iff_guard.1 ⟨nd0, hnd0⟩)
  have hlt0 : user st < crypto.members.size := hK _ _ (honestNode_of_guard hg0)
  have hi0 : i0 = user st := (userNode_iff hlt0 i0).mp hun
  subst hi0
  have hh : HonestUser st := hg0
  have hstab : st.stable = true := pstab
  have hnidle : ¬ (payStatus st).idle? = true := pidle
  obtain ⟨c1, -, -, -, -, c6, -, -, -, -, -⟩ := common_step pcall0
      (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp aparams)
        crypto
      codec st tr qy h1
  suffices key : ¬ AbstractReplicationService.Fair
      (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec)) crypto
      ⟨userKey crypto.members st, userCounter st⟩
      (AbstractProtocol2OptionalBroadcast.state1 st)
      (AbstractProtocol2OptionalBroadcast.transition1 codec
        (cSpec (P := P) (M := M) (Nonce := Nonce)).ctx0 st
        (rTransition pcall0
          (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp aparams)
          crypto codec tr qy)) ∧
      userCounter (nextState pcall0
        (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp aparams)
        crypto codec st tr qy) = userCounter st by
    refine ⟨fun hf => key.1 hf, trivial, ?_⟩
    simp only [userKey, c1, key.2]
  set node := st.nodes[user st]!.get hh.2 with hnode
  have hn : st.nodes[user st]! = some node := (Option.some_get _).symm
  obtain ⟨-, hps, huo, hcnt⟩ := user_view st node hn hh.1
  have uo := huo.mp h1.2
  have hlen1 : (AbstractProtocol2OptionalBroadcast.state1 st).nodes.length =
      st.nodes.length := by simp [AbstractProtocol2OptionalBroadcast.state1]
  have hH1 : HonestNode (AbstractProtocol2OptionalBroadcast.state1 st).nodes
      (user st) node.first := state1_honest (honestNode_iff_getElem!.2 hn)
  rw [hps] at hnidle
  rcases hstat : ps node (userReceipts st) with _ | ⟨d, a⟩ | ok
  · exact absurd (by simp [hstat, AbstractSimplePayments.Status.idle?]) hnidle
  · obtain ⟨p1, p2, p3⟩ := pending_facts node _ uo
        (by simp [hstat, AbstractSimplePayments.Status.pending?])
    refine ⟨fun hf => ?_, ?_⟩
    · have := hf _ ⟨_, rank_user hlt0, hH1⟩ (by
        rw [hcnt, p2]
        exact ⟨le_refl _, Nat.lt_succ_self _, hstab⟩)
      split at this
      · obtain ⟨-, h'⟩ := this
        dsimp only at h'
        split at h'
        · obtain ⟨hlt, hok⟩ := h'
          rw [hcnt] at hlt
          rw [notifyOk_at _ _ _ _ (key_user hlt0)] at hok
          have k2 : user st < st.extra.first.lmach.done.length := hok.2.1
          have k3 := hok.2.2
          have e : ((AbstractProtocol2OptionalBroadcast.state1
              st).extra.lmach.done[user st]!).length
              = node.first.notified := by
            rw [← p3]
            simp only [userReceipts, k2, ↓reduceIte]
            rfl
          rw [e] at k3
          unfold Counter at *
          omega
        · exact h'.elim
      · exact this.elim
    · rcases tr with ⟨base, abs⟩
      rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
      · obtain ⟨e1, -, -, -⟩ := next_global pcall0 _ crypto codec st g abs qy
        have hc := next_facts pcall0
          (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp aparams)
          crypto codec st ⟨.global g, abs⟩ qy
        exact
          (view_congr crypto.members _ st e1 (by simp only [user]; rw [hc.1])
          (hc.2.2.2.2.2.1 trivial).2).2.2.2.2.1
      · exact (pending_step pcall0 _ crypto codec st _ qy h1 hK hq ⟨trivial, hh⟩
          (by rw [hps, hstat]; rfl)).2
  · obtain ⟨k1, k2⟩ := completed_task pcall0
      (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp
      aparams) crypto codec st tr qy h1 hq ⟨hh, by rw [hps, hstat]; rfl⟩ hlt0
        hstab
    have hnf : ¬ AbstractReplicationService.Fair
        (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec)) crypto
        ⟨userKey crypto.members st, userCounter st⟩
        (AbstractProtocol2OptionalBroadcast.state1 st)
        (AbstractProtocol2OptionalBroadcast.transition1 codec
          (cSpec (P := P) (M := M) (Nonce := Nonce)).ctx0 st
          (rTransition pcall0
            (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp
                aparams)
            crypto codec tr qy)) := by
      intro hf
      have k := k1 hf
      apply hconc
      rcases tr with ⟨base, abs⟩
      rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
      · exact k.elim
      · cases l with
        | interrupt => exact k.elim
        | timeout t => exact k.elim
        | message created src msg presigs =>
          obtain ⟨hd, hs⟩ := k
          refine ⟨(userNode_iff hlt0 dest).mpr hd, ?_⟩
          subst hd
          exact hs
    exact ⟨hnf, k2 hnf⟩

noncomputable def Traverses {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List
      (Option SimplePaymentsDirectImplementation.ImplParameters)) : Prop :=
  let vx := cSpec (P := P) (M := M) (Nonce := Nonce)
  let avx := AbstractSimplePayments.spec
    (PrivParams := RSMImplementation.PrivateParameters) (Private := Private P)
    (Message := Message M) (Nonce := Nonce)
  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall0 aparams crypto)
    SimplePaymentsDirectImplementation.context
      SimplePaymentsDirectImplementation.interface
    (ProofBuilder.mapParams SimplePaymentsDirectImplementation.pp aparams)
      aparams vx pcall0 avx (interpretPrivateCall pcall0) none none

theorem traversal {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option SimplePaymentsDirectImplementation.ImplParameters))
    (hD : ProofBuilder.Params.DirectoryAt
      (fun q : SimplePaymentsDirectImplementation.ImplParameters => q.pay.dir)
      (crypto.directory addr) aparams) (hU : UserKnown aparams) :
    Traverses pcall0 crypto codec aparams := by
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ :=
      side_conditions (Nonce := Nonce) pcall0 crypto codec aparams
  exact ⟨Orders.nat_spec, hs1, hs2, hs3, hs4, hs5,
    fun st => state_condition_at pcall0 crypto codec aparams hD hU st,
    fun st id evt qy => query_condition_at pcall0 crypto codec
      aparams st id evt qy,
    fun st tr qy => transition_condition_at pcall0 crypto codec
      aparams st tr qy,
    fun st tr qy id => transition_node_condition_at pcall0 crypto codec
      aparams st tr qy id,
    fun atask st tr qy => transition_task_condition_at pcall0 crypto codec
      aparams atask st tr qy,
    fun _ _ _ _ => trivial⟩

theorem proof_ok {M P Nonce : Type} [DecidableEq (Message M)] :
    ProofBuilder.EdgeOk (proof (M := M) (P := P) (Nonce := Nonce)) := by
  intro pcall crypto addr codec params hI
  exact ⟨fun h => param_refinement params h _ hI.2.1,
        traversal pcall crypto codec params hI.2.1 hI.2.2⟩

end SimplePaymentsDirectRestriction
