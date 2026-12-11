import PB.LB.API
import PB.Spec
import Framework.Std.Program.JoinProgram2Sum

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.AbstractLB

abbrev Value := AbstractPB.Value

structure ExtraState where
  sender : NodeID
  proposal : Option ByteArray

structure Node where
  echoed1 : Option Value
  locked : Option Value
  cert : Option Value

abbrev State := ProofBuilder.AbstractState ExtraState Node

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node →
    node = { echoed1 := none, locked := none, cert := none }

def Init (st : State) : Prop :=
  InitNodes st.nodes ∧ st.extra.proposal = none

abbrev ExtraTransition :=
  JoinProgram2Sum.X2 AbstractPB.ExtraTransition AbstractPB.ExtraTransition

abbrev Transition (Nonce : Type) :=
  AbstractNetwork.Transition LBAPI.Context Nonce ExtraTransition

inductive Task where
  | certifyF
  deriving DecidableEq

structure PrivateCall where

noncomputable def echoers1 (st : State) (vp : Value) : Finset NodeID :=
  (Finset.range st.nodes.length).filter fun i =>
    ∃ n, HonestNode st.nodes i n ∧ n.echoed1 = some vp

noncomputable def lockers (st : State) (vt : Value) : Finset NodeID :=
  (Finset.range st.nodes.length).filter fun i =>
    ∃ n, HonestNode st.nodes i n ∧ n.locked = some vt

noncomputable def dishonest (st : State) : Finset NodeID :=
  (Finset.range st.nodes.length).filter fun i => st.nodes[i]? = some none

def Lockable {Nonce : Type} (crypto : Cryptosystem Nonce) (st : State)
    (vp : Value) : Prop :=
  crypto.threshold ≤ (echoers1 st vp).card + (dishonest st).card

def Deliverable {Nonce : Type} (crypto : Cryptosystem Nonce) (st : State)
    (vt : Value) : Prop :=
  crypto.threshold ≤ (lockers st vt).card + (dishonest st).card

noncomputable def honest (st : State) : Finset NodeID :=
  (Finset.range st.nodes.length).filter fun i => ∃ n, HonestNode st.nodes i n

def HonestSender (st : State) : Prop :=
  ∃ s, HonestNode st.nodes st.extra.sender s

noncomputable def nextExtra {Nonce : Type} (st : State)
    (tr : Transition Nonce) : ExtraState :=
  match tr.base with
  | .local_ dest ctx .interrupt =>
    match ctx.propose () with
    | some v =>
      if dest = st.extra.sender ∧ HonestSender st ∧
          st.extra.proposal = none then
        { st.extra with proposal := some v }
      else
        st.extra
    | none => st.extra
  | .local_ dest ctx (.message ..) =>
    match tr.abs.first with
    | .propose v _ =>
      if dest = st.extra.sender ∧ st.extra.proposal = none ∧
          (HonestSender st → ctx.propose () = some v) then
        { st.extra with proposal := some v }
      else
        st.extra
    | _ => st.extra
  | .global _ => st.extra

noncomputable def nextNode1 {Nonce : Type} (st : State)
    (tr : Transition Nonce) (id : NodeID) (node : Node) : Node :=
  match tr.abs.first with
  | .echo v p =>
    match tr.base with
    | .local_ dest _ (.message ..) =>
      if dest = id ∧ node.echoed1 = none ∧
          (HonestSender st → st.extra.proposal = some v) then
        { node with echoed1 := some (v, p) }
      else
        node
    | _ => node
  | _ => node

noncomputable def nextNode2 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition Nonce) (id : NodeID) (node : Node) : Node :=
  match tr.abs.second with
  | .echo v ts =>
    match tr.base with
    | .local_ dest _ (.message ..) =>
      if dest = id ∧ node.locked = none ∧
          Lockable crypto st (v, ByteArray.empty) then
        { node with locked := some (v, ts) }
      else
        node
    | _ => node
  | .certify v ts =>
    match tr.base with
    | .local_ dest _ _ =>
      if dest = id ∧ node.cert = none ∧ Deliverable crypto st (v, ts) then
        { node with cert := some (v, ts) }
      else
        node
    | .global _ => node
  | _ => node

noncomputable def nextNode {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition Nonce) (id : NodeID) (node : Node) : Node :=
  nextNode2 crypto st tr id (nextNode1 st tr id node)

def QueryValid {Nonce : Type} (crypto : Cryptosystem Nonce) (st : State)
    (id : NodeID) (evt : Event) (query : LBAPI.Query) : Prop :=
  ifHonest st.nodes id (fun node =>
    query.lock () = node.locked ∧
    (∀ v ts1 ts2, query.cert () = some (v, ts1, ts2) →
      node.cert = some (v, ts1)))
    True

def CertifyEnabled {Nonce : Type} (crypto : Cryptosystem Nonce) (st : State) :
    Prop :=
  crypto.threshold ≤ (honest st).card ∧ st.extra.proposal.isSome ∧
    ∃ s, HonestNode st.nodes st.extra.sender s ∧ s.cert = none

noncomputable def Certifies {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition Nonce) : Prop :=
  ∃ s, HonestNode st.nodes st.extra.sender s ∧
    (nextNode crypto st tr st.extra.sender s).cert.isSome

noncomputable def Fair {Nonce : Type} (crypto : Cryptosystem Nonce)
    (task : Task) (st : State) (tr : Transition Nonce) : Prop :=
  match task with
  | .certifyF => CertifyEnabled crypto st → Certifies crypto st tr

abbrev sig (PC M : Type) : ProofBuilder.Sig LBAPI.Parameters PC M where
  ExtraState := ExtraState
  ExtraTransition := ExtraTransition
  Node := Node
  Context := LBAPI.Context
  Query := LBAPI.Query
  Task := Task
  Pub := NodeID
  toPublic := (·.sender)
  paramsOf := (·.sender)

abbrev Vertex (PC Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Message) Nonce

noncomputable def spec {PC Message Nonce : Type} : Vertex PC Message Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ _ => Init,
      Qyp := fun crypto _ _ => QueryValid crypto,
      extra' := fun _ _ _ => nextExtra,
      node' := fun crypto _ _ => nextNode crypto,
      Fair := fun crypto _ _ => Fair crypto }

noncomputable def proofSpec {PC Message Nonce : Type} :
    ProofBuilder.Spec (sig PC Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end Async.AbstractLB
