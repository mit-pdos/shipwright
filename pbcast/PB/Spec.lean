import PB.API
import Async.Link.Abstract
import Async.Link.Spec

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.AbstractPB

abbrev Value := ByteArray × ByteArray

structure ExtraState where
  sender : NodeID
  proposal : Option Value

structure Node where
  echoed : Option Value
  cert : Option Value
  notified : Bool

abbrev State := ProofBuilder.AbstractState ExtraState Node

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node →
    node = { echoed := none, cert := none, notified := false }

def Init (st : State) : Prop :=
  InitNodes st.nodes ∧ st.extra.proposal = none

inductive ExtraTransition where
  | noop
  | propose (v p : ByteArray)
  | echo (v p : ByteArray)
  | certify (v p : ByteArray)
  | notify

abbrev Transition (C Nonce : Type) :=
  AbstractNetwork.Transition C Nonce ExtraTransition

inductive Task where
  | certifyF
  | notifyF
  deriving DecidableEq

structure PrivateCall where

structure Reader (C : Type) where
  input : C → Option Value
  ev : C → ByteArray → ByteArray → Bool

def contextReader : Reader PBAPI.Context :=
  { input := fun ctx => ctx.propose (), ev := fun ctx => ctx.ev }

def inputReader : Reader PBAPI.Input :=
  { input := fun ctx => ctx.propose (), ev := fun _ _ _ => true }

noncomputable def honest (st : State) : Finset NodeID :=
  (Finset.range st.nodes.length).filter fun i => ∃ n, HonestNode st.nodes i n

noncomputable def echoers (st : State) (vp : Value) : Finset NodeID :=
  (Finset.range st.nodes.length).filter fun i =>
    ∃ n, HonestNode st.nodes i n ∧ n.echoed = some vp

noncomputable def dishonest (st : State) : Finset NodeID :=
  (Finset.range st.nodes.length).filter fun i => st.nodes[i]? = some none

def Certifiable {Nonce : Type} (crypto : Cryptosystem Nonce) (st : State)
    (vp : Value) : Prop :=
  crypto.threshold ≤ (echoers st vp).card + (dishonest st).card

def HonestSender (st : State) : Prop :=
  ∃ s, HonestNode st.nodes st.extra.sender s

noncomputable def nextExtra {C Nonce : Type} (rd : Reader C) (st : State)
    (tr : Transition C Nonce) : ExtraState :=
  match tr.base with
  | .local_ dest ctx .interrupt =>
    match rd.input ctx with
    | some vp =>
      if dest = st.extra.sender ∧ HonestSender st ∧
          st.extra.proposal = none then
        { st.extra with proposal := some vp }
      else
        st.extra
    | none => st.extra
  | _ => st.extra

noncomputable def nextNode {C Nonce : Type} (rd : Reader C)
    (crypto : Cryptosystem Nonce) (st : State) (tr : Transition C Nonce)
    (id : NodeID) (node : Node) : Node :=
  match tr.abs with
  | .echo v p =>
    match tr.base with
    | .local_ dest ctx (.message ..) =>
      if dest = id ∧ node.echoed = none ∧ rd.ev ctx v p = true ∧
          (HonestSender st → st.extra.proposal = some (v, p)) then
        { node with echoed := some (v, p) }
      else
        node
    | _ => node
  | .certify v p =>
    match tr.base with
    | .local_ dest _ _ =>
      if dest = id ∧ node.cert = none ∧ Certifiable crypto st (v, p) ∧
          (HonestSender st → st.extra.proposal = some (v, p)) then
        { node with cert := some (v, p) }
      else
        node
    | .global _ => node
  | .notify =>
    match tr.base with
    | .local_ dest _ (.message ..) =>
      if dest = id ∧ node.cert.isSome then
        { node with notified := true }
      else
        node
    | _ => node
  | _ => node

def QueryValid {Message Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (propose : ByteArray → ByteArray → Message)
    (st : State) (id : NodeID) (evt : Event) (query : PBAPI.Query) : Prop :=
  ifHonest st.nodes id (fun node =>
    query.echoed () = node.echoed ∧
    (∀ v p ts, query.cert () = some (v, p, ts) →
      node.cert = some (v, p) ∧ query.verifyCert v p ts = true) ∧
    (∀ v p ts, query.verifyCert v p ts = true ↔
      (ts = crypto.combined (codec.enc (propose v p)) ∧
        Certifiable crypto st (v, p))) ∧
    (∀ v p, node.cert = some (v, p) → ∃ ts, query.cert () = some (v, p, ts)))
    True

def CertifyEnabled {Nonce : Type} (crypto : Cryptosystem Nonce) (st : State) :
    Prop :=
  crypto.threshold ≤ (honest st).card ∧ st.extra.proposal.isSome ∧
    ∃ s, HonestNode st.nodes st.extra.sender s ∧ s.cert = none

noncomputable def Certifies {C Nonce : Type} (rd : Reader C)
    (crypto : Cryptosystem Nonce) (st : State) (tr : Transition C Nonce) :
    Prop :=
  ∃ s, HonestNode st.nodes st.extra.sender s ∧
    (nextNode rd crypto st tr st.extra.sender s).cert.isSome

def NotifyEnabled (st : State) : Prop :=
  ∃ s, HonestNode st.nodes st.extra.sender s ∧ s.cert.isSome ∧
    s.notified = false

noncomputable def Notifies {C Nonce : Type} (rd : Reader C)
    (crypto : Cryptosystem Nonce) (st : State) (tr : Transition C Nonce) :
    Prop :=
  ∃ s, HonestNode st.nodes st.extra.sender s ∧
    (nextNode rd crypto st tr st.extra.sender s).notified = true

noncomputable def Fair {C Nonce : Type} (rd : Reader C)
    (crypto : Cryptosystem Nonce) (task : Task) (st : State)
    (tr : Transition C Nonce) : Prop :=
  match task with
  | .certifyF => CertifyEnabled crypto st → Certifies rd crypto st tr
  | .notifyF => NotifyEnabled st → Notifies rd crypto st tr

def ContextStep {C Nonce : Type} (rd : Reader C) (st : State)
    (tr : Transition C Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx (.message ..) =>
    (∃ n, HonestNode st.nodes dest n) → HonestSender st →
      ∀ v p, st.extra.proposal = some (v, p) → rd.ev ctx v p = true
  | _ => True

abbrev sig (C : Type) [Nonempty C] (PC M : Type) :
    ProofBuilder.Sig PBAPI.Parameters PC M where
  ExtraState := ExtraState
  ExtraTransition := ExtraTransition
  Node := Node
  Context := C
  Query := PBAPI.Query
  Task := Task
  Pub := NodeID
  toPublic := (·.sender)
  paramsOf := (·.sender)

abbrev Vertex (C : Type) [Nonempty C] (PC Message Nonce : Type) :=
  ProofBuilder.Vertex (sig C PC Message) Nonce

noncomputable def spec {C : Type} [Nonempty C] {PC Message Nonce : Type}
    (rd : Reader C) (propose : ByteArray → ByteArray → Message) :
    Vertex C PC Message Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ _ => Init,
      Qyp := fun crypto codec _ => QueryValid crypto codec propose,
      extra' := fun _ _ _ => nextExtra rd,
      node' := fun crypto _ _ => nextNode rd crypto,
      Fair := fun crypto _ _ => Fair rd crypto }

noncomputable def proofSpec {C : Type} [Nonempty C] {PC Message Nonce : Type}
    (rd : Reader C) (propose : ByteArray → ByteArray → Message) :
    ProofBuilder.Spec (sig C PC Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec rd propose }

def contextStep {C : Type} [Nonempty C] {PC Message Nonce : Type}
    (rd : Reader C) : (sig C PC Message).ContextStep Nonce :=
  some (fun _ _ _ => ContextStep rd)

end Async.AbstractPB
