import ABC.Dissem.API
import Async.Link.Abstract
import Async.Link.Spec

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.AbstractDissem

structure ExtraState where
  leader : NodeID
  proposal : Option ByteArray

structure Node where
  recorded : Option ByteArray
  notified : Bool

abbrev State := ProofBuilder.AbstractState ExtraState Node

def Node.init : Node :=
  { recorded := none, notified := false }

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → node = Node.init

def Init (st : State) : Prop :=
  InitNodes st.nodes ∧ st.extra.proposal = none

structure ExtraTransition where
  record : Option ByteArray
  notify : Bool

def ExtraTransition.noop : ExtraTransition :=
  { record := none, notify := false }

abbrev Transition (Nonce : Type) :=
  AbstractNetwork.Transition DissemAPI.Context Nonce ExtraTransition

inductive Task where
  | recordF (i : NodeID)
  | notifyF (i : NodeID)
  deriving DecidableEq

structure PrivateCall where

def HonestLeader (st : State) : Prop :=
  ∃ l, HonestNode st.nodes st.extra.leader l

noncomputable def nextExtra {Nonce : Type} (st : State)
    (tr : Transition Nonce) : ExtraState :=
  match tr.base with
  | .local_ dest ctx _ =>
    match ctx.propose () with
    | some v =>
      if dest = st.extra.leader ∧ HonestLeader st ∧
          st.extra.proposal = none then
        { st.extra with proposal := some v }
      else
        st.extra
    | none => st.extra
  | .global _ => st.extra

noncomputable def recordStep (st : State) (lbl : ExtraTransition)
    (node : Node) : Node :=
  match lbl.record with
  | some v =>
    if node.recorded = none ∧
        (HonestLeader st → st.extra.proposal = some v) then
      { node with recorded := some v }
    else
      node
  | none => node

def notifyStep (lbl : ExtraTransition) (pre node : Node) : Node :=
  if lbl.notify = true ∧ pre.recorded.isSome = true then
    { node with notified := true }
  else
    node

noncomputable def nextNode {Nonce : Type} (st : State) (tr : Transition Nonce)
    (id : NodeID) (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ (.message ..) =>
    if dest = id then notifyStep tr.abs node (recordStep st tr.abs node)
    else node
  | _ => node

def QueryValid (st : State) (id : NodeID) (evt : Event)
    (query : DissemAPI.Query) : Prop :=
  ifHonest st.nodes id (fun node => query.recorded () = node.recorded) True

def RecordEnabled (st : State) (i : NodeID) : Prop :=
  HonestLeader st ∧ st.extra.proposal.isSome = true ∧
    ∃ node, HonestNode st.nodes i node ∧ node.recorded = none

def Records {Nonce : Type} (st : State) (tr : Transition Nonce) (i : NodeID) :
    Prop :=
  ∃ node, HonestNode st.nodes i node ∧
    (nextNode st tr i node).recorded.isSome = true

def NotifyEnabled (st : State) (i : NodeID) : Prop :=
  ∃ node, HonestNode st.nodes i node ∧ node.recorded.isSome = true ∧
    node.notified = false

def Notifies {Nonce : Type} (st : State) (tr : Transition Nonce) (i : NodeID) :
    Prop :=
  ∃ node, HonestNode st.nodes i node ∧ (nextNode st tr i node).notified = true

def Fair {Nonce : Type} (task : Task) (st : State) (tr : Transition Nonce) :
    Prop :=
  match task with
  | .recordF i => RecordEnabled st i → Records st tr i
  | .notifyF i => NotifyEnabled st i → Notifies st tr i

abbrev sig (PC M : Type) : ProofBuilder.Sig DissemAPI.Parameters PC M where
  ExtraState := ExtraState
  ExtraTransition := ExtraTransition
  Node := Node
  Context := DissemAPI.Context
  Query := DissemAPI.Query
  Task := Task
  Pub := NodeID
  toPublic := (·.leader)
  paramsOf := (·.leader)

abbrev Vertex (PC Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Message) Nonce

noncomputable def spec {PC Message Nonce : Type} : Vertex PC Message Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ _ => Init,
      Qyp := fun _ _ _ => QueryValid,
      extra' := fun _ _ _ => nextExtra,
      node' := fun _ _ _ => nextNode,
      Fair := fun _ _ _ => Fair }

noncomputable def proofSpec {PC Message Nonce : Type} :
    ProofBuilder.Spec (sig PC Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end Async.AbstractDissem
