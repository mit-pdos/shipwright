import ABC.Consensus.API
import Async.Link.Abstract
import Async.Link.Spec

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.AbstractConsensus

structure ExtraState where
  leader : NodeID
  proposal : Option ByteArray

structure Node where
  decided : Option ByteArray
  notified : Bool

abbrev State := ProofBuilder.AbstractState ExtraState Node

def Node.init : Node :=
  { decided := none, notified := false }

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → node = Node.init

def Init (st : State) : Prop :=
  InitNodes st.nodes ∧ st.extra.proposal = none

structure ExtraTransition where
  decide : Option ByteArray
  notify : Bool

def ExtraTransition.noop : ExtraTransition :=
  { decide := none, notify := false }

abbrev Transition (Nonce : Type) :=
  AbstractNetwork.Transition ConsensusAPI.Context Nonce ExtraTransition

inductive Task where
  | decideF (i : NodeID)
  | notifyF (i : NodeID)
  deriving DecidableEq

structure PrivateCall where

noncomputable def honest (nodes : List (Option Node)) : Finset NodeID :=
  (Finset.range nodes.length).filter fun i => ∃ n, HonestNode nodes i n

noncomputable def dishonest (nodes : List (Option Node)) : Finset NodeID :=
  (Finset.range nodes.length).filter fun i => nodes[i]? = some none

def HonestLeader (st : State) : Prop :=
  ∃ l, HonestNode st.nodes st.extra.leader l

def Decidable_ (st : State) (v : ByteArray) : Prop :=
  (HonestLeader st → st.extra.proposal = some v) ∧
    (st.nodes.length + (dishonest st.nodes).card <
        2 * ABCCommon.quorum st.nodes.length →
      ∀ (j : Nat) (nj : Node) (v' : ByteArray), HonestNode st.nodes j nj →
        nj.decided = some v' → v' = v)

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

noncomputable def decideStep (st : State) (lbl : ExtraTransition)
    (node : Node) : Node :=
  match lbl.decide with
  | some v =>
    if node.decided = none ∧ Decidable_ st v then
      { node with decided := some v }
    else
      node
  | none => node

def notifyStep (lbl : ExtraTransition) (pre node : Node) : Node :=
  if lbl.notify = true ∧ pre.decided.isSome = true then
    { node with notified := true }
  else
    node

noncomputable def nextNode {Nonce : Type} (st : State) (tr : Transition Nonce)
    (id : NodeID) (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest = id then notifyStep tr.abs node (decideStep st tr.abs node)
    else node
  | .global _ => node

def QueryValid (st : State) (id : NodeID) (evt : Event)
    (query : ConsensusAPI.Query) : Prop :=
  ifHonest st.nodes id (fun node => query.decided () = node.decided) True

def DecideEnabled (st : State) (i : NodeID) : Prop :=
  HonestLeader st ∧ st.extra.proposal.isSome = true ∧
    ABCCommon.quorum st.nodes.length ≤ (honest st.nodes).card ∧
    ∃ node, HonestNode st.nodes i node ∧ node.decided = none

def Decides {Nonce : Type} (st : State) (tr : Transition Nonce) (i : NodeID) :
    Prop :=
  ∃ node, HonestNode st.nodes i node ∧
    (nextNode st tr i node).decided.isSome = true

def NotifyEnabled (st : State) (i : NodeID) : Prop :=
  ∃ node, HonestNode st.nodes i node ∧ node.decided.isSome = true ∧
    node.notified = false

def Notifies {Nonce : Type} (st : State) (tr : Transition Nonce) (i : NodeID) :
    Prop :=
  ∃ node, HonestNode st.nodes i node ∧ (nextNode st tr i node).notified = true

def Fair {Nonce : Type} (task : Task) (st : State) (tr : Transition Nonce) :
    Prop :=
  match task with
  | .decideF i => DecideEnabled st i → Decides st tr i
  | .notifyF i => NotifyEnabled st i → Notifies st tr i

abbrev sig (PC M : Type) : ProofBuilder.Sig ConsensusAPI.Parameters PC M where
  ExtraState := ExtraState
  ExtraTransition := ExtraTransition
  Node := Node
  Context := ConsensusAPI.Context
  Query := ConsensusAPI.Query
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

end Async.AbstractConsensus
