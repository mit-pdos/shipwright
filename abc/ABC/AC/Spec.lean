import ABC.AC.API
import Async.Link.Abstract
import Async.Link.Spec

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.AbstractAC

structure ExtraState where

structure Node where
  submitted : Option ByteArray
  confirmed : Option ByteArray
  light : Option ByteArray
  alarmed : Option ByteArray
  detected : Option (List (NodeID × ByteArray))
  notified : Bool

abbrev Nodes := List (Option Node)

abbrev State := ProofBuilder.AbstractState ExtraState Node

def Node.init : Node :=
  { submitted := none, confirmed := none, light := none, alarmed := none,
    detected := none, notified := false }

def InitNodes (nodes : Nodes) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → node = Node.init

def Init (st : State) : Prop :=
  InitNodes st.nodes

structure ExtraTransition where
  confirm : Bool
  light : Bool
  alarm : Bool
  detect : Option (List (NodeID × ByteArray))
  notify : Bool

def ExtraTransition.noop : ExtraTransition :=
  { confirm := false, light := false, alarm := false, detect := none,
    notify := false }

abbrev Transition (Nonce : Type) :=
  AbstractNetwork.Transition ACAPI.Context Nonce ExtraTransition

inductive Task where
  | confirmF (i : NodeID)
  | notifyF (i : NodeID)
  | alarmF (i : NodeID)
  | detectF (k : NodeID)
  deriving DecidableEq

structure PrivateCall where

structure Step where
  dest : NodeID
  offer : Option ByteArray
  message : Bool
  label : ExtraTransition

noncomputable def honest (nodes : Nodes) : Finset NodeID :=
  (Finset.range nodes.length).filter fun i => ∃ n, HonestNode nodes i n

noncomputable def dishonest (nodes : Nodes) : Finset NodeID :=
  (Finset.range nodes.length).filter fun i => nodes[i]? = some none

noncomputable def submitters (nodes : Nodes) (v : ByteArray) : Finset NodeID :=
  (Finset.range nodes.length).filter fun i =>
    ∃ n, HonestNode nodes i n ∧ n.submitted = some v

def Confirmable (nodes : Nodes) (v : ByteArray) : Prop :=
  ABCCommon.quorum nodes.length ≤
    (submitters nodes v).card + (dishonest nodes).card

def Detectable (nodes : Nodes) (F : List NodeID) : Prop :=
  F.Nodup ∧ (∀ j ∈ F, j ∈ dishonest nodes) ∧
    2 * ABCCommon.quorum nodes.length ≤ F.length + nodes.length

def submitStep (offer : Option ByteArray) (node : Node) : Node :=
  match node.submitted, offer with
  | none, some v => { node with submitted := some v }
  | _, _ => node

noncomputable def confirmStep (t : Nat) (nodes : Nodes) (lbl : ExtraTransition)
    (node : Node) : Node :=
  match node.submitted with
  | some v =>
    if lbl.confirm = true ∧ node.confirmed = none ∧ Confirmable nodes v then
      { node with
        confirmed := some v,
        light :=
          if t ≤ ABCCommon.quorum nodes.length ∨ lbl.light = true then some v
          else node.light }
    else
      node
  | none => node

def alarmStep (lbl : ExtraTransition) (node : Node) : Node :=
  if lbl.alarm = true ∧ node.alarmed = none ∧ node.confirmed.isSome = true then
    { node with alarmed := node.confirmed }
  else
    node

noncomputable def detectStep (nodes : Nodes) (lbl : ExtraTransition)
    (node : Node) : Node :=
  match lbl.detect with
  | some F =>
    if node.detected = none ∧ Detectable nodes (F.map Prod.fst) then
      { node with detected := some F }
    else
      node
  | none => node

def notifyStep (message : Bool) (lbl : ExtraTransition) (pre node : Node) :
    Node :=
  if lbl.notify = true ∧ message = true ∧ pre.confirmed.isSome = true then
    { node with notified := true }
  else
    node

noncomputable def localStep (t : Nat) (nodes : Nodes) (s : Step) (node : Node) :
    Node :=
  notifyStep s.message s.label node (detectStep nodes s.label (alarmStep s.label
        (confirmStep t nodes s.label (submitStep s.offer node))))

noncomputable def stepNode (t : Nat) (nodes : Nodes) (s : Option Step)
    (id : NodeID) (node : Node) : Node :=
  match s with
  | some s => if s.dest = id then localStep t nodes s node else node
  | none => node

noncomputable def stepNodes (t : Nat) (nodes : Nodes) (s : Option Step) :
    Nodes :=
  nodes.mapIdx fun id node => node.map (stepNode t nodes s id)

def stepOf {Nonce : Type} (tr : Transition Nonce) : Option Step :=
  match tr.base with
  | .local_ dest ctx .interrupt =>
    some { dest := dest, offer := ctx.submit (), message := false,
           label := tr.abs }
  | .local_ dest ctx (.message ..) =>
    some { dest := dest, offer := ctx.submit (), message := true,
           label := tr.abs }
  | .global _ => none

def QueryValid (st : State) (id : NodeID) (evt : Event) (query : ACAPI.Query) :
    Prop :=
  ifHonest st.nodes id (fun node =>
    query.confirmed () = node.confirmed ∧
    query.detected () = node.detected ∧
    (∀ F, query.detected () = some F → Detectable st.nodes (F.map Prod.fst)) ∧
    (∀ k nk F, HonestNode st.nodes k nk → nk.detected = some F →
      ∀ jp ∈ F, query.checkCulprit jp.1 jp.2 = true) ∧
    (∀ j pf, query.checkCulprit j pf = true → j ∈ dishonest st.nodes))
    True

def ConfirmEnabled (nodes : Nodes) (i : NodeID) : Prop :=
  ∃ node v, HonestNode nodes i node ∧ node.submitted = some v ∧
    node.confirmed = none ∧
    ABCCommon.quorum nodes.length ≤ (submitters nodes v).card

def Confirms (t : Nat) (nodes : Nodes) (s : Option Step) (i : NodeID) : Prop :=
  ∃ node, HonestNode nodes i node ∧
    (stepNode t nodes s i node).confirmed.isSome = true

def NotifyEnabled (nodes : Nodes) (i : NodeID) : Prop :=
  ∃ node, HonestNode nodes i node ∧ node.confirmed.isSome = true ∧
    node.notified = false

def Notifies (t : Nat) (nodes : Nodes) (s : Option Step) (i : NodeID) : Prop :=
  ∃ node, HonestNode nodes i node ∧ (stepNode t nodes s i node).notified = true

def AlarmEnabled (nodes : Nodes) (i : NodeID) : Prop :=
  ∃ node v, HonestNode nodes i node ∧ node.confirmed = some v ∧
    node.alarmed = none ∧
    ∃ j nj v', HonestNode nodes j nj ∧ nj.light = some v' ∧ v' ≠ v

def Alarms (t : Nat) (nodes : Nodes) (s : Option Step) (i : NodeID) : Prop :=
  ∃ node, HonestNode nodes i node ∧
    (stepNode t nodes s i node).alarmed.isSome = true

def DetectEnabled (nodes : Nodes) (k : NodeID) : Prop :=
  ∃ node, HonestNode nodes k node ∧ node.detected = none ∧
    ∃ i ni j nj v v', HonestNode nodes i ni ∧ HonestNode nodes j nj ∧
      ni.alarmed = some v ∧ nj.alarmed = some v' ∧ v ≠ v'

def Detects (t : Nat) (nodes : Nodes) (s : Option Step) (k : NodeID) : Prop :=
  ∃ node, HonestNode nodes k node ∧
    (stepNode t nodes s k node).detected.isSome = true

def Fair (t : Nat) (task : Task) (nodes : Nodes) (s : Option Step) : Prop :=
  match task with
  | .confirmF i => ConfirmEnabled nodes i → Confirms t nodes s i
  | .notifyF i => NotifyEnabled nodes i → Notifies t nodes s i
  | .alarmF i => AlarmEnabled nodes i → Alarms t nodes s i
  | .detectF k => DetectEnabled nodes k → Detects t nodes s k

abbrev sig (PC M : Type) : ProofBuilder.Sig ACAPI.Parameters PC M where
  ExtraState := ExtraState
  ExtraTransition := ExtraTransition
  Node := Node
  Context := ACAPI.Context
  Query := ACAPI.Query
  Task := Task

abbrev Vertex (PC Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Message) Nonce

noncomputable def spec {PC Message Nonce : Type} : Vertex PC Message Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ _ => Init,
      Qyp := fun _ _ _ => QueryValid,
      node' := fun crypto _ _ st tr =>
        stepNode crypto.threshold st.nodes (stepOf tr),
      Fair := fun crypto _ _ task st tr =>
        Fair crypto.threshold task st.nodes (stepOf tr) }

noncomputable def proofSpec {PC Message Nonce : Type} :
    ProofBuilder.Spec (sig PC Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end Async.AbstractAC
