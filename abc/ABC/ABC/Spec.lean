import ABC.ABC.API
import ABC.AC.Spec

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.AbstractABC

structure ExtraState where
  leader : NodeID
  proposal : Option ByteArray

structure Node where
  bcDecided : Option ByteArray
  ac : AbstractAC.Node

abbrev State := ProofBuilder.AbstractState ExtraState Node

def Node.init : Node :=
  { bcDecided := none, ac := AbstractAC.Node.init }

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → node = Node.init

def Init (st : State) : Prop :=
  InitNodes st.nodes ∧ st.extra.proposal = none

structure ExtraTransition where
  bc : Option ByteArray
  ac : AbstractAC.ExtraTransition

def ExtraTransition.noop : ExtraTransition :=
  { bc := none, ac := AbstractAC.ExtraTransition.noop }

abbrev Transition (Nonce : Type) :=
  AbstractNetwork.Transition ABCAPI.Context Nonce ExtraTransition

inductive Task where
  | decideF (i : NodeID)
  | ac (task : AbstractAC.Task)
  deriving DecidableEq

structure PrivateCall where

def acNodes (nodes : List (Option Node)) : AbstractAC.Nodes :=
  nodes.map (Option.map (·.ac))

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

noncomputable def nextDecided {Nonce : Type} (st : State)
    (tr : Transition Nonce) (id : NodeID) (d : Option ByteArray) :
    Option ByteArray :=
  match tr.base, tr.abs.bc with
  | .local_ dest _ _, some v =>
    if dest = id ∧ d = none ∧
        (HonestLeader st → st.extra.proposal = some v) then
      some v
    else
      d
  | _, _ => d

def offerAt (nodes : List (Option Node)) (dest : NodeID) : Option ByteArray :=
  ifHonest nodes dest (·.bcDecided) none

def stepOf {Nonce : Type} (st : State) (tr : Transition Nonce) :
    Option AbstractAC.Step :=
  match tr.base with
  | .local_ dest _ .interrupt =>
    some { dest := dest, offer := offerAt st.nodes dest, message := false,
           label := tr.abs.ac }
  | .local_ dest _ (.message ..) =>
    some { dest := dest, offer := offerAt st.nodes dest, message := true,
           label := tr.abs.ac }
  | .global _ => none

noncomputable def nextNode {Nonce : Type} (t : Nat) (st : State)
    (tr : Transition Nonce) (id : NodeID) (node : Node) : Node :=
  { bcDecided := nextDecided st tr id node.bcDecided,
    ac := AbstractAC.stepNode t (acNodes st.nodes) (stepOf st tr) id node.ac }

def QueryValid (st : State) (id : NodeID) (evt : Event) (query : ABCAPI.Query) :
    Prop :=
  ifHonest st.nodes id (fun node =>
    query.decided () = node.ac.confirmed ∧
    query.detected () = node.ac.detected ∧
    (∀ F, query.detected () = some F →
      AbstractAC.Detectable (acNodes st.nodes) (F.map Prod.fst)) ∧
    (∀ k nk F, HonestNode st.nodes k nk → nk.ac.detected = some F →
      ∀ jp ∈ F, query.checkCulprit jp.1 jp.2 = true) ∧
    (∀ j pf, query.checkCulprit j pf = true →
      j ∈ AbstractAC.dishonest (acNodes st.nodes)))
    True

def DecideEnabled (st : State) (i : NodeID) : Prop :=
  HonestLeader st ∧ st.extra.proposal.isSome = true ∧
    ABCCommon.quorum st.nodes.length ≤
      (AbstractAC.honest (acNodes st.nodes)).card ∧
    ∃ node, HonestNode st.nodes i node ∧ node.ac.confirmed = none

def Fair {Nonce : Type} (t : Nat) (task : Task) (st : State)
    (tr : Transition Nonce) : Prop :=
  match task with
  | .decideF i =>
    DecideEnabled st i →
      AbstractAC.Confirms t (acNodes st.nodes) (stepOf st tr) i
  | .ac task => AbstractAC.Fair t task (acNodes st.nodes) (stepOf st tr)

abbrev sig (PC M : Type) : ProofBuilder.Sig ABCAPI.Parameters PC M where
  ExtraState := ExtraState
  ExtraTransition := ExtraTransition
  Node := Node
  Context := ABCAPI.Context
  Query := ABCAPI.Query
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
      node' := fun crypto _ _ => nextNode crypto.threshold,
      Fair := fun crypto _ _ => Fair crypto.threshold }

noncomputable def proofSpec {PC Message Nonce : Type} :
    ProofBuilder.Spec (sig PC Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end Async.AbstractABC
