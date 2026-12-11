import ABC.ABC.Spec
import ABC.ABC.Implementation
import ABC.Consensus.Properties
import ABC.AC.Properties
import Async.Link.Spec
import Async.Link.AbstractProof
import Async.Pbftaux.Spec.AbstractProtocol2Sum

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.ABCRestriction

abbrev X2 := JoinProgram2Sum.X2

abbrev BSig :=
  AbstractConsensus.sig AbstractConsensus.PrivateCall
    ConsensusImplementation.Message

abbrev ACSig := AbstractAC.sig AbstractAC.PrivateCall ACImplementation.Message

abbrev CSig := AbstractProtocol2Sum.sig BSig ACSig

abbrev Message := ABCImplementation.Message

abbrev ASig := AbstractABC.sig AbstractABC.PrivateCall Message

abbrev State := CSig.State

abbrev Transition (Nonce : Type) :=
  AbstractNetwork.Transition ABCAPI.Context Nonce CSig.ExtraTransition

abbrev Query := CSig.Query

abbrev PC := X2 AbstractConsensus.PrivateCall AbstractAC.PrivateCall

noncomputable def cvx {Nonce : Type} : ProofBuilder.Vertex CSig Nonce :=
  AbstractProtocol2Sum.spec AbstractConsensus.spec AbstractAC.spec

abbrev fn := ABCImplementation.context (M := Message)

noncomputable def restricted {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (tr : Transition Nonce)
    (query : Option Query) : CSig.Transition Nonce :=
  { base := ProofBuilder.restrictTransition fn crypto codec
      (cvx (Nonce := Nonce)).ctx0 query tr.base,
    abs := tr.abs }

noncomputable abbrev child1 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) : AbstractConsensus.Transition Nonce :=
  AbstractProtocol2Sum.transition1 codec (cvx (Nonce := Nonce)).ctx0 st
    (restricted crypto codec tr query)

noncomputable abbrev child2 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) : AbstractAC.Transition Nonce :=
  AbstractProtocol2Sum.transition2 codec (cvx (Nonce := Nonce)).ctx0 st
    (restricted crypto codec tr query)

abbrev state1 (st : State) : AbstractConsensus.State :=
  AbstractProtocol2Sum.state1 st

abbrev nodes2 (st : State) : AbstractAC.Nodes :=
  (AbstractProtocol2Sum.state2 st).nodes

noncomputable abbrev acStep {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) : Option AbstractAC.Step :=
  AbstractAC.stepOf (child2 crypto codec st tr query)

noncomputable def postAC {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (id : NodeID) (x : AbstractAC.Node) :
    AbstractAC.Node :=
  AbstractAC.stepNode crypto.threshold (nodes2 st)
    (acStep crypto codec st tr query) id x

noncomputable def postBC {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (id : NodeID) (x : AbstractConsensus.Node) :
    AbstractConsensus.Node :=
  AbstractConsensus.nextNode (state1 st) (child1 crypto codec st tr query) id x

def maskLabel (s : AbstractAC.Step) : AbstractAC.ExtraTransition :=
  { s.label with notify := s.label.notify && s.message }

noncomputable def acLabel {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) : AbstractAC.ExtraTransition :=
  match acStep crypto codec st tr query with
  | some s => maskLabel s
  | none => .noop

def interpretExtra (codec : Codec.Bytes Message) (st : State) :
    AbstractABC.ExtraState :=
  { leader := st.extra.first.leader, proposal := st.extra.first.proposal }

def absNode (node : CSig.Node) : AbstractABC.Node :=
  { bcDecided := node.first.decided, ac := node.second }

def interpretNode (codec : Codec.Bytes Message) (st : State) (id : NodeID)
    (node : CSig.Node) : AbstractABC.Node :=
  absNode node

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message) (st : State)
    (tr : Transition Nonce) (query : Option Query) :
    AbstractABC.ExtraTransition :=
  match tr.base with
  | .local_ d _ _ =>
    match st.nodes[d]? with
    | some (some x) =>
      { bc := (postBC crypto codec st tr query d x.first).decided,
        ac := acLabel crypto codec st tr query }
    | _ => .noop
  | .global _ => .noop

def weight (st : State) (j : Nat) : Nat :=
  match st.nodes[j]? with
  | some (some x) =>
    if x.first.decided = none then 2
    else if x.second.submitted = none then 1
    else 0
  | _ => 0

def total (st : State) : Nat :=
  ((List.range st.nodes.length).map (weight st)).sum

def pick (n : Nat) (f : Nat → Nat) (i : NodeID) :
    ProofBuilder.AbstractTask CSig.Task :=
  match (List.range n).find? (fun j => f j == 2) with
  | some j => .extraF (.first (.decideF j))
  | none =>
    match (List.range n).find? (fun j => f j == 1) with
    | some j => .extraF (.first (.notifyF j))
    | none => .extraF (.second (.confirmF i))

def measure_ (codec : Codec.Bytes Message) (task : AbstractABC.Task)
    (st : State) : Nat × ProofBuilder.AbstractTask CSig.Task :=
  match task with
  | .decideF i => (total st, pick st.nodes.length (weight st) i)
  | .ac t => (0, .extraF (.second t))

structure Invar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) : Prop where
  bc : AbstractConsensus.Inv (state1 st)
  submitted_decided : ∀ (i : Nat) (x : CSig.Node), HonestNode st.nodes i x →
    ∀ v, x.second.submitted = some v → x.first.decided = some v
  notified_submitted : ∀ (i : Nat) (x : CSig.Node), HonestNode st.nodes i x →
    x.first.notified = true → x.second.submitted.isSome = true

abbrev Edge (Nonce : Type) :=
  ProofBuilder.AbstractEdge CSig.ExtraState ASig.ExtraState
    CSig.ExtraTransition ASig.ExtraTransition CSig.Node ASig.Node Message
    CSig.Query ASig.Context Nonce CSig.Task ASig.Task Nat

noncomputable def refinement {Nonce : Type}
    (aparams : List (Option ABCAPI.Parameters))
    (crypto : Cryptosystem Nonce) : Edge Nonce :=
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition,
    measure := measure_,
    Invar := Invar }

abbrev interp (codec : Codec.Bytes Message) (st : State) : AbstractABC.State :=
  ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st

end Async.ABCRestriction
