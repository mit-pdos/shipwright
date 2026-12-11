import ABC.Consensus.Spec
import ABC.Consensus.Implementation
import ABC.Dissem.Properties
import ABC.AC.Properties
import Async.Link.Spec
import Async.Link.AbstractProof
import Async.Pbftaux.Spec.AbstractProtocol2Sum

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.ConsensusRestriction

abbrev X2 := JoinProgram2Sum.X2

abbrev DSig :=
  AbstractDissem.sig AbstractDissem.PrivateCall DissemImplementation.Message

abbrev ACSig := AbstractAC.sig AbstractAC.PrivateCall ACImplementation.Message

abbrev CSig := AbstractProtocol2Sum.sig DSig ACSig

abbrev Message := ConsensusImplementation.Message

abbrev ASig := AbstractConsensus.sig AbstractConsensus.PrivateCall Message

abbrev State := CSig.State

abbrev Transition (Nonce : Type) :=
  AbstractNetwork.Transition ConsensusAPI.Context Nonce CSig.ExtraTransition

abbrev Query := CSig.Query

abbrev PC := X2 AbstractDissem.PrivateCall AbstractAC.PrivateCall

noncomputable def cvx {Nonce : Type} : ProofBuilder.Vertex CSig Nonce :=
  AbstractProtocol2Sum.spec AbstractDissem.spec AbstractAC.spec

abbrev fn := ConsensusImplementation.context (M := Message)

noncomputable def restricted {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (tr : Transition Nonce)
    (query : Option Query) : CSig.Transition Nonce :=
  { base := ProofBuilder.restrictTransition fn crypto codec
      (cvx (Nonce := Nonce)).ctx0 query tr.base,
    abs := tr.abs }

noncomputable abbrev child1 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) : AbstractDissem.Transition Nonce :=
  AbstractProtocol2Sum.transition1 codec (cvx (Nonce := Nonce)).ctx0 st
    (restricted crypto codec tr query)

noncomputable abbrev child2 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) : AbstractAC.Transition Nonce :=
  AbstractProtocol2Sum.transition2 codec (cvx (Nonce := Nonce)).ctx0 st
    (restricted crypto codec tr query)

abbrev state1 (st : State) : AbstractDissem.State :=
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

def interpretExtra (codec : Codec.Bytes Message) (st : State) :
    AbstractConsensus.ExtraState :=
  { leader := st.extra.first.leader, proposal := st.extra.first.proposal }

def absNode (node : CSig.Node) : AbstractConsensus.Node :=
  { decided := node.second.confirmed, notified := node.second.notified }

def interpretNode (codec : Codec.Bytes Message) (st : State) (id : NodeID)
    (node : CSig.Node) : AbstractConsensus.Node :=
  absNode node

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message) (st : State)
    (tr : Transition Nonce) (query : Option Query) :
    AbstractConsensus.ExtraTransition :=
  match tr.base with
  | .local_ d _ _ =>
    match st.nodes[d]? with
    | some (some x) =>
      { decide := (postAC crypto codec st tr query d x.second).confirmed,
        notify := (postAC crypto codec st tr query d x.second).notified }
    | _ => .noop
  | .global _ => .noop

def weight (st : State) (j : Nat) : Nat :=
  match st.nodes[j]? with
  | some (some x) =>
    if x.first.recorded = none then 2
    else if x.second.submitted = none then 1
    else 0
  | _ => 0

def total (st : State) : Nat :=
  ((List.range st.nodes.length).map (weight st)).sum

def pick (n : Nat) (f : Nat → Nat) (i : NodeID) :
    ProofBuilder.AbstractTask CSig.Task :=
  match (List.range n).find? (fun j => f j == 2) with
  | some j => .extraF (.first (.recordF j))
  | none =>
    match (List.range n).find? (fun j => f j == 1) with
    | some j => .extraF (.first (.notifyF j))
    | none => .extraF (.second (.confirmF i))

def measure_ (codec : Codec.Bytes Message) (task : AbstractConsensus.Task)
    (st : State) : Nat × ProofBuilder.AbstractTask CSig.Task :=
  match task with
  | .decideF i => (total st, pick st.nodes.length (weight st) i)
  | .notifyF i => (0, .extraF (.second (.notifyF i)))

structure Invar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) : Prop where
  ac : AbstractAC.Inv crypto.threshold (nodes2 st)
  dissem : AbstractDissem.Inv (state1 st)
  submitted_recorded : ∀ (i : Nat) (x : CSig.Node), HonestNode st.nodes i x →
    ∀ v, x.second.submitted = some v → x.first.recorded = some v
  notified_submitted : ∀ (i : Nat) (x : CSig.Node), HonestNode st.nodes i x →
    x.first.notified = true → x.second.submitted.isSome = true

abbrev Edge (Nonce : Type) :=
  ProofBuilder.AbstractEdge CSig.ExtraState ASig.ExtraState
    CSig.ExtraTransition ASig.ExtraTransition CSig.Node ASig.Node Message
    CSig.Query ASig.Context Nonce CSig.Task ASig.Task Nat

noncomputable def refinement {Nonce : Type}
    (aparams : List (Option ConsensusAPI.Parameters))
    (crypto : Cryptosystem Nonce) : Edge Nonce :=
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition,
    measure := measure_,
    Invar := Invar }

abbrev interp (codec : Codec.Bytes Message) (st : State) :
    AbstractConsensus.State :=
  ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st

end Async.ConsensusRestriction
