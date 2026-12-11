import FrameworkTest.LatchSpec
import FrameworkTest.LatchAPI
import Async.Link.Abstract
import Async.Link.Spec

open Runtime (NodeID)
open Async.Runtime (Event)
open Classical

namespace Async.AbstractLatch

export _root_.AbstractLatch (ExtraState ExtraTransition InitNodes Node
  PrivateCall Task)

abbrev State := ProofBuilder.AbstractState ExtraState Node

def Init (st : State) : Prop :=
  InitNodes st.extra.user st.nodes

abbrev Transition (Nonce : Type) :=
  AbstractNetwork.Transition LatchAPI.Context Nonce ExtraTransition

def nextNode {Nonce : Type} (pcall : PrivateCall) (st : State)
    (tr : Transition Nonce) (id : NodeID) (node : Node) : Node :=
  match tr.base with
  | .local_ dest ctx _ =>
    if h : dest = id ∧ (ctx.write ()).isSome = true then
      { node with busy := (ctx.write ()).get h.2 }
    else
      node
  | .global _ => node

def QueryValid (pcall : PrivateCall) (st : State) (id : NodeID)
    (evt : Event) (query : LatchAPI.Query) : Prop :=
  ifHonest st.nodes id (fun node => query.owner () = node.owner ∧
      query.busy () = node.busy) True

abbrev sig (PC M : Type) : ProofBuilder.Sig LatchAPI.Parameters PC M where
  ExtraState := ExtraState
  ExtraTransition := ExtraTransition
  Node := Node
  Context := LatchAPI.Context
  Query := LatchAPI.Query
  Task := Task
  Pub := NodeID
  toPublic := (·.user)
  paramsOf := (·.user)

abbrev Vertex (PC Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Message) Nonce

noncomputable def spec {Message Nonce : Type} :
    Vertex PrivateCall Message Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ _ => Init,
      Qyp := fun _ _ pcall => QueryValid pcall,
      node' := fun _ _ pcall => nextNode pcall
      }

noncomputable def proofSpec {Message Nonce : Type} :
    ProofBuilder.Spec (sig PrivateCall Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end Async.AbstractLatch
