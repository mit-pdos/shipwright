import FrameworkTest.LatchAPI
import Framework.Link.Abstract
import Framework.Link.Spec

open Runtime (NodeID Event)
open Classical

namespace AbstractLatch

structure ExtraState where
  user : NodeID

structure Node where
  owner : Bool
  busy : Bool

abbrev State := ProofBuilder.AbstractState ExtraState Node

def InitNodes (user : NodeID) (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node →
    node = { owner := decide (id = user), busy := false }

def Init (st : State) : Prop :=
  InitNodes st.extra.user st.nodes

structure ExtraTransition where

abbrev Transition (Nonce : Type) :=
  AbstractNetwork.Transition LatchAPI.Context Nonce ExtraTransition

structure Task where

structure PrivateCall where

noncomputable def nextNode {Nonce : Type} (pcall : PrivateCall) (st : State)
    (tr : Transition Nonce) (id : NodeID) (node : Node) : Node :=
  match tr.base with
  | .local_ dest ctx l =>
    if h : dest = id ∧ ¬ (match l with | .timeout _ => True | _ => False) ∧
        (ctx.write ()).isSome = true then
      { node with busy := (ctx.write ()).get h.2.2 }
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

end AbstractLatch
