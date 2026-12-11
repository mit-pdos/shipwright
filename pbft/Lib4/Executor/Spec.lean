import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.ExecutorAPI
import Framework.Link.Spec

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum)
open Classical

namespace AbstractExecutor

variable {T Private Machine Result Message Nonce : Type}
variable (A : ReplicationServiceAPI.App)

abbrev Key := ExecutorAPI.Key

abbrev Counter := ExecutorAPI.Counter

abbrev Parameters (Machine : Type) := ExecutorAPI.PublicParameters Machine

structure Node (Machine Result : Type) where
  mach : Machine
  recent : NatMap (List Result)
  height : SeqNum

structure ExtraState (Private Machine : Type) where
  params : Parameters Machine
  priv : Private

abbrev State (Private Machine Result : Type) :=
  ProofBuilder.AbstractState (ExtraState Private Machine) (Node Machine Result)

structure ExtraTransition (Private : Type) where
  priv : Private

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition ExecutorAPI.Context Nonce (ExtraTransition Private)

structure Task where

structure PrivateCall where

abbrev sig (PC Private Machine Result M : Type) :
    ProofBuilder.Sig (ExecutorAPI.Parameters Machine) PC M where
  ExtraState := ExtraState Private Machine
  ExtraTransition := ExtraTransition Private
  Node := Node Machine Result
  Context := ExecutorAPI.Context
  Query := ExecutorAPI.Query Result
  Task := Task
  Pub := Parameters Machine
  toPublic := (·.toPublicParameters)
  paramsOf := (·.params)

abbrev Vertex (PC Private Machine Result Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Machine Result Message) Nonce

def apply (dir : Runtime.Members) (allotment : SeqNum)
    (mach : A.Machine) (recent : NatMap (List A.Result))
    (cmds : List ExecutorAPI.Command) :
    A.Machine × NatMap (List A.Result) :=
  ExecutorAPI.apply A dir allotment mach recent cmds

def concrete (dir : Runtime.Directory.Indexed) (size : NodeID) (id : NodeID)
    (allotment : SeqNum) (node : Node Machine Result) :
    ExecutorAPI.Node Machine Result :=
  { params :=
      { size := size, init := node.mach, id := id, allotment := allotment,
        dir := dir },
    mach := node.mach, recent := node.recent, height := node.height }

def abstract (node : ExecutorAPI.Node Machine Result) :
    Node Machine Result :=
  { mach := node.mach, recent := node.recent, height := node.height }

def next (dir : Runtime.Directory.Indexed) (id : NodeID) (allotment : SeqNum)
    (node : Node A.Machine A.Result) (cmds : List ExecutorAPI.Command)
    (install : ExecutorAPI.Install) : Node A.Machine A.Result :=
  abstract (ExecutorAPI.next A
    (concrete dir 0 id allotment node) cmds install)

def initNode (init : Machine) : Node Machine Result :=
  { mach := init, recent := NatMap.empty, height := 0 }

def InitNodes (init : Machine)
    (nodes : List (Option (Node Machine Result))) : Prop :=
  ∀ (id : Nat) (node : Node Machine Result), HonestNode nodes id node →
    node = initNode init

def Init (st : State Private Machine Result) : Prop :=
  InitNodes st.extra.params.init st.nodes

noncomputable def nextNode (pcall : PrivateCall)
    (st : State Private A.Machine A.Result) (tr : Transition Private Nonce)
    (id : NodeID) (node : Node A.Machine A.Result) : Node A.Machine A.Result :=
  match tr.base with
  | .local_ dest ctx l =>
    if dest = id ∧ ¬ (match l with | .timeout _ => True | _ => False) then
      next A st.extra.params.dir id st.extra.params.allotment node
        (ctx.cmds ()) (ctx.install ())
    else
      node
  | .global _ => node

def nextBase (pcall : PrivateCall) (st : State Private Machine Result)
    (tr : Transition Private Nonce) : ExtraState Private Machine :=
  { st.extra with priv := tr.abs.priv }

def QueryValidHelper (dir : Runtime.Directory.Indexed) (size : NodeID)
    (allotment : SeqNum) (id : NodeID) (query : ExecutorAPI.Query A.Result)
    (node : Node A.Machine A.Result) : Prop :=
  let cnode := concrete dir size id allotment node
  (∀ install : ExecutorAPI.Install, ∀ cmds : List ExecutorAPI.Command,
    query.snapshotAfter install cmds =
      ExecutorAPI.snapshotAfter A cnode install cmds) ∧
  (∀ install : ExecutorAPI.Install, ∀ cmds : List ExecutorAPI.Command,
    query.allResults install cmds =
      ExecutorAPI.allResults A cnode install cmds)

def QueryValid (pcall : PrivateCall) (st : State Private A.Machine A.Result)
    (id : NodeID) (evt : Event) (query : ExecutorAPI.Query A.Result) : Prop :=
  ifHonest st.nodes id (QueryValidHelper A st.extra.params.dir st.nodes.length
      st.extra.params.allotment id query) True

noncomputable def spec :
    Vertex PrivateCall Private A.Machine A.Result Message Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ _ => Init,
      Qyp := fun _ _ pcall => QueryValid A pcall,
      extra' := fun _ _ pcall => nextBase pcall,
      node' := fun _ _ pcall => nextNode A pcall
      }

noncomputable def proofSpec :
    ProofBuilder.Spec (sig PrivateCall Private A.Machine A.Result Message)
      Nonce :=
  ProofBuilder.Spec.build { vx := spec A }

end AbstractExecutor
