import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.PreprepareAPI
import Framework.Link.Spec

open Runtime (NodeID Time Event)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractPreprepare

variable {Private T CNode Message Nonce Prefix : Type}

abbrev Parameters := PreprepareAPI.PublicParameters

structure Node where
  recv : Option (ViewValue × ViewProof)
  retired : Bool
  deriving DecidableEq, Repr, Inhabited

structure ExtraTransition (Private : Type) where
  deadline : Option Time
  priv : Private

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition PreprepareAPI.Context Nonce
    (ExtraTransition Private)

def Retiring (time : Time) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    ctx.retire () = true ∧ (match l with | .timeout t => t ≤ time | _ => True)
  | .global _ => False

def RetireOk (node : Node) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx _ => node.retired = true → ctx.retire () = true
  | .global _ => True

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  send : Option (ViewValue × ViewProof)
  deadline : Option Time

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

def ValidContextHelper (send : Option (ViewValue × ViewProof))
    (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  send.isSome = true → (unseal_ send.get!.2 ()).isSome = true ∧
    send.get!.1 = (unseal_ send.get!.2 ()).get!.1

def ValidContext (st : State Private) (unseal_ : PreprepareAPI.UnsealQ) :
    Prop :=
  ValidContextHelper st.extra.send unseal_

def TickOkHelper (deadline : Option Time) (time : Time) : Prop :=
  deadline.isSome = true → time ≤ deadline.get!

def TickOk (st : State Private) : Prop :=
  TickOkHelper st.extra.deadline st.time

def AllDelivered (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node →
    ¬ (node.recv.isNone = true)

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node →
    node.recv.isNone = true ∧ node.retired = false

def ExistsHonest (nodes : List (Option Node)) : Prop :=
  ∃ (id : Nat) (node : Node), HonestNode nodes id node

def Init (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  ExistsHonest st.nodes ∧
  st.extra.send.isNone = true ∧
  st.extra.deadline.isNone = true

def leader (st : State Private) : NodeID :=
  ProtocolDefinitions.leader (leader0 := st.extra.params.leader0)
    (size := st.nodes.length) (view := st.extra.params.view)

structure PrivateCall (Private : Type) where
  Accept : PreprepareAPI.UnsealQ → Private → NodeID → Event → Prop
  decode : Runtime.Message → Option ViewProof

def AcceptMessage (codec : Codec.Bytes Message)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : PrivateCall Private)
    (ex : ExtraState Private) (leaderok : Bool) (node : Node)
    (id : NodeID) (evt : Event) : Prop :=
  match evt with
  | .message msg _ =>
    (codec.dec msg).isSome = true ∧
    priv.Accept unseal_ ex.priv id evt ∧
    (priv.decode msg).isSome = true ∧

    (unseal_ (priv.decode msg).get! ()).isSome = true ∧
    node.recv.isNone = true ∧
    (leaderok = true → ex.send.isSome = true ∧
      (priv.decode msg).get! = ex.send.get!.2)
  | _ => False

def InterruptTransitionOk
    (leader : NodeID) (leaderok : Bool) (ex : ExtraState Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    (match l with | .interrupt => True | _ => False) ∧
    leaderok = true ∧
    dest = leader ∧
    ex.send.isNone = true ∧
    (match ctx.interrupt () with | .send .. => True | _ => False)
  | .global _ => False

def MessageTransitionOk (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (priv : PrivateCall Private)
    (ex : ExtraState Private) (leaderok : Bool) (node : Node)
    (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest ctx _ =>
    AcceptMessage codec ctx.unseal_ priv ex leaderok node dest evt
  | .global _ => False

noncomputable def nextNodeRule (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (priv : PrivateCall Private)
    (ex : ExtraState Private) (leaderok : Bool) (leader : NodeID)
    (time : Time) (tr : Transition Private Nonce) (node : Node) : Node :=
  if Retiring time tr then
    match tr.base with
    | .local_ dest _ _ =>
      { recv := none, retired := node.retired ||
          (decide (dest = leader) && ex.send.isSome) }
    | .global _ => node
  else if MessageTransitionOk crypto codec priv ex leaderok node tr then
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    match tr.base, evt with
    | .local_ _ ctx _, .message msg _ =>
      let vproof := (priv.decode msg).get!
      let val := (ctx.unseal_ vproof ()).get!.1
      { node with recv := some (val, vproof) }
    | _, _ => node
  else
    node

noncomputable def nextNodeLocal
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : PrivateCall Private)
    (ex : ExtraState Private) (leaderok : Bool) (leader : NodeID)
    (time : Time) (tr : Transition Private Nonce) (node : Node) : Node :=
  nextNodeRule crypto codec priv ex leaderok leader time tr node

def LeaderOk (st : State Private) : Prop :=
  let leader := AbstractPreprepare.leader st
  ∃ node : Node, HonestNode st.nodes leader node ∧ node.retired = false

noncomputable def nextNodeHelper
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) (id : NodeID) (node : Node) : Node :=
  let leader := AbstractPreprepare.leader st
  let leaderok := decide (LeaderOk st)
  match tr.base with
  | .local_ dest _ _ =>
    if dest = id then nextNodeLocal crypto codec priv st.extra leaderok leader
                       st.time tr node
    else node
  | .global _ => node

structure Task where
  dest : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig PreprepareAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := PreprepareAPI.Context
  Query := PreprepareAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := (·.toPublicParameters)
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  nextNodeHelper crypto codec pcall st tr id node

noncomputable def nextNodes (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (priv : PrivateCall Private)
    (st : State Private) (tr : Transition Private Nonce) : List (Option Node) :=
  match tr.base with
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun n => st.nodes.set dest
          (some (nextNodeHelper crypto codec priv st tr dest n)))
      st.nodes
  | .global _ => st.nodes

def nextExtra (ex : ExtraState Private) (stable : Bool)
    (time : Time) (delay : Time)
    (newsend : Bool) (delivered' : Bool)
    (deadline : Option Time) (interrupt : PreprepareAPI.InterruptQ)
    (retiring : Bool) (leaderRetiring : Bool) : ExtraState Private :=
  let ctrl := interrupt ()
  let send :=
    if newsend && (match interrupt () with | .send .. => true | _ => false) then
      (match ctrl with | .send val pay _ => some (val, pay) | _ => ex.send)
    else ex.send
  if leaderRetiring then
    { ex with send := none, deadline := none }
  else if !stable || delivered' then
    { ex with send := send, deadline := none }
  else if newsend &&
        (match interrupt () with | .send .. => true | _ => false) then
    let deadline := if stable then some (time + delay) else none
    { ex with send := send, deadline := deadline }

  else if stable && ex.deadline.isSome && !retiring then
    { ex with send := send }
  else if send.isSome then
    let deadline' :=
      if deadline.isSome = true ∧ time ≤ deadline.get! + 1 ∧
          deadline.get! ≤ time + delay ∧
          (ex.deadline.isSome = true → deadline.get! ≤ ex.deadline.get!) then
        deadline
      else none
    { ex with send := send, deadline := deadline' }
  else
    ex

noncomputable def nextBaseHelper (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (priv : PrivateCall Private)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest ctx _ =>
    ifHonest st.nodes dest (fun _ =>
      let nodes := nextNodes crypto codec priv st tr
      let leader := AbstractPreprepare.leader st
      let leaderhonest := decide (∃ n, HonestNode st.nodes leader n)
      let retiring := decide (Retiring st.time tr)
      { nextExtra st.extra st.stable st.time st.delay
          (decide (InterruptTransitionOk leader leaderhonest st.extra tr))
          (decide (AllDelivered nodes)) tr.abs.deadline ctx.interrupt retiring
          (retiring && decide (dest = leader)) with
        priv := tr.abs.priv }) st.extra

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  nextBaseHelper crypto codec pcall st tr

def FairHelper (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (priv : PrivateCall Private) (task : Task)
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  ((∃ node, HonestNode st.nodes task.dest node ∧
      node.recv.isNone = true ∧ node.retired = false) ∧
    LeaderOk st ∧
    st.extra.send.isSome = true ∧
    st.extra.deadline.isSome = true ∧

    (match tr.base with
      | .local_ dest ctx _ =>
        (∃ n, HonestNode st.nodes dest n) → ¬ ctx.retire () = true
      | .global _ => True))
  →

  match tr.base with
  | .local_ dest ctx _ =>
    dest = task.dest ∧
    ∀ node, HonestNode st.nodes task.dest node →
      AcceptMessage codec ctx.unseal_ priv st.extra true node dest evt
  | .global _ => False

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  FairHelper crypto codec pcall task st tr

def NowSendableMessageOkAt (priv : PrivateCall Private)
    (codec : Codec.Bytes Message) (ex : ExtraState Private)
    (nodes : List (Option Node)) (leader : NodeID) (id : NodeID) (evt : Event)
    (nowSendableMessage : Option (ViewValue × Option ValueCertificate ×
        ViewProof)) (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  let leaderok := decide (∃ n, HonestNode nodes leader n ∧ n.retired = false)
  (nowSendableMessage.isSome = true ↔
    ∃ node, HonestNode nodes id node ∧
      AcceptMessage codec unseal_ priv ex leaderok node id evt) ∧
  (nowSendableMessage.isSome = true →
    let rmsg := match evt with | .message msg _ =>
                                (priv.decode msg).get! | _ => default
    nowSendableMessage.get! = ((unseal_ rmsg ()).get!.1,
                                (unseal_ rmsg ()).get!.2, rmsg))

def NowSendableMessageOk (priv : PrivateCall Private)
    (codec : Codec.Bytes Message) (ex : ExtraState Private)
    (nodes : List (Option Node)) (leader : NodeID) (id : NodeID) (evt : Event)
    (nowSendableMessage : PreprepareAPI.UnsealQ → RuntimeLibrary.FutureOption
      (ViewValue × Option ValueCertificate × ViewProof)) : Prop :=
  ∀ unseal_, NowSendableMessageOkAt priv codec ex nodes leader id evt
    (nowSendableMessage unseal_ ()) unseal_

def CurrentLeaderOk (st : State Private) (currentLeader : NodeID) : Prop :=
  leader st = currentLeader

def UnsealEquivalence (unseal_ unseal' : PreprepareAPI.UnsealQ) : Prop :=
  ∀ pay, unseal_ pay () = unseal' pay ()

def AcceptEquivalence
    (accept : PreprepareAPI.UnsealQ → Private → NodeID → Event → Prop) : Prop :=
  ∀ unseal_ unseal' priv id evt, UnsealEquivalence unseal_ unseal' →
    (accept unseal_ priv id evt ↔ accept unseal' priv id evt)

def QueryValidHelper
    (codec : Codec.Bytes Message) (priv : PrivateCall Private)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : PreprepareAPI.Query) : Prop :=

  NowSendableMessageOk priv codec st.extra st.nodes
      (AbstractPreprepare.leader st) id evt query.nowSendableMessage ∧
  CurrentLeaderOk st (query.currentLeader ()) ∧
  AcceptEquivalence priv.Accept

def QueryValid (pcall : PrivateCall Private) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : PreprepareAPI.Query) : Prop :=
  QueryValidHelper codec pcall st id evt query

def QueryEquivalence (qy qy' : PreprepareAPI.Query) : Prop :=
  (∀ unseal_ unseal', UnsealEquivalence unseal_ unseal' →
    qy.nowSendableMessage unseal_ () = qy'.nowSendableMessage unseal' ()) ∧
  qy.currentLeader () = qy'.currentLeader ()

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Eqvqy := QueryEquivalence,
      Init := fun _ _ => Init,
      Tickp := TickOk,
      Qyp := fun _ codec pcall0 => QueryValid (pcall0 codec) codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

abbrev Route (Private Params CNode Message Nonce Prefix : Type) :=
  ProofBuilder.Route Params CNode (ExtraState Private)
    (ExtraTransition Private) Node Message
    PreprepareAPI.Context Nonce Task Prefix

def ContextStep (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    ∀ node : Node, HonestNode st.nodes dest node → RetireOk node tr ∧
      ValidContextHelper st.extra.send ctx.unseal_
  | .global _ => True

def contextStep : (sig (Codec.Bytes Message → PrivateCall Private) Private
      Message).ContextStep Nonce :=
  some fun _ _ _ => ContextStep

def Reachable
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (priv : Codec.Bytes Message → PrivateCall Private)
    (params : List (Option PreprepareAPI.Parameters))
    (rte : Route Private PreprepareAPI.Parameters CNode Message Nonce Prefix)
    (prog : NetworkAbstraction.Program PreprepareAPI.Parameters CNode Message
      PreprepareAPI.Context)
    (iface : ProofBuilder.Interface CNode Message PreprepareAPI.Query) : Prop :=
  ProofBuilder.ReducedConditions crypto addr codec params rte prog iface spec priv
    contextStep

noncomputable def proofSpec : ProofBuilder.Spec
      (sig (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractPreprepare
