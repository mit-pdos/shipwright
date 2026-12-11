import FrameworkTest.ServiceAPI
import Framework.Link.Abstract

open Runtime (NodeID Event Signature)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractService

structure Parameters (Machine : Type) where
  size : NodeID
  capacity : ServiceAPI.SeqNum
  allotment : ServiceAPI.SeqNum
  period : ServiceAPI.SeqNum
  window : ServiceAPI.SeqNum
  init : Machine

structure Key where
  src : NodeID
  cnt : ServiceAPI.Counter

structure Logged (Machine Result : Type) where
  mach : Machine
  done : List (List Result)

structure ExtraState (Private Machine Operation Result : Type) where
  params : Parameters Machine
  priv : Private

  lmach : Logged Machine Result

structure Node (Operation : Type) where
  issued : List Operation
  notified : ServiceAPI.Counter

abbrev State (Private Machine Operation Result : Type) :=
  ProofBuilder.AbstractState (ExtraState Private Machine Operation Result)
    (Node Operation)

def InitNodes {Operation : Type} (nodes : List (Option (Node Operation))) :
    Prop :=
  ∀ id : Nat, ∀ h : id < nodes.length ∧ nodes[id]!.isSome = true,
    ((nodes[id]!.get h.2).issued = []) ∧
    ((nodes[id]!.get h.2).notified = 0)

def Init {Private Machine Operation Result : Type}
    (params : List (Option (ServiceAPI.Parameters Machine)))
    (st : State Private Machine Operation Result) : Prop :=
  st.extra.lmach.mach = st.extra.params.init ∧
  st.extra.lmach.done = Dafny.Seq.gen st.extra.params.size (fun _ => []) ∧
  InitNodes st.nodes

structure ExtraTransition (Private Operation : Type) where
  priv : Private
  ops : List (NodeID × Operation)

abbrev Transition (Private Operation Nonce : Type) :=
  AbstractNetwork.Transition (ServiceAPI.Context Operation) Nonce
    (ExtraTransition Private Operation)

structure Task (Operation : Type) where
  notifyF ::
  key : Key

structure PrivateCall (Private Operation Result : Type) where
  notify : Private → NodeID → Runtime.Message → List Signature →
    ServiceAPI.Counter

def execAll {Private Machine Operation Result : Type}
    (update : ServiceAPI.Update Machine Operation Result)
    (st : State Private Machine Operation Result)
    (ops : List (NodeID × Operation)) (lmach : Logged Machine Result)
    (ok : Bool) : Logged Machine Result × Bool :=
  if h0 : ops.length = 0 then
    (lmach, ok)
  else if !ok then
    (lmach, ok)
  else
    let (src, op) := ops[0]'(by omega)
    if src < st.nodes.length ∧ src < lmach.done.length then
      let cnt := (lmach.done[src]!).length
      match st.nodes[src]! with
      | some node =>
        if hc : cnt < node.issued.length then
          let op := node.issued[cnt]'hc
          let req : ServiceAPI.Request Operation :=
              { src := src, op := op, cnt := cnt }
          let (mach, result) := update lmach.mach req
          let done := lmach.done.set src (lmach.done[src]! ++ [result])
          let lmach : Logged Machine Result := { mach := mach, done := done }
          execAll update st (ops.drop 1) lmach ok
        else
          (lmach, false)
      | none =>
        let req : ServiceAPI.Request Operation :=
            { src := src, op := op, cnt := cnt }
        let (mach, result) := update lmach.mach req
        let done := lmach.done.set src (lmach.done[src]! ++ [result])
        let lmach : Logged Machine Result := { mach := mach, done := done }
        execAll update st (ops.drop 1) lmach ok
    else
      (lmach, false)
termination_by ops.length
decreasing_by all_goals (simp only [List.length_drop]; omega)

def nextBase {Private Machine Operation Result Nonce : Type}
    (update : ServiceAPI.Update Machine Operation Result)
    (pcall : PrivateCall Private Operation Result)
    (st : State Private Machine Operation Result)
    (tr : Transition Private Operation Nonce) :
    ExtraState Private Machine Operation Result :=
  match tr.base with
  | .global _ => { st.extra with priv := tr.abs.priv }
  | .local_ _ _ _ =>
    let (lmach, ok) := execAll update st tr.abs.ops st.extra.lmach true
    if ok then
      { st.extra with priv := tr.abs.priv, lmach := lmach }
    else
      { st.extra with priv := tr.abs.priv }

def nextNode {Private Machine Operation Result Nonce : Type}
    (pcall : PrivateCall Private Operation Result) (crypto : Cryptosystem Nonce)
    (st : State Private Machine Operation Result)
    (tr : Transition Private Operation Nonce) (id : NodeID)
    (node : Node Operation) : Node Operation :=
  match tr.base with
  | .global _ => node
  | .local_ dest ctx l =>
    if ¬ dest = id then
      node
    else
      match l with
      | .interrupt =>
        let op := ctx.issue ()
        match op with
        | some v => { node with issued := node.issued ++ [v] }
        | none => node
      | .message _ _ _ _ =>
        let evt := EnumeratedNetwork.transitionEvent crypto tr.base
        match evt with
        | .message msg sigs =>
          let delta := pcall.notify st.extra.priv id msg sigs
          let cnt' := node.notified + delta
          if cnt' ≤ node.issued.length ∧ id < st.extra.lmach.done.length ∧
              cnt' ≤ (st.extra.lmach.done[id]!).length then
            { node with notified := cnt' }
          else
            node
        | _ => node
      | .timeout _ => node

def ServiceConfigured {Machine : Type} (params : Parameters Machine) : Prop :=
  params.capacity > 0 ∧
  params.allotment > 0 ∧
  params.allotment * params.size < params.capacity ∧
  0 < params.period ∧
  params.period < params.window

def FairNotifyHelper {Private Machine Operation Result Nonce : Type}
    (crypto : Cryptosystem Nonce) (pcall : PrivateCall Private Operation Result)
    (st : State Private Machine Operation Result)
    (tr : Transition Private Operation Nonce) (src : NodeID)
    (cnt : ServiceAPI.Counter) : Prop :=
  ∀ h : src < st.nodes.length ∧ st.nodes[src]!.isSome = true,
    (st.nodes[src]!.get h.2).notified ≤ cnt ∧
    cnt < (st.nodes[src]!.get h.2).issued.length ∧
    ServiceConfigured st.extra.params ∧
    st.stable = true
    →
    match tr.base with
    | .local_ dest _ (.message _ _ _ _) =>
      dest = src ∧
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      match evt with
      | .message msg sigs =>
        let delta := pcall.notify st.extra.priv src msg sigs
        let cnt' := (st.nodes[src]!.get h.2).notified + delta
        cnt < cnt' ∧
        cnt' ≤ (st.nodes[src]!.get h.2).issued.length ∧
        src < st.extra.lmach.done.length ∧
        cnt' ≤ (st.extra.lmach.done[src]!).length
      | _ => False
    | _ => False

def Fair {Private Machine Operation Result Nonce : Type}
    (pcall : PrivateCall Private Operation Result)
    (crypto : Cryptosystem Nonce) (task : Task Operation)
    (st : State Private Machine Operation Result)
    (tr : Transition Private Operation Nonce) : Prop :=
  FairNotifyHelper crypto pcall st tr task.key.src task.key.cnt

def notifications {Private Machine Operation Result : Type}
    (pcall : PrivateCall Private Operation Result)
    (st : State Private Machine Operation Result) (id : NodeID)
    (evt : Event) (node : Node Operation) : List Result :=
  match evt with
  | .message msg sigs =>
    let delta := pcall.notify st.extra.priv id msg sigs
    let cnt' := node.notified + delta
    if h : cnt' ≤ node.issued.length ∧ id < st.extra.lmach.done.length ∧
        cnt' ≤ (st.extra.lmach.done[id]!).length then
      Dafny.Seq.gen delta (fun i : Fin delta =>
        (st.extra.lmach.done[id]!)[node.notified + i.val]'(by
          have h3 : (node.notified : Nat) + (delta : Nat) ≤
              (st.extra.lmach.done[id]!).length := h.2.2
          have h4 : (i : Nat) < (delta : Nat) := i.isLt
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h4 _) h3))
    else
      []
  | _ => []

def QueryValidHelper {Private Machine Operation Result : Type}
    (pcall : PrivateCall Private Operation Result)
    (st : State Private Machine Operation Result) (id : NodeID)
    (evt : Event) (query : ServiceAPI.Query Operation Result)
    (node : Node Operation) : Prop :=
  (query.unused () = node.issued.length) ∧
  (query.notifications () = notifications pcall st id evt node)

def QueryValid {Private Machine Operation Result : Type}
    (pcall : PrivateCall Private Operation Result)
    (st : State Private Machine Operation Result) (id : NodeID)
    (evt : Event) (query : ServiceAPI.Query Operation Result) : Prop :=
  if h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true then
    QueryValidHelper pcall st id evt query (st.nodes[id]!.get h.2)
  else
    True

abbrev sig (PC Private Machine Operation Result M : Type) :
    ProofBuilder.Sig (ServiceAPI.Parameters Machine) PC M :=
  .mk (ExtraState Private Machine Operation Result)
    (ExtraTransition Private Operation)
    (Node Operation) (ServiceAPI.Context Operation)
      (ServiceAPI.Query Operation Result)
    (Task Operation)

abbrev Vertex (PC Private Machine Operation Result Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Machine Operation Result Message) Nonce

noncomputable def spec {Private Machine Operation Result Message Nonce : Type}
    (update : ServiceAPI.Update Machine Operation Result) :
    Vertex (Codec.Bytes Message → PrivateCall Private Operation Result) Private
      Machine Operation Result Message Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ params => Init params,
      Qyp := fun _ codec pcall0 => QueryValid (pcall0 codec),
      extra' := fun _ codec pcall0 => nextBase update (pcall0 codec),
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto }

noncomputable def specAt {Private Machine Operation Result Message Nonce : Type}
    (update : ServiceAPI.Update Machine Operation Result) :
    Vertex (Codec.Bytes Message → PrivateCall Private Operation Result) Private
      Machine Operation Result Message Nonce :=
  spec update

def ParamInit {Machine : Type} (params0 : ServiceAPI.Parameters Machine)
    (params1 : ServiceAPI.Parameters Machine) : Prop :=
  params0.leader = params1.leader ∧
  params0.cduration = params1.cduration ∧
  params0.vduration = params1.vduration ∧
  params0.capacity = params1.capacity ∧
  params0.allotment = params1.allotment ∧
  params0.period = params1.period ∧
  params0.window = params1.window ∧
  params0.init = params1.init

def ParamsInit {Machine : Type}
    (params : List (Option (ServiceAPI.Parameters Machine)))
    (pp : ServiceAPI.Parameters Machine) : Prop :=
  ∀ id : Nat, ∀ h : id < params.length ∧ params[id]!.isSome = true,
    ParamInit (params[id]!.get h.2) pp ∧
    (params[id]!.get h.2).size = params.length ∧
    (params[id]!.get h.2).id = id

def honestParams {Machine : Type}
    (params : List (Option (ServiceAPI.Parameters Machine))) : Partition.T :=
  Dafny.Seq.gen params.length (fun i : Fin params.length => params[i].isSome)

def ParamsOk {Machine : Type}
    (params : List (Option (ServiceAPI.Parameters Machine))) : Prop :=
  let honest := honestParams params
  (∃ id : Nat, ∃ h : id < params.length ∧ params[id]!.isSome = true,
    ParamsInit params (params[id]!.get h.2)) ∧
  Quorum.supermajority honest.length (Partition.count honest) = true

end AbstractService
