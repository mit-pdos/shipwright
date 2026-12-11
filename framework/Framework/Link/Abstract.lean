import Framework.Netaux.NetworkAbstraction
import Framework.Netaux.KeyedAbstractNetwork
import Framework.Pbftaux.Spec.Equivalence
import Framework.Link.Params

open Runtime (NodeID Time Event)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace ProofBuilder

structure AbstractState (Extra Node : Type) where
  stable : Bool
  delay : Time
  time : Time
  extra : Extra
  nodes : List (Option Node)

abbrev State (CNode Extra Node : Type) :=
    AbstractNetwork.State CNode (AbstractState Extra Node)

abbrev honestNodes {T : Type} (nodes : List (Option T)) : List Bool :=
  EnumeratedNetwork.honestNodes nodes

abbrev Interface (CNode Message Query : Type) :=
  ProgramQuery.Interface CNode Message LazySignature Query

def CrossInvarAt {CNode Extra Node Message Nonce Query : Type}
    (crypto : Cryptosystem Nonce)
    (tickOk : AbstractState Extra Node → Prop) (qok : AbstractState Extra Node →
      NodeID → Event → Query → Prop)
    (iface : Interface CNode Message Query) (codec : Codec.Bytes Message)
    (st : EnumeratedNetwork.State CNode) (ast : AbstractState Extra Node) : Prop :=
  st.nodes.length = ast.nodes.length ∧
  honestNodes st.nodes = honestNodes ast.nodes ∧
  st.sched.stable = ast.stable ∧
  st.sched.delay = ast.delay ∧
  st.sched.time = ast.time ∧
  (EnumeratedNetwork.TickOk st.sched st.nodes.length → tickOk ast) ∧
  AbstractNetwork.InterfaceOk iface crypto codec qok st ast

def CrossInvar {CNode Extra Node Message Nonce Query : Type}
    (crypto : Cryptosystem Nonce)
    (tickOk : AbstractState Extra Node → Prop) (qok : AbstractState Extra Node →
      NodeID → Event → Query → Prop) (iface : Interface CNode Message Query)
    (codec : Codec.Bytes Message) (st : EnumeratedNetwork.State CNode)
    (ast : AbstractState Extra Node) : Prop :=
  CrossInvarAt crypto tickOk qok iface codec st ast

def KeyedCrossInvarAt {CNode Extra Node Message Nonce Query : Type}
    (crypto : Network.Cryptosystem Nonce)
    (tickOk : AbstractState Extra Node → Prop) (qok : AbstractState Extra Node →
      NodeID → Event → Query → Prop)
    (iface : Interface CNode Message Query) (codec : Codec.Bytes Message)
    (st : Network.State CNode) (ast : AbstractState Extra Node) : Prop :=
  crypto.directory.size = ast.nodes.length ∧
  honestNodes (crypto.directory.ranked.map st.nodes) = honestNodes ast.nodes ∧
  st.sched.stable = ast.stable ∧
  st.sched.delay = ast.delay ∧
  st.sched.time = ast.time ∧
  (Network.TickOk st.sched crypto.directory → tickOk ast) ∧
  KeyedAbstractNetwork.InterfaceOk iface crypto codec qok st ast

def KeyedCrossInvar {CNode Extra Node Message Nonce Query : Type}
    (crypto : Network.Cryptosystem Nonce)
    (tickOk : AbstractState Extra Node → Prop) (qok : AbstractState Extra Node →
      NodeID → Event → Query → Prop) (iface : Interface CNode Message Query)
    (codec : Codec.Bytes Message) (st : Network.State CNode)
    (ast : AbstractState Extra Node) : Prop :=
  KeyedCrossInvarAt crypto tickOk qok iface codec st ast

abbrev Transition (Context Nonce ExtraTransition : Type) :=
  AbstractNetwork.Transition Context Nonce ExtraTransition

inductive AbstractTask (Task : Type) where
  | stabilizeF
  | tickF
  | extraF (task : Task)
  deriving DecidableEq

abbrev AbstractSpec
    (ExtraState ExtraTransition Node Message Context Nonce Task : Type) :=
  Codec.Bytes Message → SimpleSpec.T (AbstractState ExtraState Node)
    (Transition Context Nonce ExtraTransition) (AbstractTask Task)

abbrev Refinement
    (CNode ExtraState ExtraTransition Node Message Context Nonce Task
    Prefix : Type) :=
  NetworkAbstraction.AbstractRefinement CNode Message Context Nonce
    (AbstractState ExtraState Node)
    ExtraTransition
    (AbstractTask Task)
    Prefix

def Init {ExtraState Node Message : Type} (codec : Codec.Bytes Message)
    (init : AbstractState ExtraState Node → Prop)
    (st : AbstractState ExtraState Node) : Prop :=
  st.time = 0 ∧
  init st

def nextNodes {ExtraState ExtraTransition Node Context Nonce : Type}
    (nextNode : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition →
        NodeID → Node → Node) (st : AbstractState ExtraState Node)
    (tr : AbstractNetwork.Transition Context Nonce ExtraTransition) :
    List (Option Node) :=
  Dafny.Seq.gen st.nodes.length (fun id : Fin st.nodes.length =>
    match st.nodes[id] with
    | some n => some (nextNode st tr id.val n)
    | none => none)

noncomputable def next {ExtraState ExtraTransition Node Context Nonce : Type}
    (tickOk : AbstractState ExtraState Node → Prop)
    (nextExtra : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → ExtraState)
    (nextNode : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition →
        NodeID → Node → Node) (st : AbstractState ExtraState Node)
    (tr : AbstractNetwork.Transition Context Nonce ExtraTransition) :
    AbstractState ExtraState Node :=
  let extra := nextExtra st tr
  if (match tr.base with | .global .tick => true | _ => false) = true ∧
      ¬ tickOk st then
    st
  else
    let inter := { st with extra := extra }
    match tr.base with
    | .global g =>
      match g with
      | .stabilize => { inter with stable := true }
      | .tick => { inter with time := st.time + 1 }
      | .noop =>
        st
    | .local_ _ _ _ =>
      let nodes := nextNodes nextNode st tr
      { inter with nodes := nodes }

def Fair {ExtraState ExtraTransition Node Context Nonce Task : Type}
    (tickOk : AbstractState ExtraState Node → Prop)
    (fair : Task → AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → Prop)
    (task : AbstractTask Task) (st : AbstractState ExtraState Node)
    (tr : AbstractNetwork.Transition Context Nonce ExtraTransition) : Prop :=
  match task with
  | .stabilizeF =>
    (match tr.base with | .global .stabilize => True | _ => False)
  | .tickF =>
    (match tr.base with | .global .tick => True | _ => False) ∧
    tickOk st
  | .extraF t => fair t st tr

noncomputable def abstractSpec
    {ExtraState ExtraTransition Node Message Context Nonce Task : Type}
    (tickOk : AbstractState ExtraState Node → Prop)
    (init : AbstractState ExtraState Node → Prop)
    (nextExtra : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → ExtraState)
    (nextNode : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition →
        NodeID → Node → Node) (fair : Task → AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → Prop) :
    AbstractSpec ExtraState ExtraTransition Node Message Context Nonce Task :=
  fun (codec : Codec.Bytes Message) =>
    { Init := Init codec init, next := next tickOk nextExtra nextNode,
      Fair := Fair tickOk fair }

abbrev AbstractRefinementT
    (CNode ExtraState ExtraTransition Node Context Nonce Task Prefix : Type) :=
  SimpleInductive.Refinement (EnumeratedNetwork.State CNode)
    (EnumeratedNetwork.Transition Context Nonce)
    EnumeratedNetwork.Task
    (AbstractState ExtraState Node)
    ExtraTransition
    (AbstractTask Task)
    Prefix

def interpretNodes {Parameters CNode Node Message : Type}
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node) (codec : Codec.Bytes Message)
    (params : List (Option Parameters)) (st : EnumeratedNetwork.State CNode) :
    List (Option Node) :=
  Dafny.Seq.gen st.nodes.length (fun i : Fin st.nodes.length =>
    match st.nodes[i] with
    | none => none
    | some n => some (refn codec params st i.val n))

def interpretStateExtra {Parameters CNode ExtraState Node Message : Type}
    (codec : Codec.Bytes Message) (params : List (Option Parameters))
    (refst : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node) (st : EnumeratedNetwork.State CNode) :
    AbstractState ExtraState Node :=
  { stable := st.sched.stable,
    delay := st.sched.delay,
    time := st.sched.time,
    extra := refst codec params st,
    nodes := interpretNodes refn codec params st }

def measure_ {Parameters CNode Message Nonce Task Prefix : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (params : List (Option Parameters)) (any : Prefix)
    (measure : Cryptosystem Nonce → Codec.Bytes Message →
      List (Option Parameters) → Task →
      EnumeratedNetwork.State CNode → Prefix × EnumeratedNetwork.Task) (atask : AbstractTask Task)
    (st : EnumeratedNetwork.State CNode) : Prefix × EnumeratedNetwork.Task :=
  match atask with
  | .stabilizeF => (any, EnumeratedNetwork.Task.stabilizeF)
  | .tickF => (any, EnumeratedNetwork.Task.tickF)
  | .extraF task => measure crypto codec params task st

def interpretState {Parameters CNode ExtraState Node Message : Type}
    (codec : Codec.Bytes Message) (params : List (Option Parameters))
    (refst : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node)
    (st : EnumeratedNetwork.State CNode) : AbstractState ExtraState Node :=
  interpretStateExtra codec params refst refn st

def abstractRefinement
    {Parameters CNode ExtraState ExtraTransition Node Message Context Nonce
        Task Prefix : Type}
    (crypto : Cryptosystem Nonce) (params : List (Option Parameters))
    (less : Order.T Prefix)
    (refst : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node)
    (reftr : Codec.Bytes Message → EnumeratedNetwork.State CNode →
      EnumeratedNetwork.Transition Context Nonce → ExtraTransition)
    (measure : Cryptosystem Nonce → Codec.Bytes Message →
      List (Option Parameters) → Task →
      EnumeratedNetwork.State CNode → Prefix × EnumeratedNetwork.Task) (any : Prefix)
    (invar : Codec.Bytes Message → EnumeratedNetwork.State CNode → Prop)
    (codec : Codec.Bytes Message) :
    AbstractRefinementT CNode ExtraState ExtraTransition Node Context
      Nonce Task Prefix :=
  { Less := less,
    st := interpretState codec params refst refn,
    tr := reftr codec,
    measure := measure_ crypto codec params any measure,
    Invar := invar codec }

def ReducedConditionsStateAt
    {Parameters CNode ExtraState Node Message Context : Type}
    (codec : Codec.Bytes Message) (params : List (Option Parameters))
    (refst : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node)
    (invar : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → Prop)
    (prog : NetworkAbstraction.Program Parameters CNode Message Context)
    (tickOk : AbstractState ExtraState Node → Prop)
    (init : AbstractState ExtraState Node → Prop)
    (st : EnumeratedNetwork.State CNode) : Prop :=
  let ast := interpretStateExtra codec params refst refn st
  (invar codec params st ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length →
      tickOk ast) ∧
  (EnumeratedNetwork.Init prog.init params st → invar codec params st ∧ init ast)

def ReducedConditionsState
    {Parameters CNode ExtraState Node Message Context : Type}
    (codec : Codec.Bytes Message) (params : List (Option Parameters))
    (refst : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node)
    (invar : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → Prop)
    (prog : NetworkAbstraction.Program Parameters CNode Message Context)
    (tickOk : AbstractState ExtraState Node → Prop)
    (init : AbstractState ExtraState Node → Prop) : Prop :=
  ∀ st, ReducedConditionsStateAt codec params refst refn invar
    prog tickOk init st

def ReducedConditionsStateNodeAt
    {Parameters CNode ExtraState Node Message Context Nonce Query : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (params : List (Option Parameters))
    (refst : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node)
    (prog : NetworkAbstraction.Program Parameters CNode Message Context)
    (qok : AbstractState ExtraState Node → NodeID → Event → Query → Prop)
    (iface : Interface CNode Message Query) (st : EnumeratedNetwork.State CNode)
    (id : NodeID) (evt : Event) : Prop :=
  let honest := EnumeratedNetwork.honestNodes st.nodes
  ∀ h : (EnumeratedNetwork.Init prog.init params st ∧ id < st.nodes.length ∧
    st.nodes[id]!.isSome = true),
    let time := if id ∈ st.sched.donet then st.sched.donet.get! id else 0
    let sys := EnumeratedNetwork.procedures crypto honest st.sched.signed time
    let csys : ProgramQuery.Cryptography LazySignature :=
      { sign := sys.sign, verify := sys.verify, hash := sys.hash }
    let input : ProgramQuery.Input LazySignature := { sys := csys, evt := evt }
    qok (interpretStateExtra codec params refst refn st) id evt
      (iface codec (st.nodes[id]!.get h.2.2) input)

def ReducedConditionsStateNode
    {Parameters CNode ExtraState Node Message Context Nonce Query : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (params : List (Option Parameters))
    (refst : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node)
    (prog : NetworkAbstraction.Program Parameters CNode Message Context)
    (qok : AbstractState ExtraState Node → NodeID → Event → Query → Prop)
    (iface : Interface CNode Message Query) : Prop :=
  ∀ st, ∀ id : NodeID, ∀ evt,
    ReducedConditionsStateNodeAt crypto codec params refst refn prog qok
      iface st id evt

def ReducedConditionsTransitionAt
    {Parameters CNode ExtraState ExtraTransition Node Message
        Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option Parameters))
    (refst : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      List (Option Parameters) →
      EnumeratedNetwork.State CNode → EnumeratedNetwork.Transition Context Nonce → ExtraTransition)
    (invar : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → Prop)
    (prog : NetworkAbstraction.Program Parameters CNode Message Context)
    (tickOk : AbstractState ExtraState Node → Prop)
    (nextExtra : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → ExtraState)
    (nextNode : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition →
        NodeID → Node → Node) (cond : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → Prop)
    (st : EnumeratedNetwork.State CNode) (tr : EnumeratedNetwork.Transition Context Nonce) : Prop :=
  let ast := interpretStateExtra codec params refst refn st
  let ftr := NetworkAbstraction.filterTransition st tr
  let atr : AbstractNetwork.Transition Context Nonce ExtraTransition :=
    { base := ftr, abs := reftr crypto codec params st tr }
  let st' := EnumeratedNetwork.nextState crypto addr (prog.handle codec) st tr
  let ast' := interpretStateExtra codec params refst refn st'
  invar codec params st ∧ cond ast atr → invar codec params st' ∧
    (ast'.extra = (next tickOk nextExtra nextNode ast atr).extra) ∧
    (ast'.nodes = (next tickOk nextExtra nextNode ast atr).nodes)

def ReducedConditionsTransition
    {Parameters CNode ExtraState ExtraTransition Node Message
        Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option Parameters))
    (refst : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      List (Option Parameters) →
      EnumeratedNetwork.State CNode → EnumeratedNetwork.Transition Context Nonce → ExtraTransition)
    (invar : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → Prop)
    (prog : NetworkAbstraction.Program Parameters CNode Message Context)
    (tickOk : AbstractState ExtraState Node → Prop)
    (nextExtra : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → ExtraState)
    (nextNode : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition →
        NodeID → Node → Node) (cond : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → Prop) : Prop :=
  ∀ st tr, ReducedConditionsTransitionAt crypto addr codec params refst refn reftr
    invar prog tickOk nextExtra nextNode cond st tr

def ReducedConditionsTransitionNodeAt
    {Parameters CNode ExtraState ExtraTransition Node Message Context Nonce
        Query : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option Parameters))
    (refst : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      List (Option Parameters) →
      EnumeratedNetwork.State CNode → EnumeratedNetwork.Transition Context Nonce → ExtraTransition)
    (invar : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → Prop)
    (prog : NetworkAbstraction.Program Parameters CNode Message Context)
    (qok : AbstractState ExtraState Node → NodeID → Event → Query → Prop)
    (iface : Interface CNode Message Query)
    (cond : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → Prop)
    (st : EnumeratedNetwork.State CNode)
    (tr : EnumeratedNetwork.Transition Context Nonce) (id : NodeID)
    (evt : Event) : Prop :=
  let ast := interpretStateExtra codec params refst refn st
  let ftr := NetworkAbstraction.filterTransition st tr
  let atr : AbstractNetwork.Transition Context Nonce ExtraTransition :=
    { base := ftr, abs := reftr crypto codec params st tr }
  let st' := EnumeratedNetwork.nextState crypto addr (prog.handle codec) st tr
  let honest := EnumeratedNetwork.honestNodes st.nodes
  let time := if id ∈ st.sched.donet then st.sched.donet.get! id else 0
  let time' := if id ∈ st'.sched.donet then st'.sched.donet.get! id else 0
  let sys := EnumeratedNetwork.procedures crypto honest st.sched.signed time
  let sys' := EnumeratedNetwork.procedures crypto honest st'.sched.signed time'
  let csys : ProgramQuery.Cryptography LazySignature :=
    { sign := sys.sign, verify := sys.verify, hash := sys.hash }
  let csys' : ProgramQuery.Cryptography LazySignature :=
    { sign := sys.sign, verify := sys'.verify, hash := sys'.hash }
  let input : ProgramQuery.Input LazySignature := { sys := csys, evt := evt }
  let input' : ProgramQuery.Input LazySignature := { sys := csys', evt := evt }
  ∀ h : (invar codec params st ∧ id < st.nodes.length ∧
    st.nodes[id]!.isSome = true ∧ cond ast atr),
    qok (interpretStateExtra codec params refst refn st) id evt
      (iface codec (st.nodes[id]!.get h.2.2.1) input) →
    match st'.nodes[id]! with
    | some n' =>
      qok (interpretStateExtra codec params refst refn st') id evt
        (iface codec n' input')
    | none => False

def ReducedConditionsTransitionNode
    {Parameters CNode ExtraState ExtraTransition Node Message Context Nonce
        Query : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option Parameters))
    (refst : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      List (Option Parameters) →
      EnumeratedNetwork.State CNode → EnumeratedNetwork.Transition Context Nonce → ExtraTransition)
    (invar : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → Prop)
    (prog : NetworkAbstraction.Program Parameters CNode Message Context)
    (qok : AbstractState ExtraState Node → NodeID → Event → Query → Prop)
    (iface : Interface CNode Message Query)
    (cond : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → Prop) : Prop :=
  ∀ st tr id evt,
    ReducedConditionsTransitionNodeAt crypto addr codec params refst refn reftr invar
      prog qok iface cond st tr id evt

def ReducedConditionsTaskAt
    {Parameters CNode ExtraState ExtraTransition Node Message Context Nonce
        Task Prefix : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option Parameters)) (less : Order.T Prefix)
    (refst : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      List (Option Parameters) →
      EnumeratedNetwork.State CNode → EnumeratedNetwork.Transition Context Nonce → ExtraTransition)
    (measure : Cryptosystem Nonce → Codec.Bytes Message →
      List (Option Parameters) → Task →
      EnumeratedNetwork.State CNode → Prefix × EnumeratedNetwork.Task)
    (invar : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → Prop)
    (prog : NetworkAbstraction.Program Parameters CNode Message Context)
    (fair : Task → AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → Prop)
    (cond : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → Prop)
    (atask : Task) (st : EnumeratedNetwork.State CNode)
    (tr : EnumeratedNetwork.Transition Context Nonce) : Prop :=
  let st' := EnumeratedNetwork.nextState crypto addr (prog.handle codec) st tr
  let ast := interpretStateExtra codec params refst refn st
  let ftr := NetworkAbstraction.filterTransition st tr
  let atr : AbstractNetwork.Transition Context Nonce ExtraTransition :=
    { base := ftr, abs := reftr crypto codec params st tr }
  let (amu, ctask) := measure crypto codec params atask st
  let (amu', ctask') := measure crypto codec params atask st'
  invar codec params st ∧ cond ast atr → fair atask ast atr ∨ less amu' amu ∨
    (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask')

def ReducedConditionsTask
    {Parameters CNode ExtraState ExtraTransition Node Message Context Nonce
        Task Prefix : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option Parameters)) (less : Order.T Prefix)
    (refst : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      List (Option Parameters) →
      EnumeratedNetwork.State CNode → EnumeratedNetwork.Transition Context Nonce → ExtraTransition)
    (measure : Cryptosystem Nonce → Codec.Bytes Message →
      List (Option Parameters) → Task →
      EnumeratedNetwork.State CNode → Prefix × EnumeratedNetwork.Task)
    (invar : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → Prop)
    (prog : NetworkAbstraction.Program Parameters CNode Message Context)
    (fair : Task → AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → Prop)
    (cond : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → Prop) : Prop :=
  ∀ atask st tr, ReducedConditionsTaskAt crypto addr codec params less refst refn
    reftr measure invar prog fair cond atask st tr

structure Sig (Params PC M : Type) where
  ExtraState : Type
  ExtraTransition : Type
  Node : Type
  Context : Type
  Query : Type
  Task : Type
  [ctxNonempty : Nonempty Context]
  Pub : Type := by exact Unit
  toPublic : Params → Pub := by exact fun _ => ()
  paramsOf : ExtraState → Pub := by exact fun _ => ()

namespace Sig

variable {Params PC M : Type} (S : Sig Params PC M)

instance : Nonempty S.Context := S.ctxNonempty

noncomputable def ctx0 : S.Context :=
  Classical.choice S.ctxNonempty

abbrev State : Type :=
  AbstractState S.ExtraState S.Node

abbrev Transition (Nonce : Type) : Type :=
  AbstractNetwork.Transition S.Context Nonce S.ExtraTransition

abbrev InitP : Type :=
  PC → List (Option Params) → S.State → Prop

abbrev TickP : Type :=
  S.State → Prop

abbrev QueryP (Nonce : Type) : Type :=
  Cryptosystem Nonce → Codec.Bytes M → PC →
    S.State → NodeID → Event → S.Query → Prop

abbrev ExtraStep (Nonce : Type) : Type :=
  Cryptosystem Nonce → Codec.Bytes M → PC →
    S.State → S.Transition Nonce → S.ExtraState

abbrev NodeStep (Nonce : Type) : Type :=
  Cryptosystem Nonce → Codec.Bytes M → PC →
    S.State → S.Transition Nonce → NodeID → S.Node → S.Node

abbrev FairP (Nonce : Type) : Type :=
  Cryptosystem Nonce → Codec.Bytes M → PC →
    S.Task → S.State → S.Transition Nonce → Prop

abbrev ContextStepP (Nonce : Type) : Type :=
  Cryptosystem Nonce → Codec.Bytes M → PC → S.State → S.Transition Nonce → Prop

abbrev ContextStep (Nonce : Type) : Type :=
  Option (S.ContextStepP Nonce)

end Sig

def ContextStepAt {Params PC M : Type} {S : Sig Params PC M} {Nonce : Type}
    (cs : S.ContextStep Nonce) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (pcall : PC) :
    S.State → S.Transition Nonce → Prop :=
  match cs with
  | none => fun _ _ => True
  | some C => C crypto codec pcall

def PublicInit {PP PC M : Type} {S : Sig PP PC M} (params : List (Option PP))
    (init : S.State → Prop) (ast : S.State) : Prop :=
  Params.PublicAt S.toPublic (S.paramsOf ast.extra) params ∧ init ast

def InitAt {PP PC M : Type} {S : Sig PP PC M} (params : List (Option PP))
    (init : S.State → Prop) (ast : S.State) : Prop :=
  honestNodes ast.nodes = honestNodes params ∧ PublicInit params init ast

structure Behavior {Params PC M : Type} (S : Sig Params PC M) (Nonce : Type)
    where
  Init : S.InitP

  Tickp : S.TickP
  Qyp : S.QueryP Nonce

  extra' : S.ExtraStep Nonce
  node' : S.NodeStep Nonce

  Fair : S.FairP Nonce

structure Vertex {Params PC M : Type} (S : Sig Params PC M) (Nonce : Type)
    extends Behavior S Nonce where
  ctx0 : S.Context
  Eqvctx : S.Context → S.Context → Prop
  Eqvqy : S.Query → S.Query → Prop

structure Behavior.Builder {Params PC M : Type} (S : Sig Params PC M)
    (Nonce : Type) extends Behavior S Nonce where
  Init := fun _ _ _ => True
  Tickp := fun _ => True
  Qyp := fun _ _ _ _ _ _ _ => True
  extra' := fun _ _ _ st _ => st.extra
  node' := fun _ _ _ _ _ _ node => node
  Fair := fun _ _ _ _ _ _ => True

abbrev Behavior.build {Params PC M : Type} {S : Sig Params PC M} {Nonce : Type}
    (b : Behavior.Builder S Nonce) : Behavior S Nonce :=
  b.toBehavior

structure Vertex.Builder {Params PC M : Type} (S : Sig Params PC M)
    (Nonce : Type) extends Vertex S Nonce where
  ctx0 := S.ctx0
  Eqvctx := fun c c' => c = c'
  Eqvqy := fun q q' => q = q'
  Init := fun _ _ _ => True
  Tickp := fun _ => True
  Qyp := fun _ _ _ _ _ _ _ => True
  extra' := fun _ _ _ st _ => st.extra
  node' := fun _ _ _ _ _ _ node => node
  Fair := fun _ _ _ _ _ _ => True

abbrev Vertex.build {Params PC M : Type} {S : Sig Params PC M} {Nonce : Type}
    (b : Vertex.Builder S Nonce) : Vertex S Nonce :=
  b.toVertex

noncomputable abbrev Vertex.ofBehavior {Params PC M : Type} {S : Sig Params PC M}
    {Nonce : Type} (b : Behavior S Nonce) : Vertex S Nonce :=
  Vertex.build { toBehavior := b }

structure Route
    (Parameters CNode ExtraState ExtraTransition Node Message Context Nonce Task
        Prefix : Type) where
  pfx0 : Prefix
  Less : Order.T Prefix

  refst : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → ExtraState
  refn : Codec.Bytes Message → List (Option Parameters) → EnumeratedNetwork.State CNode →
    NodeID → CNode → Node
  reftr : Cryptosystem Nonce → Codec.Bytes Message → List (Option Parameters) →
    EnumeratedNetwork.State CNode → EnumeratedNetwork.Transition Context Nonce → ExtraTransition
  measure : Cryptosystem Nonce → Codec.Bytes Message →
    List (Option Parameters) → Task →
    EnumeratedNetwork.State CNode → Prefix × EnumeratedNetwork.Task
  Invar : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → Prop

structure AbstractEdge
    (ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2
    Node1 Node2 Message Query1 Context2 Nonce Task1 Task2 Prefix : Type) where
  pfx0 : Prefix
  Less : Order.T Prefix

  refst : Codec.Bytes Message → AbstractState ExtraState1 Node1 → ExtraState2
  refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2
  reftr : Cryptosystem Nonce → Codec.Bytes Message →
    AbstractState ExtraState1 Node1 →
    AbstractNetwork.Transition Context2 Nonce ExtraTransition1 → Option Query1 →
      ExtraTransition2
  measure : Codec.Bytes Message → Task2 → AbstractState ExtraState1 Node1 →
    Prefix × AbstractTask Task1
  Invar : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 → Prop

def signedFilter {M : Type} (codec : Codec.Bytes M)
    (signed : Finset EnumeratedNetwork.Envelope) : Finset EnumeratedNetwork.Envelope :=
  (signed.filter (fun env => (codec.dec env.msg).isSome = true)).image
    (fun env => ({ src := env.src, msg := env.msg } : EnumeratedNetwork.Envelope))

def ValidEncoding {M : Type} (codec : Codec.Bytes M) (data : EnumeratedNetwork.Message) :
    Prop :=
  ∃ msg, codec.enc msg = data

def TransmissionEncodingValidBuffer {M : Type} (codec : Codec.Bytes M)
    (buf : Buffer) : Prop :=
  ∀ tx ∈ buf, ValidEncoding codec tx.msg ∧
    ∀ i : Nat, ∀ h : i < tx.sigs.length, ValidEncoding codec tx.sigs[i]

def ProgramHandleValidAt {PP N C NN M Q : Type}
    (cprog : NetworkAbstraction.Program PP N M C)
    (iface : Interface N M Q) (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M) (eqvctx : C → C → Prop) (eqvqy : Q → Q → Prop)
    (node : N) (inputb : Runtime.Input Buffer C LazySignature)
    (ctx : C) (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time) : Prop :=
  let prog := ProgramCodec.program cprog codec

  let sys := EnumeratedNetwork.procedures crypto honest signed time
  let csys : ProgramQuery.Cryptography LazySignature :=
    { sign := sys.sign, verify := sys.verify, hash := sys.hash }
  let input := { inputb with sys := sys }
  let input0 := { input with env := ∅ }

  let sysv :=
      { sys with verify := EnumeratedNetwork.verifyKey crypto honest
                  (signedFilter codec signed) }
  let csysv : ProgramQuery.Cryptography LazySignature :=
    { sign := sysv.sign, verify := sysv.verify, hash := sysv.hash }
  let inputv := { input with sys := sysv }

  prog.handle node input =
      ((prog.handle node input0).1, input.env ∪ (prog.handle node input0).2) ∧
    TransmissionEncodingValidBuffer codec (prog.handle node input0).2 ∧
    (prog.handle node input = prog.handle node inputv) ∧
    (eqvctx input.ctx ctx → prog.handle node input = prog.handle node
        { input with ctx := ctx }) ∧

    (eqvqy (iface codec node { sys := csys, evt := input.evt })
      (iface codec node { sys := csysv, evt := input.evt }))

def ProgramHandleValid {PP N C NN M Q : Type}
    (prog : NetworkAbstraction.Program PP N M C) (iface : Interface N M Q)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M)
    (eqvctx : C → C → Prop) (eqvqy : Q → Q → Prop) : Prop :=
  ∀ node input ctx honest signed time,
    ProgramHandleValidAt prog iface crypto codec eqvctx eqvqy node input ctx
      honest signed time

def QueryValidCompatibleAt {ExtraState Query : Type}
    (eqvqy : Query → Query → Prop) (qyp : ExtraState → NodeID →
      Event → Query → Prop) (st : ExtraState) (id : NodeID)
    (evt : Event) (qy : Query) (qy' : Query) : Prop :=
  eqvqy qy qy' → (qyp st id evt qy ↔ qyp st id evt qy')

def QueryValidCompatible {ExtraState Query : Type}
    (eqvqy : Query → Query → Prop) (qyp : ExtraState → NodeID →
      Event → Query → Prop) : Prop :=
  ∀ st id evt qy qy', QueryValidCompatibleAt eqvqy qyp st id evt qy qy'

def ReducedConditions {Parameters CNode Message Nonce Prefix PC : Type}
    {S : Sig Parameters PC Message}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option Parameters))
    (rte : Route Parameters CNode S.ExtraState S.ExtraTransition S.Node Message
      S.Context Nonce S.Task Prefix)
    (prog : NetworkAbstraction.Program Parameters CNode Message S.Context)
    (iface : Interface CNode Message S.Query)
    (vx : Vertex S Nonce) (pcall : PC) (cs : S.ContextStep Nonce) : Prop :=
  let cond := ContextStepAt cs crypto codec pcall
  Order.WellFounded rte.Less ∧

  Equivalence_.Relation vx.Eqvqy ∧
  QueryValidCompatible vx.Eqvqy (vx.Qyp crypto codec pcall) ∧
  ProgramHandleValid prog iface crypto codec vx.Eqvctx vx.Eqvqy ∧

  ReducedConditionsState codec params rte.refst rte.refn rte.Invar prog vx.Tickp
    (PublicInit params (vx.Init pcall params)) ∧
  ReducedConditionsStateNode crypto codec params rte.refst rte.refn
      prog (vx.Qyp crypto codec pcall) iface ∧
  ReducedConditionsTransition crypto addr codec params rte.refst rte.refn
    rte.reftr rte.Invar prog vx.Tickp (vx.extra' crypto codec pcall)
      (vx.node' crypto codec pcall) cond ∧
  ReducedConditionsTransitionNode crypto addr codec params rte.refst rte.refn
    rte.reftr rte.Invar prog (vx.Qyp crypto codec pcall) iface cond ∧
  ReducedConditionsTask crypto addr codec params rte.Less rte.refst rte.refn
    rte.reftr rte.measure rte.Invar prog (vx.Fair crypto codec pcall) cond

def InvarCodec {Parameters CNode Message : Type}
    (params : List (Option Parameters))
    (invar : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → Prop) (codec : Codec.Bytes Message)
    (st : EnumeratedNetwork.State CNode) : Prop :=
  invar codec params st

def interpretTransitionCodec
    {Parameters CNode ExtraTransition Message Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (params : List (Option Parameters))
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      List (Option Parameters) →
      EnumeratedNetwork.State CNode → EnumeratedNetwork.Transition Context Nonce →
        ExtraTransition) (codec : Codec.Bytes Message)
    (st : EnumeratedNetwork.State CNode) (tr : EnumeratedNetwork.Transition Context Nonce) :
    ExtraTransition :=
  reftr crypto codec params st tr

def SoundnessConditions {Parameters CNode Message Nonce Prefix PC : Type}
    {S : Sig Parameters PC Message}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option Parameters))
    (rte : Route Parameters CNode S.ExtraState S.ExtraTransition S.Node Message
      S.Context Nonce S.Task Prefix)
    (prog : NetworkAbstraction.Program Parameters CNode Message S.Context)
    (iface : Interface CNode Message S.Query)
    (vx : Vertex S Nonce) (pcall : PC) (cs : S.ContextStep Nonce) : Prop :=
  let tickOk := vx.Tickp
  let qok := vx.Qyp crypto codec pcall
  let init := InitAt params (vx.Init pcall params)
  let nextExtra := vx.extra' crypto codec pcall
  let nextNode := vx.node' crypto codec pcall
  let fair := vx.Fair crypto codec pcall
  let less := rte.Less
  let refst := rte.refst
  let refn := rte.refn
  let reftr := rte.reftr
  let measure := rte.measure
  let any := rte.pfx0
  let invar := rte.Invar

  let ref := abstractRefinement crypto params less refst refn
    (interpretTransitionCodec crypto params reftr) measure any
      (InvarCodec params invar)
  let spec := abstractSpec tickOk init nextExtra nextNode fair

  NetworkAbstraction.SoundnessConditions crypto addr codec vx.Eqvctx params ref prog
    spec
    (CrossInvar crypto tickOk qok iface) (ContextStepAt cs crypto codec pcall)

def QueryEquivalenceAt {CNode Message Nonce Query : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (eqvi : Query → Query → Prop) (iface : Interface CNode Message Query)
    (node : CNode) (evt : Event) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time) : Prop :=
  let procs := EnumeratedNetwork.procedures crypto honest signed time
  let _sys : ProgramQuery.Cryptography LazySignature :=
    { sign := procs.sign, verify := procs.verify, hash := procs.hash }

  let sys1 := { procs with verify := EnumeratedNetwork.verifyKey crypto honest signed }
  let sys2 := { procs with
    verify := EnumeratedNetwork.verifyKey crypto honest
                 (NetworkAbstraction.signedFilter codec signed) }

  let csys1 : ProgramQuery.Cryptography LazySignature :=
    { sign := sys1.sign, verify := sys1.verify, hash := sys1.hash }
  let csys2 : ProgramQuery.Cryptography LazySignature :=
    { sign := sys2.sign, verify := sys2.verify, hash := sys2.hash }

  eqvi (iface codec node { sys := csys1, evt := evt })
      (iface codec node { sys := csys2, evt := evt })

def QueryEquivalence {CNode Message Nonce Query : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (eqvi : Query → Query → Prop)
    (iface : Interface CNode Message Query) : Prop :=
  ∀ node evt honest signed time,
    QueryEquivalenceAt crypto codec eqvi iface node evt honest signed time

def semiInterpretNodes {Message ExtraState1 Node1 Node2 : Type}
    (refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
        NodeID → Node1 → Node2)
    (codec : Codec.Bytes Message) (st : AbstractState ExtraState1 Node1) :
    List (Option Node2) :=
  Dafny.Seq.gen st.nodes.length (fun i : Fin st.nodes.length =>
    match st.nodes[i] with
    | some n => some (refn codec st i.val n)
    | none => none)

def semiInterpretStateExtra {ExtraState1 ExtraState2 Node1 Node2 Message : Type}
    (codec : Codec.Bytes Message)
    (refst : Codec.Bytes Message → AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
        NodeID → Node1 → Node2)
    (st : AbstractState ExtraState1 Node1) : AbstractState ExtraState2 Node2 :=
  { stable := st.stable,
    delay := st.delay,
    time := st.time,
    extra := refst codec st,
    nodes := semiInterpretNodes refn codec st }

def TransparentSemiReducedConditionsStateAt
    {Nonce ExtraState1 ExtraState2 Node1 Node2 Message : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (refst : Codec.Bytes Message → AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
        NodeID → Node1 → Node2)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 →
      Prop) (init1 : AbstractState ExtraState1 Node1 → Prop)
    (init2 : AbstractState ExtraState2 Node2 → Prop)
    (tickOk1 : AbstractState ExtraState1 Node1 → Prop)
    (tickOk2 : AbstractState ExtraState2 Node2 → Prop)
    (st : AbstractState ExtraState1 Node1) : Prop :=
  (init1 st → invar crypto codec st ∧
      init2 (semiInterpretStateExtra codec refst refn st)) ∧
  (invar crypto codec st ∧ tickOk1 st →
      tickOk2 (semiInterpretStateExtra codec refst refn st))

def TransparentSemiReducedConditionsState
    {Nonce ExtraState1 ExtraState2 Node1 Node2 Message : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (refst : Codec.Bytes Message → AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
        NodeID → Node1 → Node2)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 →
      Prop) (init1 : AbstractState ExtraState1 Node1 → Prop)
    (init2 : AbstractState ExtraState2 Node2 → Prop)
    (tickOk1 : AbstractState ExtraState1 Node1 → Prop)
    (tickOk2 : AbstractState ExtraState2 Node2 → Prop) : Prop :=
  ∀ st, TransparentSemiReducedConditionsStateAt crypto codec refst refn invar
    init1 init2 tickOk1 tickOk2 st

def wrapQueryTransition {M Context NN Context0 Query : Type}
    (fn : ProgramQuery.TransparentContext M Query Context Context0)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (qy : Query)
    (tr : EnumeratedNetwork.Transition Context0 NN) : EnumeratedNetwork.Transition Context NN :=
  match tr with
  | .global g => .global g
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr
    let ctx := fn codec evt qy trctx
    match l with
    | .interrupt => .local_ dest ctx .interrupt
    | .timeout time => .local_ dest ctx (.timeout time)
    | .message created src msg presigs =>
      .local_ dest ctx (.message created src msg presigs)

def restrictTransition {M Context NN Context0 Query : Type}
    (fn : ProgramQuery.TransparentContext M Query Context Context0)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : Context)
    (qy : Option Query) (tr : EnumeratedNetwork.Transition Context0 NN) :
    EnumeratedNetwork.Transition Context NN :=
  match tr with
  | .global g => .global g
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr
    let ctx := match qy with
      | some q => fn codec evt q trctx
      | none => ctx0
    .local_ dest ctx l

def QueryContextCompatibleAt {Message Context1 Context2 Query1 : Type}
    (codec : Codec.Bytes Message)
    (fn : ProgramQuery.TransparentContext Message Query1 Context1 Context2)
    (eqvi : Query1 → Query1 → Prop) (eqvc : Context1 → Context1 → Prop)
    (evt : Event) (ctx : Context2) (qy : Query1) (qy' : Query1) : Prop :=
  eqvi qy qy' → eqvc (fn codec evt qy ctx) (fn codec evt qy' ctx)

def QueryContextCompatible {Message Context1 Context2 Query1 : Type}
    (codec : Codec.Bytes Message)
    (fn : ProgramQuery.TransparentContext Message Query1 Context1 Context2)
    (eqvi : Query1 → Query1 → Prop)
    (eqvc : Context1 → Context1 → Prop) : Prop :=
  ∀ evt ctx qy qy', QueryContextCompatibleAt codec fn eqvi eqvc evt ctx qy qy'

def QueryEquivalencePreservedAt {Message Query1 Query2 : Type}
    (codec : Codec.Bytes Message) (eqvi1 : Query1 → Query1 → Prop)
    (eqvi2 : Query2 → Query2 → Prop)
    (iface2 : ProgramQuery.TransparentInterface Message Query1 Query2)
    (evt : Event) (qy : Query1) (qy' : Query1) : Prop :=
  eqvi1 qy qy' → eqvi2 (iface2 codec evt qy) (iface2 codec evt qy')

def QueryEquivalencePreserved {Message Query1 Query2 : Type}
    (codec : Codec.Bytes Message) (eqvi1 : Query1 → Query1 → Prop)
    (eqvi2 : Query2 → Query2 → Prop)
    (iface2 : ProgramQuery.TransparentInterface Message Query1 Query2) : Prop :=
  ∀ evt qy qy', QueryEquivalencePreservedAt codec eqvi1 eqvi2 iface2 evt qy qy'

def ContextEquivalencePreservedAt {Message Query Context1 Context2 : Type}
    (codec : Codec.Bytes Message)
    (fn : ProgramQuery.TransparentContext Message Query Context1 Context2)
    (eqvi1 : Query → Query → Prop) (eqv1 : Context1 → Context1 → Prop)
    (eqv2 : Context2 → Context2 → Prop) (evt : Event) (qy : Query)
    (ctx : Context2) (ctx' : Context2) : Prop :=
  eqvi1 qy qy ∧ eqv2 ctx ctx' →
    eqv1 (fn codec evt qy ctx) (fn codec evt qy ctx')

def ContextEquivalencePreserved {Message Query Context1 Context2 : Type}
    (codec : Codec.Bytes Message)
    (fn : ProgramQuery.TransparentContext Message Query Context1 Context2)
    (eqvi1 : Query → Query → Prop) (eqv1 : Context1 → Context1 → Prop)
    (eqv2 : Context2 → Context2 → Prop) : Prop :=
  ∀ evt qy ctx ctx', ContextEquivalencePreservedAt codec fn eqvi1 eqv1 eqv2
    evt qy ctx ctx'

def TransparentSemiReducedConditionsQueryAt
    {Nonce Message ExtraState1 ExtraState2 Node1 Node2 Query1 Query2 : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 →
      Prop) (qok1 : AbstractState ExtraState1 Node1 →
      NodeID → Event → Query1 → Prop) (qok2 : AbstractState ExtraState2 Node2 →
      NodeID → Event → Query2 → Prop)
    (refst : Codec.Bytes Message → AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
        NodeID → Node1 → Node2)
    (iface2 : ProgramQuery.TransparentInterface Message Query1 Query2)
    (st : AbstractState ExtraState1 Node1) (id : NodeID)
    (evt : Event) (qy : Query1) : Prop :=
  invar crypto codec st ∧
  qok1 st id evt qy → qok2 (semiInterpretStateExtra codec refst refn st) id evt
      (iface2 codec evt qy)

def TransparentSemiReducedConditionsQuery
    {Nonce Message ExtraState1 ExtraState2 Node1 Node2 Query1 Query2 : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 →
      Prop) (qok1 : AbstractState ExtraState1 Node1 →
      NodeID → Event → Query1 → Prop) (qok2 : AbstractState ExtraState2 Node2 →
      NodeID → Event → Query2 → Prop)
    (refst : Codec.Bytes Message → AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
        NodeID → Node1 → Node2)
    (iface2 : ProgramQuery.TransparentInterface Message Query1 Query2) : Prop :=
  ∀ st id evt qy,
    TransparentSemiReducedConditionsQueryAt crypto codec invar qok1 qok2 refst
      refn iface2 st id evt qy

def QueryValidity {Message ExtraState1 Node1 Context2 Nonce Query1 : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)

    (qok1 : AbstractState ExtraState1 Node1 → NodeID → Event → Query1 → Prop)

    (st : AbstractState ExtraState1 Node1)
    (tr : EnumeratedNetwork.Transition Context2 Nonce)
    (query : Option Query1) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr

  ((match tr with
    | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    | .global _ => False) ↔ query.isSome = true) ∧
  (∀ q, query = some q →
    match tr with
    | .local_ dest _ _ => qok1 st dest evt q
    | .global _ => False)

def TransparentSemiReducedConditionsTransitionNodeAt
    {Message ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2
      Node1 Node2 Context1
      Context2 Nonce Query1 : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : ProgramQuery.TransparentContext Message Query1 Context1 Context2)

    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 → Prop)

    (refst : Codec.Bytes Message → AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
        NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)

    (nextExtra1 : AbstractState ExtraState1 Node1 → AbstractNetwork.Transition
      Context1 Nonce ExtraTransition1 → ExtraState1)
    (nextExtra2 : AbstractState ExtraState2 Node2 → AbstractNetwork.Transition
      Context2 Nonce ExtraTransition2 → ExtraState2)

    (nextNode1 : AbstractState ExtraState1 Node1 → AbstractNetwork.Transition
      Context1 Nonce ExtraTransition1 → NodeID → Node1 → Node1)
    (nextNode2 : AbstractState ExtraState2 Node2 → AbstractNetwork.Transition
      Context2 Nonce ExtraTransition2 → NodeID → Node2 → Node2)

    (tickOk1 : AbstractState ExtraState1 Node1 → Prop)
    (qok1 : AbstractState ExtraState1 Node1 → NodeID → Event → Query1 → Prop)
    (cond2 : AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop)

    (st : AbstractState ExtraState1 Node1)
    (tr : AbstractNetwork.Transition Context2 Nonce ExtraTransition1)
    (query : Option Query1)
    (id : NodeID) : Prop :=
  let brtr := restrictTransition fn crypto codec ctx0 query tr.base
  let rtr : AbstractNetwork.Transition Context1 Nonce ExtraTransition1 :=
    { base := brtr, abs := tr.abs }

  let ast := semiInterpretStateExtra codec refst refn st
  let atr : AbstractNetwork.Transition Context2 Nonce ExtraTransition2 :=
    { base := tr.base, abs := reftr crypto codec st tr query }

  let st' := next tickOk1 nextExtra1 nextNode1 st rtr

  let _evt := EnumeratedNetwork.transitionEvent crypto tr.base

  ∀ h : (invar crypto codec st ∧
    QueryValidity crypto codec qok1 st tr.base query ∧
    id < st.nodes.length ∧
    st.nodes[id]!.isSome = true ∧
    cond2 ast atr),
    let n := st.nodes[id]!.get h.2.2.2.1
    match tr.base with
    | .global _ => refn codec st' id n = refn codec st id n
    | .local_ _ _ _ =>
      refn codec st' id (nextNode1 st rtr id n)
        = nextNode2 ast atr id (refn codec st id n)

def TransparentSemiReducedConditionsTransitionNode
    {Message ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2
      Node1 Node2 Context1
      Context2 Nonce Query1 : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : ProgramQuery.TransparentContext Message Query1 Context1 Context2)

    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 → Prop)

    (refst : Codec.Bytes Message → AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
        NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)

    (nextExtra1 : AbstractState ExtraState1 Node1 → AbstractNetwork.Transition
      Context1 Nonce ExtraTransition1 → ExtraState1)
    (nextExtra2 : AbstractState ExtraState2 Node2 → AbstractNetwork.Transition
      Context2 Nonce ExtraTransition2 → ExtraState2)

    (nextNode1 : AbstractState ExtraState1 Node1 → AbstractNetwork.Transition
      Context1 Nonce ExtraTransition1 → NodeID → Node1 → Node1)
    (nextNode2 : AbstractState ExtraState2 Node2 → AbstractNetwork.Transition
      Context2 Nonce ExtraTransition2 → NodeID → Node2 → Node2)

    (tickOk1 : AbstractState ExtraState1 Node1 → Prop)
    (qok1 : AbstractState ExtraState1 Node1 → NodeID → Event → Query1 → Prop)
    (cond2 : AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop) :
    Prop :=
  ∀ st tr query id,
    TransparentSemiReducedConditionsTransitionNodeAt crypto codec ctx0 fn invar
      refst refn reftr
      nextExtra1 nextExtra2 nextNode1 nextNode2 tickOk1 qok1 cond2 st tr query
      id

def TransparentSemiReducedConditionsTransitionTaskAt
    {Message ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2
      Node1 Node2 Context1 Context2 Nonce Query1 Task1 Task2 Prefix : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (ctx0 : Context1)

    (fn : ProgramQuery.TransparentContext Message Query1 Context1 Context2)

    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 → Prop)

    (less : Order.T Prefix)
    (refst : Codec.Bytes Message → AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
        NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (measure : Codec.Bytes Message → Task2 → AbstractState ExtraState1 Node1 →
      Prefix × AbstractTask Task1)

    (nextExtra1 : AbstractState ExtraState1 Node1 → AbstractNetwork.Transition
      Context1 Nonce ExtraTransition1 → ExtraState1)

    (nextNode1 : AbstractState ExtraState1 Node1 → AbstractNetwork.Transition
      Context1 Nonce ExtraTransition1 → NodeID → Node1 → Node1)

    (tickOk1 : AbstractState ExtraState1 Node1 → Prop)
    (qok1 : AbstractState ExtraState1 Node1 → NodeID → Event → Query1 → Prop)

    (fair1 : Task1 → AbstractState ExtraState1 Node1 →
        AbstractNetwork.Transition Context1 Nonce ExtraTransition1 →
      Prop)
    (fair2 : Task2 → AbstractState ExtraState2 Node2 →
        AbstractNetwork.Transition Context2 Nonce ExtraTransition2 →
      Prop)
    (cond2 : AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop)

    (atask : Task2)
    (st : AbstractState ExtraState1 Node1)
    (tr : AbstractNetwork.Transition Context2 Nonce ExtraTransition1)
    (query : Option Query1) : Prop :=
  let _evt := EnumeratedNetwork.transitionEvent crypto tr.base

  invar crypto codec st ∧
  QueryValidity crypto codec qok1 st tr.base query ∧
  cond2 (semiInterpretStateExtra codec refst refn st)
    { base := tr.base, abs := reftr crypto codec st tr query } →
    let brtr := restrictTransition fn crypto codec ctx0 query tr.base
    let rtr : AbstractNetwork.Transition Context1 Nonce ExtraTransition1 :=
      { base := brtr, abs := tr.abs }

    let ast := semiInterpretStateExtra codec refst refn st
    let atr : AbstractNetwork.Transition Context2 Nonce ExtraTransition2 :=
      { base := tr.base, abs := reftr crypto codec st tr query }

    let st' := next tickOk1 nextExtra1 nextNode1 st rtr

    let (amu, ctask) := measure codec atask st
    let (amu', ctask') := measure codec atask st'

    fair2 atask ast atr ∨
    less amu' amu ∨
    (¬ Fair tickOk1 fair1 ctask st rtr ∧ amu = amu' ∧ ctask = ctask')

def TransparentSemiReducedConditionsTransitionTask
    {Message ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2
      Node1 Node2 Context1 Context2 Nonce Query1 Task1 Task2 Prefix : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (ctx0 : Context1)

    (fn : ProgramQuery.TransparentContext Message Query1 Context1 Context2)

    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 → Prop)

    (less : Order.T Prefix)
    (refst : Codec.Bytes Message → AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
        NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (measure : Codec.Bytes Message → Task2 → AbstractState ExtraState1 Node1 →
      Prefix × AbstractTask Task1)

    (nextExtra1 : AbstractState ExtraState1 Node1 → AbstractNetwork.Transition
      Context1 Nonce ExtraTransition1 → ExtraState1)

    (nextNode1 : AbstractState ExtraState1 Node1 → AbstractNetwork.Transition
      Context1 Nonce ExtraTransition1 → NodeID → Node1 → Node1)

    (tickOk1 : AbstractState ExtraState1 Node1 → Prop)
    (qok1 : AbstractState ExtraState1 Node1 → NodeID → Event → Query1 → Prop)

    (fair1 : Task1 → AbstractState ExtraState1 Node1 →
        AbstractNetwork.Transition Context1 Nonce ExtraTransition1 →
      Prop)
    (fair2 : Task2 → AbstractState ExtraState2 Node2 →
        AbstractNetwork.Transition Context2 Nonce ExtraTransition2 →
      Prop)
    (cond2 : AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop) :
    Prop :=
  ∀ atask st tr qy,
    TransparentSemiReducedConditionsTransitionTaskAt crypto codec ctx0 fn invar
      less refst refn
      reftr measure nextExtra1 nextNode1 tickOk1 qok1 fair1 fair2 cond2 atask st
      tr qy

def TransparentSemiReducedConditionsTransitionAt
    {Message ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2
      Node1 Node2 Context1
      Context2 Nonce Query1 : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : ProgramQuery.TransparentContext Message Query1 Context1 Context2)

    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 → Prop)

    (refst : Codec.Bytes Message → AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
        NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)

    (nextExtra1 : AbstractState ExtraState1 Node1 → AbstractNetwork.Transition
      Context1 Nonce ExtraTransition1 → ExtraState1)
    (nextExtra2 : AbstractState ExtraState2 Node2 → AbstractNetwork.Transition
      Context2 Nonce ExtraTransition2 → ExtraState2)

    (nextNode1 : AbstractState ExtraState1 Node1 → AbstractNetwork.Transition
      Context1 Nonce ExtraTransition1 → NodeID → Node1 → Node1)

    (tickOk1 : AbstractState ExtraState1 Node1 → Prop)
    (qok1 : AbstractState ExtraState1 Node1 → NodeID → Event → Query1 → Prop)
    (cond2 : AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop)

    (st : AbstractState ExtraState1 Node1)
    (tr : AbstractNetwork.Transition Context2 Nonce ExtraTransition1)
    (query : Option Query1) : Prop :=
  let _evt := EnumeratedNetwork.transitionEvent crypto tr.base

  invar crypto codec st ∧
  QueryValidity crypto codec qok1 st tr.base query ∧
  cond2 (semiInterpretStateExtra codec refst refn st)
    { base := tr.base, abs := reftr crypto codec st tr query } →

    let brtr := restrictTransition fn crypto codec ctx0 query tr.base
    let rtr : AbstractNetwork.Transition Context1 Nonce ExtraTransition1 :=
      { base := brtr, abs := tr.abs }

    let ast := semiInterpretStateExtra codec refst refn st
    let atr : AbstractNetwork.Transition Context2 Nonce ExtraTransition2 :=
      { base := tr.base, abs := reftr crypto codec st tr query }

    let st' := next tickOk1 nextExtra1 nextNode1 st rtr

    invar crypto codec st' ∧
    refst codec st' = nextExtra2 ast atr

def TransparentSemiReducedConditionsTransition
    {Message ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2
      Node1 Node2 Context1
      Context2 Nonce Query1 : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : ProgramQuery.TransparentContext Message Query1 Context1 Context2)

    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 → Prop)

    (refst : Codec.Bytes Message → AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
        NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)

    (nextExtra1 : AbstractState ExtraState1 Node1 → AbstractNetwork.Transition
      Context1 Nonce ExtraTransition1 → ExtraState1)
    (nextExtra2 : AbstractState ExtraState2 Node2 → AbstractNetwork.Transition
      Context2 Nonce ExtraTransition2 → ExtraState2)

    (nextNode1 : AbstractState ExtraState1 Node1 → AbstractNetwork.Transition
      Context1 Nonce ExtraTransition1 → NodeID → Node1 → Node1)

    (tickOk1 : AbstractState ExtraState1 Node1 → Prop)
    (qok1 : AbstractState ExtraState1 Node1 → NodeID → Event → Query1 → Prop)
    (cond2 : AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop) :
    Prop :=
  ∀ st tr qy,
    TransparentSemiReducedConditionsTransitionAt crypto codec ctx0 fn invar
      refst refn reftr nextExtra1 nextExtra2 nextNode1 tickOk1 qok1 cond2 st tr
      qy

def TransparentSemiReducedConditionsContextAt
    {Message ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2
      Node1 Node2 Context1
      Context2 Nonce Query1 : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : ProgramQuery.TransparentContext Message Query1 Context1 Context2)

    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 → Prop)

    (refst : Codec.Bytes Message → AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
        NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)

    (qok1 : AbstractState ExtraState1 Node1 → NodeID → Event → Query1 → Prop)
    (cond1 : AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → Prop)
    (cond2 : AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop)

    (st : AbstractState ExtraState1 Node1)
    (tr : AbstractNetwork.Transition Context2 Nonce ExtraTransition1)
    (query : Option Query1) : Prop :=
  let brtr := restrictTransition fn crypto codec ctx0 query tr.base
  let rtr : AbstractNetwork.Transition Context1 Nonce ExtraTransition1 :=
    { base := brtr, abs := tr.abs }

  let ast := semiInterpretStateExtra codec refst refn st
  let atr : AbstractNetwork.Transition Context2 Nonce ExtraTransition2 :=
    { base := tr.base, abs := reftr crypto codec st tr query }

  invar crypto codec st ∧
  QueryValidity crypto codec qok1 st tr.base query ∧
  cond2 ast atr →
  cond1 st rtr

def TransparentSemiReducedConditionsContext
    {Message ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2
      Node1 Node2 Context1
      Context2 Nonce Query1 : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : ProgramQuery.TransparentContext Message Query1 Context1 Context2)

    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 → Prop)

    (refst : Codec.Bytes Message → AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → AbstractState ExtraState1 Node1 →
        NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)

    (qok1 : AbstractState ExtraState1 Node1 → NodeID → Event → Query1 → Prop)
    (cond1 : AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → Prop)
    (cond2 : AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop) :
    Prop :=
  ∀ st tr qy,
    TransparentSemiReducedConditionsContextAt crypto codec ctx0 fn invar refst
      refn reftr qok1 cond1 cond2 st tr qy

def TransparentSemiReducedConditions
    {PP1 PP2 PC1 PC2 Message Nonce Prefix : Type} {S1 : Sig PP1 PC1 Message}
    {S2 : Sig PP2 PC2 Message}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)

    (ee : AbstractEdge S1.ExtraState S2.ExtraState S1.ExtraTransition
      S2.ExtraTransition S1.Node
      S2.Node Message S1.Query S2.Context Nonce S1.Task S2.Task Prefix)

    (fn : ProgramQuery.TransparentContext Message S1.Query
        S1.Context S2.Context)
    (iface2 : ProgramQuery.TransparentInterface Message S1.Query S2.Query)

    (cparams : List (Option PP1))
    (params : List (Option PP2))
    (vx1 : Vertex S1 Nonce) (pcall : PC1)
    (vx2 : Vertex S2 Nonce) (apcall : PC2)
    (cs1 : S1.ContextStep Nonce) (cs2 : S2.ContextStep Nonce) : Prop :=
  let cond1 := ContextStepAt cs1 crypto codec pcall
  let cond2 := ContextStepAt cs2 crypto codec apcall
  let eqvi1 := vx1.Eqvqy
  let eqvi2 := vx2.Eqvqy
  let eqv1 := vx1.Eqvctx
  let eqv2 := vx2.Eqvctx
  let init1 := InitAt cparams (vx1.Init pcall cparams)
  let init2 := PublicInit params (vx2.Init apcall params)
  let tickOk1 := vx1.Tickp
  let tickOk2 := vx2.Tickp
  let qok1 := vx1.Qyp crypto codec pcall
  let qok2 := vx2.Qyp crypto codec apcall
  let nextExtra1 := vx1.extra' crypto codec pcall
  let nextExtra2 := vx2.extra' crypto codec apcall
  let nextNode1 := vx1.node' crypto codec pcall
  let nextNode2 := vx2.node' crypto codec apcall
  let fair1 := vx1.Fair crypto codec pcall
  let fair2 := vx2.Fair crypto codec apcall

  let less := ee.Less
  let refst := ee.refst
  let refn := ee.refn
  let reftr := ee.reftr
  let measure := ee.measure
  let invar := ee.Invar

  Order.WellFounded less ∧

  Equivalence_.Relation vx2.Eqvqy ∧
  QueryContextCompatible codec fn eqvi1 eqv1 ∧
  QueryEquivalencePreserved codec eqvi1 eqvi2 iface2 ∧
  ContextEquivalencePreserved codec fn eqvi1 eqv1 eqv2 ∧
  QueryValidCompatible vx2.Eqvqy (vx2.Qyp crypto codec apcall) ∧

  TransparentSemiReducedConditionsState crypto codec refst refn invar
    init1 init2 tickOk1 tickOk2 ∧
  TransparentSemiReducedConditionsQuery crypto codec invar qok1 qok2
      refst refn iface2 ∧

  TransparentSemiReducedConditionsTransition crypto codec vx1.ctx0 fn invar
    refst refn reftr nextExtra1 nextExtra2 nextNode1 tickOk1 qok1 cond2 ∧
  TransparentSemiReducedConditionsTransitionNode crypto codec vx1.ctx0 fn invar
    refst refn reftr nextExtra1 nextExtra2 nextNode1 nextNode2 tickOk1 qok1
    cond2 ∧
  TransparentSemiReducedConditionsTransitionTask crypto codec vx1.ctx0 fn invar
    less refst refn reftr measure nextExtra1 nextNode1 tickOk1 qok1 fair1 fair2
    cond2 ∧
  TransparentSemiReducedConditionsContext crypto codec vx1.ctx0 fn invar refst
    refn reftr qok1 cond1 cond2

end ProofBuilder
