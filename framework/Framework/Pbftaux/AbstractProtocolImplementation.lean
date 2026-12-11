import Framework.Netop.Spec.RestrictNetwork
import Framework.Link.Reduction

open Runtime (NodeID Time Event)
open EnumeratedNetwork (Cryptosystem LazySignature)
open Classical

namespace AbstractProtocolImplementation

def semiInterpretState (CNode : Type)
    {ExtraState1 ExtraState2 Node1 Node2 Message : Type}
    (codec : Codec.Bytes Message)
    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)
    (st : AbstractNetwork.State CNode
        (ProofBuilder.AbstractState ExtraState1 Node1)) :
    ProofBuilder.AbstractState ExtraState2 Node2 :=
  ProofBuilder.semiInterpretStateExtra codec refst refn st.abs

def semiMeasure (CNode : Type)
    {Message ExtraState1 Node1 Task1 Task2 Prefix : Type}
    (codec : Codec.Bytes Message) (any : Prefix)
    (measure : Codec.Bytes Message → Task2 → ProofBuilder.AbstractState
      ExtraState1 Node1 → Prefix × ProofBuilder.AbstractTask Task1)
    (atask : ProofBuilder.AbstractTask Task2)
    (st : AbstractNetwork.State CNode
        (ProofBuilder.AbstractState ExtraState1 Node1)) :
    Prefix × ProofBuilder.AbstractTask Task1 :=
  match atask with
  | .stabilizeF => (any, .stabilizeF)
  | .tickF => (any, .tickF)
  | .extraF task => measure codec task st.abs

abbrev Interface (CNode Message Query : Type) :=
  ProgramQuery.Interface CNode Message LazySignature Query

def Invar {CNode ExtraState1 Node1 Message Nonce Query1 : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)

    (tickOk1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop)
    (iface1 : Interface CNode Message Query1)

    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop) :
    AbstractNetwork.State CNode (ProofBuilder.AbstractState ExtraState1 Node1) →
        Prop :=
  fun (st : AbstractNetwork.State CNode
      (ProofBuilder.AbstractState ExtraState1 Node1)) =>
    invar crypto codec st.abs ∧
    ProofBuilder.CrossInvar crypto tickOk1 qok1 iface1 codec st.base st.abs

noncomputable def deriveQuery {CNode Message Context2 Nonce Query : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : EnumeratedNetwork.State CNode) (tr : EnumeratedNetwork.Transition Context2 Nonce)
    (iface : Interface CNode Message Query) : Option Query :=
  match tr with
  | .local_ dest _ _ =>
    if h : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true then
      let time := if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0
      let node := st.nodes[dest]!.get h.2
      let evt := EnumeratedNetwork.transitionEvent crypto tr
      let honest := EnumeratedNetwork.honestNodes st.nodes
      let signed := st.sched.signed
      let sys := EnumeratedNetwork.procedures crypto honest signed time
      let csys : ProgramQuery.Cryptography LazySignature :=
        { sign := sys.sign, verify := sys.verify, hash := sys.hash }
      let _input : ProgramQuery.Input LazySignature :=
          { sys := csys, evt := evt }
      let qy := iface codec node { sys := csys, evt := evt }
      some qy
    else
      none
  | .global _ => none

noncomputable def semiInterpretTransition
      {CNode ExtraState1 ExtraTransition1 ExtraTransition2
      Node1 Message Context2 Nonce Query1 : Type}
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (iface1 : Interface CNode Message Query1)
    (st : AbstractNetwork.State CNode
        (ProofBuilder.AbstractState ExtraState1 Node1))
    (tr : AbstractNetwork.Transition Context2 Nonce ExtraTransition1) :
    ExtraTransition2 :=
  reftr crypto codec st.abs tr (deriveQuery crypto codec st.base tr.base iface1)

noncomputable def semiAbstractRefinement
      {CNode ExtraState1 ExtraState2 ExtraTransition1
      ExtraTransition2 Node1 Node2 Message Context2 Nonce Task1 Task2
                                           Query1 Prefix : Type}
    (crypto : Cryptosystem Nonce) (less : Order.T Prefix)
    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (measure : Codec.Bytes Message → Task2 → ProofBuilder.AbstractState
      ExtraState1 Node1 →
      Prefix × ProofBuilder.AbstractTask Task1) (any : Prefix)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (tickOk1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop) (iface1 : Interface CNode Message Query1) :
    RestrictNetwork.RefinementT CNode Message Context2 Nonce
      (ProofBuilder.AbstractState ExtraState1 Node1) ExtraTransition1
      (ProofBuilder.AbstractTask Task1)
      (ProofBuilder.AbstractState ExtraState2 Node2)
      ExtraTransition2 (ProofBuilder.AbstractTask Task2) Prefix :=
  fun (codec : Codec.Bytes Message) =>
    { Less := less,
      st := semiInterpretState CNode codec refst refn,
      tr := semiInterpretTransition reftr crypto codec iface1,
      measure := semiMeasure CNode codec any measure,
      Invar := Invar crypto codec tickOk1 qok1 iface1 invar }

def SemiSoundnessConditions
      {CNode ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2 Node1
      Node2 Message Context1 Context2 Nonce Query1 Query2 Task1 Task2 Prefix :
                              Type}
      [Nonempty Context1] (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : Codec.Bytes Message → CNode →
      ProgramQuery.Argument Context2 LazySignature → Context1)
    (eqv1 : Context1 → Context1 → Prop)
    (eqv2 : Context2 → Context2 → Prop)

    (less : Order.T Prefix)
    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (measure : Codec.Bytes Message → Task2 → ProofBuilder.AbstractState
      ExtraState1 Node1 → Prefix × ProofBuilder.AbstractTask Task1)
    (any : Prefix)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)

    (inner : AbstractNetwork.Internal CNode Message Context1 Nonce)

    (init1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (init2 : ProofBuilder.AbstractState ExtraState2 Node2 → Prop)

    (nextExtra1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → ExtraState1)
    (nextExtra2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → ExtraState2)

    (nextNode1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 →
        NodeID → Node1 → Node1)
    (nextNode2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 →
        NodeID → Node2 → Node2)

    (fair1 : Task1 → ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → Prop)
    (fair2 : Task2 → ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop)

    (tickOk1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (tickOk2 : ProofBuilder.AbstractState ExtraState2 Node2 → Prop)

    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop)
    (qok2 : ProofBuilder.AbstractState ExtraState2 Node2 → NodeID →
      Event → Query2 → Prop)

    (iface1 : Interface CNode Message Query1)
    (iface2 : Interface CNode Message Query2)

    (cond1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → Prop)
    (cond2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop) :
    Prop :=
  let ref2 := semiAbstractRefinement crypto less refst refn reftr measure any
    invar tickOk1 qok1 iface1

  let spec1 :=
      ProofBuilder.abstractSpec tickOk1 init1 nextExtra1 nextNode1 fair1
  let spec2 :=
      ProofBuilder.abstractSpec tickOk2 init2 nextExtra2 nextNode2 fair2

  RestrictNetwork.SoundnessConditions crypto addr codec ctx0

    ref2
    fn
    eqv1
    eqv2

    spec1
    (ProofBuilder.CrossInvar crypto tickOk1 qok1 iface1)

    spec2
    (ProofBuilder.CrossInvar crypto tickOk2 qok2 iface2)

    inner cond1 cond2

def SemiReducedConditionsQueryAt
      {CNode ExtraState1 ExtraState2 Node1 Node2 Message Nonce Query1
      Query2 : Type} (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)

    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)

    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)

    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop)
    (qok2 : ProofBuilder.AbstractState ExtraState2 Node2 → NodeID →
      Event → Query2 → Prop)

    (iface1 : Interface CNode Message Query1)
    (iface2 : Interface CNode Message Query2)

    (st : ProofBuilder.AbstractState ExtraState1 Node1)
    (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time)
    (evt : Event)
    (id : NodeID)
    (node : CNode) : Prop :=
  let sys := EnumeratedNetwork.procedures crypto honest signed time
  let csys : ProgramQuery.Cryptography LazySignature :=
    { sign := sys.sign, verify := sys.verify, hash := sys.hash }
  let _input : ProgramQuery.Input LazySignature := { sys := csys, evt := evt }

  invar crypto codec st ∧
  qok1 st id evt (iface1 codec node { sys := csys, evt := evt })
  →
  qok2 (ProofBuilder.semiInterpretStateExtra codec refst refn st) id evt
    (iface2 codec node { sys := csys, evt := evt })

def SemiReducedConditionsQuery
      {CNode ExtraState1 ExtraState2 Node1 Node2 Message Nonce Query1
      Query2 : Type} (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)

    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)

    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)

    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop)
    (qok2 : ProofBuilder.AbstractState ExtraState2 Node2 → NodeID →
      Event → Query2 → Prop)

    (iface1 : Interface CNode Message Query1)
    (iface2 : Interface CNode Message Query2) : Prop :=
  ∀ st honest signed time evt id node,
    SemiReducedConditionsQueryAt crypto codec refst refn invar qok1 qok2 iface1
      iface2 st honest signed time evt id node

def SemiReducedConditionsTransitionAt
      {CNode ExtraState1 ExtraState2 ExtraTransition1
      ExtraTransition2 Node1 Node2 Message Context1 Context2 Nonce Query1 :
                                        Type}
      [Nonempty Context1] (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : Codec.Bytes Message → CNode →
      ProgramQuery.Argument Context2 LazySignature → Context1)

    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)

    (nextExtra1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → ExtraState1)
    (nextExtra2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → ExtraState2)

    (nextNode1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 →
        NodeID → Node1 → Node1)

    (tickOk1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop)
    (iface1 : Interface CNode Message Query1)
    (cond2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop)

    (st : ProofBuilder.AbstractState ExtraState1 Node1)
    (tr : AbstractNetwork.Transition Context2 Nonce ExtraTransition1)
    (cst : EnumeratedNetwork.State CNode) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let query := deriveQuery crypto codec cst tr.base iface1

  let yftr := RestrictNetwork.wrapTransition fn crypto codec ctx0 cst tr.base
  let yatr : AbstractNetwork.Transition Context1 Nonce ExtraTransition1 :=
    { base := yftr, abs := tr.abs }

  let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
  let atr : AbstractNetwork.Transition Context2 Nonce ExtraTransition2 :=
    { base := tr.base, abs := reftr crypto codec st tr query }

  let ast1 := ProofBuilder.next tickOk1 nextExtra1 nextNode1 st yatr

  invar crypto codec st ∧
  (ProofBuilder.honestNodes st.nodes = ProofBuilder.honestNodes cst.nodes) ∧
  (∀ q, query = some q →
    match tr.base with
    | .local_ dest _ _ => qok1 st dest evt q
    | .global _ => False) ∧
  cond2 ast atr
  →
  invar crypto codec ast1 ∧
  refst codec ast1 = nextExtra2 ast atr

def SemiReducedConditionsTransition
      {CNode ExtraState1 ExtraState2 ExtraTransition1
      ExtraTransition2 Node1 Node2 Message Context1 Context2 Nonce Query1 :
                                      Type}
      [Nonempty Context1] (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : Codec.Bytes Message → CNode →
      ProgramQuery.Argument Context2 LazySignature → Context1)

    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)

    (nextExtra1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → ExtraState1)
    (nextExtra2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → ExtraState2)

    (nextNode1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 →
        NodeID → Node1 → Node1)

    (tickOk1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop)
    (iface1 : Interface CNode Message Query1)
    (cond2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop) :
    Prop :=
  ∀ st tr cst,
    SemiReducedConditionsTransitionAt crypto codec ctx0 fn refst refn reftr
      invar nextExtra1 nextExtra2 nextNode1 tickOk1 qok1 iface1 cond2 st tr cst

def SemiReducedConditionsTransitionNodeAt
      {CNode ExtraState1 ExtraState2 ExtraTransition1
      ExtraTransition2 Node1 Node2 Message Context1 Context2 Nonce Query1 :
                                            Type}
      [Nonempty Context1] (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : Codec.Bytes Message → CNode →
      ProgramQuery.Argument Context2 LazySignature → Context1)

    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)

    (nextExtra1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → ExtraState1)

    (nextNode1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 →
        NodeID → Node1 → Node1)
    (nextNode2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 →
        NodeID → Node2 → Node2)

    (tickOk1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop)
    (iface1 : Interface CNode Message Query1)
    (cond2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop)

    (st : ProofBuilder.AbstractState ExtraState1 Node1)
    (tr : AbstractNetwork.Transition Context2 Nonce ExtraTransition1)
    (cst : EnumeratedNetwork.State CNode)
    (id : NodeID) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let query := deriveQuery crypto codec cst tr.base iface1

  let yftr := RestrictNetwork.wrapTransition fn crypto codec ctx0 cst tr.base
  let yatr : AbstractNetwork.Transition Context1 Nonce ExtraTransition1 :=
    { base := yftr, abs := tr.abs }

  let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
  let atr : AbstractNetwork.Transition Context2 Nonce ExtraTransition2 :=
    { base := tr.base,
      abs :=
        reftr crypto codec st tr (deriveQuery crypto codec cst tr.base iface1) }

  let ast1 := ProofBuilder.next tickOk1 nextExtra1 nextNode1 st yatr

  ∀ h : (invar crypto codec st ∧ id < st.nodes.length ∧
    st.nodes[id]!.isSome = true ∧
    (ProofBuilder.honestNodes st.nodes = ProofBuilder.honestNodes cst.nodes) ∧
    (∀ q, query = some q →
      match tr.base with
      | .local_ dest _ _ => qok1 st dest evt q
      | .global _ => False) ∧
    cond2 ast atr),
    let node1 := st.nodes[id]!.get h.2.2.1
    let anode1 := refn codec st id node1
    match tr.base with
    | .global _ => refn codec ast1 id node1 = anode1
    | .local_ _ _ _ =>
      let node1' := nextNode1 st yatr id node1
      refn codec ast1 id node1' = nextNode2 ast atr id anode1

def SemiReducedConditionsTransitionNode
      {CNode ExtraState1 ExtraState2 ExtraTransition1
      ExtraTransition2 Node1 Node2 Message Context1 Context2 Nonce Query1 :
                                          Type}
      [Nonempty Context1] (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : Codec.Bytes Message → CNode →
      ProgramQuery.Argument Context2 LazySignature → Context1)

    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)

    (nextExtra1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → ExtraState1)

    (nextNode1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 →
        NodeID → Node1 → Node1)
    (nextNode2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 →
        NodeID → Node2 → Node2)

    (tickOk1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop)
    (iface1 : Interface CNode Message Query1)
    (cond2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop) :
    Prop :=
  ∀ st tr cst id,
    SemiReducedConditionsTransitionNodeAt crypto codec ctx0 fn refst refn reftr
      invar nextExtra1 nextNode1 nextNode2 tickOk1 qok1 iface1 cond2 st tr cst
      id

def SemiReducedConditionsTaskAt
      {CNode ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2
      Node1 Node2 Message Context1 Context2 Nonce Query1 Task1 Task2 Prefix :
                                  Type}
      [Nonempty Context1] (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : Codec.Bytes Message → CNode →
      ProgramQuery.Argument Context2 LazySignature → Context1)

    (less : Order.T Prefix)
    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (measure : Codec.Bytes Message → Task2 → ProofBuilder.AbstractState
      ExtraState1 Node1 → Prefix × ProofBuilder.AbstractTask Task1)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)

    (nextExtra1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → ExtraState1)

    (nextNode1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 →
        NodeID → Node1 → Node1)

    (fair1 : Task1 → ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → Prop)
    (fair2 : Task2 → ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop)

    (tickOk1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop)
    (iface1 : Interface CNode Message Query1)
    (cond2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop)

    (atask : Task2)
    (st : ProofBuilder.AbstractState ExtraState1 Node1)
    (tr : AbstractNetwork.Transition Context2 Nonce ExtraTransition1)
    (cst : EnumeratedNetwork.State CNode) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let query := deriveQuery crypto codec cst tr.base iface1

  let yftr := RestrictNetwork.wrapTransition fn crypto codec ctx0 cst tr.base
  let yatr : AbstractNetwork.Transition Context1 Nonce ExtraTransition1 :=
    { base := yftr, abs := tr.abs }
  let ast1 := ProofBuilder.next tickOk1 nextExtra1 nextNode1 st yatr

  let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
  let atr : AbstractNetwork.Transition Context2 Nonce ExtraTransition2 :=
    { base := tr.base,
      abs :=
        reftr crypto codec st tr (deriveQuery crypto codec cst tr.base iface1) }

  let (amu, ctask) := measure codec atask st
  let (amu', ctask') := measure codec atask ast1

  invar crypto codec st ∧
  (ProofBuilder.honestNodes st.nodes = ProofBuilder.honestNodes cst.nodes) ∧
  (∀ q, query = some q →
    match tr.base with
    | .local_ dest _ _ => qok1 st dest evt q
    | .global _ => False) ∧
  cond2 ast atr
  →
  fair2 atask ast atr ∨
  less amu' amu ∨
  (¬ ProofBuilder.Fair tickOk1 fair1 ctask st yatr ∧ amu = amu' ∧
      ctask = ctask')

def SemiReducedConditionsTask
      {CNode ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2
      Node1 Node2 Message Context1 Context2 Nonce Query1 Task1 Task2 Prefix :
                                Type}
      [Nonempty Context1] (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : Codec.Bytes Message → CNode →
      ProgramQuery.Argument Context2 LazySignature → Context1)

    (less : Order.T Prefix)
    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (measure : Codec.Bytes Message → Task2 → ProofBuilder.AbstractState
      ExtraState1 Node1 → Prefix × ProofBuilder.AbstractTask Task1)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)

    (nextExtra1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → ExtraState1)

    (nextNode1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 →
        NodeID → Node1 → Node1)

    (fair1 : Task1 → ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → Prop)
    (fair2 : Task2 → ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop)

    (tickOk1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop)
    (iface1 : Interface CNode Message Query1)
    (cond2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop) :
    Prop :=
  ∀ atask st tr cst,
    SemiReducedConditionsTaskAt crypto codec ctx0 fn less refst refn reftr
      measure invar nextExtra1
      nextNode1 fair1 fair2 tickOk1 qok1 iface1 cond2 atask st tr cst

def SemiReducedConditionsContextAt
      {CNode ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2
      Node1 Node2 Message Context1 Context2 Nonce Query1 : Type}
      [Nonempty Context1] (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : Codec.Bytes Message → CNode →
      ProgramQuery.Argument Context2 LazySignature → Context1)

    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)

    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop)
    (iface1 : Interface CNode Message Query1)
    (cond1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → Prop)
    (cond2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop)

    (st : ProofBuilder.AbstractState ExtraState1 Node1)
    (tr : AbstractNetwork.Transition Context2 Nonce ExtraTransition1)
    (cst : EnumeratedNetwork.State CNode) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let query := deriveQuery crypto codec cst tr.base iface1

  let yftr := RestrictNetwork.wrapTransition fn crypto codec ctx0 cst tr.base
  let yatr : AbstractNetwork.Transition Context1 Nonce ExtraTransition1 :=
    { base := yftr, abs := tr.abs }

  let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
  let atr : AbstractNetwork.Transition Context2 Nonce ExtraTransition2 :=
    { base := tr.base, abs := reftr crypto codec st tr query }

  invar crypto codec st ∧
  (ProofBuilder.honestNodes st.nodes = ProofBuilder.honestNodes cst.nodes) ∧
  (∀ q, query = some q →
    match tr.base with
    | .local_ dest _ _ => qok1 st dest evt q
    | .global _ => False) ∧
  cond2 ast atr
  →
  cond1 st yatr

def SemiReducedConditionsContext
      {CNode ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2
      Node1 Node2 Message Context1 Context2 Nonce Query1 : Type}
      [Nonempty Context1] (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : Codec.Bytes Message → CNode →
      ProgramQuery.Argument Context2 LazySignature → Context1)

    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)

    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop)
    (iface1 : Interface CNode Message Query1)
    (cond1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → Prop)
    (cond2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop) :
    Prop :=
  ∀ st tr cst,
    SemiReducedConditionsContextAt crypto codec ctx0 fn refst refn reftr invar
      qok1 iface1 cond1 cond2 st tr cst

def SemiReducedConditions
      {CNode ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2 Node1
      Node2 Message Context1 Context2 Nonce Query1 Query2 Task1 Task2 Prefix :
                            Type}
      [Nonempty Context1] (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : Codec.Bytes Message → CNode →
      ProgramQuery.Argument Context2 LazySignature → Context1)
    (eqv1 : Context1 → Context1 → Prop)
    (eqv2 : Context2 → Context2 → Prop)

    (less : Order.T Prefix)
    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (measure : Codec.Bytes Message → Task2 → ProofBuilder.AbstractState
      ExtraState1 Node1 → Prefix × ProofBuilder.AbstractTask Task1)
    (any : Prefix)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)

    (init1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (init2 : ProofBuilder.AbstractState ExtraState2 Node2 → Prop)

    (nextExtra1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → ExtraState1)
    (nextExtra2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → ExtraState2)

    (nextNode1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 →
        NodeID → Node1 → Node1)
    (nextNode2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 →
        NodeID → Node2 → Node2)

    (fair1 : Task1 → ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → Prop)
    (fair2 : Task2 → ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop)

    (tickOk1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (tickOk2 : ProofBuilder.AbstractState ExtraState2 Node2 → Prop)

    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop)
    (qok2 : ProofBuilder.AbstractState ExtraState2 Node2 → NodeID →
      Event → Query2 → Prop)

    (iface1 : Interface CNode Message Query1)
    (iface2 : Interface CNode Message Query2)

    (inner : AbstractNetwork.Internal CNode Message Context1 Nonce)

    (cond1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → Prop)
    (cond2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop) :
    Prop :=
  RestrictNetwork.ContextEquivalence crypto codec fn eqv1 ∧
  RestrictNetwork.ContextEquivalencePreserved crypto codec fn eqv1 eqv2 ∧
  Order.WellFounded less ∧

  ProofBuilder.TransparentSemiReducedConditionsState crypto codec refst refn
    invar init1 init2 tickOk1 tickOk2 ∧
  SemiReducedConditionsQuery crypto codec refst refn invar qok1 qok2
      iface1 iface2 ∧
  SemiReducedConditionsTransition crypto codec ctx0 fn refst refn reftr invar
    nextExtra1 nextExtra2 nextNode1 tickOk1 qok1 iface1 cond2 ∧
  SemiReducedConditionsTransitionNode crypto codec ctx0 fn refst refn reftr
    invar nextExtra1 nextNode1 nextNode2 tickOk1 qok1 iface1 cond2 ∧
  SemiReducedConditionsTask crypto codec ctx0 fn less refst refn reftr measure
    invar nextExtra1 nextNode1 fair1 fair2 tickOk1 qok1 iface1 cond2 ∧
  SemiReducedConditionsContext crypto codec ctx0 fn refst refn reftr invar
    qok1 iface1 cond1 cond2

theorem next_wrap_handle {N M C NN C0 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument C0 LazySignature →
        C) (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes M) (ctx0 : C)
    (handle : Codec.Bytes M → EnumeratedNetwork.Handler N C NN)
    (st : EnumeratedNetwork.State N) (tr : EnumeratedNetwork.Transition C0 NN) :
    EnumeratedNetwork.next crypto addr (RestrictProgram.handle fn handle codec) st tr =
      EnumeratedNetwork.next crypto addr (handle codec) st
        (RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr) := by
  rcases tr with g | ⟨dest, c, l⟩
  · simp only [RestrictNetwork.wrapTransition, EnumeratedNetwork.next, EnumeratedNetwork.nextState,
      EnumeratedNetwork.TransitionOk]
    by_cases h : EnumeratedNetwork.TickOk st.sched st.nodes.length <;>
        cases g <;> simp [h]
  · simp only [RestrictNetwork.wrapTransition]
    split
    next hd =>
      cases l <;>
        simp [EnumeratedNetwork.next, EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk, hd,
        RestrictProgram.handle, RestrictProgram.input, EnumeratedNetwork.transitionEvent,
        EnumeratedNetwork.schedHandle]
    next hd =>
      have h1 : ∀ l : EnumeratedNetwork.LocalTransition NN,
          ¬ EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest c l) := by
        intro l h; exact hd ⟨h.1, h.2.1⟩
      have h2 : ∀ l : EnumeratedNetwork.LocalTransition NN,
          ¬ EnumeratedNetwork.TransitionOk st
            (EnumeratedNetwork.Transition.local_ dest ctx0 l) := by
        intro l h; exact hd ⟨h.1, h.2.1⟩
      cases l <;>
        simp only [EnumeratedNetwork.next, EnumeratedNetwork.nextState, h1, h2, not_false_eq_true,
        dite_true] <;> rfl

def DerivedQueryOk {ExtraState1 Node1 Message Context2 Nonce Query1 : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID → Event →
      Query1 → Prop) (ast : ProofBuilder.AbstractState ExtraState1 Node1)
    (trb : EnumeratedNetwork.Transition Context2 Nonce) (q : Query1) : Prop :=
  match trb with
  | .local_ dest _ _ => qok1 ast dest (EnumeratedNetwork.transitionEvent crypto trb) q
  | .global _ => False

theorem deriveQuery_valid
    {CNode ExtraState1 Node1 Message Context2 Nonce Query1 : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop) (iface1 : Interface CNode Message Query1)
    (cst : EnumeratedNetwork.State CNode)
    (ast : ProofBuilder.AbstractState ExtraState1 Node1)
    (trb : EnumeratedNetwork.Transition Context2 Nonce)
    (h : AbstractNetwork.InterfaceOk iface1 crypto codec qok1 cst ast) :
    ∀ q, deriveQuery crypto codec cst trb iface1 = some q →
      match trb with
      | .local_ dest _ _ => qok1 ast dest (EnumeratedNetwork.transitionEvent crypto trb) q
      | .global _ => False := by
  intro q hq
  rcases trb with g | ⟨dest, c, l⟩
  · simp [deriveQuery] at hq
  · simp only [deriveQuery] at hq
    split at hq
    next hd =>
      cases hq
      exact h dest _ hd
    · cases hq

theorem semiInterpretNodes_getElem? {Message ExtraState1 Node1 Node2 : Type}
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2) (codec : Codec.Bytes Message)
    (st : ProofBuilder.AbstractState ExtraState1 Node1)
    (i : Nat) : (ProofBuilder.semiInterpretNodes refn codec st)[i]? =
      (st.nodes[i]?).map (Option.map (refn codec st i)) := by
  by_cases hi : i < st.nodes.length
  · rw [List.getElem?_eq_getElem
      (by simpa [ProofBuilder.semiInterpretNodes] using hi),
      List.getElem?_eq_getElem hi]
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [List.getElem?_eq_none
      (by simpa [ProofBuilder.semiInterpretNodes] using hi),
      List.getElem?_eq_none (by omega : st.nodes.length ≤ i)]
    rfl

theorem nextNodes_getElem?
    {ExtraState ExtraTransition Node Context Nonce : Type}
    (nextNode : ProofBuilder.AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition →
        NodeID → Node → Node) (st : ProofBuilder.AbstractState ExtraState Node)
    (tr : AbstractNetwork.Transition Context Nonce ExtraTransition) (i : Nat) :
    (ProofBuilder.nextNodes nextNode st tr)[i]? =
      (st.nodes[i]?).map (Option.map (nextNode st tr i)) := by
  by_cases hi : i < st.nodes.length
  · rw [List.getElem?_eq_getElem (by simpa [ProofBuilder.nextNodes] using hi),
      List.getElem?_eq_getElem hi]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [List.getElem?_eq_none (by simpa [ProofBuilder.nextNodes] using hi),
      List.getElem?_eq_none (by omega : st.nodes.length ≤ i)]
    rfl

theorem present_node {T : Type} (nodes : List (Option T)) (i : Nat) (n : T)
    (h : nodes[i]? = some (some n)) :
    i < nodes.length ∧ ∃ h2 : nodes[i]!.isSome =
      true, nodes[i]!.get h2 = n := by
  have h1 : i < nodes.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  have h3 : nodes[i]! = some n := by
    rw [List.getElem!_eq_getElem?_getD, h]
    rfl
  exact ⟨h1, by simp [h3], by simp [h3]⟩

theorem semiInterpretNodes_congr {Message ExtraState1 Node1 Node2 : Type}
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2) (codec : Codec.Bytes Message)
    (a b : ProofBuilder.AbstractState ExtraState1 Node1)
    (h : ∀ id n, b.nodes[id]? = some (some n) → refn codec a id n =
        refn codec b id n)
    (hn : a.nodes = b.nodes) : ProofBuilder.semiInterpretNodes refn codec a =
      ProofBuilder.semiInterpretNodes refn codec b := by
  apply List.ext_getElem?
  intro i
  rw [semiInterpretNodes_getElem?, semiInterpretNodes_getElem?, hn]
  rcases hb : b.nodes[i]? with _ | _ | n
  · rfl
  · rfl
  · simp [h i n hb]

theorem wrapTransition_local {N M Context NN Context0 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument Context0
        LazySignature → Context)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : Context)
    (st : EnumeratedNetwork.State N) (dest : NodeID) (c : Context0)
    (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ c', RestrictNetwork.wrapTransition fn crypto codec ctx0 st
      (.local_ dest c l) = .local_ dest c' l := by
  simp only [RestrictNetwork.wrapTransition]
  split <;> cases l <;> exact ⟨_, rfl⟩

theorem semi_interpret_next
      {CNode ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2
      Node1 Node2 Message Context1 Context2 Nonce Query1 :
                              Type} [Nonempty Context1]
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (ctx0 : Context1) (fn : Codec.Bytes Message → CNode →
      ProgramQuery.Argument Context2 LazySignature → Context1)
    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (nextExtra1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → ExtraState1)
    (nextExtra2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → ExtraState2)
    (nextNode1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 →
        NodeID → Node1 → Node1)
    (nextNode2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 →
        NodeID → Node2 → Node2)
    (tickOk1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (tickOk2 : ProofBuilder.AbstractState ExtraState2 Node2 → Prop)
    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop) (iface1 : Interface CNode Message Query1)
    (cond2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop)
    (st : ProofBuilder.AbstractState ExtraState1 Node1)
    (tr : AbstractNetwork.Transition Context2 Nonce ExtraTransition1)
    (cst : EnumeratedNetwork.State CNode) (hc : invar crypto codec st ∧
      (ProofBuilder.honestNodes st.nodes = ProofBuilder.honestNodes cst.nodes) ∧
      (∀ q, deriveQuery crypto codec cst tr.base iface1 = some q →
        match tr.base with
        | .local_ dest _ _ =>
            qok1 st dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
        | .global _ => False) ∧
      cond2 (ProofBuilder.semiInterpretStateExtra codec refst refn st)
        { base := tr.base,
          abs := reftr crypto codec st tr
            (deriveQuery crypto codec cst tr.base iface1) })
    (htr : SemiReducedConditionsTransitionAt crypto codec ctx0 fn refst refn
      reftr invar nextExtra1 nextExtra2 nextNode1 tickOk1 qok1 iface1 cond2 st
      tr cst)
    (hnode : ∀ id, SemiReducedConditionsTransitionNodeAt crypto codec ctx0 fn
      refst refn reftr
      invar nextExtra1 nextNode1 nextNode2 tickOk1 qok1 iface1 cond2 st tr cst
      id)
    (htick : tr.base = .global .tick → tickOk1 st ∧
        tickOk2 (ProofBuilder.semiInterpretStateExtra codec refst refn st)) :
    ProofBuilder.semiInterpretStateExtra codec refst refn
        (ProofBuilder.next tickOk1 nextExtra1 nextNode1 st
          { base := RestrictNetwork.wrapTransition fn crypto codec
              ctx0 cst tr.base,
            abs := tr.abs }) =
      ProofBuilder.next tickOk2 nextExtra2 nextNode2
        (ProofBuilder.semiInterpretStateExtra codec refst refn st)
        { base := tr.base,
          abs := reftr crypto codec st tr
            (deriveQuery crypto codec cst tr.base iface1) } := by
  have hx := (htr hc).2
  rcases tr with ⟨trb, tabs⟩
  rcases trb with g | ⟨dest, c, l⟩
  · have hnodes : ∀ id n, st.nodes[id]? = some (some n) →
        refn codec (ProofBuilder.next tickOk1 nextExtra1 nextNode1 st
          { base := .global g, abs := tabs }) id n = refn codec st id n := by
      intro id n hid
      obtain ⟨h1, h2, h3⟩ := present_node st.nodes id n hid
      have := hnode id ⟨hc.1, h1, h2, hc.2.1, hc.2.2.1, hc.2.2.2⟩
      simp only [RestrictNetwork.wrapTransition, h3] at this
      exact this
    simp only [RestrictNetwork.wrapTransition] at hx htick ⊢
    cases g
    · simp only [ProofBuilder.next, Bool.false_eq_true, false_and, ↓reduceIte]
          at hx hnodes ⊢
      simp only [ProofBuilder.semiInterpretStateExtra, hx,
        semiInterpretNodes_congr refn codec _ st hnodes rfl]
    · obtain ⟨t1, t2⟩ := htick rfl
      simp only [ProofBuilder.next, t1, t2, not_true_eq_false,
        and_false, ↓reduceIte] at hx hnodes ⊢
      simp only [ProofBuilder.semiInterpretStateExtra, hx,
        semiInterpretNodes_congr refn codec _ st hnodes rfl]
    · simp only [ProofBuilder.next, Bool.false_eq_true, false_and, ↓reduceIte]
  · have hnodes : ∀ id n, st.nodes[id]? = some (some n) →
        refn codec (ProofBuilder.next tickOk1 nextExtra1 nextNode1 st
          { base := RestrictNetwork.wrapTransition fn crypto codec ctx0 cst
              (.local_ dest c l),
            abs := tabs }) id
          (nextNode1 st
            { base := RestrictNetwork.wrapTransition fn crypto codec ctx0 cst
                (.local_ dest c l),
              abs := tabs } id n) =
        nextNode2 (ProofBuilder.semiInterpretStateExtra codec refst refn st)
          { base := .local_ dest c l,
            abs :=
              reftr crypto codec st { base := .local_ dest c l, abs := tabs }
              (deriveQuery crypto codec cst (.local_ dest c l) iface1) } id
          (refn codec st id n) := by
      intro id n hid
      obtain ⟨h1, h2, h3⟩ := present_node st.nodes id n hid
      have := hnode id ⟨hc.1, h1, h2, hc.2.1, hc.2.2.1, hc.2.2.2⟩
      simp only [h3] at this
      exact this
    obtain ⟨c', hw⟩ := wrapTransition_local fn crypto codec ctx0 cst dest c l
    simp only [hw] at hx hnodes ⊢
    simp only [ProofBuilder.next, Bool.false_eq_true, false_and, ↓reduceIte]
        at hx hnodes ⊢
    simp only [ProofBuilder.semiInterpretStateExtra, hx,
               ProofBuilder.AbstractState.mk.injEq,
      true_and]
    apply List.ext_getElem?
    intro i
    rw [semiInterpretNodes_getElem?, nextNodes_getElem?, nextNodes_getElem?,
      semiInterpretNodes_getElem?]
    rcases hb : st.nodes[i]? with _ | _ | n
    · rfl
    · rfl
    · simp only [Option.map_some, hnodes i n hb]
      rfl

theorem abstractSpec_next_valid {Node Msg Ctx Nonce AS AT AF Ctx0 : Type}
    (fn : Codec.Bytes Msg → Node → ProgramQuery.Argument Ctx0
        LazySignature → Ctx)
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Msg) (ctx0 : Ctx)
    (spec : Codec.Bytes Msg → SimpleSpec.T AS
        (AbstractNetwork.Transition Ctx Nonce AT) AF)
    (xinvar : Codec.Bytes Msg → EnumeratedNetwork.State Node → AS → Prop)
    (inner : AbstractNetwork.Internal Node Msg Ctx Nonce)
    (st : AbstractNetwork.State Node AS)
    (tr : AbstractNetwork.Transition Ctx0 Nonce AT)
    (h : RestrictNetwork.ValidTransition fn (spec codec).next
      (NetworkAbstraction.EncodeCrossInvar codec xinvar) crypto addr codec ctx0
      (RestrictProgram.handle fn inner.handle codec) st tr) :
    (RestrictNetwork.abstractSpec fn crypto addr codec ctx0 spec xinvar inner).next
      st tr =
      { base := EnumeratedNetwork.next crypto
          addr (RestrictProgram.handle fn inner.handle codec) st.base tr.base,
        abs := (spec codec).next st.abs
          (RestrictNetwork.abstractTransition fn crypto codec
              ctx0 st tr) } := by
  have h1 : xinvar codec
      (EnumeratedNetwork.next crypto addr (RestrictProgram.handle fn inner.handle codec)
          st.base tr.base)
      ((spec codec).next st.abs
          (RestrictNetwork.abstractTransition fn crypto codec ctx0 st tr)) :=
    h.1
  rw [next_wrap_handle fn crypto addr codec ctx0 inner.handle] at h1 ⊢
  show (if xinvar codec (EnumeratedNetwork.next crypto addr (inner.handle codec) st.base
      (RestrictNetwork.wrapTransition fn crypto codec ctx0 st.base tr.base))
      ((spec codec).next st.abs
          (RestrictNetwork.abstractTransition fn crypto codec ctx0 st tr))
    then _ else st) = _
  split
  · rfl
  · contradiction

theorem honestNodes_semiInterpretNodes {Message ExtraState1 Node1 Node2 : Type}
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2) (codec : Codec.Bytes Message)
    (st : ProofBuilder.AbstractState ExtraState1 Node1) :
    ProofBuilder.honestNodes (ProofBuilder.semiInterpretNodes refn codec st) =
      ProofBuilder.honestNodes st.nodes := by
  rw [ProofBuilder.honestNodes_eq_map, ProofBuilder.honestNodes_eq_map]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map, semiInterpretNodes_getElem?]
  rcases st.nodes[i]? with _ | _ | n <;> rfl

theorem semi_crossInvar
      {CNode ExtraState1 ExtraState2 Node1 Node2 Message Nonce Query1
      Query2 : Type} (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (init1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (init2 : ProofBuilder.AbstractState ExtraState2 Node2 → Prop)
    (tickOk1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (tickOk2 : ProofBuilder.AbstractState ExtraState2 Node2 → Prop)
    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop)
    (qok2 : ProofBuilder.AbstractState ExtraState2 Node2 → NodeID →
      Event → Query2 → Prop) (iface1 : Interface CNode Message Query1)
    (iface2 : Interface CNode Message Query2) (cst : EnumeratedNetwork.State CNode)
    (ast : ProofBuilder.AbstractState ExtraState1 Node1)
    (hx : ProofBuilder.CrossInvarAt crypto tickOk1 qok1 iface1 codec cst ast)
    (hinv : invar crypto codec ast)
    (hst : ProofBuilder.TransparentSemiReducedConditionsStateAt crypto codec
      refst refn invar init1 init2 tickOk1 tickOk2 ast)
    (hq : SemiReducedConditionsQuery crypto codec refst refn invar qok1 qok2
        iface1 iface2) :
    ProofBuilder.CrossInvarAt crypto tickOk2 qok2 iface2 codec cst
      (ProofBuilder.semiInterpretStateExtra codec refst refn ast) := by
  obtain ⟨hlen, hhon, hs, hd, ht, htick, hif⟩ := hx
  refine ⟨?_, ?_, hs, hd, ht, fun hT => hst.2 ⟨hinv, htick hT⟩, ?_⟩
  · simp [ProofBuilder.semiInterpretStateExtra, ProofBuilder.semiInterpretNodes,
        hlen]
  · simp only [ProofBuilder.semiInterpretStateExtra,
        honestNodes_semiInterpretNodes, hhon]
  · intro id evt hid
    exact hq ast _ _ _ evt id _ ⟨hinv, hif id evt hid⟩

theorem fair_stabilizeF
    {ExtraState ExtraTransition Node Context Nonce Task : Type}
    (tickOk : ProofBuilder.AbstractState ExtraState Node → Prop) (fair : Task →
      ProofBuilder.AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → Prop)
    (st : ProofBuilder.AbstractState ExtraState Node)
    (tr : AbstractNetwork.Transition Context Nonce ExtraTransition) :
    ProofBuilder.Fair tickOk fair .stabilizeF st tr ↔
      tr.base = .global .stabilize := by
  rcases tr with ⟨g | ⟨d, c, l⟩, a⟩
  · cases g <;> simp [ProofBuilder.Fair]
  · simp [ProofBuilder.Fair]

theorem fair_tickF {ExtraState ExtraTransition Node Context Nonce Task : Type}
    (tickOk : ProofBuilder.AbstractState ExtraState Node → Prop) (fair : Task →
      ProofBuilder.AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → Prop)
    (st : ProofBuilder.AbstractState ExtraState Node)
    (tr : AbstractNetwork.Transition Context Nonce ExtraTransition) :
    ProofBuilder.Fair tickOk fair .tickF st tr ↔
      tr.base = .global .tick ∧ tickOk st := by
  rcases tr with ⟨g | ⟨d, c, l⟩, a⟩
  · cases g <;> simp [ProofBuilder.Fair]
  · simp [ProofBuilder.Fair]

theorem wrapTransition_global_iff {N M Context NN Context0 : Type}
    (fn : Codec.Bytes M → N → ProgramQuery.Argument Context0
        LazySignature → Context)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : Context)
    (st : EnumeratedNetwork.State N) (tr : EnumeratedNetwork.Transition Context0 NN)
    (g : EnumeratedNetwork.GlobalTransition) :
    RestrictNetwork.wrapTransition fn crypto codec ctx0 st tr = .global g ↔
      tr = .global g := by
  rcases tr with g' | ⟨dest, c, l⟩
  · simp [RestrictNetwork.wrapTransition]
  · obtain ⟨c', hw⟩ := wrapTransition_local fn crypto codec ctx0 st dest c l
    simp [hw]

theorem wrap_instantiate {CNode Message Context1 Context2 Nonce Query1 : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (ctx0 : Context1)
    (fn : ProgramQuery.TransparentContext Message Query1 Context1 Context2)
    (iface1 : Interface CNode Message Query1) (cst : EnumeratedNetwork.State CNode)
    (trb : EnumeratedNetwork.Transition Context2 Nonce) :
    RestrictNetwork.wrapTransition (ProgramQuery.instantiateContext iface1 fn)
        crypto codec ctx0
        cst trb = ProofBuilder.restrictTransition fn crypto codec ctx0
        (deriveQuery crypto codec cst trb iface1) trb := by
  rcases trb with g | ⟨dest, c, l⟩
  · rfl
  · simp only [RestrictNetwork.wrapTransition, deriveQuery,
        ProofBuilder.restrictTransition]
    split <;> cases l <;> rfl

theorem queryValidity_derive
    {CNode ExtraState1 Node1 Message Context2 Nonce Query1 : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop) (iface1 : Interface CNode Message Query1)
    (st : ProofBuilder.AbstractState ExtraState1 Node1)
    (cst : EnumeratedNetwork.State CNode) (trb : EnumeratedNetwork.Transition Context2 Nonce)
    (hh : ProofBuilder.honestNodes st.nodes =
        ProofBuilder.honestNodes cst.nodes)
    (hq : ∀ q, deriveQuery crypto codec cst trb iface1 = some q →
      match trb with
      | .local_ dest _ _ => qok1 st dest (EnumeratedNetwork.transitionEvent crypto trb) q
      | .global _ => False) :
    ProofBuilder.QueryValidity crypto codec qok1 st trb
      (deriveQuery crypto codec cst trb iface1) := by
  refine ⟨?_, hq⟩
  rcases trb with g | ⟨dest, c, l⟩
  · simp [deriveQuery]
  · rw [ProofBuilder.honestNodes_eq_map, ProofBuilder.honestNodes_eq_map] at hh
    have hl : st.nodes.length = cst.nodes.length := by
      simpa using congrArg List.length hh
    have he : ∀ i : Nat, (st.nodes[i]?).map Option.isSome =
        (cst.nodes[i]?).map Option.isSome := by
      intro i
      have := congrArg (fun l : List Bool => l[i]?) hh
      simpa [List.getElem?_map] using this
    simp only [deriveQuery]
    have hiff : (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) ↔
        (dest < cst.nodes.length ∧ cst.nodes[dest]!.isSome = true) := by
      rw [hl]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := he dest
        rw [List.getElem?_eq_getElem (hl ▸ h1), List.getElem?_eq_getElem h1]
            at this
        rw [getElem!_pos st.nodes dest (hl ▸ h1)] at h2
        rw [getElem!_pos cst.nodes dest h1]
        simpa [h2] using this.symm
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := he dest
        rw [List.getElem?_eq_getElem (hl ▸ h1), List.getElem?_eq_getElem h1]
            at this
        rw [getElem!_pos cst.nodes dest h1] at h2
        rw [getElem!_pos st.nodes dest (hl ▸ h1)]
        simpa [h2] using this
    split
    next hd => simpa using hiff.2 hd
    next hd => simpa using fun h => hd (hiff.1 h)

theorem semi_reduction_local
      {CNode ExtraState1 ExtraState2 ExtraTransition1 ExtraTransition2 Node1
      Node2 Message Context1 Context2 Nonce Query1 Query2 Task1 Task2 Prefix :
                               Type}
      [Nonempty Context1] (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes Message) (ctx0 : Context1)

    (fn : Codec.Bytes Message → CNode →
      ProgramQuery.Argument Context2 LazySignature → Context1)
    (eqv1 : Context1 → Context1 → Prop)
    (eqv2 : Context2 → Context2 → Prop)

    (less : Order.T Prefix)
    (refst : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1
        Node1 → ExtraState2)
    (refn : Codec.Bytes Message → ProofBuilder.AbstractState ExtraState1 Node1 →
      NodeID → Node1 → Node2)
    (reftr : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition1 →
        Option Query1 → ExtraTransition2)
    (measure : Codec.Bytes Message → Task2 → ProofBuilder.AbstractState
      ExtraState1 Node1 → Prefix × ProofBuilder.AbstractTask Task1)
    (any : Prefix)
    (invar : Cryptosystem Nonce → Codec.Bytes Message →
      ProofBuilder.AbstractState ExtraState1 Node1 → Prop)

    (inner : AbstractNetwork.Internal CNode Message Context1 Nonce)

    (init1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (init2 : ProofBuilder.AbstractState ExtraState2 Node2 → Prop)

    (nextExtra1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → ExtraState1)
    (nextExtra2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → ExtraState2)

    (nextNode1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 →
        NodeID → Node1 → Node1)
    (nextNode2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 →
        NodeID → Node2 → Node2)

    (fair1 : Task1 → ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → Prop)
    (fair2 : Task2 → ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop)

    (tickOk1 : ProofBuilder.AbstractState ExtraState1 Node1 → Prop)
    (tickOk2 : ProofBuilder.AbstractState ExtraState2 Node2 → Prop)

    (qok1 : ProofBuilder.AbstractState ExtraState1 Node1 → NodeID →
      Event → Query1 → Prop)
    (qok2 : ProofBuilder.AbstractState ExtraState2 Node2 → NodeID →
      Event → Query2 → Prop)

    (iface1 : Interface CNode Message Query1)
    (iface2 : Interface CNode Message Query2)

    (cond1 : ProofBuilder.AbstractState ExtraState1 Node1 →
      AbstractNetwork.Transition Context1 Nonce ExtraTransition1 → Prop)
    (cond2 : ProofBuilder.AbstractState ExtraState2 Node2 →
      AbstractNetwork.Transition Context2 Nonce ExtraTransition2 → Prop)

    (st : AbstractNetwork.State CNode
        (ProofBuilder.AbstractState ExtraState1 Node1))
    (tr : AbstractNetwork.Transition Context2 Nonce ExtraTransition1)
    (h1 : SemiReducedConditions crypto codec ctx0 fn eqv1 eqv2 less refst refn
      reftr measure any
      invar init1 init2 nextExtra1 nextExtra2 nextNode1 nextNode2 fair1 fair2
        tickOk1 tickOk2 qok1
      qok2 iface1 iface2 inner cond1 cond2)
    (h2 : SemiReducedConditionsTransitionAt crypto codec ctx0 fn refst refn
      reftr invar nextExtra1
      nextExtra2 nextNode1 tickOk1 qok1 iface1 cond2 st.abs tr st.base)
    (h3 : ProofBuilder.TransparentSemiReducedConditionsStateAt crypto codec
      refst refn invar init1 init2 tickOk1 tickOk2 st.abs) :
    let ref2 := semiAbstractRefinement crypto less refst refn reftr measure any
      invar tickOk1 qok1 iface1

    let spec1 := ProofBuilder.abstractSpec tickOk1 init1 nextExtra1 nextNode1
      fair1
    let spec2 := ProofBuilder.abstractSpec tickOk2 init2 nextExtra2 nextNode2
      fair2

    let xinvar1 := ProofBuilder.CrossInvar crypto tickOk1 qok1 iface1
    let xinvar2 := ProofBuilder.CrossInvar crypto tickOk2 qok2 iface2

    let handle := RestrictProgram.handle fn inner.handle codec
    let espec := spec1 codec
    let _espec2 := spec2 codec
    let exinvar := NetworkAbstraction.EncodeCrossInvar codec xinvar1
    let _exinvar2 := NetworkAbstraction.EncodeCrossInvar codec xinvar2
    let eref2 := ref2 codec

    let trok := fun (st : AbstractNetwork.State CNode
        (ProofBuilder.AbstractState ExtraState1 Node1))
        (tr : AbstractNetwork.Transition Context2 Nonce ExtraTransition1) =>
      RestrictNetwork.ValidTransition fn espec.next exinvar crypto
        addr codec ctx0 handle st tr ∧
      cond2 (eref2.st st) (RestrictNetwork.semiInterpretTransition eref2.tr st
        tr)
    let cspec :=
        RestrictNetwork.abstractSpec fn crypto addr codec ctx0 spec1 xinvar1 inner

    let iref := RestrictNetwork.abstractSemirefinement trok eref2

    SimpleInductive.SemirefinesLocal iref cspec (spec2 codec) st tr := by
  intro ref2 spec1 spec2 xinvar1 xinvar2 handle espec _espec2 exinvar _exinvar2
      eref2 trok cspec iref
  rintro ⟨⟨hcond, hcond2⟩, hinv⟩
  let yatr : AbstractNetwork.Transition Context1 Nonce ExtraTransition1 :=
    { base := RestrictNetwork.wrapTransition fn crypto codec ctx0 st.base
        tr.base, abs := tr.abs }
  have hinv' : invar crypto codec st.abs ∧
      ProofBuilder.CrossInvarAt crypto tickOk1 qok1 iface1 codec
        st.base st.abs := hinv
  have hcond' : ProofBuilder.CrossInvarAt crypto tickOk1 qok1 iface1 codec
      (EnumeratedNetwork.next crypto addr (RestrictProgram.handle fn inner.handle codec)
          st.base tr.base)
      (ProofBuilder.next tickOk1 nextExtra1 nextNode1 st.abs yatr) ∧
      (tr.base = .global .tick → EnumeratedNetwork.TickOk st.base.sched
          st.base.nodes.length) := hcond
  rw [next_wrap_handle fn crypto addr codec ctx0 inner.handle] at hcond'
  have hstep : cspec.next st tr =
      { base := EnumeratedNetwork.next crypto addr (inner.handle codec) st.base yatr.base,
        abs :=
          ProofBuilder.next tickOk1 nextExtra1 nextNode1 st.abs yatr } := by
    show (if ProofBuilder.CrossInvarAt crypto tickOk1 qok1 iface1 codec
        (EnumeratedNetwork.next crypto addr (inner.handle codec) st.base yatr.base)
        (ProofBuilder.next tickOk1 nextExtra1 nextNode1 st.abs yatr) then _
      else st) = _
    split
    · rfl
    next hn => exact absurd hcond'.1 hn
  have hc : invar crypto codec st.abs ∧
      (ProofBuilder.honestNodes st.abs.nodes = ProofBuilder.honestNodes
          st.base.nodes) ∧
      (∀ q, deriveQuery crypto codec st.base tr.base iface1 = some q →
        match tr.base with
        | .local_ dest _ _ =>
          qok1 st.abs dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
        | .global _ => False) ∧
      cond2 (ProofBuilder.semiInterpretStateExtra codec refst refn st.abs)
        { base := tr.base,
          abs := reftr crypto codec st.abs tr
            (deriveQuery crypto codec st.base tr.base iface1) } :=
    ⟨hinv'.1, hinv'.2.2.1.symm,
      deriveQuery_valid crypto codec qok1 iface1 st.base st.abs tr.base
        hinv'.2.2.2.2.2.2.2, hcond2⟩
  have htr := h2 hc
  rw [hstep]
  refine ⟨⟨htr.1, hcond'.1⟩, ?_⟩
  exact semi_interpret_next crypto codec ctx0 fn refst refn reftr invar
    nextExtra1 nextExtra2
    nextNode1 nextNode2 tickOk1 tickOk2 qok1 iface1 cond2 st.abs tr st.base hc
    h2 (fun id => h1.2.2.2.2.2.2.1 st.abs tr st.base id)
    (fun ht => let t1 := hinv'.2.2.2.2.2.2.1 (hcond'.2 ht);
                ⟨t1, h3.2 ⟨hinv'.1, t1⟩⟩)

theorem semi_reduction {CNode Message Nonce Prefix PP1 PP2 PC1 PC2 : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 Message}
    {S2 : ProofBuilder.Sig PP2 PC2 Message}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (cparams : List (Option PP1)) (params : List (Option PP2))

    (ee : ProofBuilder.AbstractEdge S1.ExtraState S2.ExtraState
      S1.ExtraTransition
      S2.ExtraTransition S1.Node S2.Node Message S1.Query S2.Context Nonce
        S1.Task S2.Task Prefix)

    (vx1 : ProofBuilder.Vertex S1 Nonce) (pcall : PC1)
    (vx2 : ProofBuilder.Vertex S2 Nonce) (apcall : PC2)

    (fn : Codec.Bytes Message → CNode →
      ProgramQuery.Argument S2.Context LazySignature → S1.Context)

    (inner : AbstractNetwork.Internal CNode Message S1.Context Nonce)

    (iface1 : Interface CNode Message S1.Query)
    (iface2 : Interface CNode Message S2.Query)
    (cond1 : S1.State → S1.Transition Nonce → Prop)
    (cond2 : S2.State → S2.Transition Nonce → Prop)
    (h : let ctx0 := vx1.ctx0

      let _eqvi1 := vx1.Eqvqy
      let _eqvi2 := vx2.Eqvqy
      let eqv1 := vx1.Eqvctx
      let eqv2 := vx2.Eqvctx
      let init1 := ProofBuilder.InitAt cparams (vx1.Init pcall cparams)
      let init2 := ProofBuilder.InitAt params (vx2.Init apcall params)
      let tickOk1 := vx1.Tickp
      let tickOk2 := vx2.Tickp
      let qok1 := (vx1.Qyp crypto codec pcall)
      let qok2 := (vx2.Qyp crypto codec apcall)
      let nextExtra1 := (vx1.extra' crypto codec pcall)
      let nextExtra2 := (vx2.extra' crypto codec apcall)
      let nextNode1 := (vx1.node' crypto codec pcall)
      let nextNode2 := (vx2.node' crypto codec apcall)
      let fair1 := (vx1.Fair crypto codec pcall)
      let fair2 := (vx2.Fair crypto codec apcall)

      let less := ee.Less
      let refst := ee.refst
      let refn := ee.refn
      let reftr := ee.reftr
      let measure := ee.measure
      let invar := ee.Invar
      let any := ee.pfx0

      SemiReducedConditions crypto codec ctx0 fn eqv1 eqv2 less refst refn reftr
        measure any invar
        init1 init2 nextExtra1 nextExtra2 nextNode1 nextNode2 fair1 fair2
          tickOk1 tickOk2 qok1 qok2
        iface1 iface2 inner cond1 cond2) :
    let ctx0 := vx1.ctx0

    let _eqvi1 := vx1.Eqvqy
    let _eqvi2 := vx2.Eqvqy
    let eqv1 := vx1.Eqvctx
    let eqv2 := vx2.Eqvctx
    let init1 := ProofBuilder.InitAt cparams (vx1.Init pcall cparams)
    let init2 := ProofBuilder.InitAt params (vx2.Init apcall params)
    let tickOk1 := vx1.Tickp
    let tickOk2 := vx2.Tickp
    let qok1 := (vx1.Qyp crypto codec pcall)
    let qok2 := (vx2.Qyp crypto codec apcall)
    let nextExtra1 := (vx1.extra' crypto codec pcall)
    let nextExtra2 := (vx2.extra' crypto codec apcall)
    let nextNode1 := (vx1.node' crypto codec pcall)
    let nextNode2 := (vx2.node' crypto codec apcall)
    let fair1 := (vx1.Fair crypto codec pcall)
    let fair2 := (vx2.Fair crypto codec apcall)

    let less := ee.Less
    let refst := ee.refst
    let refn := ee.refn
    let reftr := ee.reftr
    let measure := ee.measure
    let invar := ee.Invar
    let any := ee.pfx0

    SemiSoundnessConditions crypto addr codec ctx0 fn eqv1 eqv2 less refst refn reftr
      measure any invar
      inner init1 init2 nextExtra1 nextExtra2 nextNode1 nextNode2 fair1 fair2
        tickOk1 tickOk2 qok1
      qok2 iface1 iface2 cond1 cond2 := by
  intro ctx0 eqvi1 eqvi2 eqv1 eqv2 init1 init2 tickOk1 tickOk2 qok1 qok2
    nextExtra1 nextExtra2
    nextNode1 nextNode2 fair1 fair2 less refst refn reftr measure invar any
  have h0 := h
  obtain ⟨hce, hcep, hwf, hstate, hquery, htrans, hnode, htask, hctx⟩ := h
  have hcOf : ∀ (st : AbstractNetwork.State CNode
      (ProofBuilder.AbstractState S1.ExtraState S1.Node))
      (trb : EnumeratedNetwork.Transition S2.Context Nonce),
      invar crypto codec st.abs ∧
        ProofBuilder.CrossInvarAt crypto tickOk1 qok1 iface1 codec
          st.base st.abs →
      invar crypto codec st.abs ∧
        (ProofBuilder.honestNodes st.abs.nodes = ProofBuilder.honestNodes
            st.base.nodes) ∧
        (∀ q, deriveQuery crypto codec st.base trb iface1 = some q →
          DerivedQueryOk crypto codec qok1 st.abs trb q) := fun st trb hinv =>
    ⟨hinv.1, hinv.2.2.1.symm,
      deriveQuery_valid crypto codec qok1 iface1 st.base st.abs trb
        hinv.2.2.2.2.2.2.2⟩
  have hstepOf : ∀ (st : AbstractNetwork.State CNode
      (ProofBuilder.AbstractState S1.ExtraState S1.Node))
      (tr : AbstractNetwork.Transition S2.Context Nonce S1.ExtraTransition),
      invar crypto codec st.abs ∧
        ProofBuilder.CrossInvarAt crypto tickOk1 qok1 iface1 codec
          st.base st.abs →
      (tr.base = .global .tick → EnumeratedNetwork.TickOk st.base.sched
          st.base.nodes.length) →
      cond2 (ProofBuilder.semiInterpretStateExtra codec refst refn st.abs)
        { base := tr.base,
          abs := reftr crypto codec st.abs tr
            (deriveQuery crypto codec st.base tr.base iface1) } →
      let yatr : AbstractNetwork.Transition S1.Context Nonce
        S1.ExtraTransition :=
        { base := RestrictNetwork.wrapTransition fn crypto codec ctx0
            st.base tr.base,
          abs := tr.abs }
      invar crypto codec (ProofBuilder.next tickOk1 nextExtra1 nextNode1 st.abs
          yatr) ∧
      ProofBuilder.semiInterpretStateExtra codec refst refn
          (ProofBuilder.next tickOk1 nextExtra1 nextNode1 st.abs yatr) =
        ProofBuilder.next tickOk2 nextExtra2 nextNode2
          (ProofBuilder.semiInterpretStateExtra codec refst refn st.abs)
          { base := tr.base,
            abs := reftr crypto codec st.abs tr
              (deriveQuery crypto codec st.base tr.base iface1) } :=
    fun st tr hinv htk hcond2 =>
    let hc := hcOf st tr.base hinv
    ⟨(htrans st.abs tr st.base ⟨hc.1, hc.2.1, hc.2.2, hcond2⟩).1,
      semi_interpret_next crypto codec ctx0 fn refst refn reftr invar
        nextExtra1 nextExtra2
        nextNode1 nextNode2 tickOk1 tickOk2 qok1 iface1 cond2 st.abs tr st.base
          ⟨hc.1, hc.2.1, hc.2.2, hcond2⟩
        (htrans st.abs tr st.base) (fun id => hnode st.abs tr st.base id)
        (fun ht => let t1 := hinv.2.2.2.2.2.2.1 (htk ht);
                    ⟨t1, (hstate st.abs).2 ⟨hinv.1, t1⟩⟩)⟩
  refine ⟨hce, hcep, ⟨hwf, ?init, ?loc, ?task⟩, ?uinit, ?unext, ?ctx⟩
  case init =>
    rintro st ⟨-, ⟨ht0, hi1⟩, hx⟩
    obtain ⟨hinv, hi2⟩ := (hstate st.abs).1 hi1
    exact ⟨⟨hinv, hx⟩, ht0, hi2⟩
  case loc =>
    intro st tr
    exact semi_reduction_local crypto addr codec ctx0 fn eqv1 eqv2 less refst refn
      reftr measure any invar
      inner init1 init2 nextExtra1 nextExtra2 nextNode1 nextNode2 fair1 fair2
        tickOk1 tickOk2 qok1
      qok2 iface1 iface2 cond1 cond2 st tr h0 (htrans st.abs tr st.base)
      (hstate st.abs)
  case uinit =>
    rintro st ⟨-, ⟨-, hi1⟩, hx⟩
    exact semi_crossInvar crypto codec refst refn invar init1 init2 tickOk1
      tickOk2 qok1 qok2 iface1
      iface2 st.base st.abs hx ((hstate st.abs).1 hi1).1 (hstate st.abs) hquery
  case unext =>
    rintro st tr ⟨-, hinv, hcond, hcond2⟩
    obtain ⟨hinv', heq⟩ := hstepOf st tr hinv hcond.2 hcond2
    show ProofBuilder.CrossInvarAt crypto tickOk2 qok2 iface2 codec
      (EnumeratedNetwork.next crypto addr (RestrictProgram.handle fn inner.handle codec)
          st.base tr.base)
      (ProofBuilder.next tickOk2 nextExtra2 nextNode2
        (ProofBuilder.semiInterpretStateExtra codec refst refn st.abs)
        { base := tr.base,
          abs := reftr crypto codec st.abs tr
            (deriveQuery crypto codec st.base tr.base iface1) })
    rw [← heq]
    exact semi_crossInvar crypto codec refst refn invar init1 init2 tickOk1
      tickOk2 qok1 qok2 iface1 iface2 _ _ hcond.1 hinv' (hstate _) hquery
  case ctx =>
    rintro st tr ⟨hinv, hcond2⟩
    have hc := hcOf st tr.base hinv
    exact hctx st.abs tr st.base ⟨hc.1, hc.2.1, hc.2.2, hcond2⟩
  case task =>
    rintro atask st tr ⟨⟨hcond, hcond2⟩, hinv⟩
    have hstep := abstractSpec_next_valid fn crypto addr codec ctx0
      (ProofBuilder.abstractSpec tickOk1 init1 nextExtra1 nextNode1 fair1)
      (ProofBuilder.CrossInvar crypto tickOk1 qok1 iface1) inner st tr hcond
    have hstep' := congrArg AbstractNetwork.State.abs hstep
    simp only [RestrictNetwork.abstractSemirefinement,
      semiAbstractRefinement, semiMeasure,
      RestrictNetwork.semiInterpretTransition, semiInterpretTransition,
        semiInterpretState,
      ProofBuilder.abstractSpec, RestrictNetwork.abstractSpec,
        SpecNext.spec, SpecNext.Fair,
      AbstractNetwork.spec, AbstractNetwork.Fair,
        RestrictNetwork.abstractTransition] at hstep' ⊢
    rcases atask with _ | _ | t
    · by_cases hS : tr.base = .global .stabilize
      · exact Or.inl ((fair_stabilizeF _ _ _ _).2 hS)
      · refine Or.inr (Or.inr ⟨fun hf => hS ?_, rfl, rfl⟩)
        exact
          (wrapTransition_global_iff fn crypto codec ctx0 st.base tr.base _).1
          ((fair_stabilizeF _ _ _ _).1 hf)
    · by_cases hT : tr.base = .global .tick ∧ tickOk1 st.abs
      · exact Or.inl
            ((fair_tickF _ _ _ _).2 ⟨hT.1, (hstate st.abs).2 ⟨hinv.1, hT.2⟩⟩)
      · refine Or.inr (Or.inr ⟨fun hf => hT ?_, rfl, rfl⟩)
        obtain ⟨h1, h2⟩ := (fair_tickF _ _ _ _).1 hf
        exact ⟨(wrapTransition_global_iff fn crypto codec ctx0 st.base
            tr.base _).1 h1, h2⟩
    · rw [hstep']
      have hc := hcOf st tr.base hinv
      have hT := htask t st.abs tr st.base ⟨hc.1, hc.2.1, hc.2.2, hcond2⟩
      exact hT

theorem transparent_semi_reduction
    {CNode Message Nonce Prefix PP1 PP2 PC1 PC2 : Type}
    {S1 : ProofBuilder.Sig PP1 PC1 Message}
    {S2 : ProofBuilder.Sig PP2 PC2 Message}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)

    (ee : ProofBuilder.AbstractEdge S1.ExtraState S2.ExtraState
      S1.ExtraTransition
      S2.ExtraTransition S1.Node S2.Node Message S1.Query S2.Context Nonce
        S1.Task S2.Task Prefix)

    (fn : ProgramQuery.TransparentContext Message S1.Query
        S1.Context S2.Context)
    (iface2 : ProgramQuery.TransparentInterface Message S1.Query S2.Query)

    (cparams : List (Option PP1)) (params : List (Option PP2))
    (vx1 : ProofBuilder.Vertex S1 Nonce) (pcall : PC1)
    (vx2 : ProofBuilder.Vertex S2 Nonce) (apcall : PC2)

    (inner : AbstractNetwork.Internal CNode Message S1.Context Nonce)
    (iface1 : Interface CNode Message S1.Query)
    (cs1 : S1.ContextStep Nonce) (cs2 : S2.ContextStep Nonce)
    (hpat : ProofBuilder.honestNodes cparams = ProofBuilder.honestNodes params)
    (h1 : Equivalence_.Relation vx1.Eqvqy)
    (h2 : ProofBuilder.QueryEquivalence crypto codec vx1.Eqvqy iface1)
    (h3 : ProofBuilder.TransparentSemiReducedConditions crypto codec ee fn
      iface2 cparams params vx1 pcall vx2 apcall cs1 cs2) :
    (let iface := ProgramQuery.instantiateInterface iface1 iface2
     ProofBuilder.QueryEquivalence crypto codec vx2.Eqvqy iface) ∧
    ProofBuilder.QueryValidCompatible vx2.Eqvqy (vx2.Qyp crypto codec apcall) ∧
    Equivalence_.Relation vx2.Eqvqy ∧
    (let _eqvi1 := vx1.Eqvqy
     let _eqvi2 := vx2.Eqvqy
     let eqv1 := vx1.Eqvctx
     let eqv2 := vx2.Eqvctx
     let init1 := ProofBuilder.InitAt cparams (vx1.Init pcall cparams)
     let init2 := ProofBuilder.InitAt params (vx2.Init apcall params)
     let tickOk1 := vx1.Tickp
     let tickOk2 := vx2.Tickp
     let qok1 := (vx1.Qyp crypto codec pcall)
     let qok2 := (vx2.Qyp crypto codec apcall)
     let nextExtra1 := (vx1.extra' crypto codec pcall)
     let nextExtra2 := (vx2.extra' crypto codec apcall)
     let nextNode1 := (vx1.node' crypto codec pcall)
     let nextNode2 := (vx2.node' crypto codec apcall)
     let fair1 := (vx1.Fair crypto codec pcall)
     let fair2 := (vx2.Fair crypto codec apcall)

     let less := ee.Less
     let refst := ee.refst
     let refn := ee.refn
     let reftr := ee.reftr
     let measure := ee.measure
     let invar := ee.Invar

     let impl := ProgramQuery.instantiateContext iface1 fn
     let iface := ProgramQuery.instantiateInterface iface1 iface2
     SemiReducedConditions crypto codec vx1.ctx0 impl eqv1 eqv2 less refst
       refn reftr measure
       ee.pfx0 invar init1 init2 nextExtra1 nextExtra2 nextNode1 nextNode2
         fair1 fair2 tickOk1
       tickOk2 qok1 qok2 iface1 iface inner
       (ProofBuilder.ContextStepAt cs1 crypto codec pcall)
       (ProofBuilder.ContextStepAt cs2 crypto codec apcall)) := by
  obtain ⟨hwf, hrel2, hqcc, hqep, hcep, hqvc, hstate, hquery, htrans,
      hnode, htask, hctx⟩ := h3
  have hQE : ProofBuilder.QueryEquivalence crypto codec vx2.Eqvqy
      (ProgramQuery.instantiateInterface iface1 iface2) := by
    intro node evt honest signed time
    exact hqep evt _ _ (h2 node evt honest signed time)
  have hstate' : ProofBuilder.TransparentSemiReducedConditionsState crypto codec
      ee.refst ee.refn ee.Invar
        (ProofBuilder.InitAt cparams (vx1.Init pcall cparams))
        (ProofBuilder.InitAt params (vx2.Init apcall params))
      vx1.Tickp vx2.Tickp := by
    intro st
    refine ⟨fun hi => ?_, (hstate st).2⟩
    obtain ⟨hinv, hi2⟩ := (hstate st).1 hi
    refine ⟨hinv, ?_, hi2⟩
    simp only [ProofBuilder.semiInterpretStateExtra,
        honestNodes_semiInterpretNodes]
    exact hi.1.trans hpat
  refine ⟨hQE, hqvc, hrel2, ?ce, ?cep, hwf, hstate', ?q, ?tr, ?trn, ?task, ?ctx⟩
  case ce =>
    intro node inputb honest signed time
    exact Or.inr
        (hqcc inputb.evt inputb.ctx _ _ (h2 node inputb.evt honest signed time))
  case cep =>
    intro node inputb honest signed time ctx hctx
    have hq := h2 node inputb.evt honest signed time
    have hqq := h1.2 _ _ _ ⟨hq, (h1.1 _ _).1 hq⟩
    exact hcep inputb.evt _ inputb.ctx ctx ⟨hqq, hctx⟩
  case q =>
    intro st honest signed time evt id node hc
    exact hquery st id evt _ hc
  case tr =>
    rintro st tr cst ⟨hinv, hh, hq, hcond⟩
    have := htrans st tr (deriveQuery crypto codec cst tr.base iface1)
      ⟨hinv, queryValidity_derive crypto codec
          (vx1.Qyp crypto codec pcall) iface1 st cst tr.base hh hq, hcond⟩
    simp only [] at this ⊢
    rw [wrap_instantiate]
    exact this
  case trn =>
    intro st tr cst id h
    have := hnode st tr (deriveQuery crypto codec cst tr.base iface1) id
      ⟨h.1, queryValidity_derive crypto codec (vx1.Qyp crypto codec pcall)
        iface1 st cst tr.base h.2.2.2.1 h.2.2.2.2.1, h.2.1, h.2.2.1,
        h.2.2.2.2.2⟩
    simp only [] at this ⊢
    rw [wrap_instantiate]
    exact this
  case task =>
    rintro atask st tr cst ⟨hinv, hh, hq, hcond⟩
    have := htask atask st tr (deriveQuery crypto codec cst tr.base iface1)
      ⟨hinv, queryValidity_derive crypto codec
          (vx1.Qyp crypto codec pcall) iface1 st cst tr.base hh hq, hcond⟩
    simp only [] at this ⊢
    rw [wrap_instantiate]
    exact this
  case ctx =>
    rintro st tr cst ⟨hinv, hh, hq, hcond⟩
    have := hctx st tr (deriveQuery crypto codec cst tr.base iface1)
      ⟨hinv, queryValidity_derive crypto codec
          (vx1.Qyp crypto codec pcall) iface1 st cst tr.base hh hq, hcond⟩
    show ProofBuilder.ContextStepAt cs1 crypto codec pcall st
      { base := RestrictNetwork.wrapTransition
          (ProgramQuery.instantiateContext iface1 fn) crypto codec vx1.ctx0 cst
          tr.base,
        abs := tr.abs }
    rw [wrap_instantiate]
    exact this

end AbstractProtocolImplementation
