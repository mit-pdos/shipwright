import Framework.Link.Abstract
import Framework.Link.Params
import Framework.Netop.Spec.JoinNetwork
import Framework.Pbftaux.Spec.JoinNetwork2
import Framework.Std.Program.ProgramBuilder

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)

namespace ProofBuilder

def networkProgram {PP N M C Q : Type}
    (prog : ProgramBuilder.Leaf PP N Buffer M C
        LazySignature Q) : NetworkAbstraction.Program PP N M C :=
  ⟨prog.init, prog.empty, prog.handle⟩

structure Spec {PP PC M : Type} (S : Sig PP PC M) (NN : Type) where
  ParamsOk : List (Option PP) → Prop
  vx : Vertex S NN

structure Spec.Builder {PP PC M : Type} (S : Sig PP PC M) (NN : Type)
    extends Spec S NN where
  ParamsOk := Params.Agree S.toPublic

abbrev Spec.build {PP PC M : Type} {S : Sig PP PC M} {NN : Type}
    (b : Spec.Builder S NN) : Spec S NN :=
  b.toSpec

structure Leaf (N NN O : Type) {PP PC M : Type} (S : Sig PP PC M) where
  prog : ProgramBuilder.Leaf PP N Buffer M S.Context LazySignature S.Query
  spec : Spec S NN
  priv : Cryptosystem NN → PC
  rte : (crypto : Cryptosystem NN) → EnumeratedNetwork.Addresses crypto.members →
    Route PP N S.ExtraState S.ExtraTransition S.Node M S.Context NN S.Task O
  ImplParamsOk : Runtime.Directory → List (Option PP) → Prop := fun _ _ => True
  ContextStep : S.ContextStep NN := none

def LeafOkFor {PP N M PC NN O : Type} {S : Sig PP PC M} [DecidableEq M]
    (t : Leaf N NN O S) (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes M) (params : List (Option PP)) : Prop :=
  let nprog := networkProgram t.prog
  t.ImplParamsOk (crypto.directory addr) params →
  t.spec.ParamsOk params ∧ Codec.Invertible codec →
    ReducedConditions crypto addr codec params (t.rte crypto addr) nprog t.prog.iface
      t.spec.vx (t.priv crypto) t.ContextStep

def LeafOk {PP N M PC NN O : Type} {S : Sig PP PC M} [DecidableEq M]
    (t : Leaf N NN O S) : Prop :=
  Codec.Invertible t.prog.codec ∧
  JoinNetwork.InertUnderTimeout (networkProgram t.prog) ∧
  JoinNetwork.EmptyIsInit (networkProgram t.prog) ∧
  (∀ crypto addr codec params, LeafOkFor t crypto addr codec params)

structure Edge (NN O : Type) {PP PC APP APC M : Type} (S : Sig PP PC M)
    (AS : Sig APP APC M) where
  ref : PC → List (Option APP) → Cryptosystem NN →
    AbstractEdge S.ExtraState AS.ExtraState S.ExtraTransition AS.ExtraTransition
      S.Node AS.Node M S.Query AS.Context NN S.Task AS.Task O
  cspec : Spec S NN
  aspec : Spec AS NN
  apcall : PC → APC
  prog : ProgramBuilder.Edge M PP APP S.Context S.Query AS.Context AS.Query
  ImplParamsOk : Runtime.Directory → List (Option APP) → Prop := fun _ _ => True
  cContextStep : S.ContextStep NN := none
  aContextStep : AS.ContextStep NN := none

def mapParams {PP APP : Type} (pp : APP → PP) (params : List (Option APP)) :
    List (Option PP) :=
  Dafny.Seq.gen params.length (fun i : Fin params.length =>
    match params[i] with
    | some v => some (pp v)
    | none => none)

def TreeAddEdgeImplParamsOk {PP APP : Type}
    (own : Runtime.Directory → List (Option APP) → Prop) (pp : APP → PP)
    (child : Runtime.Directory → List (Option PP) → Prop)
    (dir : Runtime.Directory) (params : List (Option APP)) : Prop :=
  own dir params ∧ child dir (mapParams pp params)

def EdgeOkFor {M PP PC APP APC NN O : Type} {S : Sig PP PC M}
    {AS : Sig APP APC M} [DecidableEq M] (e : Edge NN O S AS) (pcall : PC)
    (crypto : Cryptosystem NN) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes M) (params : List (Option APP)) : Prop :=
  e.ImplParamsOk (crypto.directory addr) params →
  (e.aspec.ParamsOk params → e.cspec.ParamsOk (mapParams e.prog.pp params)) ∧
  TransparentSemiReducedConditions crypto codec (e.ref pcall params crypto)
    e.prog.ctx e.prog.qy (mapParams e.prog.pp params) params
      e.cspec.vx pcall e.aspec.vx (e.apcall pcall) e.cContextStep e.aContextStep

def EdgeOk {M PP PC APP APC NN O : Type} {S : Sig PP PC M} {AS : Sig APP APC M}
    [DecidableEq M] (e : Edge NN O S AS) : Prop :=
  ∀ pcall crypto addr codec params, EdgeOkFor e pcall crypto addr codec params

structure Tree (N NN O : Type) {PP PC M : Type} (S : Sig PP PC M) where
  prog : ProgramBuilder.Leaf PP N Buffer M S.Context LazySignature S.Query
  spec : Spec S NN
  priv : Cryptosystem NN → PC
  ref : (crypto : Cryptosystem NN) → EnumeratedNetwork.Addresses crypto.members →
    List (Option PP) → NetworkAbstraction.AbstractRefinement N M S.Context NN S.State
      S.ExtraTransition (AbstractTask S.Task) O
  ImplParamsOk : Runtime.Directory → List (Option PP) → Prop
  ContextStep : S.ContextStep NN

def Tree.Admits {N M PC NN O : Type} {PP : Type} {S : Sig PP PC M}
    (t : Tree N NN O S) (dir : Runtime.Directory)
    (params : List (Option PP)) : Prop :=
  t.spec.ParamsOk params ∧ t.ImplParamsOk dir params

def nodesOverNat {K N : Type} (nodes : List (Option (K → Option N))) (k : K) :
    List (Option N) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some m => if h :
        Dafny.IMap.Mem m k then some (Dafny.IMap.get m k h) else none
    | none => none)

theorem nodesOverNat_spec {K N : Type} (nodes : List (Option (K → Option N)))
    (k : K) : nodes.length = (nodesOverNat nodes k).length := by
  simp [nodesOverNat]

abbrev overNat {PP PC M : Type} (S : Sig PP PC M) (MPP : Type) :
    Sig MPP PC (Nat × M) where
  ExtraState := Nat → Option S.ExtraState
  ExtraTransition := Nat → S.ExtraTransition
  Node := Nat → Option S.Node
  Context := JoinProgram.MapContext Nat S.Context
  Query := ProgramBuilder.NatQuery S.Query
  Task := Nat × S.Task

abbrev OverNatState {PP PC M : Type} (S : Sig PP PC M) : Type :=
  AbstractState (Nat → Option S.ExtraState) (Nat → Option S.Node)

abbrev OverNatTransition {PP PC M : Type} (S : Sig PP PC M) (NN : Type) :
    Type :=
  AbstractNetwork.Transition (JoinProgram.MapContext Nat S.Context) NN
    (Nat → S.ExtraTransition)

def TreeOverNatParamsOk {MPP PP : Type} (paramsok : List (Option PP) → Prop)
    (pgen : Nat → MPP → PP) (pp : List (Option MPP)) : Prop :=
  ∀ k : Nat, paramsok (JoinNetwork.computeParams pp pgen k)

def TreeOverNatQueryEquivAt {PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN) (qy : ProgramBuilder.NatQuery S.Query)
    (qy' : ProgramBuilder.NatQuery S.Query) (key : Nat) : Prop :=
  vx.Eqvqy (qy.fn key) (qy'.fn key)

def TreeOverNatQueryEquiv {PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN) (qy : ProgramBuilder.NatQuery S.Query)
    (qy' : ProgramBuilder.NatQuery S.Query) : Prop :=
  ∀ key : Nat, TreeOverNatQueryEquivAt vx qy qy' key

def TreeOverNatQueryValidAt {PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M))
    (pcall : PC) (st : OverNatState S) (id : NodeID) (evt : Event)
    (kqy : ProgramBuilder.NatQuery S.Query) (key : Nat) : Prop :=
  ∃ h : Dafny.IMap.Mem st.extra key,
    let stk : S.State :=
      ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra key h,
          nodesOverNat st.nodes key⟩
    let evtk := JoinProgram.eventFor key codec.dec evt
    vx.Qyp crypto (JoinProgram.codecAt codec key) pcall stk id evtk (kqy.fn key)

def TreeOverNatQueryValid {PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M))
    (pcall : PC) (st : OverNatState S) (id : NodeID)
    (evt : Event) (kqy : ProgramBuilder.NatQuery S.Query) : Prop :=
  ∀ key : Nat, TreeOverNatQueryValidAt vx crypto codec pcall st id evt kqy key

def wrapTransition {M Context NN AS AN : Type}
    (_crypto : Cryptosystem NN) (_codec : Codec.Bytes M)
    (ctx0 : Context) (st : AbstractState (Nat → Option AS) (Nat → Option AN))
    (tr : EnumeratedNetwork.Transition Context NN) : EnumeratedNetwork.Transition Context NN :=
  match tr with
  | .global g => .global g
  | .local_ dest ctx l =>
    let «local» := fun (c : Context) =>
      match l with
      | .interrupt => EnumeratedNetwork.Transition.local_ dest c .interrupt
      | .timeout time => .local_ dest c (.timeout time)
      | .message created src msg presigs =>
          .local_ dest c (.message created src msg presigs)
    if h : dest < st.nodes.length then
      if (st.nodes[dest]'h).isSome then
        «local» ctx
      else
        «local» ctx0
    else
      «local» ctx0

def overNatContext0 {PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN) (_key : Nat) : S.Context :=
  vx.ctx0

def treeOverNatVertexNodeKey {PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M))
    (pcall : PC) (st : OverNatState S)
    (tr : OverNatTransition S NN) (id : NodeID)
    (extra : S.ExtraState) (node : S.Node) (key : Nat) : S.Node :=
  let kctx := overNatContext0 vx
  let ctx0 : JoinProgram.MapContext Nat S.Context :=
    { iter := [], kctx := kctx }
  let stk : S.State :=
    ⟨st.stable, st.delay, st.time, extra, nodesOverNat st.nodes key⟩
  let rtr0 := wrapTransition crypto codec ctx0 st tr.base
  let rtr : OverNatTransition S NN := { base := rtr0, abs := tr.abs }
  let trk := JoinNetwork.transitionAt codec rtr key
  match trk.base with
  | .global .noop => node
  | _ => vx.node' crypto (JoinProgram.codecAt codec key) pcall stk trk id node

def treeOverNatVertexNode {PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M))
    (pcall : PC) (st : OverNatState S) (tr : OverNatTransition S NN)
    (id : NodeID) (node : (Nat → Option S.Node)) : (Nat → Option S.Node) :=
  fun (key : Nat) =>
    if h : Dafny.IMap.Mem st.extra key ∧ Dafny.IMap.Mem node key then
      some (treeOverNatVertexNodeKey vx crypto codec pcall st tr id
        (Dafny.IMap.get st.extra key h.1) (Dafny.IMap.get node key h.2) key)
    else
      none

def TreeOverNatQueryTickOk {PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN) (st : OverNatState S) : Prop :=
  ∀ key : Nat, ∀ h : Dafny.IMap.Mem st.extra key,
    let stk : S.State :=
      ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra key h,
          nodesOverNat st.nodes key⟩
    vx.Tickp stk

def KeyInNodes {Key Node : Type} (nodes : List (Option (Key → Option Node)))
    (key : Key) : Prop :=
  ∀ id : NodeID, ∀ h : id < nodes.length, ∀ hs : (nodes[id]'h).isSome,
    Dafny.IMap.Mem ((nodes[id]'h).get hs) key

def TreeOverNatInitAt {MPP PP M PC NN : Type} {S : Sig PP PC M}
    (pgen : Nat → MPP → PP) (vx : Vertex S NN)
    (pcall : PC) (params : List (Option MPP)) (st : (overNat S MPP).State)
    (key : Nat) : Prop :=
  ∃ h : Dafny.IMap.Mem st.extra key,
    KeyInNodes st.nodes key ∧
    (let stk : S.State :=
      ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra key h,
          nodesOverNat st.nodes key⟩
     PublicInit (JoinNetwork.computeParams params pgen key)
       (vx.Init pcall (JoinNetwork.computeParams params pgen key)) stk)

def TreeOverNatInit {MPP PP M PC NN : Type} {S : Sig PP PC M}
    (pgen : Nat → MPP → PP)
    (vx : Vertex S NN) (pcall : PC) (params : List (Option MPP))
    (st : (overNat S MPP).State) : Prop :=
  ∀ key : Nat, TreeOverNatInitAt pgen vx pcall params st key

def treeOverNatVertexExtraKey {PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M))
    (pcall : PC) (st : OverNatState S)
    (tr : OverNatTransition S NN) (extra : S.ExtraState)
    (key : Nat) : S.ExtraState :=
  let kctx := overNatContext0 vx
  let ctx0 : JoinProgram.MapContext Nat S.Context :=
    { iter := [], kctx := kctx }
  let stk : S.State :=
    ⟨st.stable, st.delay, st.time, extra, nodesOverNat st.nodes key⟩
  let rtr0 := wrapTransition crypto codec ctx0 st tr.base
  let rtr : OverNatTransition S NN := { base := rtr0, abs := tr.abs }
  let trk := JoinNetwork.transitionAt codec rtr key
  match trk.base with
  | .global .noop => stk.extra
  | _ => vx.extra' crypto (JoinProgram.codecAt codec key) pcall stk trk

def treeOverNatVertexExtra {PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M))
    (pcall : PC) (st : OverNatState S) (tr : OverNatTransition S NN) :
    (Nat → Option S.ExtraState) :=
  fun (key : Nat) =>
    if h : Dafny.IMap.Mem st.extra key then
      some (treeOverNatVertexExtraKey vx crypto codec pcall st tr
        (Dafny.IMap.get st.extra key h) key)
    else
      none

def TreeOverNatVertexFair {PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M))
    (pcall : PC) : Nat × S.Task →
      OverNatState S → OverNatTransition S NN → Prop :=
  let kctx := overNatContext0 vx
  let ctx0 : JoinProgram.MapContext Nat S.Context :=
    { iter := [], kctx := kctx }

  fun (ktask : Nat × S.Task) (st : OverNatState S)
      (tr : OverNatTransition S NN) =>
    let (key, task) := ktask
    ∀ h : Dafny.IMap.Mem st.extra key,
      let stk : S.State :=
        ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra key h,
            nodesOverNat st.nodes key⟩
      let rtr0 := wrapTransition crypto codec ctx0 st tr.base
      let rtr : OverNatTransition S NN := { base := rtr0, abs := tr.abs }
      let trk := JoinNetwork.transitionAt codec rtr key
      vx.Fair crypto (JoinProgram.codecAt codec key) pcall task stk trk

def treeOverNatContext0 {PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN) : JoinProgram.MapContext Nat S.Context :=
  { iter := [], kctx := overNatContext0 vx }

def OverNatEquiv {PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN) (_key : Nat) : S.Context → S.Context → Prop :=
  vx.Eqvctx

def TreeOverNatContextEquiv {PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN) : JoinProgram.MapContext Nat S.Context →
      JoinProgram.MapContext Nat S.Context → Prop :=
  JoinNetwork.MapContextEquiv (OverNatEquiv vx)

def TreeOverNatContextStepAt {PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN) (C : S.ContextStepP NN)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M))
    (pcall : PC) (st : OverNatState S) (tr : OverNatTransition S NN) : Prop :=
  let kctx := overNatContext0 vx
  let ctx0 : JoinProgram.MapContext Nat S.Context :=
    { iter := [], kctx := kctx }
  ∀ key : Nat, ∀ h : Dafny.IMap.Mem st.extra key,
    let stk : S.State :=
      ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra key h,
          nodesOverNat st.nodes key⟩
    let rtr0 := wrapTransition crypto codec ctx0 st tr.base
    let rtr : OverNatTransition S NN := { base := rtr0, abs := tr.abs }
    let trk := JoinNetwork.transitionAt codec rtr key
    C crypto (JoinProgram.codecAt codec key) pcall stk trk

def treeOverNatContextStep {MPP PP M PC NN : Type} {S : Sig PP PC M}
    (vx : Vertex S NN) (cs : S.ContextStep NN) :
    (overNat S MPP).ContextStep NN :=
  match cs with
  | none => none
  | some C => some (TreeOverNatContextStepAt vx C)

def treeOverNatVertex {MPP PP M PC NN : Type} {S : Sig PP PC M}
    (pgen : Nat → MPP → PP) (vx : Vertex S NN) : Vertex (overNat S MPP) NN :=
  { ctx0 := treeOverNatContext0 vx,
    Eqvctx := TreeOverNatContextEquiv vx,
    Eqvqy := TreeOverNatQueryEquiv vx,
    Init := TreeOverNatInit pgen vx,
    Tickp := TreeOverNatQueryTickOk vx,
    Qyp := TreeOverNatQueryValid vx,
    extra' := treeOverNatVertexExtra vx,
    node' := treeOverNatVertexNode vx,
    Fair := TreeOverNatVertexFair vx }

def TreeFrom2ParamsOk {PP0 PP1 : Type} (ok0 : List (Option PP0) → Prop)
    (ok1 : List (Option PP1) → Prop) (params : List (Option (PP0 × PP1))) :
    Prop :=
  let params0 := JoinNetwork2.computeParams0 params
  let params1 := JoinNetwork2.computeParams1 params
  ok0 params0 ∧ ok1 params1

end ProofBuilder
