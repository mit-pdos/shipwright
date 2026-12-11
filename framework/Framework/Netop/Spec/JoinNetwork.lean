import Framework.Netaux.NetworkAbstraction
import Framework.Progop.JoinProgram

open EnumeratedNetwork (LazySignature Buffer)

namespace JoinNetwork

def computeParams {K MPP PP : Type} (params : List (Option MPP))
    (pgen : K → MPP → PP) (k : K) : List (Option PP) :=
  Dafny.Seq.gen params.length (fun id : Fin params.length =>
    match params[id] with
    | some p => some (pgen k p)
    | none => none)

theorem computeParams_spec {K MPP PP : Type} (params : List (Option MPP))
    (pgen : K → MPP → PP)
    (k : K) : (computeParams params pgen k).length = params.length := by
  simp [computeParams]

def MapContextKeysEquiv {K C : Type} (eqv : K → C → C → Prop) (kctx : K → C)
    (kctx' : K → C) : Prop :=
  ∀ k, eqv k (kctx k) (kctx' k)

def MapContextEquiv {K C : Type} (eqv : K → C → C → Prop)
    (ctx : JoinProgram.MapContext K C) (ctx' : JoinProgram.MapContext K C) :
    Prop :=
  ctx.iter = ctx'.iter ∧
  MapContextKeysEquiv eqv ctx.kctx ctx'.kctx

def InertUnderTimeoutFor {PP N M C : Type}
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (codec : Codec.Bytes M) (params : PP)
    (input : Runtime.Input Buffer C LazySignature) : Prop :=
  (match input.evt with | .timeout _ => True | _ => False) →
    (prog.handle codec (prog.init params) input = (prog.init params, input.env))

def InertUnderTimeout {PP N M C : Type}
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature) : Prop :=
  ∀ codec params input, InertUnderTimeoutFor prog codec params input

def EmptyIsInitFor {PP N M C : Type}
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (params : PP) (node : N) : Prop :=
  prog.empty params node = true → node = prog.init params

def EmptyIsInit {PP N M C : Type} (prog : ProgramCodec.ProgramT PP N Buffer M C
        LazySignature) : Prop :=
  ∀ params node, EmptyIsInitFor prog params node

def signedAt {K M : Type} [DecidableEq K] (codec : Codec.Bytes (K × M))
    (signed : Finset EnumeratedNetwork.Envelope) (k : K) : Finset EnumeratedNetwork.Envelope :=
  NetworkAbstraction.signedFilter (JoinProgram.codecAt codec k) signed

def pendingAt {K M : Type} [DecidableEq K] (codec : Codec.Bytes (K × M))
    (pending : Finset EnumeratedNetwork.MessageEvent) (k : K) :
      Finset EnumeratedNetwork.MessageEvent :=
  (pending.filter
    (fun evt => ((JoinProgram.codecAt codec k).dec evt.msg).isSome)).image
    (fun evt => EnumeratedNetwork.MessageEvent.mk evt.created evt.dest evt.src
        evt.msg evt.sigs)

def scheduleAt {K M : Type} [DecidableEq K] (codec : Codec.Bytes (K × M))
    (sched : EnumeratedNetwork.Schedule) (k : K) : EnumeratedNetwork.Schedule :=
  { stable := sched.stable,
    delay := sched.delay,
    time := sched.time,
    signed := signedAt codec sched.signed k,
    pendingm := pendingAt codec sched.pendingm k,
    donet := sched.donet }

def nodesAt {MPP PP K N M C : Type} [DecidableEq K]
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP) (nodes : List (Option (JoinProgram.MapNode MPP K N)))
    (k : K) : List (Option N) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    match nodes[i] with
    | some nd =>
      if h : k ∈ nd.knode then
        some (nd.knode.get k h)
      else
        some (prog.init (pgen k nd.params))
    | none => none)

theorem nodesAt_spec {MPP PP K N M C : Type} [DecidableEq K]
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP) (nodes : List (Option (JoinProgram.MapNode MPP K N)))
    (k : K) : (nodesAt prog pgen nodes k).length = nodes.length := by
  simp [nodesAt]

def stateAt {MPP PP K N M C : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP) (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N))
    (k : K) : EnumeratedNetwork.State N :=
  { sched := scheduleAt codec st.sched k, nodes :=
      nodesAt prog pgen st.nodes k }

def Init {K M C NN AS AT AF : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF) (ast : (K → Option AS)) :
    Prop :=
  ∀ k, ∃ h : Dafny.IMap.Mem ast k,
    (spec k (JoinProgram.codecAt codec k)).Init (Dafny.IMap.get ast k h)

def baseTransitionAt {K M C NN : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (tr : EnumeratedNetwork.Transition (JoinProgram.MapContext K C) NN) (k : K) :
    EnumeratedNetwork.Transition C NN :=
  match tr with
  | .global g => .global g
  | .local_ dest ctx (.timeout time) =>
    .local_ dest (ctx.kctx k) (.timeout time)
  | .local_ dest ctx l =>
    let other : EnumeratedNetwork.Transition C NN :=
      let iter0 := ctx.iter
      let iter := if iter0.length = (JoinProgram.setOf_ iter0).card then iter0 else []
      if k ∈ iter then
        .local_ dest (ctx.kctx k) .interrupt
      else
        .global .noop
    match l with
    | .message created src msg presigs =>
      match codec.dec msg with
      | some kmsg =>
        if kmsg.1 = k then
          .local_ dest (ctx.kctx k) (.message created src msg presigs)
        else
          other
      | none => other
    | _ => other

def transitionAt {K M C NN AT : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (atr : AbstractNetwork.Transition (JoinProgram.MapContext K C) NN (K → AT))
    (k : K) : AbstractNetwork.Transition C NN AT :=
  { base := baseTransitionAt codec atr.base k, abs := atr.abs k }

def next {K M C NN AS AT AF : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF) (ast : (K → Option AS))
    (atr : AbstractNetwork.Transition (JoinProgram.MapContext K C) NN
        (K → AT)) : (K → Option AS) :=
  fun k =>
    if h : Dafny.IMap.Mem ast k then
      some ((spec k (JoinProgram.codecAt codec k)).next (Dafny.IMap.get ast k h)
        (transitionAt codec atr k))
    else
      none

def Fair {K M C NN AS AT AF : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (spec : K → Codec.Bytes M → SimpleSpec.T AS
        (AbstractNetwork.Transition C NN AT) AF) (atask : K × AF)
    (ast : (K → Option AS))
    (atr : AbstractNetwork.Transition (JoinProgram.MapContext K C) NN
        (K → AT)) : Prop :=
  if h : Dafny.IMap.Mem ast atask.1 then
    (spec atask.1 (JoinProgram.codecAt codec atask.1)).Fair atask.2
      (Dafny.IMap.get ast atask.1 h) (transitionAt codec atr atask.1)
  else
    True

def Less {N M C NN AS AT AF P K : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (ref : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P) :
      Order.T (K × P) :=
  fun (mu : K × P) (mu' : K × P) =>
    mu.1 = mu'.1 ∧ (ref mu.1 (JoinProgram.codecAt codec mu.1)).Less mu.2 mu'.2

def interpretState {MPP PP N M C NN AS AT AF P K : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP)
    (ref : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)
    (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N)) : (K → Option AS) :=
  fun k =>
      some ((ref k (JoinProgram.codecAt codec k)).st
      (stateAt codec prog pgen st k))

noncomputable def interpretTransition {MPP PP N M C NN AS AT AF P K : Type}
    [DecidableEq K] (codec : Codec.Bytes (K × M))
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP)
    (ref : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)
    (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N))
    (tr : EnumeratedNetwork.Transition (JoinProgram.MapContext K C) NN) : (K → AT) :=
  let ftr := NetworkAbstraction.filterTransition st tr
  fun (k : K) => (ref k (JoinProgram.codecAt codec k)).tr
    (stateAt codec prog pgen st k) (baseTransitionAt codec ftr k)

def measure_ {MPP PP N M C NN AS AT AF P K : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP)
    (ref : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)
    (atask : K × AF) (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N)) :
    (K × P) × EnumeratedNetwork.Task :=
  let stk := stateAt codec prog pgen st atask.1
  let pfx := ((ref atask.1 (JoinProgram.codecAt codec atask.1)).measure atask.2
      stk).1
  let ctask :=
      ((ref atask.1 (JoinProgram.codecAt codec atask.1)).measure atask.2 stk).2
  ((atask.1, pfx), ctask)

def Invar {MPP PP N M C NN AS AT AF P K : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M))
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP)
    (ref : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P)
    (st : EnumeratedNetwork.State (JoinProgram.MapNode MPP K N)) : Prop :=
  ∀ k, (ref k (JoinProgram.codecAt codec k)).Invar
      (stateAt codec prog pgen st k)

noncomputable def compose {MPP PP N M C NN AS AT AF P K : Type} [DecidableEq K]
    (prog : ProgramCodec.ProgramT PP N Buffer M C LazySignature)
    (pgen : K → MPP → PP)
    (ref : K → NetworkAbstraction.AbstractRefinement N M C NN AS AT AF P) :
    NetworkAbstraction.AbstractRefinement (JoinProgram.MapNode MPP K N) (K × M)
      (JoinProgram.MapContext K C) NN (K → Option AS) (K → AT)
      (K × AF) (K × P) :=
  fun (codec : Codec.Bytes (K × M)) =>
    { Less := Less codec ref,
      st := interpretState codec prog pgen ref,
      tr := interpretTransition codec prog pgen ref,
      measure := measure_ codec prog pgen ref,
      Invar := Invar codec prog pgen ref }

end JoinNetwork
