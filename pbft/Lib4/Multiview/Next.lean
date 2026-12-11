import Framework.Std.Lemmas
import Lib4.Multiview.Interpret
import Lib4.Pbft3.MultiviewImplementation

open Runtime (NodeID Time)
open ProtocolDefinitions (View ViewProof)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace MultiviewRestriction

structure NextArgs (M P Nonce : Type) where
  crypto : Cryptosystem Nonce
  cparams : List (Option MultiviewAPI.Parameters)
  codec : Codec.Bytes (View × M)
  ctx0 : Context
  pcall0 : PrePrivateCall M P
  st : State P
  tr : Transition P Nonce
  qy : Option Query

noncomputable def baseV {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (tr : EnumeratedNetwork.Transition MultiviewAPI.Context Nonce) (ctx0 : Context)
    (qy : Option Query) (view : View) :
    EnumeratedNetwork.Transition ViewAPI.Context Nonce :=
  match tr with
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr
    let ctx : Context := match qy with
      | some q => MultiviewImplementation.context codec evt q trctx
      | none => ctx0
    let wtr : EnumeratedNetwork.Transition Context Nonce := .local_ dest ctx l
    JoinNetwork.baseTransitionAt codec wtr view
  | .global g => .global g

noncomputable def transitionV {M P Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (tr : Transition P Nonce) (ctx0 : Context) (qy : Option Query)
    (view : View) : AbstractView.Transition P Nonce :=
  { base := baseV crypto codec tr.base ctx0 qy view, abs := tr.abs view }

def ValidContextNodeAt (node : Node) (unseal_ : PreprepareAPI.UnsealQ)
    (view : View) : Prop :=
  (Dafny.IMap.Mem node view ∧ (node view).get!.vproof.isSome = true →
    (unseal_ (node view).get!.vproof.get!.1 ()).isSome = true)

def ValidContextNodes (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ) (view : View) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
    ValidContextNodeAt nodes[id]!.get! unseal_ view

def NodeSynchronizedAt (time delay : Time) (nodes : List (Option Node))
    (id : NodeID) (view : View) : Prop :=
  id < nodes.length ∧
  nodes[id]!.isSome = true ∧
  Dafny.IMap.Mem
    nodes[id]!.get! view
  →
  (if (nodes[id]!.get! view).get!.vproof.isSome = true then
    time ≤ (nodes[id]!.get! view).get!.start +
        AbstractView.synchronizationTolerance delay
  else
    time ≤ (nodes[id]!.get! view).get!.time +
        AbstractView.synchronizationTolerance delay)

def NodesSynchronized (time delay : Time) (nodes : List (Option Node))
    (view : View) : Prop :=
  ∀ id : NodeID, NodeSynchronizedAt time delay nodes id view

def NodeTimedOut {Private : Type} (time : Time)
    (extra : AbstractView.ExtraState Private)
    (nodes : List (Option Node)) (id : NodeID) (view : View) : Prop :=
  let duration := ProtocolDefinitions.duration
    (duration0 := extra.params.duration0)
    (size := nodes.length)
    (view := extra.params.view)

  id < nodes.length ∧
  nodes[id]!.isSome = true ∧
  Dafny.IMap.Mem nodes[id]!.get! view ∧
  (nodes[id]!.get! view).get!.vproof.isSome = true ∧
  (nodes[id]!.get! view).get!.start + duration < time

def NoNodesTimedOut {Private : Type} (time : Time)
    (extra : AbstractView.ExtraState Private)
    (nodes : List (Option Node)) (view : View) : Prop :=
  ∀ id : NodeID, ¬ NodeTimedOut time extra nodes id view

def nodesSent (view : View) (nodes : List (Option Node)) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && decide (Dafny.IMap.Mem nodes[i].get! view) &&
        (nodes[i].get! view).get!.vcsent)

theorem nodesSent_spec (view : View) (nodes : List (Option Node)) :
    nodes.length = (nodesSent view nodes).length := by
  simp [nodesSent]

def ExistsSent (view : View) (nodes : List (Option Node)) : Prop :=
  Partition.count (nodesSent view nodes) > 0

def MajoritySent (view : View) (nodes : List (Option Node)) : Prop :=
  Quorum.majority (Partition.count (AbstractMultiview.seqHonest nodes))
    (Partition.count (nodesSent view nodes)) = true

def AllNewViewDelivered (view : View) (nodes : List (Option Node)) : Prop :=
  ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true ∧
    Dafny.IMap.Mem nodes[id]!.get! view →
    (nodes[id]!.get! view).get!.nvrecv = true

noncomputable def summarize {P : Type} (time delay : Time)
    (extra : AbstractView.ExtraState P) (nodes : List (Option Node))
    (view : View) : AbstractView.Summary :=
  { sync := decide (NodesSynchronized time delay nodes view),
    active := decide (NoNodesTimedOut time extra nodes view),
    esent := decide (ExistsSent view nodes),
    msent := decide (MajoritySent view nodes),
    committable := decide (CommittableView nodes view),
    committed := decide (AllNodesCommitted nodes view),
    nvdelivered := decide (AllNewViewDelivered view nodes) }

noncomputable def proxy {P : Type} (pcall : AbstractView.PrivateCall P)
    (st : State P) (extra : AbstractView.ExtraState P)
    (nodes : List (Option Node)) (node : Node)
    (view : View) : AbstractView.StateProxy P :=
  let leader := ProtocolDefinitions.leader (leader0 := extra.params.leader0)
    (size := nodes.length) (view := view)
  let leaderok := decide (leader < nodes.length) && nodes[leader]!.isSome
  let vnode := if Dafny.IMap.Mem node view then (node view).get! else AbstractView.initNode
  { extra := extra, stable := st.stable, delay := st.delay, time := st.time,
    size := nodes.length, node := vnode, leaderok := leaderok,
    xz := summarize st.time st.delay extra nodes view }

noncomputable def nextNodeView {M P Nonce : Type} (args : NextArgs M P Nonce)
    (extra : AbstractView.ExtraState P) (ctx : MultiviewAPI.Context)
    (qy : Query) (node : Node) (view : View) : AbstractView.Node :=
  let vcodec := JoinProgram.codecAt args.codec view
  let stv := proxy (args.pcall0 vcodec) args.st extra args.st.nodes node view
  let trv := transitionV args.crypto args.codec args.tr args.ctx0 args.qy view
  let _vnodes := ProofBuilder.nodesOverNat args.st.nodes view
  match trv.base with
  | .local_ .. =>
    AbstractView.nextNodeLocal (args.pcall0 vcodec) args.crypto vcodec stv trv
  | .global _ => stv.node

noncomputable def nextNode {M P Nonce : Type} (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (node : Node) : Node :=
  fun (view : View) =>
    if h : Dafny.IMap.Mem args.st.extra view ∧ Dafny.IMap.Mem node view then
      some (nextNodeView args (Dafny.IMap.get args.st.extra view h.1)
          ctx qy node view)
    else
      none

noncomputable def nextNodes {M P Nonce : Type} (args : NextArgs M P Nonce) :
    List (Option Node) :=
  match args.tr.base, args.qy with
  | .local_ dest ctx _, some qy =>
    if dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true then
      let vnode := nextNode args ctx qy args.st.nodes[dest]!.get!
      args.st.nodes.set dest (some vnode)
    else
      args.st.nodes
  | _, _ => args.st.nodes

noncomputable def nextExtraView {M P Nonce : Type} (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query)
    (nodes : List (Option Node)) (node : Node)
    (extra : AbstractView.ExtraState P) (view : View) :
    AbstractView.ExtraState P :=
  let vcodec := JoinProgram.codecAt args.codec view
  let stv := proxy (args.pcall0 vcodec) args.st extra args.st.nodes node view
  let trv := transitionV args.crypto args.codec args.tr args.ctx0 args.qy view
  let nodes := ProofBuilder.nodesOverNat nodes view
  let nodes' := AbstractView.nextNodes (args.pcall0 vcodec) args.crypto
    args.codec stv nodes trv
  AbstractView.nextExtra (args.pcall0 vcodec) args.crypto vcodec stv trv
    (AbstractView.summarize stv.time stv.delay stv.extra.params nodes')

noncomputable def nextExtraHelper {M P Nonce : Type} (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (nodes : List (Option Node))
    (node : Node) : ExtraState P :=
  fun (view : View) =>
    if h : Dafny.IMap.Mem args.st.extra view then
      some (nextExtraView args ctx qy nodes node
          (Dafny.IMap.get args.st.extra view h) view)
    else
      none

def nextExtraGlobal {M P Nonce : Type} (args : NextArgs M P Nonce) :
    ExtraState P :=
  fun (view : View) =>
    if h : Dafny.IMap.Mem args.st.extra view then
      some (Dafny.IMap.get args.st.extra view h)
    else
      none

noncomputable def nextExtra {M P Nonce : Type} (args : NextArgs M P Nonce) :
    ExtraState P :=
  match args.tr.base, args.qy with
  | .local_ dest ctx _, some qy =>
    if dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true then
      nextExtraHelper args ctx qy args.st.nodes args.st.nodes[dest]!.get!
    else
      args.st.extra
  | .global _, _ => nextExtraGlobal args
  | .local_ .., none => args.st.extra

def NodeViewTickOk {P : Type} (st : State P) (id : NodeID)
    (view : View) : Prop :=
  id < st.nodes.length ∧
  st.nodes[id]!.isSome = true ∧
  Dafny.IMap.Mem st.nodes[id]!.get! view
  →
  ∀ h : Dafny.IMap.Mem st.extra view,
  let duration := ProtocolDefinitions.duration
    (duration0 := (Dafny.IMap.get st.extra view h).params.duration0)
    (size := st.nodes.length)
    (view := view)

  st.time ≤ (st.nodes[id]!.get! view).get!.time + st.delay ∧
  ((Dafny.IMap.get st.extra view h).committing = true ∧
      (st.nodes[id]!.get! view).get!.vproof.isSome = true ∧
      (st.nodes[id]!.get! view).get!.start + duration = st.time →
    AbstractView.AllNodesCommitted (ProofBuilder.nodesOverNat st.nodes view))

def NodesTickOk {P : Type} (st : State P) : Prop :=
  ∀ (id : NodeID) (view : View), NodeViewTickOk st id view

def DeadlinesTickOk {P : Type} (st : State P) : Prop :=
  ∀ view : View, ∀ h : Dafny.IMap.Mem st.extra view,
    (Dafny.IMap.get st.extra view h).vdeadline.isSome = true
    →
    st.time ≤ (Dafny.IMap.get st.extra view h).vdeadline.get!

def TickOk {P : Type} (st : State P) : Prop :=
  DeadlinesTickOk st ∧
  (st.stable = true → NodesTickOk st)

noncomputable def next {M P Nonce : Type} (args : NextArgs M P Nonce) :
    State P :=
  if (match args.tr.base with | .global .tick => True | _ => False) ∧
    ¬ TickOk args.st then
    args.st
  else
    match args.tr.base with
    | .global g =>
      let inter := { args.st with extra := nextExtra args }
      match g with
      | .stabilize => { inter with stable := true }
      | .tick => { inter with time := args.st.time + 1 }
      | .noop => args.st
    | .local_ .. =>
      let nodes := nextNodes args
      let extra := nextExtra args
      let inter := { args.st with extra := extra }
      { inter with nodes := nodes }

noncomputable def interpretMaliciousSend {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option MultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) : Option ViewProof :=
  let spec := @AbstractView.spec P M Nonce
  let ctx0 := ProofBuilder.treeOverNatContext0 spec
  let trv0 := transitionV crypto codec tr ctx0 qy 0
  match trv0.base with
  | .local_ .. => (tr.abs 0).msend
  | .global _ => none

noncomputable def interpretTransitionHelper {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option MultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) :
    AbstractMultiview.ExtraTransition (Private P) :=
  let spec := @AbstractView.spec P M Nonce
  let ctx0 := ProofBuilder.treeOverNatContext0 spec
  let args : NextArgs M P Nonce :=
    { crypto := crypto, cparams := cparams, codec := codec, ctx0 := ctx0,
        pcall0 := pcall0,
      st := st, tr := tr, qy := qy }
  let st' := next args
  let extra' := interpretExtraHelper codec pcall0 st'

  let msend := interpretMaliciousSend pcall0 cparams crypto codec st tr qy

  let trv0 := transitionV crypto codec tr ctx0 qy 0

  let st := args.st

  if h0 : ¬ Dafny.IMap.Mem st.extra 0 then

    { priv := interpretPrivate st', pstable := false, msend := none,
      committed0 := extra'.committed0, committable := none, committing := false,
      vproof := none }

  else
    match trv0.base with
    | .local_ tdest _ _ =>
      let pstable' := extra'.pstable
      let committing' := extra'.committing

      let vproof0 := match tr.base, qy with
        | .local_ _ ctx _, some q =>
          if tdest < st.nodes.length ∧ st.nodes[tdest]!.isSome = true ∧
              Dafny.IMap.Mem st.nodes[tdest]!.get! 0 then
            (nextNodeView args (Dafny.IMap.get st.extra 0 (not_not.mp h0)) ctx q
              st.nodes[tdest]!.get! 0).vproof
          else
            none
        | _, _ => none
      let vproof := if vproof0.isNone = true then none else some vproof0.get!.1

      { priv := interpretPrivate st', pstable := pstable', msend := msend,
        committed0 := extra'.committed0, committable := extra'.committable,
        committing := committing', vproof := vproof }
    | .global _ =>

      let st0 := Dafny.IMap.get st.extra 0 (not_not.mp h0)
      let committing' := extra'.committing

      { priv := interpretPrivate st', pstable := st0.cstable, msend := msend,
        committed0 := extra'.committed0, committable := extra'.committable,
        committing := committing', vproof := none }

noncomputable def interpretTransition {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option MultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) :
    AbstractMultiview.ExtraTransition (Private P) :=
  interpretTransitionHelper pcall0 cparams crypto codec st tr qy

def NoneDormantIn (nodes : List (Option Node)) (view bound : View) : Prop :=
  ∀ view', view ≤ view' ∧ view' < bound → ¬ DormantView nodes view'

def FirstDormantView (nodes : List (Option Node))
    (view bound res : View) : Prop :=
  if view ≥ bound then
    res = view
  else if DormantView nodes view then
    res = view
  else
    view ≤ res ∧
    res ≤ bound ∧
    NoneDormantIn nodes view res ∧
    if res < bound then
      DormantView nodes res
    else
      True

noncomputable def pickFirstDormantView (nodes : List (Option Node))
    (view bound : View) : View :=
  if view ≥ bound then
    view
  else if DormantView nodes view then
    view
  else
    pickFirstDormantView nodes (view+1) bound
termination_by bound - view
decreasing_by all_goals (unfold View at *; omega)

theorem pickFirstDormantView_spec (nodes : List (Option Node))
    (view bound : View) : FirstDormantView nodes view bound
      (pickFirstDormantView nodes view bound) := by
  induction view using MultiviewRestriction.pickFirstDormantView.induct
      nodes bound with
  | case1 view h => rw [pickFirstDormantView]; simp [FirstDormantView, h]
  | case2 view h1 h2 =>
     rw [pickFirstDormantView]; simp [FirstDormantView, h1, h2]
  | case3 view h1 h2 ih =>
    rw [pickFirstDormantView]
    simp only [h1, h2, ite_false, FirstDormantView] at ih ⊢
    generalize pickFirstDormantView nodes (view + 1) bound = r at ih ⊢
    unfold View at *
    have hn : ∀ v, view ≤ v ∧ v < r → v = view ∨
        (view + 1 ≤ v ∧ v < r) := by intro v hv; omega
    by_cases g1 : view + 1 ≥ bound
    · simp only [g1, ite_true] at ih
      subst ih; refine ⟨by omega, by omega, ?_, ?_⟩
      · intro v hv; have : v = view :=
                     Nat.le_antisymm (Nat.le_of_lt_succ hv.2) hv.1
        subst this; exact h2
      · simp; omega
    simp only [g1, ite_false] at ih
    by_cases g2 : DormantView nodes (view + 1)
    · simp only [g2] at ih
      subst ih; refine ⟨by omega, by omega, ?_, ?_⟩
      · intro v hv; have : v = view :=
                     Nat.le_antisymm (Nat.le_of_lt_succ hv.2) hv.1
        subst this; exact h2
      · simp [g2]
    simp only [g2, ite_false] at ih
    obtain ⟨a, b, c, d⟩ := ih
    refine ⟨by omega, b, ?_, d⟩
    intro v hv
    rcases hn v hv with e | e
    · subst e; exact h2
    · exact c v e

def NodeSyncOk {P : Type} (st : State P) (view : View) (id : NodeID) : Prop :=
  id < st.nodes.length ∧
  st.nodes[id]!.isSome = true ∧
  Dafny.IMap.Mem st.nodes[id]!.get! view
  →
  st.time ≤ (st.nodes[id]!.get! view).get!.time + st.delay + 1

def NodesSyncOk {P : Type} (st : State P) (view : View) : Prop :=
  ∀ id : NodeID, NodeSyncOk st view id

def ViewSyncOk {P : Type} (st : State P) (view : View) : Prop :=
  NodesSyncOk st view

def SyncOk {P : Type} (st : State P) : Prop :=
  st.stable = true → ∀ view : View, ViewSyncOk st view

def honestLeaderMeasure {P : Type} (st : State P) (view : View) : NodeID :=
  if h : ¬ Dafny.IMap.Mem st.extra view then
    0
  else
    let leader := ProtocolDefinitions.leader
      (Dafny.IMap.get st.extra view (not_not.mp h)).params.leader0
        st.nodes.length view
    let honest := AbstractMultiview.seqHonest st.nodes
    let first := SeqUtil.find honest
    if leader < first then
      first - leader
    else
      let end_ :=
          if leader < st.nodes.length then st.nodes.length - 1 - leader else 0
      1 + end_ + first

def delayOkMeasure {P : Type} (st : State P) (view : View) : NodeID :=
  if h : ¬ Dafny.IMap.Mem st.extra view then
    0
  else
    let extra := Dafny.IMap.get st.extra view (not_not.mp h)
    let duration :=
      ProtocolDefinitions.duration (duration0 := extra.params.duration0)
      (size := st.nodes.length) (view := extra.params.view)
    let delay := AbstractView.delayLowerBound st.delay

    if duration < delay then delay - duration else 0

def ViewAboutToCommit {P : Type} (extra : AbstractView.ExtraState P) : Prop :=
  extra.send.isSome = true ∧
  extra.send.get!.2.isSome = true ∧
  extra.committing = true ∧
  extra.cstable = true

def NoneAboutToCommit {P : Type} (extra : ExtraState P)
    (view bound : View) : Prop :=
  ∀ view', view ≤ view' ∧ view' < bound →
    ∀ h : Dafny.IMap.Mem extra view', ¬ ViewAboutToCommit
      (Dafny.IMap.get extra view' h)

def FirstViewAboutToCommit {P : Type} (extra : ExtraState P)
    (view bound res : View) : Prop :=
  if view ≥ bound then
    res = view
  else if ∃ h : Dafny.IMap.Mem extra view, ViewAboutToCommit
        (Dafny.IMap.get extra view h) then
    res = view
  else
    view ≤ res ∧
    res ≤ bound ∧
    NoneAboutToCommit extra view res ∧
    if res < bound then
      ∃ h : Dafny.IMap.Mem extra res, ViewAboutToCommit
          (Dafny.IMap.get extra res h)
    else
      True

noncomputable def pickFirstViewAboutToCommit {P : Type} (extra : ExtraState P)
    (view bound : View) : View :=
  if view ≥ bound then
    view
  else if ∃ h : Dafny.IMap.Mem extra view, ViewAboutToCommit
        (Dafny.IMap.get extra view h) then
    view
  else
    pickFirstViewAboutToCommit extra (view+1) bound
termination_by bound - view
decreasing_by all_goals (unfold View at *; omega)

theorem pickFirstViewAboutToCommit_spec {P : Type} (extra : ExtraState P)
    (view bound : View) : FirstViewAboutToCommit extra view bound
      (pickFirstViewAboutToCommit extra view bound) := by
  induction view using MultiviewRestriction.pickFirstViewAboutToCommit.induct
      extra bound with
  | case1 view h =>
     rw [pickFirstViewAboutToCommit]; simp [FirstViewAboutToCommit, h]
  | case2 view h1 h2 =>
     rw [pickFirstViewAboutToCommit]; simp [FirstViewAboutToCommit, h1, h2]
  | case3 view h1 h2 ih =>
    rw [pickFirstViewAboutToCommit]
    simp only [h1, h2, ite_false, FirstViewAboutToCommit] at ih ⊢
    generalize pickFirstViewAboutToCommit extra (view + 1) bound = r at ih ⊢
    unfold View at *
    have hn : ∀ v, view ≤ v ∧ v < r → v = view ∨
        (view + 1 ≤ v ∧ v < r) := by intro v hv; omega
    by_cases g1 : view + 1 ≥ bound
    · simp only [g1, ite_true] at ih
      subst ih; refine ⟨by omega, by omega, ?_, ?_⟩
      · intro v hv; have : v = view :=
                     Nat.le_antisymm (Nat.le_of_lt_succ hv.2) hv.1
        subst this; exact fun h hc => h2 ⟨h, hc⟩
      · simp; omega
    simp only [g1, ite_false] at ih
    by_cases g2 : ∃ h : Dafny.IMap.Mem extra (view + 1),
        ViewAboutToCommit (Dafny.IMap.get extra (view + 1) h)
    · simp only [g2] at ih
      subst ih; refine ⟨by omega, by omega, ?_, ?_⟩
      · intro v hv; have : v = view :=
                     Nat.le_antisymm (Nat.le_of_lt_succ hv.2) hv.1
        subst this; exact fun h hc => h2 ⟨h, hc⟩
      · simp [g2]
    simp only [g2, ite_false] at ih
    obtain ⟨a, b, c, d⟩ := ih
    refine ⟨by omega, b, ?_, d⟩
    intro v hv
    rcases hn v hv with e | e
    · subst e; exact fun h hc => h2 ⟨h, hc⟩
    · exact c v e

def NodeStartDeadlineBoundAt (nodes : List (Option Node)) (cview : View)
    (vdeadline delay : Time) (id : NodeID) : Prop :=
  id < nodes.length ∧
  nodes[id]!.isSome = true ∧
  Dafny.IMap.Mem nodes[id]!.get! cview
  →
  let node := (nodes[id]!.get! cview).get!

  if (nodes[id]!.get! cview).get!.vproof.isSome = true then
    vdeadline ≤ node.start + delay + delay + delay + 3
  else
    vdeadline ≤ node.time + delay + delay + delay + 3

def NodeStartDeadlineBound (nodes : List (Option Node)) (cview : View)
    (vdeadline delay : Time) : Prop :=
  ∀ id : NodeID, NodeStartDeadlineBoundAt nodes cview vdeadline delay id

def CommittingViewAboutToStart {P : Type} (st : State P)
    (cview : View) : Prop :=
  ∃ hc : Dafny.IMap.Mem st.extra cview,
  cview > 0 ∧
  ∃ hp : Dafny.IMap.Mem st.extra (cview-1),
    let pview : View := cview-1
    let pextra := Dafny.IMap.get st.extra pview hp
    let cextra := Dafny.IMap.get st.extra cview hc
    let duration :=
      ProtocolDefinitions.duration (duration0 := cextra.params.duration0)
      (size := st.nodes.length) (view := cextra.params.view)
    let cleader := ProtocolDefinitions.leader cextra.params.leader0
      st.nodes.length cview
    let cleaderok : Prop := cleader < st.nodes.length ∧
      st.nodes[cleader]!.isSome = true

    AbstractView.DelayOk st.delay duration ∧
    cextra.cstable = true ∧
    pextra.vstable = true ∧
    cextra.send.isNone = true ∧
    cleaderok ∧
    NoNodesTimedOut st.time cextra st.nodes cview ∧
    pextra.vdeadline.isSome = true ∧
    NodeStartDeadlineBound st.nodes cview pextra.vdeadline.get! st.delay

def ViewSynchronized {P : Type} (st : State P) (view : View) : Prop :=
  ∃ h : Dafny.IMap.Mem st.extra view,
    ((Dafny.IMap.get st.extra view h).vdeadline.isNone = true →
      ¬ AbstractView.MajoritySent (ProofBuilder.nodesOverNat st.nodes view))

noncomputable def measure_ {P Message : Type} (codec : Codec.Bytes Message)
    (atask : AbstractMultiview.Task) (st : State P) :
    (Nat × Nat) × ProofBuilder.AbstractTask Task :=
  let bound := anyDormantView st.nodes
  let dview := pickFirstDormantView st.nodes 0 bound
  let xview := pickFirstViewAboutToCommit st.extra 0 bound

  if ¬ st.stable = true then
    ((9, 0), .stabilizeF)
  else if dview = 0 then
    ((0, 0), .stabilizeF)

  else if ∃ h : Dafny.IMap.Mem st.extra xview, ViewAboutToCommit
        (Dafny.IMap.get st.extra xview h)
  then
    ((1, xview), .extraF (xview, .commitF atask.dest))

  else
    let cview : View := dview-1
    let honest := AbstractMultiview.seqHonest st.nodes
    let first := SeqUtil.find honest

    if ¬ SyncOk st then
      ((8, 0), .tickF)
    else if dview < 3 then
      let vleft := 4 - dview
      ((7, vleft), .extraF (cview, .terminateF first))
    else
      let pview : View := dview-2

      if hc : ¬ Dafny.IMap.Mem st.extra cview then
        ((0, 0), .extraF (0, .commitF atask.dest))
      else
        let cleader := ProtocolDefinitions.leader
          (Dafny.IMap.get st.extra cview (not_not.mp hc)).params.leader0
            st.nodes.length cview

        let cextra := Dafny.IMap.get st.extra cview (not_not.mp hc)

        let duration := ProtocolDefinitions.duration
          (duration0 := cextra.params.duration0)
          (size := st.nodes.length)
          (view := cextra.params.view)

        if cextra.vstable = true ∧ CommittingViewAboutToStart st cview then
          ((2, 0), .extraF (pview, .terminateF cleader))

        else if cextra.vstable = true ∧
              AbstractView.DelayOk st.delay duration then
          let nmsent : Prop := ViewSynchronized st cview
          let hmu0 := honestLeaderMeasure st cview

          let hmu :=
              if hmu0 ≤ 1 ∧
              ¬ nmsent then st.nodes.length + st.nodes.length + 4 else hmu0

          ((3, hmu), .extraF (cview, .terminateF first))

        else if cextra.vstable = true then
          let dmu := delayOkMeasure st cview
          ((5, dmu), .extraF (cview, .terminateF first))

        else
          ((6, 0), .extraF (cview, .terminateF first))

def QueryValidityHelper {M P Nonce : Type} (args : NextArgs M P Nonce) : Prop :=
  let spec := @AbstractView.spec P M Nonce
  let evt := EnumeratedNetwork.transitionEvent args.crypto args.tr.base
  let qyp := ProofBuilder.TreeOverNatQueryValid spec
    args.crypto args.codec args.pcall0

  match args.qy, args.tr.base with
  | some qy, .local_ dest _ _ => qyp args.st dest evt qy
  | _, _ => True

def QueryValidity {M P Nonce : Type} (args : NextArgs M P Nonce) : Prop :=
  let spec := @AbstractView.spec P M Nonce
  let ctx0 := ProofBuilder.treeOverNatContext0 spec

  ((match args.tr.base with
    | .local_ dest _ _ => dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    | .global _ => False) ↔ args.qy.isSome = true) ∧
  QueryValidityHelper args ∧
  (args.ctx0 = ctx0)

end MultiviewRestriction
