import Lib4.Multiview.Simplify

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace MultiviewRestriction

structure ConstantArgs (P M Nonce : Type) where
  pcall0 : PrePrivateCall M P
  crypto : Cryptosystem Nonce
  codec : Codec.Bytes (View × M)
  tr : Transition P Nonce
  qy : Query

structure NextArgs' (P M Nonce : Type) where
  ca : ConstantArgs P M Nonce
  stk : AbstractView.State P
  node : AbstractView.Node
  view : View

def NodeInvarAt1 {P M : Type} (epcertx : ValueCertificate →
        Option ViewValue) (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : AbstractView.State P) (view : View)
    (id : NodeID) : Prop :=
  let vcodec := JoinProgram.codecAt codec view
  id < st.nodes.length ∧
  st.nodes[id]!.isSome = true
  →
  let node := st.nodes[id]!.get!

  (node.vproof.isSome = true ∧ node.vproof.get!.2.2.isSome = true →
    node.vproof.get!.2.2.get!.view < view ∧
    epcertx node.vproof.get!.2.2.get! = some node.vproof.get!.2.1) ∧

  (node.vcsent = true → node.vproof.isSome = true) ∧

  (node.time ≤ st.time) ∧

  (node.pcert.isSome = true → node.pcert.get!.1.view ≤ view ∧
    node.vproof.isSome = true ∧
    (node.pcert.get!.1.view > 0 →
      (AbstractView.privateCertificateValueHelper (pcall0 vcodec).pcertx epcertx
        st.extra.priv view node.pcert.get!.1 = some node.pcert.get!.2))) ∧

  (node.pcommit = true → node.pcert.isSome = true ∧
      node.pcert.get!.1.view = view)

def NodesInvar1 {P M : Type} (epcertx : ValueCertificate →
        Option ViewValue) (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (st : AbstractView.State P) (view : View) : Prop :=
  ∀ id : NodeID, NodeInvarAt1 epcertx pcall0 codec st view id

def nodesSentPrepareCertificatesFreshViewPartition
    (nodes : List (Option AbstractView.Node)) (view : View) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun id : Fin nodes.length =>
    nodes[id].isSome &&
    nodes[id].get!.pcert.isSome &&
    decide (nodes[id].get!.pcert.get!.1.view ≥ view))

def NodesSentPrepareCertificatesFreshView
    (nodes : List (Option AbstractView.Node)) (view : View) : Prop :=
  let honest := AbstractMultiview.seqHonest nodes
  let spart := nodesSentPrepareCertificatesFreshViewPartition nodes view
  Quorum.majority (Partition.count honest) (Partition.count spart) = true

noncomputable def ViewStateInvar1 {P M : Type} (epcertx : ValueCertificate →
        Option ViewValue)
    (pcall0 : PrePrivateCall M P) (st : AbstractView.State P)
    (codec : Codec.Bytes (View × M)) (view : View) : Prop :=
  let vcodec := JoinProgram.codecAt codec view
  let pcertx := AbstractView.privateCertificateValue (pcall0 vcodec).pcertx
    epcertx st.extra.priv st.extra.params.view

  (st.extra.params.view = view) ∧

  (view = 0 ∧ st.extra.send.isSome = true →
      st.extra.send.get!.1.isSome = true) ∧

  (CommittableView1 st.nodes → st.extra.send.isSome = true) ∧
  (st.extra.send.isSome = true → ¬ NoNodesStartedView1 st.nodes) ∧

  AbstractView.CheckPrepareCertificateConsistent pcertx st.extra.pcerts ∧

  (st.extra.vdeadline.isSome = true → AbstractView.MajoritySent st.nodes ∧
    st.extra.vdeadline.get! ≤ st.time + st.delay + st.delay + 2 ∧
    st.time ≤ st.extra.vdeadline.get! + 1) ∧

  NodesInvar1 epcertx pcall0 codec st view

def SendSealedIn {P M : Type} (epcertx : ValueCertificate → Option ViewValue)
    (pcall0 : PrePrivateCall M P) (st1 : AbstractView.State P)
    (send : ViewValue) (codec : Codec.Bytes (View × M)) (view : View)
    (vproof : ViewProof) : Prop :=
  let vcodec1 := JoinProgram.codecAt codec view
  let pcertx := AbstractView.privateCertificateValue (pcall0 vcodec1).pcertx
    epcertx st1.extra.priv view
  let res := (pcall0 vcodec1).vcertx st1.extra.priv pcertx vproof
  res.isSome = true ∧
  (res.get!.isSome = true →
    let pcert := res.get!.get!
    let vval := (if pcert.view = view then (pcall0 vcodec1).pcertx
                                            st1.extra.priv pcert
      else epcertx pcert)
    vval.isSome = true ∧
    send = vval.get!) ∧
  (res.get!.isNone = true → send.isNone = true)

def SendSealedInValidCertificate {P M : Type} (epcertx : ValueCertificate →
        Option ViewValue)
    (pcall0 : PrePrivateCall M P) (st1 : AbstractView.State P)
    (send : Option ViewProof) (codec : Codec.Bytes (View × M))
    (view : View) : Prop :=
  ∃ vproof, SendSealedIn epcertx pcall0 st1 send codec view vproof

def SendValidationInvar {P M : Type} (epcertx : ValueCertificate →
        Option ViewValue)
    (pcall0 : PrePrivateCall M P) (st1 : AbstractView.State P)
    (codec : Codec.Bytes (View × M)) (view : View) (vval : ViewValue)
    (vproof : ViewProof) : Prop :=
  let vcodec := JoinProgram.codecAt codec view
  let apcertx :=
    AbstractView.privateCertificateValue (pcall0 vcodec).pcertx epcertx
    st1.extra.priv view
  let pcert := (pcall0 vcodec).vcertx st1.extra.priv apcertx vproof

  pcert.isSome = true ∧
  (pcert.get!.isNone = true → vval.isNone = true) ∧
  (pcert.get!.isSome = true →
    let pval := AbstractView.privateCertificateValueHelper
      (pcall0 vcodec).pcertx epcertx
      st1.extra.priv st1.extra.params.view pcert.get!.get!
    pval.isSome = true ∧
    pval.get! = vval)

def NodeInvarAt2 {P M : Type} (epcertx : ValueCertificate →
        Option ViewValue) (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (st1 st2 : AbstractView.State P) (view : View) (id : NodeID) : Prop :=
  id < st1.nodes.length ∧
  id < st2.nodes.length ∧
  st1.nodes[id]!.isSome = true ∧
  st2.nodes[id]!.isSome = true
  →

  (st1.nodes[id]!.get!.time = st2.nodes[id]!.get!.time) ∧
  (st1.nodes[id]!.get!.nvrecv = true →
      st2.nodes[id]!.get!.vproof.isSome = true) ∧
  (st2.nodes[id]!.get!.vproof.isSome = true →
    let vproof := st2.nodes[id]!.get!.vproof.get!
    let vcodec := JoinProgram.codecAt codec view
    let pcertx :=
      AbstractView.privateCertificateValue (pcall0 vcodec).pcertx epcertx
      st1.extra.priv view
    let pcert := (pcall0 vcodec).vcertx st1.extra.priv pcertx vproof.1
    pcert.isSome = true ∧
    SendSealedIn epcertx pcall0 st1 st2.nodes[id]!.get!.vproof.get!.2.1 codec
      view st2.nodes[id]!.get!.vproof.get!.1 ∧
    AbstractView.MajoritySent st1.nodes ∧
    AbstractView.NodesSendsFresh st1.nodes
      st2.nodes[id]!.get!.vproof.get!.2.2) ∧

  (let pcert := if st2.nodes[id]!.get!.pcert.isSome = true then
      some st2.nodes[id]!.get!.pcert.get!.1 else none
   (st2.nodes[id]!.get!.vcsent = true → AbstractView.NodesSendsFresh
       st1.nodes pcert) ∧
   (st2.nodes[id]!.get!.pcert.isSome = true → AbstractView.NodesSendsFresh
       st1.nodes pcert))

def NodesInvar2 {P M : Type} (epcertx : ValueCertificate →
        Option ViewValue) (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (st1 st2 : AbstractView.State P) (view : View) : Prop :=
  ∀ id : NodeID, NodeInvarAt2 epcertx pcall0 codec st1 st2 view id

def ViewStateInvar2 {P M : Type} (epcertx : ValueCertificate → Option ViewValue)
    (pcall0 : PrePrivateCall M P) (st1 st2 : AbstractView.State P)
    (codec : Codec.Bytes (View × M)) (view : View) : Prop :=
  let view1 : View := view+1
  let leader2 := ProtocolDefinitions.leader st2.extra.params.leader0
    st2.nodes.length view1

  (st1.extra.params.leader0 = st2.extra.params.leader0) ∧
  (st1.extra.params.duration0 = st2.extra.params.duration0) ∧
  (st2.extra.send.isSome = true →
    SendSealedInValidCertificate epcertx pcall0 st1
      st2.extra.send.get!.1 codec view) ∧
  (st2.extra.send.isSome = true ∧ st2.extra.send.get!.2.isSome = true →
    SendValidationInvar epcertx pcall0 st1 codec view st2.extra.send.get!.1
      st2.extra.send.get!.2.get!) ∧

  (leader2 < st1.nodes.length ∧ st1.nodes[leader2]!.isSome = true ∧
      st2.extra.send.isNone = true →
    ¬ st1.nodes[leader2]!.get!.nvrecv = true) ∧

  NodesInvar2 epcertx pcall0 codec st1 st2 view

def InvarHelperAt' {P M : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (view : View) : Prop :=
  ∀ h0 : Dafny.IMap.Mem st.extra view,
  ∀ h1 : Dafny.IMap.Mem st.extra (view+1),
  let view1 : View := view+1
  let stk : AbstractView.State P :=
    ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view h0,
      ProofBuilder.nodesOverNat st.nodes view⟩
  let stk1 : AbstractView.State P :=
    ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view1 h1,
      ProofBuilder.nodesOverNat st.nodes view1⟩
  let epcertx := checkEarlierPrepareCertificateProxy pcall0 codec st.extra view
  ViewStateInvar1 epcertx pcall0 stk codec view ∧
  ViewStateInvar2 epcertx pcall0 stk stk1 codec view

def InvarHelper' {P M : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  (∀ view : View, InvarHelperAt' pcall0 codec st view)

def SendBound (node : AbstractView.Node) (bound : View) : Prop :=
  (node.vcsent = true → node.pcert.isSome = true) ∧
  (node.pcert.isSome = true → (node.pcert.get!.1.view ≥ bound))

noncomputable def sendBoundPartition (nodes : List (Option AbstractView.Node))
    (bound : View) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun id : Fin nodes.length =>
    nodes[id].isSome && decide (SendBound nodes[id].get! bound))

def Invar' {P M : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ViewsInState st ∧
  ExistsDormantView st.nodes ∧
  0 < Partition.count (AbstractMultiview.seqHonest st.nodes) ∧
  InvarHelper' pcall0 codec st

def Invar {P Message Nonce : Type} (pcall0 : PrePrivateCall Message P)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × Message)) (st : State P) : Prop :=
  Invar' pcall0 codec st ∧
  PartialInvar pcall0 codec st

noncomputable def baseV' {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (tr : EnumeratedNetwork.Transition MultiviewAPI.Context Nonce) (qy : Query)
    (view : View) : EnumeratedNetwork.Transition ViewAPI.Context Nonce :=
  match tr with
  | .local_ dest trctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr
    let ctx := MultiviewImplementation.context codec evt qy trctx
    let wtr : EnumeratedNetwork.Transition Context Nonce := .local_ dest ctx l
    JoinNetwork.baseTransitionAt codec wtr view
  | .global g => .global g

noncomputable def nextExtraView' {P M Nonce : Type}
    (args : NextArgs' P M Nonce) : AbstractView.ExtraState P :=
  let vnodes := args.stk.nodes
  let extra := args.stk.extra

  let vcodec := JoinProgram.codecAt args.ca.codec args.view
  let pcall := args.ca.pcall0 vcodec
  match args.ca.tr.base with
  | .local_ dest _ _ =>
    if dest < args.stk.nodes.length ∧ args.stk.nodes[dest]!.isSome = true ∧
        dest < vnodes.length
    then
      let stv := AbstractView.proxy pcall args.ca.crypto args.stk args.node
      let trv : AbstractView.Transition P Nonce :=
        { base := baseV' args.ca.crypto args.ca.codec args.ca.tr.base
            args.ca.qy args.view,
          abs := args.ca.tr.abs args.view }

      let node' := match trv.base with
        | .local_ .. =>
          AbstractView.nextNodeLocal pcall args.ca.crypto vcodec stv trv
        | .global _ => args.node
      let vnodes' := vnodes.set dest (some node')

      AbstractView.nextExtra pcall args.ca.crypto vcodec stv trv
        (AbstractView.summarize stv.time stv.delay stv.extra.params vnodes')
    else
      extra
  | .global _ => extra

noncomputable def nextExtraHelper' {M P Nonce : Type}
    (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (nodes : List (Option Node))
    (node : Node) : ExtraState P :=
  match args.tr.base, args.qy with
  | .local_ dest _ _, some qyv =>
    if dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true then
      fun (view : View) =>
        if h : Dafny.IMap.Mem args.st.extra view ∧ Dafny.IMap.Mem node view then
          let vnodes := ProofBuilder.nodesOverNat args.st.nodes view
          let st := args.st

          let cargs : ConstantArgs P M Nonce :=
            { pcall0 := args.pcall0,
              crypto := args.crypto,
              codec := args.codec,
              tr := args.tr,
              qy := qyv }

          let args : NextArgs' P M Nonce :=
            { ca := cargs,
              stk := ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra
                  view h.1, vnodes⟩,
              node := (node view).get!,
              view := view }
          some (nextExtraView' args)
        else
          none
    else
      args.st.extra
  | _, _ => args.st.extra

noncomputable def nextExtra' {M P Nonce : Type} (args : NextArgs M P Nonce) :
    ExtraState P :=
  match args.tr.base, args.qy with
  | .local_ dest ctx _, some qy =>
    if dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true then
      nextExtraHelper' args ctx qy args.st.nodes args.st.nodes[dest]!.get!
    else
      args.st.extra
  | .global _, _ => nextExtraGlobal args
  | .local_ .., none => args.st.extra

noncomputable def nextNodeView' {M P Nonce : Type}
    (args : NextArgs' P M Nonce) : AbstractView.Node :=
  let vcodec := JoinProgram.codecAt args.ca.codec args.view
  let pcall := args.ca.pcall0 vcodec
  let stv := AbstractView.proxy pcall args.ca.crypto args.stk args.node
  let trv : AbstractView.Transition P Nonce :=
    { base := baseV' args.ca.crypto args.ca.codec args.ca.tr.base
        args.ca.qy args.view,
      abs := args.ca.tr.abs args.view }
  match trv.base with
  | .local_ .. => AbstractView.nextNodeLocal pcall args.ca.crypto vcodec stv trv
  | .global _ => stv.node

noncomputable def nextNodesHelper' {P M Nonce : Type}
    (args : NextArgs M P Nonce)
    (ctx : MultiviewAPI.Context) (qy : Query) (node : Node) : Node :=
  match args.tr.base, args.qy with
  | .local_ dest _ _, some qyv =>
    if dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true then
      fun (view : View) =>
        if h : Dafny.IMap.Mem args.st.extra view ∧ Dafny.IMap.Mem node view then
          let vnodes := ProofBuilder.nodesOverNat args.st.nodes view
          let st := args.st

          let cargs : ConstantArgs P M Nonce :=
            { pcall0 := args.pcall0,
              crypto := args.crypto,
              codec := args.codec,
              tr := args.tr,
              qy := qyv }

          let args : NextArgs' P M Nonce :=
            { ca := cargs,
              stk := ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra
                  view h.1, vnodes⟩,
              node := (node view).get!,
              view := view }

          some (nextNodeView' args)
        else
          none
    else
      node
  | _, _ => node

noncomputable def nextNodes' {M P Nonce : Type} (args : NextArgs M P Nonce) :
    List (Option Node) :=
  match args.tr.base, args.qy with
  | .local_ dest ctx _, some qy =>
    if dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true then
      let vnode := nextNodesHelper' args ctx qy args.st.nodes[dest]!.get!
      args.st.nodes.set dest (some vnode)
    else
      args.st.nodes
  | _, _ => args.st.nodes

noncomputable def next' {M P Nonce : Type} (args : NextArgs M P Nonce) :
    State P :=
  if (match args.tr.base with | .global .tick => True | _ => False) ∧
    ¬ TickOk args.st then
    args.st
  else
    match args.tr.base with
    | .global g =>
      let inter := { args.st with extra := nextExtra' args }
      match g with
      | .stabilize => { inter with stable := true }
      | .tick => { inter with time := args.st.time + 1 }
      | .noop => args.st
    | .local_ .. =>
      { args.st with extra := nextExtra' args, nodes := nextNodes' args }

theorem committableView_matchingEarlierSend_aux {P : Type} (st : State P)
    (viewb view0 : View) (h1 : AllMatchEarlierSend st)
    (h2 : CommittableView1 (ProofBuilder.nodesOverNat st.nodes viewb))
    (h3 : viewb ≤ view0) (h4 : Dafny.IMap.Mem st.extra (view0+1))
    (h5 : (Dafny.IMap.get st.extra (view0+1) h4).send.isSome = true) :
    ∃ hb : Dafny.IMap.Mem st.extra viewb,
      (Dafny.IMap.get st.extra viewb hb).send.isSome = true ∧
      (Dafny.IMap.get st.extra viewb hb).send.get!.1 =
        (Dafny.IMap.get st.extra (view0+1) h4).send.get!.1 := by
  induction view0 using Nat.strong_induction_on with
  | _ view0 ih =>
    obtain ⟨viewe, hbe, hel, he, h1', hse, hs1, heq⟩ :=
        h1 viewb view0 ⟨h2, h3⟩ h4 h5
    by_cases hv : viewe = viewb
    · subst hv
      exact ⟨he, hse, heq⟩
    · have hlt : viewe - 1 < view0 := by
        unfold View at *; omega
      have hb' : viewb ≤ viewe - 1 := by unfold View at *; omega
      have hk : viewe - 1 + 1 = viewe := by unfold View at *; omega
      have he' : Dafny.IMap.Mem st.extra (viewe - 1 + 1) := hk ▸ he
      have hse' :
          (Dafny.IMap.get st.extra (viewe - 1 + 1) he').send.isSome = true := by
        have : ∀ (v : Nat) (hv1 : Dafny.IMap.Mem st.extra v) (e : v = viewe),
            (Dafny.IMap.get st.extra v hv1) =
              Dafny.IMap.get st.extra viewe he := by
          intro v hv1 e; subst e; rfl
        rw [this _ he' hk]; exact hse
      obtain ⟨hb, hsb, heqb⟩ := ih (viewe - 1) hlt hb' he' hse'
      refine ⟨hb, hsb, ?_⟩
      rw [heqb, ← heq]
      have : ∀ (v : Nat) (hv1 : Dafny.IMap.Mem st.extra v) (e : v = viewe),
          (Dafny.IMap.get st.extra v hv1) =
            Dafny.IMap.get st.extra viewe he := by
        intro v hv1 e; subst e; rfl
      rw [this _ he' hk]

theorem mv_ccert_send {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (id : NodeID)
    (view : View) (h1 : ViewsInState st)
    (h2 : PartialInvarViews pcall0 codec st) (h3 : id < st.nodes.length)
    (h4 : st.nodes[id]!.isSome = true)
    (h7 : (st.nodes[id]!.get! view).get!.ccert.isSome = true) :
    ∃ hx : Dafny.IMap.Mem st.extra view,
      CommittableView1 (ProofBuilder.nodesOverNat st.nodes view) ∧
      (Dafny.IMap.get st.extra view hx).send.isSome = true ∧
      (st.nodes[id]!.get! view).get!.ccert.get! =
        (Dafny.IMap.get st.extra view hx).send.get!.1 := by
  obtain ⟨hx, hn, _⟩ := h1 view
  refine ⟨hx, ?_⟩
  have hv := (h2 view hx).2 id
  have hb : (ProofBuilder.nodesOverNat st.nodes view)[id]! =
      some (st.nodes[id]!.get! view).get! := by
    rw [mv_nodesOverNat_bang st.nodes view hn]
    rcases hnd : st.nodes[id]! with _ | m
    · rw [hnd] at h4; cases h4
    · rfl
  simp only [PartialNodeInvarAt1, mv_nodesOverNat_length, hb,
    Option.isSome_some, Option.get!_some] at hv
  obtain ⟨-, -, hc3, -, hc5, -⟩ := hv ⟨h3, trivial⟩
  obtain ⟨hc, hs⟩ := hc5 h7
  exact ⟨hc, hs, hc3 ⟨h7, hs⟩⟩

theorem node_commits_match {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (id : NodeID)
    (view view' : View) (h1 : Invar' pcall0 codec st)
    (h2 : PartialInvar pcall0 codec st) (h3 : id < st.nodes.length)
    (h4 : st.nodes[id]!.isSome = true)
    (h5 : Dafny.IMap.Mem st.nodes[id]!.get! view)
    (h6 : Dafny.IMap.Mem st.nodes[id]!.get! view')
    (h7 : (st.nodes[id]!.get! view).get!.ccert.isSome = true)
    (h8 : (st.nodes[id]!.get! view').get!.ccert.isSome = true) :
    (st.nodes[id]!.get! view).get!.ccert.get! =
      (st.nodes[id]!.get! view').get!.ccert.get! := by
  obtain ⟨hx, hc, hs, he⟩ :=
      mv_ccert_send pcall0 codec st id view h1.1 h2.1 h3 h4 h7
  obtain ⟨hx', hc', hs', he'⟩ :=
      mv_ccert_send pcall0 codec st id view' h1.1 h2.1 h3 h4 h8
  rw [he, he']
  have key : ∀ (va vb : View) (ha : Dafny.IMap.Mem st.extra va)
      (hb : Dafny.IMap.Mem st.extra vb), va < vb →
      CommittableView1 (ProofBuilder.nodesOverNat st.nodes va) →
      (Dafny.IMap.get st.extra vb hb).send.isSome = true →
      (Dafny.IMap.get st.extra va ha).send.get!.1 =
        (Dafny.IMap.get st.extra vb hb).send.get!.1 := by
    intro va vb ha hb hlt hca hsb
    have hk : vb - 1 + 1 = vb := by unfold View at *; omega
    have hg : ∀ (v : Nat) (hv1 : Dafny.IMap.Mem st.extra v) (e : v = vb),
        (Dafny.IMap.get st.extra v hv1) = Dafny.IMap.get st.extra vb hb := by
      intro v hv1 e; subst e; rfl
    have hb' : Dafny.IMap.Mem st.extra (vb - 1 + 1) := hk ▸ hb
    obtain ⟨_, _, hq⟩ :=
      committableView_matchingEarlierSend_aux st va (vb - 1) h2.2.1 hca
      (by unfold View at *; omega) hb' (by rw [hg _ hb' hk]; exact hsb)
    rw [hq, hg _ hb' hk]
  rcases lt_trichotomy view view' with hlt | heq | hgt
  · exact key view view' hx hx' hlt hc hs'
  · subst heq; rfl
  · exact (key view' view hx' hx hgt hc' hs).symm

theorem mv_baseV_eq' {M P Nonce : Type} (args : NextArgs M P Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) (qy : Query)
    (hqy : args.qy = some qy) (view : View) :
    baseV args.crypto args.codec args.tr.base args.ctx0 args.qy view =
      baseV' args.crypto args.codec args.tr.base qy view := by
  rw [hloc, hqy]; rfl

noncomputable def mvArgsAt {M P Nonce : Type}
    (args : NextArgs M P Nonce) (qy : Query) (node : Node) (view : View)
    (h : Dafny.IMap.Mem args.st.extra view) : NextArgs' P M Nonce :=
  { ca := { pcall0 := args.pcall0, crypto := args.crypto, codec :=
             args.codec, tr := args.tr,
            qy := qy },
    stk := ⟨args.st.stable, args.st.delay, args.st.time,
      Dafny.IMap.get args.st.extra view h,
      ProofBuilder.nodesOverNat args.st.nodes view⟩,
    node := (node view).get!,
    view := view }

theorem mv_node_view_eq' {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l) (qy : Query)
    (hqy : args.qy = some qy) (node : Node) (view : View)
    (hx : Dafny.IMap.Mem args.st.extra view) (hm : Dafny.IMap.Mem node view) :
    nextNodeView args (Dafny.IMap.get args.st.extra view hx) ctx qy node view =
      nextNodeView' (mvArgsAt args qy node view hx) := by
  obtain ⟨_, hn, hv⟩ := h1 view
  have hp := mv_proxy_eq (args.pcall0 (JoinProgram.codecAt args.codec view))
    args.crypto args.st view node hx hm hn hv
  have hb := mv_baseV_eq' args dest ctx l hloc qy hqy view
  unfold nextNodeView nextNodeView'
  simp only [transitionV, mvArgsAt, hp, hb]
  rfl

theorem mv_extra_view_eq' {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (hd : dest < args.st.nodes.length) (hs : args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy)
    (view : View) (hx : Dafny.IMap.Mem args.st.extra view) :
    nextExtraView args ctx qy args.st.nodes args.st.nodes[dest]!.get!
        (Dafny.IMap.get args.st.extra view hx) view =
      nextExtraView' (mvArgsAt args qy args.st.nodes[dest]!.get! view hx) := by
  obtain ⟨_, hn, hv⟩ := h1 view
  have hm : Dafny.IMap.Mem args.st.nodes[dest]!.get! view := hn dest ⟨hd, hs⟩
  have hp := mv_proxy_eq (args.pcall0 (JoinProgram.codecAt args.codec view))
    args.crypto args.st view args.st.nodes[dest]!.get! hx hm hn hv
  have hb := mv_baseV_eq' args dest ctx l hloc qy hqy view
  have hvn : (ProofBuilder.nodesOverNat args.st.nodes view)[dest]! =
      some (args.st.nodes[dest]!.get! view).get! := by
    rw [mv_nodesOverNat_bang args.st.nodes view hn]
    rcases hnd : args.st.nodes[dest]! with _ | m
    · rw [hnd] at hs; cases hs
    · rfl
  unfold nextExtraView nextExtraView'
  simp only [transitionV, mvArgsAt, hp, hb]
  have hshape :
      (∃ g, baseV' args.crypto args.codec args.tr.base qy view = .global g) ∨
      ∃ c l', baseV' args.crypto args.codec args.tr.base qy view =
        .local_ dest c l' := by
    rcases hb2 :
        baseV' args.crypto args.codec args.tr.base qy view with g | ⟨d, c, l'⟩
    · exact .inl ⟨g, rfl⟩
    · refine .inr ⟨c, l', ?_⟩
      have hb3 := hb2
      rw [hloc] at hb3
      obtain ⟨_, _, e⟩ := mv_base_at_dest args.codec _ view d c l' hb3
      injection e with e1; rw [e1]
  rcases hshape with ⟨g, hb2⟩ | ⟨c, l', hb2⟩
  · simp only [hb2]
    simp only [hloc]
    simp only [mv_nodesOverNat_length, hd, hvn, Option.isSome_some,
        and_self, ite_true]
    simp only [AbstractView.nextExtra]
  · have hdec := fun msg sigs (he : EnumeratedNetwork.transitionEvent args.crypto
        (EnumeratedNetwork.Transition.local_ dest c l') = .message msg sigs) =>
      mv_base_at_message_dec args.codec _ view args.crypto msg sigs (by
        rw [← he, ← hb2, hloc]; rfl)
    simp only [hb2]
    simp only [hloc]
    simp only [mv_nodesOverNat_length, hd, hvn, Option.isSome_some,
        and_self, ite_true]
    rw [mv_nextNodes_codec _ args.crypto args.codec
        (JoinProgram.codecAt args.codec view) _ _ _ hdec]
    simp only [AbstractView.nextNodes_old, mv_nodesOverNat_length, hd, hvn,
      Option.isSome_some, and_self, ite_true]

theorem mv_nextExtra_eq' {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) : nextExtra args = nextExtra' args := by
  rcases hb : args.tr.base with g | ⟨dest, c, l⟩
  · simp only [nextExtra, nextExtra', hb]
  · rcases hq : args.qy with _ | q
    · simp only [nextExtra, nextExtra', hb, hq]
    · simp only [nextExtra, nextExtra', hb, hq]
      split_ifs with hv
      · funext view
        simp only [nextExtraHelper, nextExtraHelper', hb, hq, hv,
            and_self, ite_true]
        obtain ⟨hx, hn, _⟩ := h1 view
        have hm : Dafny.IMap.Mem args.st.nodes[dest]!.get! view := hn dest hv
        simp only [hx, hm, and_self, dite_true]
        exact congrArg some
            (mv_extra_view_eq' args h1 dest c l hb hv.1 hv.2 q hq view hx)
      · rfl

theorem mv_nextNodes_eq' {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) : nextNodes args = nextNodes' args := by
  rcases hb : args.tr.base with g | ⟨dest, c, l⟩
  · simp only [nextNodes, nextNodes', hb]
  · rcases hq : args.qy with _ | q
    · simp only [nextNodes, nextNodes', hb, hq]
    · simp only [nextNodes, nextNodes', hb, hq]
      split_ifs with hv
      · congr 2
        funext view
        simp only [nextNode, nextNodesHelper', hb, hq, hv, and_self, ite_true]
        by_cases hk : Dafny.IMap.Mem args.st.extra view ∧
            Dafny.IMap.Mem args.st.nodes[dest]!.get! view
        · simp only [hk, and_self, dite_true]
          exact congrArg some
              (mv_node_view_eq' args h1 dest c l hb q hq _ view hk.1 hk.2)
        · simp only [hk, dite_false]
      · rfl

theorem mv_simplify_next'_aux {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) :
    next args = next' args := by
  unfold next next'
  rw [mv_nextExtra_eq' args h1, mv_nextNodes_eq' args h1]
  rfl

theorem simplify_next' {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (h2 : QueryValidity args) :
    next args = next' args :=
  mv_simplify_next'_aux args h1

theorem committableView1_fresh {P M : Type} (epcertx : ValueCertificate →
        Option ViewValue)
    (pcall0 : PrePrivateCall M P) (st : AbstractView.State P)
    (codec : Codec.Bytes (View × M)) (view : View)
    (h1 : NodesInvar1 epcertx pcall0 codec st view)
    (h2 : CommittableView1 st.nodes) :
    NodesSentPrepareCertificatesFreshView st.nodes view := by
  simp only [CommittableView1] at h2
  simp only [NodesSentPrepareCertificatesFreshView]
  set honest := Partition.count (AbstractMultiview.seqHonest st.nodes)
  set sends := AbstractView.nodesCommitSends st.nodes with hsends
  set hm := SpecLibrary.honestMajorities honest sends with hhm
  set id := SeqUtil.find hm
  obtain ⟨hid, -, -, -⟩ := h2
  have hsl : sends.length =
      st.nodes.length := by simp [hsends, AbstractView.nodesCommitSends]
  have hml : hm.length =
      st.nodes.length := by simp [hhm, SpecLibrary.honestMajorities, hsl]
  have hfind := (SeqUtil.find_spec hm).2 (by rw [hml]; exact hid)
  have hmaj : Quorum.majority honest
      (Partition.count
          (SpecLibrary.seqMatch sends (sends[id]'(by rw [hsl]; exact hid)))) =
        true ∧
      (sends[id]'(by rw [hsl]; exact hid)).isSome = true := by
    have := hfind
    simp only [hhm, SpecLibrary.honestMajorities, Dafny.Seq.getElem_gen,
      Fin.getElem_fin, Bool.and_eq_true] at this
    exact ⟨this.2, this.1⟩
  apply Quorum.majority_monotonic _ _ _ _ hmaj.1
  apply Partition.less_eq
  rw [Partition.sub_iff]
  refine ⟨by simp [SpecLibrary.seqMatch, hsl,
              nodesSentPrepareCertificatesFreshViewPartition],
    fun i hi hi' hv => ?_⟩
  have hin :
      i < st.nodes.length := by simpa [SpecLibrary.seqMatch, hsl] using hi
  simp only [SpecLibrary.seqMatch, Dafny.Seq.getElem_gen, Fin.getElem_fin,
    decide_eq_true_eq] at hv
  have hsi : (sends[i]'(by rw [hsl]; exact hin)).isSome =
      true := by rw [hv]; exact hmaj.2
  simp only [hsends, AbstractView.nodesCommitSends, Dafny.Seq.getElem_gen,
      Fin.getElem_fin] at hsi
  split at hsi
  next hc =>
    obtain ⟨hs, hp, hc⟩ := hc
    have hinv := h1 i ⟨hin, by rw [getElem!_pos st.nodes i hin]; exact hs⟩
    simp only [getElem!_pos st.nodes i hin] at hinv
    obtain ⟨-, -, -, -, h5⟩ := hinv
    obtain ⟨-, h5⟩ := h5 hc
    simp only [nodesSentPrepareCertificatesFreshViewPartition,
      Dafny.Seq.getElem_gen,
      Fin.getElem_fin, hs, hp, Bool.true_and, decide_eq_true_eq, h5]
    exact le_refl _
  · simp at hsi

theorem mv_nextNodeLocal_pcert {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (h : st.node.pcert.isSome = true) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).pcert =
      st.node.pcert := by
  have hn : ¬ st.node.pcert.isNone = true := by
    simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none.mp h]
  unfold AbstractView.nextNodeLocal
  rcases tr with ⟨g | ⟨d, c, l⟩, abs⟩
  · simp [AbstractView.TimeoutOk]
  · cases l <;> simp only [EnumeratedNetwork.transitionEvent, hn, false_and, ite_false,
      Bool.false_eq_true, apply_ite AbstractView.Node.pcert, ite_self]

theorem mv_committable1_iff (nodes : List (Option AbstractView.Node)) :
    CommittableView1 nodes ↔ SeqUtil.find (SpecLibrary.honestMajorities
          (Partition.count (AbstractMultiview.seqHonest nodes))
          (AbstractView.nodesCommitSends nodes)) < nodes.length ∧
      (AbstractView.nodesCommitSends nodes)[SeqUtil.find
          (SpecLibrary.honestMajorities
          (Partition.count (AbstractMultiview.seqHonest nodes))
          (AbstractView.nodesCommitSends nodes))]!.isSome = true := by
  simp only [CommittableView1]
  generalize SeqUtil.find _ = id
  by_cases hid : id < nodes.length
  · rw [getElem!_pos nodes id hid,
      getElem!_pos _ id (by simpa [AbstractView.nodesCommitSends] using hid)]
    simp only [AbstractView.nodesCommitSends, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    split_ifs with hc <;> simp_all
  · simp [hid]

theorem mv_nextNodeView_pcert' {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (h : args.node.pcert.isSome = true) :
    (nextNodeView' args).pcert = args.node.pcert := by
  unfold nextNodeView'
  dsimp only
  split
  · exact mv_nextNodeLocal_pcert _ _ _ _ _ h
  · rfl

theorem committableView1_changes {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (h4 : args.node = args.stk.nodes[dest]!.get!) :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let stk' := { args.stk with extra := nextExtraView' args, nodes := nodes' }
    ¬ (CommittableView1 stk'.nodes ↔ CommittableView1 args.stk.nodes)
    →
    dest < args.stk.nodes.length ∧
    args.stk.nodes[dest]!.isSome = true ∧
    ((args.stk.nodes[dest]!.get!.pcert.isSome &&
      args.stk.nodes[dest]!.get!.pcommit) ≠
      (stk'.nodes[dest]!.get!.pcert.isSome &&
          stk'.nodes[dest]!.get!.pcommit)) := by
  intro nodes' stk' hne
  refine ⟨h2, h3, fun heq => hne ?_⟩
  simp only [stk', nodes'] at heq ⊢
  have e : (args.stk.nodes.set dest (some (nextNodeView' args)))[dest]! =
      some (nextNodeView' args) := by
    rw [getElem!_pos _ dest (by simpa using h2), List.getElem_set_self]
  rw [e, Option.get!_some, ← h4] at heq
  set nodes := args.stk.nodes
  have hlen : (nodes.set dest (some (nextNodeView' args))).length =
      nodes.length := by simp
  have hhon :
      AbstractMultiview.seqHonest (nodes.set dest (some (nextNodeView' args))) =
      AbstractMultiview.seqHonest nodes := by
    apply List.ext_getElem
    · simp [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes]
    · intro i hi1 hi2
      simp only [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes,
          List.getElem_map]
      by_cases hd : i = dest
      · subst hd
        rw [getElem!_pos nodes i h2] at h3
        simp [h3]
      · rw [List.getElem_set_ne (Ne.symm hd)]
  have hsends : AbstractView.nodesCommitSends
      (nodes.set dest (some (nextNodeView' args))) =
      AbstractView.nodesCommitSends nodes := by
    apply List.ext_getElem
    · simp [AbstractView.nodesCommitSends]
    · intro i hi1 hi2
      simp only [AbstractView.nodesCommitSends, Dafny.Seq.getElem_gen,
          Fin.getElem_fin]
      by_cases hd : i = dest
      · subst hd
        have hn : nodes[i] = some args.node := by
          rw [h4, getElem!_pos nodes i h2]
          rw [getElem!_pos nodes i h2] at h3
          exact (Option.some_get! _ h3).symm
        simp only [List.getElem_set_self, hn, Option.isSome_some,
            Option.get!_some, true_and]
        by_cases hf : args.node.pcert.isSome = true ∧ args.node.pcommit = true
        · have hp := mv_nextNodeView_pcert' args hf.1
          have hf' : (nextNodeView' args).pcert.isSome = true ∧
              (nextNodeView' args).pcommit = true := by
            rw [hf.1, hf.2] at heq
            simpa using heq.symm
          simp only [hf, hf', and_self, ite_true, hp]
        · have hf' : ¬ ((nextNodeView' args).pcert.isSome = true ∧
              (nextNodeView' args).pcommit = true) := by
            intro hc; apply hf
            rw [hc.1, hc.2] at heq
            simpa using heq
          simp only [hf, hf', ite_false]
      · rw [List.getElem_set_ne (Ne.symm hd)]
  rw [mv_committable1_iff, mv_committable1_iff, hhon, hsends, hlen]

theorem check_earlier_prepare_certificate_localization_state_aux
    {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (cparams : List (Option MultiviewAPI.Parameters))
    (codec : Codec.Bytes (View × M)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query)
    (view : View) (h1 : ViewsInState st) (h2 :
      let spec := @AbstractView.spec P M Nonce
      let qyp := ProofBuilder.TreeOverNatQueryValid spec crypto codec pcall0
      qyp st id evt qy) :
    AbstractView.CheckPrepareCertificateLocalizes
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy view)
      (checkEarlierPrepareCertificateProxy pcall0 codec st.extra view) := by
  intro pcert
  obtain ⟨hx, _, _⟩ := h1 pcert.view
  simp only [MultiviewImplementation.checkEarlierPrepareCertificateImpl,
    MultiviewImplementation.checkEarlierPrepareCertificateHelper,
    checkEarlierPrepareCertificateProxy]
  have he : extraPrivs st.extra pcert.view =
      some (Dafny.IMap.get st.extra pcert.view hx).priv := by
    unfold extraPrivs; exact dite_eq_left_of_eq_true (eq_true hx)
  have hp : Dafny.IMap.Mem (extraPrivs st.extra) pcert.view := by
    unfold Dafny.IMap.Mem; rw [he]; rfl
  have hg : Dafny.IMap.get (extraPrivs st.extra) pcert.view hp =
      (Dafny.IMap.get st.extra pcert.view hx).priv := by
    unfold Dafny.IMap.get; simp only [he, Option.get_some]; rfl
  simp only [hp, not_true_eq_false, dite_false, hg,
      checkEarlierPrepareCertificateProxyPriv]
  split_ifs with hv
  · rfl
  · obtain ⟨hx', hq⟩ := h2 pcert.view
    simp only [AbstractView.spec, AbstractView.QueryValid,
        AbstractView.QueryValidHelper] at hq
    have hloc := hq.2.2.2.1 pcert
    exact hloc

theorem mv_impl_context_at {M : Type} (codec : Codec.Bytes (View × M))
    (evt : Event) (qy : Query) (ctx : MultiviewAPI.Context) (view : View) :
    (MultiviewImplementation.context codec evt qy ctx).kctx view =
      { pp := MultiviewImplementation.preprepareContext qy view ctx,
        checkEarlierPrepareCertificate :=
          MultiviewImplementation.checkEarlierPrepareCertificateImpl
            qy view } := by
  unfold MultiviewImplementation.context
  cases evt <;> simp only
  split <;> rfl

theorem mv_proxy_succ {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (ex : ExtraState P)
    (v : View) (hx : Dafny.IMap.Mem ex v) (cert : ValueCertificate) :
    checkEarlierPrepareCertificateProxy pcall0 codec ex (v+1) cert =
      AbstractView.privateCertificateValue
        (pcall0 (JoinProgram.codecAt codec v)).pcertx
        (checkEarlierPrepareCertificateProxy pcall0 codec ex v)
        (Dafny.IMap.get ex v hx).priv v cert := by
  simp only [AbstractView.privateCertificateValue,
      AbstractView.privateCertificateValueHelper]
  split_ifs with hv
  · subst hv
    have he : extraPrivs ex cert.view =
        some (Dafny.IMap.get ex cert.view hx).priv := by
      unfold extraPrivs; exact dite_eq_left_of_eq_true (eq_true hx)
    have hp : Dafny.IMap.Mem (extraPrivs ex) cert.view := by
      unfold Dafny.IMap.Mem; rw [he]; rfl
    have hg : Dafny.IMap.get (extraPrivs ex) cert.view hp =
        (Dafny.IMap.get ex cert.view hx).priv := by
      unfold Dafny.IMap.get; simp only [he, Option.get_some]; rfl
    unfold checkEarlierPrepareCertificateProxy
        checkEarlierPrepareCertificateProxyPriv
    simp only [hp, not_true_eq_false, dite_false, hg]
    have : ¬ cert.view ≥ cert.view + 1 := by unfold View; omega
    simp only [this, ite_false]
  · simp only [checkEarlierPrepareCertificateProxy,
        checkEarlierPrepareCertificateProxyPriv]
    split_ifs with h1 h2 h3 <;> try rfl
    · exfalso; unfold View at *; omega
    · exfalso; unfold View at *; omega

def EarlierUnsealWellFormedFor (epcertx : ValueCertificate → Option ViewValue)
    (qy : Query) (ctx : MultiviewAPI.Context) (view : View)
    (vproof : ViewProof) : Prop :=
  let unseal_ := MultiviewImplementation.unsealImpl qy view ctx.unseal_
  let res := unseal_ vproof ()

  res.isSome = true ∧
  res.get!.2.isSome = true
  →
  epcertx res.get!.2.get! = some res.get!.1 ∧
  res.get!.2.get!.view < view

def EarlierUnsealWellFormedAt (epcertx : ValueCertificate → Option ViewValue)
    (qy : Query) (ctx : MultiviewAPI.Context) (view : View) : Prop :=
  ∀ vproof : ViewProof, EarlierUnsealWellFormedFor epcertx qy ctx view vproof

def EarlierInterruptWellFormedAt (epcertx : ValueCertificate → Option ViewValue)
    (qy : Query) (ctx : MultiviewAPI.Context) (view : View) : Prop :=
  let interrupt := MultiviewImplementation.interruptImpl qy view ctx
  let res := interrupt ()

  match res with
  | .send val _ ocert =>
    ocert.isSome = true
    →
    epcertx ocert.get! = some val ∧
    ocert.get!.view < view
  | .noop => True

end MultiviewRestriction
