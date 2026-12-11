import Framework.Link.Spec
import Lib4.Multiview.Guards
import Lib4.View.Guards

open Runtime (NodeID Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open Classical

namespace MultiviewRestriction

abbrev ExtraState (P : Type) :=
    View → Option (AbstractView.ExtraState P)

abbrev Node := View → Option AbstractView.Node

abbrev State (P : Type) := ProofBuilder.AbstractState (ExtraState P) Node

abbrev ExtraTransition (P : Type) :=
    View → AbstractView.ExtraTransition P

abbrev Context :=
    JoinProgram.MapContext View ViewAPI.Context

abbrev Transition (P Nonce : Type) :=
  AbstractNetwork.Transition MultiviewAPI.Context Nonce (ExtraTransition P)

abbrev Query := ProgramBuilder.NatQuery ViewAPI.Query

abbrev Task := View × AbstractView.Task

abbrev Message (M : Type) := View × M

abbrev sig (PC P M : Type) : ProofBuilder.Sig MultiviewAPI.Parameters PC M :=
  .mk (ExtraState P) (ExtraTransition P) Node Context Query Task

abbrev Vertex (PC P M Nonce : Type) :=
  ProofBuilder.Vertex (sig PC P M) Nonce

abbrev PrePrivateCall (M P : Type) := Codec.Bytes M → AbstractView.PrivateCall P

structure Private (P : Type) where
  extra : ExtraState P
  nodes : List (Option Node)

def checkViewProof (unseal_ : PreprepareAPI.UnsealQ) :
    MultiviewAPI.CheckViewProofQ :=
  fun (proof : ViewProof) => RuntimeLibrary.futureOptionBool (unseal_ proof)

def checkPrepareCertificateForViewProofHelper {M P : Type}
    (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (priv : Private P)
    (cert : ValueCertificate) (view : View) : Option ViewValue :=
  if h : Dafny.IMap.Mem priv.extra cert.view then
    if cert.view ≥ view then
      none
    else
      let cvcodec := JoinProgram.codecAt codec cert.view
      let cvpriv := Dafny.IMap.get priv.extra cert.view h
      (pcall0 cvcodec).pcertx cvpriv.priv cert
  else
    none

def checkPrepareCertificateForViewProof {M P : Type}
    (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (priv : Private P) (view : View)
    (cert : ValueCertificate) : Option ViewValue :=
  checkPrepareCertificateForViewProofHelper pcall0 codec priv cert view

def unsealAtView {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (view : View) (unseal_ : MultiviewAPI.UnsealQ)
    (priv : Private P) : PreprepareAPI.UnsealQ :=
  let unseal0 : PreprepareAPI.UnsealQ := fun (vproof : ViewProof) =>
    { get := fun () =>
        let res := unseal_ vproof ()
        if res.isNone || res.get!.isNone then
          none
        else
          some (res.get!, none) }

  if view = 0 then
    unseal0
  else
    let view_1 : View := view - 1
    if h : ¬ Dafny.IMap.Mem priv.extra view_1 then
      unseal0
    else
      let vcodec_1 := JoinProgram.codecAt codec view_1
      let priv_1 := (Dafny.IMap.get priv.extra view_1 (not_not.mp h)).priv
      fun (vproof : ViewProof) => fun () =>
        let pcertx := checkPrepareCertificateForViewProof pcall0 codec priv view
        let res := (pcall0 vcodec_1).vcertx priv_1 pcertx vproof
        if res.isSome then
          if res.get!.isNone then
            some (none, none)
          else
            let pres := if res.get!.get!.view = view_1 then
                (pcall0 vcodec_1).pcertx priv_1 res.get!.get!
              else pcertx res.get!.get!
            if pres.isNone then
              none
            else
              some (pres.get!, some res.get!.get!)
        else
          none

noncomputable def checkViewProofForCommit {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (view : View) (unseal0 : MultiviewAPI.UnsealQ)
    (priv : Private P) : MultiviewAPI.CheckViewProofQ :=
  let unseal_ := unsealAtView pcall0 codec view unseal0 priv
  fun (vproof : ViewProof) => fun () =>
    if view = 0 then
      (unseal_ vproof ()).isSome && (unseal_ vproof ()).get!.1.isSome
    else
      (unseal_ vproof ()).isSome

def nodesCommitSends (view : View) (nodes : List (Option Node)) :
    List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    if nodes[i].isSome = true ∧ Dafny.IMap.Mem nodes[i].get! view ∧
        (nodes[i].get! view).get!.pcert.isSome = true ∧
          (nodes[i].get! view).get!.pcommit = true
    then some (nodes[i].get! view).get!.pcert.get!.2
    else none)

theorem nodesCommitSends_spec (view : View) (nodes : List (Option Node)) :
    nodes.length = (nodesCommitSends view nodes).length := by
  simp [nodesCommitSends]

noncomputable def CommittableView (nodes : List (Option Node))
    (view : View) : Prop :=
  let honest := Partition.count (AbstractMultiview.seqHonest nodes)
  let id := SeqUtil.find
    (SpecLibrary.honestMajorities honest (nodesCommitSends view nodes))
  id < nodes.length ∧
  nodes[id]!.isSome = true ∧
  Dafny.IMap.Mem nodes[id]!.get! view ∧
  (nodes[id]!.get! view).get!.pcert.isSome = true ∧
  (nodes[id]!.get! view).get!.pcommit = true

noncomputable def PrivateCommitOk {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (unseal0 : MultiviewAPI.UnsealQ) (priv : Private P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Prop :=
  let ores := codec.dec msg
  ores.isSome = true ∧
  id < priv.nodes.length ∧
  priv.nodes[id]!.isSome = true ∧
  match ores with
  | some (view, _vmsg) =>
    let vcodec := JoinProgram.codecAt codec view
    ∃ h : Dafny.IMap.Mem priv.extra view,
      Dafny.IMap.Mem priv.nodes[id]!.get! view ∧
      CommittableView priv.nodes view ∧
      (let ex := Dafny.IMap.get priv.extra view h
       let res := (pcall0 vcodec).commit
         (checkViewProofForCommit pcall0 codec view unseal0 priv)
         ex.priv id msg sigs

       let vunseal := unsealAtView pcall0 codec view unseal0 priv
       let vproof := (pcall0 vcodec).vproof vunseal ex.priv id msg sigs
       ex.send.isSome = true ∧
       res.isSome = true ∧
       res.get!.2 = ex.send.get!.1 ∧
       ((priv.nodes[id]!.get! view).get!.vproof.isNone = true →
         vproof.isSome = true ∧ (vunseal vproof.get! ()).isSome = true))
  | none => False

noncomputable def privateCommitHelper {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (unseal_ : MultiviewAPI.UnsealQ) (priv : Private P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Option ViewValue :=
  if PrivateCommitOk pcall0 codec unseal_ priv id msg sigs then
    match codec.dec msg with
    | some (view, _vmsg) =>
      let vcodec := JoinProgram.codecAt codec view
      if h : Dafny.IMap.Mem priv.extra view then
        let res := (pcall0 vcodec).commit
          (checkViewProofForCommit pcall0 codec view unseal_ priv)
          (Dafny.IMap.get priv.extra view h).priv id msg sigs
        some res.get!.2
      else
        none
    | none =>
      none
  else
    none

noncomputable def privateCommit {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (unseal_ : MultiviewAPI.UnsealQ) (priv : Private P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Option ViewValue :=
  privateCommitHelper pcall0 codec unseal_ priv id msg sigs

def privateViewProofHelper {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (unseal_ : MultiviewAPI.UnsealQ) (priv : Private P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Option ViewProof :=
  let ores := codec.dec msg
  match ores with
  | none => none
  | some (view, _vmsg) =>
    if id < priv.nodes.length ∧ priv.nodes[id]!.isSome = true then
      let vcodec := JoinProgram.codecAt codec view

      if h : view = 0 ∧ Dafny.IMap.Mem priv.extra view then
        let avproof :=
          (pcall0 vcodec).vproof (unsealAtView pcall0 codec view unseal_ priv)
          (Dafny.IMap.get priv.extra view h.2).priv id msg sigs
        if avproof.isSome = true ∧ (unseal_ avproof.get! ()).isSome = true ∧
            (unseal_ avproof.get! ()).get!.isSome = true then
          avproof
        else
          none
      else
        none
    else
      none

def privateViewProof {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (unseal_ : MultiviewAPI.UnsealQ) (priv : Private P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Option ViewProof :=
  privateViewProofHelper pcall0 codec unseal_ priv id msg sigs

noncomputable def interpretPrivateCall {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) :
    AbstractMultiview.PrivateCall (Private P) :=
  { commit := privateCommit pcall0 codec, vproof :=
      privateViewProof pcall0 codec }

abbrev Edge (P M Nonce : Type) := ProofBuilder.AbstractEdge (ExtraState P)
  (AbstractMultiview.ExtraState (Private P))
  (ExtraTransition P)
  (AbstractMultiview.ExtraTransition (Private P))
  Node
  AbstractMultiview.Node
  M
  Query
  MultiviewAPI.Context
  Nonce
  Task
  AbstractMultiview.Task
  (Nat × Nat)

def interpretPrivate {P : Type} (st : State P) : Private P :=
  { extra := st.extra, nodes := st.nodes }

def NodeDormantInView (nodes : List (Option Node))
    (view : View) (id : NodeID) : Prop :=
  id < nodes.length ∧
  nodes[id]!.isSome = true ∧
  Dafny.IMap.Mem nodes[id]!.get! view
  →
  (nodes[id]!.get! view).get!.vproof.isNone = true

def NoNodesStartedView (nodes : List (Option Node)) (view : View) : Prop :=
  ∀ id : NodeID, NodeDormantInView nodes view id

def DormantView (nodes : List (Option Node)) (view : View) : Prop :=
  ∀ view' : View, view' ≥ view → NoNodesStartedView nodes view'

def ExistsDormantView (nodes : List (Option Node)) : Prop :=
  ∃ view : View, DormantView nodes view

noncomputable def anyDormantView (nodes : List (Option Node)) : View :=
  if h : ExistsDormantView nodes then
    let view := Classical.choose
      (show ∃ view : View, DormantView nodes view from h)
    view
  else
    0

def extraPrivs {P : Type} (ex : ExtraState P) (view : View) : Option P :=
  if h : Dafny.IMap.Mem ex
      view then some (Dafny.IMap.get ex view h).priv else none

def checkEarlierPrepareCertificateProxyPriv {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) (priv : P)
    (view : View) (pcert : ValueCertificate) : Option ViewValue :=
  if pcert.view ≥ view then
    none
  else
    let cvcodec := JoinProgram.codecAt codec pcert.view
    (pcall0 cvcodec).pcertx priv pcert

def checkEarlierPrepareCertificateProxy {M P : Type}
    (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (ex : ExtraState P)
    (view : View) : ValueCertificate → Option ViewValue :=
  let privs := extraPrivs ex
  fun (pcert : ValueCertificate) =>
    if h : ¬ Dafny.IMap.Mem privs pcert.view then
      none
    else
      checkEarlierPrepareCertificateProxyPriv pcall0 codec
        (Dafny.IMap.get privs pcert.view (not_not.mp h)) view pcert

def ViewsInNodes (nodes : List (Option Node)) (view : View) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
    Dafny.IMap.Mem nodes[id]!.get! view

def ViewsInState {P : Type} (st : State P) : Prop :=
  ∀ view : View,
    ∃ h : Dafny.IMap.Mem st.extra view, ViewsInNodes st.nodes view ∧
      (Dafny.IMap.get st.extra view h).params.view = view

def NoneCommittableIn (nodes : List (Option Node)) (view bound : View) : Prop :=
  ∀ view', view ≤ view' ∧ view' < bound → ¬ CommittableView nodes view'

def FirstCommittableView (nodes : List (Option Node))
    (view bound res : View) : Prop :=
  if view ≥ bound then
    res = view
  else if CommittableView nodes view then
    res = view
  else
    view ≤ res ∧
    res ≤ bound ∧
    NoneCommittableIn nodes view res ∧
    if res < bound then
      CommittableView nodes res
    else
      True

noncomputable def pickFirstCommittableView (nodes : List (Option Node))
    (view bound : View) : View :=
  if view ≥ bound then
    view
  else if CommittableView nodes view then
    view
  else
    pickFirstCommittableView nodes (view+1) bound
termination_by bound - view
decreasing_by all_goals (unfold View at *; omega)

theorem pickFirstCommittableView_spec (nodes : List (Option Node))
    (view bound : View) : FirstCommittableView nodes view bound
      (pickFirstCommittableView nodes view bound) := by
  induction view using MultiviewRestriction.pickFirstCommittableView.induct
      nodes bound with
  | case1 view h =>
     rw [pickFirstCommittableView]; simp [FirstCommittableView, h]
  | case2 view h1 h2 =>
     rw [pickFirstCommittableView]; simp [FirstCommittableView, h1, h2]
  | case3 view h1 h2 ih =>
    rw [pickFirstCommittableView]
    simp only [h1, h2, ite_false, FirstCommittableView] at ih ⊢
    generalize pickFirstCommittableView nodes (view + 1) bound = r at ih ⊢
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
    by_cases g2 : CommittableView nodes (view + 1)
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

noncomputable def CommittableView1 (nodes : List (Option AbstractView.Node)) :
    Prop :=
  let honest := Partition.count (AbstractMultiview.seqHonest nodes)
  let id := SeqUtil.find
    (SpecLibrary.honestMajorities honest (AbstractView.nodesCommitSends nodes))
  id < nodes.length ∧
  nodes[id]!.isSome = true ∧
  nodes[id]!.get!.pcert.isSome = true ∧
  nodes[id]!.get!.pcommit = true

def PartialNodeInvarAt1 {P M : Type} (epcertx : ValueCertificate →
        Option ViewValue) (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : AbstractView.State P) (view : View)
    (id : NodeID) : Prop :=
  let vcodec := JoinProgram.codecAt codec view
  id < st.nodes.length ∧
  st.nodes[id]!.isSome = true
  →
  let node := st.nodes[id]!.get!
  (node.pcert.isSome = true ∧ node.pcert.get!.1.view = view →
    ((pcall0 vcodec).pcertx st.extra.priv node.pcert.get!.1 =
        some node.pcert.get!.2)) ∧
  (node.pcert.isSome = true ∧ node.pcert.get!.1.view ≠ view →
    (epcertx node.pcert.get!.1 = some node.pcert.get!.2)) ∧
  (node.ccert.isSome = true ∧ st.extra.send.isSome = true →
    node.ccert.get! = st.extra.send.get!.1) ∧

  (node.vproof.isNone = true → node.ccert.isNone = true) ∧
  (node.ccert.isSome = true → CommittableView1 st.nodes ∧
    st.extra.send.isSome = true) ∧

  (node.vcsent = true → ¬ AbstractView.NoNodesTimedOut st.time
      st.extra.params st.nodes)

def PartialNodesInvar1 {P M : Type} (epcertx : ValueCertificate →
        Option ViewValue) (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (st : AbstractView.State P) (view : View) : Prop :=
  ∀ id : NodeID, PartialNodeInvarAt1 epcertx pcall0 codec st view id

def NoNodesStartedView1 (nodes : List (Option AbstractView.Node)) : Prop :=
  ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
    nodes[id]!.get!.vproof.isNone = true

def PartialViewStateInvar1 {P M : Type} (epcertx : ValueCertificate →
        Option ViewValue) (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (st : AbstractView.State P) (view : View) : Prop :=
  let leader := ProtocolDefinitions.leader (leader0 := st.extra.params.leader0)
    (size := st.nodes.length) (view := st.extra.params.view)
  let leaderok : Prop := leader < st.nodes.length ∧
    st.nodes[leader]!.isSome = true

  (NoNodesStartedView1 st.nodes → st.extra.vstable = true ∧
    (leaderok → st.extra.cstable = true)) ∧

  PartialNodesInvar1 epcertx pcall0 codec st view

def PartialInvarView {P M : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (view : View) : Prop :=
  let epcertx := checkEarlierPrepareCertificateProxy pcall0 codec st.extra view
  ∀ h : Dafny.IMap.Mem st.extra view,
    let stk : AbstractView.State P :=
      ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view h,
        ProofBuilder.nodesOverNat st.nodes view⟩
    PartialViewStateInvar1 epcertx pcall0 codec stk view

def PartialInvarViews {P M : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ view : View, PartialInvarView pcall0 codec st view

noncomputable def SendProvenanceInvarViewState {P M : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (epcertx : ValueCertificate → Option ViewValue)
    (ex0 ex1 exp : AbstractView.ExtraState P)
    (nodes0 : List (Option AbstractView.Node)) (view : View)
    (vproof : ViewProof) : Prop :=
  let vcodec1 := JoinProgram.codecAt codec view

  ex1.send.isSome = true ∧
  (let apcertx := AbstractView.privateCertificateValue (pcall0 vcodec1).pcertx
     epcertx ex0.priv view
   let res := (pcall0 vcodec1).vcertx ex0.priv apcertx vproof
   res.isSome = true ∧
   AbstractView.NodesSendsFresh nodes0 res.get! ∧
   (res.get!.isSome = true →
     let pcert := res.get!.get!
     let vcodecp := JoinProgram.codecAt codec pcert.view
     let vval := (pcall0 vcodecp).pcertx exp.priv pcert
     vval.isSome = true ∧
     pcert.view ≤ view ∧
     ex1.send.get!.1 = vval.get! ∧
     exp.send.isSome = true ∧
     exp.send.get!.1 = ex1.send.get!.1) ∧
   (res.get!.isNone = true → ex1.send.get!.1.isNone = true))

noncomputable def SendProvenanceInvar {P M : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (ex : ExtraState P)
    (nodes : List (Option Node)) (view : View) (vproof : ViewProof) : Prop :=
  let view0 : View := view
  let view1 : View := view0+1

  ∃ h0 : Dafny.IMap.Mem ex view0,
  ∃ h1 : Dafny.IMap.Mem ex view1,
    let ex0 := Dafny.IMap.get ex view0 h0
    let ex1 := Dafny.IMap.get ex view1 h1
    let epcertx := checkEarlierPrepareCertificateProxy pcall0 codec ex view0
    let apcertx := AbstractView.privateCertificateValue
      (pcall0 (JoinProgram.codecAt codec view)).pcertx epcertx ex0.priv view0
    let res :=
      (pcall0 (JoinProgram.codecAt codec view)).vcertx ex0.priv apcertx vproof
    let pview := if res.isSome = true ∧ res.get!.isSome = true then res.get!.get!.view else view0
    ∃ hp : Dafny.IMap.Mem ex pview,
      SendProvenanceInvarViewState pcall0 codec epcertx ex0 ex1
        (Dafny.IMap.get ex pview hp)
        (ProofBuilder.nodesOverNat nodes view0) view vproof

def AllSendProvenanceInvar {P M : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ view : View, view > 0 → ∀ h : Dafny.IMap.Mem st.extra view,
    (Dafny.IMap.get st.extra view h).send.isSome = true
    →
    let view_1 : View := view-1
    ∃ vproof : ViewProof,
      SendProvenanceInvar pcall0 codec st.extra st.nodes view_1 vproof

def ViewZeroSend {P : Type} (st : State P) (view0 : View) : Prop :=
  ∀ h1 : Dafny.IMap.Mem st.extra (view0+1),
  (Dafny.IMap.get st.extra (view0+1) h1).send.isSome = true ∧
  (Dafny.IMap.get st.extra (view0+1) h1).send.get!.1.isSome = true
  →
  ∃ h0 : Dafny.IMap.Mem st.extra 0,
    (Dafny.IMap.get st.extra 0 h0).send.isSome = true ∧
    (Dafny.IMap.get st.extra 0 h0).send.get!.1 =
      (Dafny.IMap.get st.extra (view0+1) h1).send.get!.1

def MatchingEarlierSend {P : Type} (ex : ExtraState P)
    (viewb view1 viewe : View) : Prop :=
  viewb ≤ viewe ∧
  viewe < view1 ∧
  ∃ he : Dafny.IMap.Mem ex viewe,
  ∃ h1 : Dafny.IMap.Mem ex view1,
    (Dafny.IMap.get ex viewe he).send.isSome = true ∧
    (Dafny.IMap.get ex view1 h1).send.isSome = true ∧
    (Dafny.IMap.get ex viewe he).send.get!.1 =
      (Dafny.IMap.get ex view1 h1).send.get!.1

def ExistsMatchingEarlierSend {P : Type} (ex : ExtraState P)
    (viewb view1 : View) : Prop :=
  ∃ viewe : View, MatchingEarlierSend ex viewb view1 viewe

noncomputable def ViewMatchesEarlierSend {P : Type} (st : State P)
    (viewb view0 : View) : Prop :=
  let bnodes := ProofBuilder.nodesOverNat st.nodes viewb
  CommittableView1 bnodes ∧
  viewb ≤ view0
  →
  ∀ h1 : Dafny.IMap.Mem st.extra (view0+1),
  (Dafny.IMap.get st.extra (view0+1) h1).send.isSome = true
  →
  ExistsMatchingEarlierSend st.extra viewb (view0+1)

noncomputable def AllMatchEarlierSend {P : Type} (st : State P) : Prop :=
  ∀ viewb view0 : View, ViewMatchesEarlierSend st viewb view0

noncomputable def PartialInvar {P M : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  PartialInvarViews pcall0 codec st ∧
  AllMatchEarlierSend st ∧
  AllSendProvenanceInvar pcall0 codec st

noncomputable def InterpretContextOk {M P : Type}
    (codec : Codec.Bytes (View × M))
    (pcall0 : PrePrivateCall M P) (st : State P) : Prop :=
  PartialInvar pcall0 codec st

def ViewTimesOutAfterCommittedAt {P : Type} (st : State P)
    (view : View) (id : NodeID) : Prop :=
  let vnodes := ProofBuilder.nodesOverNat st.nodes view
  ∀ h : Dafny.IMap.Mem st.extra view,
  (Dafny.IMap.get st.extra view h).committing = true ∧
  AbstractView.NodeTimedOut st.time (Dafny.IMap.get st.extra view h).params
    vnodes id
  →
  AbstractView.AllNodesCommitted vnodes

def ViewTimesOutAfterCommitted {P : Type} (st : State P) (view : View) : Prop :=
  ∀ id : NodeID, ViewTimesOutAfterCommittedAt st view id

def ViewNodeSyncAt {P : Type} (st : State P) (view : View)
    (id : NodeID) : Prop :=
  let vnodes := ProofBuilder.nodesOverNat st.nodes view
  id < vnodes.length ∧
  vnodes[id]!.isSome = true
  →
  st.time ≤ vnodes[id]!.get!.time + st.delay + 1

def ViewNodeSync {P : Type} (st : State P) (view : View) : Prop :=
  ∀ id : NodeID, ViewNodeSyncAt st view id

def ExtraCommitting {P : Type} (st : State P) : Prop :=
  ViewTimesOutAfterCommitted st 0 ∧
  ViewNodeSync st 0 ∧

  ∃ h0 : Dafny.IMap.Mem st.extra 0,
    let duration := ProtocolDefinitions.duration
      (duration0 := (Dafny.IMap.get st.extra 0 h0).params.duration0)
      (size := st.nodes.length)
      (view := 0)
    st.delay < duration

def NodeCommitted (nodes : List (Option Node)) (id : NodeID)
    (view : View) : Prop :=
  id < nodes.length ∧
  nodes[id]!.isSome = true
  →
  Dafny.IMap.Mem nodes[id]!.get! view ∧
  (nodes[id]!.get! view).get!.ccert.isSome = true

def AllNodesCommitted (nodes : List (Option Node)) (view : View) : Prop :=
  ∀ id : NodeID, NodeCommitted nodes id view

noncomputable def interpretExtraHelper {M P : Type}
    (codec : Codec.Bytes (View × M))
    (pcall0 : PrePrivateCall M P) (st : State P) :
    AbstractMultiview.ExtraState (Private P) :=
  let priv := interpretPrivate st
  let bound := anyDormantView st.nodes
  let cview := pickFirstCommittableView st.nodes 0 bound
  let committable : Option Bool :=
    if CommittableView st.nodes cview then
      some (decide (∃ h : Dafny.IMap.Mem st.extra cview,
        (Dafny.IMap.get st.extra cview h).send.isSome = true ∧
        (Dafny.IMap.get st.extra cview h).send.get!.1.isSome = true))
    else
      none
  if h0 : Dafny.IMap.Mem st.extra 0 then
    let extra0 := Dafny.IMap.get st.extra 0 h0
    let send := if extra0.send.isNone = true ∨ extra0.send.get!.1.isNone = true then none
      else some (extra0.send.get!.1.get!, extra0.send.get!.2)
    let committing := extra0.committing && decide (ExtraCommitting st)

    let cstable := extra0.cstable
    let params0 : AbstractMultiview.Parameters :=
      { leader0 := extra0.params.leader0, duration0 := extra0.params.duration0 }
    { params := params0, priv := priv, send := send,
      committed0 := decide (AllNodesCommitted st.nodes 0), committable :=
        committable,
      committing := committing, pstable := cstable }
  else
    let params0 : AbstractMultiview.Parameters := ⟨0, 0⟩
    { params := params0, priv := priv, send := none,
      committed0 := decide (AllNodesCommitted st.nodes 0), committable := none,
      committing := false, pstable := false }

noncomputable def interpretExtra {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) :
    AbstractMultiview.ExtraState (Private P) :=
  interpretExtraHelper codec pcall0 st

def NoNodeCertsIn (node : Node) (view bound : View) : Prop :=
  ∀ view', view ≤ view' ∧ view' < bound ∧ Dafny.IMap.Mem node view' →
    (node view').get!.ccert.isNone = true

def FirstNodeCertView (node : Node) (view bound res : View) : Prop :=
  if view ≥ bound then
    res = view
  else if Dafny.IMap.Mem node view ∧ (node view).get!.ccert.isSome = true then
    res = view
  else
    view ≤ res ∧
    res ≤ bound ∧
    NoNodeCertsIn node view res ∧
    if res < bound then
      Dafny.IMap.Mem node res ∧
      (node res).get!.ccert.isSome = true
    else
      True

def pickFirstNodeCertView (node : Node) (view bound : View) : View :=
  if view ≥ bound then
    view
  else if Dafny.IMap.Mem node view ∧ (node view).get!.ccert.isSome = true then
    view
  else
    pickFirstNodeCertView node (view+1) bound
termination_by bound - view
decreasing_by all_goals (unfold View at *; omega)

theorem pickFirstNodeCertView_spec (node : Node)
    (view bound : View) : FirstNodeCertView node view bound
      (pickFirstNodeCertView node view bound) := by
  induction view using MultiviewRestriction.pickFirstNodeCertView.induct
      node bound with
  | case1 view h => rw [pickFirstNodeCertView]; simp [FirstNodeCertView, h]
  | case2 view h1 h2 =>
     rw [pickFirstNodeCertView]; simp [FirstNodeCertView, h1, h2]
  | case3 view h1 h2 ih =>
    rw [pickFirstNodeCertView]
    simp only [h1, h2, ite_false, FirstNodeCertView] at ih ⊢
    generalize pickFirstNodeCertView node (view + 1) bound = r at ih ⊢
    unfold View at *
    have hn : ∀ v, view ≤ v ∧ v < r → v = view ∨
        (view + 1 ≤ v ∧ v < r) := by intro v hv; omega
    have h2' : ∀ hm :
        Dafny.IMap.Mem node view, (node view).get!.ccert.isNone = true := by
      intro hm; have := not_and.mp h2 hm; simpa using this
    by_cases g1 : view + 1 ≥ bound
    · simp only [g1, ite_true] at ih
      subst ih; refine ⟨by omega, by omega, ?_, ?_⟩
      · intro v hv; have : v = view :=
                     Nat.le_antisymm (Nat.le_of_lt_succ hv.2.1) hv.1
        subst this; exact h2' hv.2.2
      · simp; omega
    simp only [g1, ite_false] at ih
    by_cases g2 : Dafny.IMap.Mem node (view + 1) ∧
        (node (view + 1)).get!.ccert.isSome = true
    · simp only [g2] at ih
      subst ih; refine ⟨by omega, by omega, ?_, ?_⟩
      · intro v hv; have : v = view :=
                     Nat.le_antisymm (Nat.le_of_lt_succ hv.2.1) hv.1
        subst this; exact h2' hv.2.2
      · simp only [show view + 1 < bound by omega, ite_true]; exact g2
    simp only [g2, ite_false] at ih
    obtain ⟨a, b, c, d⟩ := ih
    refine ⟨by omega, b, ?_, d⟩
    intro v hv
    rcases hn v ⟨hv.1, hv.2.1⟩ with e | e
    · subst e; exact h2' hv.2.2
    · exact c v ⟨e.1, e.2, hv.2.2⟩

noncomputable def interpretNode {M P : Type}
    (codec : Codec.Bytes (View × M)) (st : State P)
    (id : NodeID) (node : Node) : AbstractMultiview.Node :=
  if Dafny.IMap.Mem node 0 then
    let node0 := (node 0).get!
    let ccert0 :=
        if node0.ccert.isSome = true then some node0.ccert.get! else none
    let bound := anyDormantView st.nodes
    let view := pickFirstNodeCertView node 0 bound

    let vproof :=
        if node0.vproof.isSome = true then some node0.vproof.get!.1 else none
    if ccert0.isSome = true then
      { start := node0.start, time := node0.time, vproof := vproof,
          ccert := ccert0 }
    else
      let ccert := if Dafny.IMap.Mem node view ∧
          (node view).get!.ccert.isSome = true then
          some (node view).get!.ccert.get!
        else none
      { start := node0.start, time := node0.time, vproof := vproof,
          ccert := ccert }
  else
    ⟨0, 0, none, none⟩

end MultiviewRestriction
