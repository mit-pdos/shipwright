import Framework.Link.Spec
import Lib4.LogMultiview.Guards
import Lib4.LogView.Guards
import Lib4.Pbft3.LogMultiviewImplementation

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogMultiviewRestriction

abbrev ExtraState (P : Type) :=
    View → Option (AbstractLogView.ExtraState P)

abbrev Node := View → Option AbstractLogView.Node

abbrev State (P : Type) := ProofBuilder.AbstractState (ExtraState P) Node

abbrev ExtraTransition (P : Type) :=
    View → AbstractLogView.ExtraTransition P

abbrev Context :=
    JoinProgram.MapContext View LogViewAPI.Context

abbrev Transition (P Nonce : Type) :=
  AbstractNetwork.Transition LogMultiviewAPI.Context Nonce (ExtraTransition P)

abbrev Query := ProgramBuilder.NatQuery LogViewAPI.Query

abbrev Task := View × AbstractLogView.Task

abbrev Message (M1 M2 : Type) :=
  View × LogMultiviewImplementation.Message2 M1 M2

abbrev sig (PC P M : Type) : ProofBuilder.Sig LogMultiviewAPI.Parameters PC M :=
  .mk (ExtraState P) (ExtraTransition P) Node Context Query Task

abbrev Vertex (PC P M Nonce : Type) :=
  ProofBuilder.Vertex (sig PC P M) Nonce

abbrev PrePrivateCall (M P : Type) :=
    Codec.Bytes M → AbstractLogView.PrivateCall P

structure Private (P : Type) where
  extra : ExtraState P
  nodes : List (Option Node)

abbrev Edge (P M Nonce : Type) :=
  ProofBuilder.AbstractEdge (ExtraState P)
    (AbstractLogMultiview.ExtraState (Private P))
    (ExtraTransition P)
    (AbstractLogMultiview.ExtraTransition (Private P))
    Node
    AbstractLogMultiview.Node
    M
    Query
    LogMultiviewAPI.Context
    Nonce
    Task
    AbstractLogMultiview.Task
    (Nat × Nat)

def interpretPrivate {P : Type} (st : State P) : Private P :=
  { extra := st.extra, nodes := st.nodes }

def NodeDormantInView (nodes : List (Option Node))
    (view : View) (id : NodeID) : Prop :=
  id < nodes.length ∧
  nodes[id]!.isSome = true ∧
  Dafny.IMap.Mem nodes[id]!.get! view
  →
  (nodes[id]!.get! view).get!.vcproof.isNone = true

def NoNodesStartedView (nodes : List (Option Node)) (view : View) : Prop :=
  ∀ id : NodeID, NodeDormantInView nodes view id

def DormantView (nodes : List (Option Node)) (view : View) : Prop :=
  ∀ view' : View, view' ≥ view → NoNodesStartedView nodes view'

def ExistsDormantView (nodes : List (Option Node)) : Prop :=
  ∃ view : View, DormantView nodes view

noncomputable def anyDormantView (nodes : List (Option Node)) : View :=
  if h : ExistsDormantView nodes then
    Classical.choose (show ∃ view : View, DormantView nodes view from h)
  else
    0

noncomputable def pickFirstDormantView (nodes : List (Option Node))
    (view : View) (bound : View) : View :=
  if h : view ≥ bound then view
  else if DormantView nodes view then view
  else pickFirstDormantView nodes (view + 1) bound
termination_by bound - view
decreasing_by all_goals (unfold View at *; omega)

def ViewAboutToCommit {P : Type} (extra : AbstractLogView.ExtraState P) :
    Prop :=
  extra.send.isSome = true ∧
  extra.send.get!.2.isSome = true ∧
  extra.sentry.isSome = true ∧
  extra.committing = true

def NodeHasValueCert (node : Node) (view : View) : Prop :=
  Dafny.IMap.Mem node view ∧
  (node view).get!.vcommit.isSome = true ∧
  (node view).get!.vcommit.get!.isSome = true

def ExtraAboutToCommitAt {P : Type} (extra : ExtraState P)
    (view : View) : Prop :=
  ∃ h : Dafny.IMap.Mem extra view, ViewAboutToCommit
    (Dafny.IMap.get extra view h)

theorem least_aboutToCommit_witness {P : Type} (extra : ExtraState P)
    (w : View) (h : ExtraAboutToCommitAt extra w) :
    ∃ v : View, ExtraAboutToCommitAt extra v ∧
      ∀ u : View, u < v → ¬ ExtraAboutToCommitAt extra u :=
  ⟨Nat.find ⟨w, h⟩, Nat.find_spec ⟨w, h⟩, fun _ hu => Nat.find_min ⟨w, h⟩ hu⟩

def NodeCommitted (node : Node) : Prop :=
  ∃ view : View, NodeHasValueCert node view

def SomeViewAboutToCommit {P : Type} (extra : ExtraState P) : Prop :=
  ∃ view : View, ExtraAboutToCommitAt extra view

noncomputable def commitViewOf {P : Type} (extra : ExtraState P) : View :=
  if h : SomeViewAboutToCommit extra then
    have hex : ∃ v : View, ExtraAboutToCommitAt extra v ∧
        ∀ u : View, u < v → ¬ ExtraAboutToCommitAt extra u := by
      obtain ⟨w, hw⟩ := h
      exact least_aboutToCommit_witness extra w hw
    Classical.choose hex
  else
    0

theorem commitViewOf_spec {P : Type} (extra : ExtraState P) :
    (SomeViewAboutToCommit extra → ExtraAboutToCommitAt extra
        (commitViewOf extra)) ∧ (SomeViewAboutToCommit extra → ∀ u : View,
      u < commitViewOf extra → ¬ ExtraAboutToCommitAt extra u) := by
  constructor <;> intro h <;> simp only [commitViewOf, h, ↓reduceDIte]
  · generalize_proofs hex; exact (Classical.choose_spec hex).1
  · generalize_proofs hex; exact (Classical.choose_spec hex).2

def NodeSyncOk {P : Type} (st : State P) (view : View) (id : NodeID) : Prop :=
  id < st.nodes.length ∧
  st.nodes[id]!.isSome = true ∧
  Dafny.IMap.Mem st.nodes[id]!.get! view
  →
  st.time ≤ (st.nodes[id]!.get! view).get!.time + st.delay + 1

def SyncOk {P : Type} (st : State P) : Prop :=
  st.stable = true → ∀ (view : View) (id : NodeID), NodeSyncOk st view id

def leaderDistance (leader n first : Nat) : Nat :=
  if leader < first then
    first - leader
  else
    let end_ := if leader < n then n - 1 - leader else 0
    1 + end_ + first

def honestLeaderMeasure {P : Type} (st : State P) (view : View) : Nat :=
  if h : ¬ Dafny.IMap.Mem st.extra view then
    0
  else
    let leader := ProtocolDefinitions.leader
      (Dafny.IMap.get st.extra view (Classical.not_not.mp h)).params.leader0
        st.nodes.length view
    let first := SeqUtil.find (AbstractLogView.seqHonest st.nodes)
    leaderDistance leader st.nodes.length first

def delayOkMeasure {P : Type} (st : State P) (view : View) : Nat :=
  if h : ¬ Dafny.IMap.Mem st.extra view then
    0
  else
    let ex := Dafny.IMap.get st.extra view (Classical.not_not.mp h)
    let duration :=
      ProtocolDefinitions.duration (duration0 := ex.params.duration0)
      (size := st.nodes.length) (view := ex.params.view)
    let delay := AbstractLogView.delayLowerBound st.delay
    if duration < delay then delay - duration else 0

def NodeCertPinnedAt {P : Type} (st : State P) (id : NodeID)
    (view : View) : Prop :=
  ∀ h : Dafny.IMap.Mem st.extra view, (id < st.nodes.length ∧
     st.nodes[id]!.isSome = true ∧
     Dafny.IMap.Mem st.nodes[id]!.get! view ∧
     (st.nodes[id]!.get! view).get!.ccert.isSome = true)
    →
    ((Dafny.IMap.get st.extra view h).send.isSome = true ∧
     (st.nodes[id]!.get! view).get!.ccert.get! =
       (Dafny.IMap.get st.extra view h).send.get!.1)

def AllCertsPinned {P : Type} (st : State P) : Prop :=
  ∀ (id : NodeID) (view : View), NodeCertPinnedAt st id view

def NodeCertLinkedAt {P : Type} (st : State P) (id : NodeID)
    (view : View) : Prop :=
  (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
   Dafny.IMap.Mem st.nodes[id]!.get! view ∧
   (st.nodes[id]!.get! view).get!.ccert.isSome = true ∧
   (st.nodes[id]!.get! view).get!.ccert.get!.isSome = true)
  →
  ((st.nodes[id]!.get! view).get!.vcommit.isSome = true ∧
   (st.nodes[id]!.get! view).get!.vcommit.get!.isSome = true)

def AllCertsLinked {P : Type} (st : State P) : Prop :=
  ∀ (id : NodeID) (view : View), NodeCertLinkedAt st id view

def bareProof (pf : ViewProof) : ViewProof :=
  let d := LogMultiviewImplementation.decodeEntryProof pf
  if d.isSome = true then d.get!.1 else pf

def HeldRequestAt {M1 M2 P : Type} (st : State P) (r : ViewValue × ViewProof) :
      Prop :=
  (∃ (id : NodeID) (view : View), view > 0 ∧
    id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem st.nodes[id]!.get! view ∧
    (st.nodes[id]!.get! view).get!.vproof.isSome = true ∧
    LogMultiviewImplementation.decodeEntryProof
      (st.nodes[id]!.get! view).get!.vproof.get!.1
      = some (bareProof (st.nodes[id]!.get! view).get!.vproof.get!.1, r.2) ∧
    (st.nodes[id]!.get! view).get!.vproof.get!.2.1 = r.1) ∨
  (∃ view : View, view > 0 ∧
    ∃ h : Dafny.IMap.Mem st.extra view,
      let ex := Dafny.IMap.get st.extra view h
      ex.send.isSome = true ∧ ex.send.get!.2.isSome = true ∧
      LogMultiviewImplementation.decodeEntryProof ex.send.get!.2.get!
        = some (bareProof ex.send.get!.2.get!, r.2) ∧
      ex.send.get!.1 = r.1) ∨
  (∃ (view : View) (p : ViewValue × ViewProof), view > 0 ∧
    ∃ h : Dafny.IMap.Mem st.extra view,
      p ∈ (Dafny.IMap.get st.extra view h).evalues ∧
      LogMultiviewImplementation.decodeEntryProof p.2 =
        some (bareProof p.2, r.2) ∧
      p.1 = r.1) ∨
  (∃ h : Dafny.IMap.Mem st.extra 0, r ∈ (Dafny.IMap.get st.extra 0 h).evalues) ∨
  (∃ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem st.nodes[id]!.get! 0 ∧
    (st.nodes[id]!.get! 0).get!.vproof.isSome = true ∧
    (st.nodes[id]!.get! 0).get!.vproof.get!.2.1 = r.1 ∧
    (st.nodes[id]!.get! 0).get!.vproof.get!.1 = r.2)

def interpretReqs {M1 M2 P : Type} (st : State P) :
    Set (ViewValue × ViewProof) :=
  {r | HeldRequestAt (M1 := M1) (M2 := M2) st r}

def HeldProofAt {P : Type} (st : State P) (q : ViewProof) : Prop :=
  (∃ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem st.nodes[id]!.get! 0 ∧
    (st.nodes[id]!.get! 0).get!.vcproof.isSome = true ∧
    (st.nodes[id]!.get! 0).get!.vcproof.get!.1 = q) ∨
  (∃ (id : NodeID) (view : View), view > 0 ∧
    id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem st.nodes[id]!.get! view ∧
    (st.nodes[id]!.get! view).get!.vcproof.isSome = true ∧
    LogMultiviewImplementation.decodeEntryProof
      (st.nodes[id]!.get! view).get!.vcproof.get!.1
      = some (bareProof (st.nodes[id]!.get! view).get!.vcproof.get!.1, q))

def interpretProofs {P : Type} (st : State P) : Set ViewProof :=
  {q | HeldProofAt st q}

def earlierCertProxy {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (extra : ExtraState P) (view : View)
    (pcert : ValueCertificate) : Option ViewValue :=
  if h : pcert.view ≥ view ∨ ¬ Dafny.IMap.Mem extra pcert.view then
    none
  else
    (pcall0 (JoinProgram.codecAt codec pcert.view)).pcertx
      (Dafny.IMap.get extra pcert.view
          (Classical.not_not.mp (not_or.mp h).2)).priv pcert

def viewCertValue {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (extra : ExtraState P)
    (w : View) : ValueCertificate → Option ViewValue :=
  if h : Dafny.IMap.Mem extra w then
    AbstractLogView.privateCertificateValue
      (pcall0 (JoinProgram.codecAt codec w)).pcertx
      (earlierCertProxy pcall0 codec extra w)
      (Dafny.IMap.get extra w h).priv w
  else
    fun (_cert : ValueCertificate) => none

def viewProofCheck {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (extra : ExtraState P)
    (w : View) (pf : ViewProof) : Option (Option ValueCertificate) :=
  if h : Dafny.IMap.Mem extra w then
    let acall := pcall0 (JoinProgram.codecAt codec w)
    acall.vcertx (Dafny.IMap.get extra w h).priv
      (viewCertValue pcall0 codec extra w) (bareProof pf)
  else
    none

def ProofValuePinnedAt {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (extra : ExtraState P)
    (view : View) (val : ViewValue) (pf : ViewProof) : Prop :=
  view > 0
  →
  (let w : View := view - 1
   let qcertx := viewCertValue pcall0 codec extra w
   let pcert := viewProofCheck pcall0 codec extra w pf
   pcert.isSome = true ∧
   (LogMultiviewImplementation.decodeEntryProof pf = none →
     (pcert.get!.isNone = true → val.isNone = true) ∧
     (pcert.get!.isSome = true → qcertx pcert.get!.get! = some val)))

def NodeProofCertifiedAt {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P) (id : NodeID)
    (view : View) : Prop :=
  (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
   Dafny.IMap.Mem st.nodes[id]!.get! view ∧
   (st.nodes[id]!.get! view).get!.vproof.isSome = true ∧
   view > 0)
  →
  ProofValuePinnedAt pcall0 codec st.extra view
    (st.nodes[id]!.get! view).get!.vproof.get!.2.1
      (st.nodes[id]!.get! view).get!.vproof.get!.1

def SendProofCertifiedAt {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P) (view : View) : Prop :=
  ∀ h : Dafny.IMap.Mem st.extra view,
    ((Dafny.IMap.get st.extra view h).send.isSome = true ∧
     (Dafny.IMap.get st.extra view h).send.get!.2.isSome = true ∧
     view > 0)
    →
    (let w : View := view - 1
     let pf := (Dafny.IMap.get st.extra view h).send.get!.2.get!
     let qcertx := viewCertValue pcall0 codec st.extra w
     let pcert := viewProofCheck pcall0 codec st.extra w pf
     pcert.isSome = true ∧
     (LogMultiviewImplementation.decodeEntryProof pf = none →
       (pcert.get!.isNone = true →
           (Dafny.IMap.get st.extra view h).send.get!.1.isNone = true) ∧
       (pcert.get!.isSome = true → qcertx pcert.get!.get! =
           some (Dafny.IMap.get st.extra view h).send.get!.1)))

def ValueProofCertifiedAt {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P) (view : View)
    (p : ViewValue × ViewProof) : Prop :=
  ∀ h : Dafny.IMap.Mem st.extra view,
    p ∈ (Dafny.IMap.get st.extra view h).evalues
    →
    ProofValuePinnedAt pcall0 codec st.extra view p.1 p.2

def AllProofsCertified {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P) : Prop :=
  (∀ (id : NodeID) (view : View),
    NodeProofCertifiedAt pcall0 codec st id view) ∧
  (∀ view : View, SendProofCertifiedAt pcall0 codec st view) ∧
  (∀ (view : View) (p : ViewValue × ViewProof),
    ValueProofCertifiedAt pcall0 codec st view p)

def ViewLeaderOkAt {P : Type} (st : State P) (view : View)
    (h : Dafny.IMap.Mem st.extra view) : Prop :=
  let leader := AbstractLogView.leader (Dafny.IMap.get st.extra view h).params
    st.nodes.length
  leader < st.nodes.length ∧ st.nodes[leader]!.isSome = true

def DormantViewPristineAt {P : Type} (st : State P) (view : View) : Prop :=
  ∀ h : Dafny.IMap.Mem st.extra view, DormantView st.nodes view →
    (Dafny.IMap.get st.extra view h).vstable = true ∧
    (ViewLeaderOkAt st view h →
      (Dafny.IMap.get st.extra view h).cstable = true ∧
      (Dafny.IMap.get st.extra view h).send.isNone = true)

def DormantViewsPristine {P : Type} (st : State P) : Prop :=
  ∀ view : View, DormantViewPristineAt st view

noncomputable def interpretExtra {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P) :
    AbstractLogMultiview.ExtraState (Private P) :=
  let params : AbstractLogMultiview.Parameters :=
    if h : Dafny.IMap.Mem st.extra 0 then
      { leader0 := (Dafny.IMap.get st.extra 0 h).params.leader0,
        duration0 := (Dafny.IMap.get st.extra 0 h).params.duration0 }
    else
      { leader0 := 0, duration0 := 0 }
  { params := params,
    priv := interpretPrivate st,
    reqs := interpretReqs (M1 := M1) (M2 := M2) st,
    proofs := interpretProofs st }

noncomputable def interpretNodeAt (node : Node) : AbstractLogMultiview.Node :=
  let vproof :=
    if Dafny.IMap.Mem node 0 ∧ (node 0).get!.vproof.isSome = true then
      some (node 0).get!.vproof.get!.1
    else none
  let time := if Dafny.IMap.Mem node 0 then (node 0).get!.time else 0
  let vcproof :=
    if Dafny.IMap.Mem node 0 ∧ (node 0).get!.vcproof.isSome = true then
      some (node 0).get!.vcproof.get!.1
    else none
  { time := time, vproof := vproof, vcproof := vcproof,
      committed := decide (NodeCommitted node) }

noncomputable def interpretNode {M1 M2 P : Type}
    (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (node : Node) : AbstractLogMultiview.Node :=
  interpretNodeAt node

noncomputable def childVertex {M1 M2 P Nonce : Type} :
    Vertex (PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P) P
      ((Message M1 M2)) Nonce :=
  ProofBuilder.treeOverNatVertex LogMultiviewImplementation.pp
    (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2) Nonce)

noncomputable def stepState {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) : State P :=
  let vx := childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)
  let brtr :=
    ProofBuilder.restrictTransition LogMultiviewImplementation.context crypto
    codec vx.ctx0 qy tr.base
  let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
    { base := brtr, abs := tr.abs }
  ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall0)
    (vx.node' crypto codec pcall0) st rtr

noncomputable def interpretTransition {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    AbstractLogMultiview.ExtraTransition (Private P) :=
  let st' := stepState pcall0 cparams crypto codec st tr qy
  let _ex := interpretExtra pcall0 codec st
  let ex' := interpretExtra pcall0 codec st'
  { priv := ex'.priv,
    reqs := ex'.reqs,
    proofs := ex'.proofs,
    vproof :=
      match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true then
          (interpretNodeAt st'.nodes[dest]!.get!).vproof
        else none
      | .global _ => none,
    vcproof :=
      match tr.base with
      | .local_ dest _ _ =>
        if dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true then
          (interpretNodeAt st'.nodes[dest]!.get!).vcproof
        else none
      | .global _ => none }

def stateUnsealAt {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (extra : ExtraState P)
    (w : View) (unseal_ : LogMultiviewAPI.UnsealQ) (pf : ViewProof) :
    Option (ViewValue × Option ValueCertificate) :=
  let qcertx := viewCertValue pcall0 codec extra w
  let pcert := viewProofCheck pcall0 codec extra w pf
  let pair := LogMultiviewImplementation.decodeEntryProof pf
  if pair.isSome = true then
    let oval := unseal_ pair.get!.2 ()
    if pcert.isSome = true ∧ oval.isSome = true ∧ oval.get!.isSome = true then
      some (oval.get!, none)
    else none
  else if pcert.isNone = true then
    none
  else if pcert.get!.isNone = true then
    some (none, none)
  else
    some (if (qcertx pcert.get!.get!).isSome = true then (qcertx pcert.get!.get!).get! else none,
          some pcert.get!.get!)

def stateUnseal {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (extra : ExtraState P) (view : View)
    (unseal_ : LogMultiviewAPI.UnsealQ) : PreprepareAPI.UnsealQ :=
  if view = 0 then
    LogMultiviewImplementation.unsealImplZero unseal_
  else
    fun (pf : ViewProof) => fun () =>
      stateUnsealAt pcall0 codec extra (view - 1) unseal_ pf

def interpretCommit {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (unseal_ : LogMultiviewAPI.UnsealQ)
    (priv : Private P) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewValue :=
  let ores := codec.dec msg
  match ores with
  | none => none
  | some ov =>
    if h : ¬ Dafny.IMap.Mem priv.extra ov.1 then
      none
    else
      let view := ov.1
      let vcodec := JoinProgram.codecAt codec view
      let res := (pcall0 vcodec).commit
        (stateUnseal pcall0 codec priv.extra view unseal_)
        (Dafny.IMap.get priv.extra view (Classical.not_not.mp h)).priv id msg
          sigs
      if res.isSome = true then some res.get!.2.2 else none

def interpretViewProof {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (unseal_ : LogMultiviewAPI.UnsealQ)
    (priv : Private P) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Option ViewProof :=
  let ores := codec.dec msg
  match ores with
  | none => none
  | some ov =>
    if h : ¬ Dafny.IMap.Mem priv.extra ov.1 then
      none
    else
      let view := ov.1
      (pcall0 (JoinProgram.codecAt codec view)).vproof
        (LogMultiviewImplementation.unsealImplZero unseal_)
        (Dafny.IMap.get priv.extra view (Classical.not_not.mp h)).priv id msg
          sigs

def interpretViewX {M1 M2 : Type} (codec : Codec.Bytes (Message M1 M2))
    (msg : Runtime.Message) : Option View :=
  let ores := codec.dec msg
  match ores with
  | some ov => some ov.1
  | none => none

def interpretPrivateCall {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) :
    AbstractLogMultiview.PrivateCall (Private P) :=
  { commit := interpretCommit pcall0 codec,
    vproof := interpretViewProof pcall0 codec,
    viewx := interpretViewX codec }

def ViewSynchronized {P : Type} (st : State P) (view : View)
    (h : Dafny.IMap.Mem st.extra view) : Prop :=
  (Dafny.IMap.get st.extra view h).vdeadline.isNone = true →
    ¬ AbstractLogView.MajorityViewChangeSent
      (ProofBuilder.nodesOverNat st.nodes view)

noncomputable def countdownMeasure {P : Type} (st : State P) (cview : View)
    (h : Dafny.IMap.Mem st.extra cview) : Nat :=
  let hmu0 := honestLeaderMeasure st cview
  if hmu0 = 1 ∧ ¬ ViewSynchronized st cview h then
    st.nodes.length + st.nodes.length + 4
  else hmu0

def viewDuration {P : Type} (st : State P) (view : View)
    (h : Dafny.IMap.Mem st.extra view) : Time :=
  ProtocolDefinitions.duration
    (duration0 := (Dafny.IMap.get st.extra view h).params.duration0)
    (size := st.nodes.length)
      (view := (Dafny.IMap.get st.extra view h).params.view)

def NodeTimerSafeAt {P : Type} (st : State P) (view : View)
    (id : NodeID) (h : Dafny.IMap.Mem st.extra view) : Prop :=
  (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem st.nodes[id]!.get! view)
  →
  if (st.nodes[id]!.get! view).get!.vcproof.isSome = true then
    st.time ≤ (st.nodes[id]!.get! view).get!.start + viewDuration st view h
  else
    st.time ≤ (st.nodes[id]!.get! view).get!.time + viewDuration st view h

def TimersSafe {P : Type} (st : State P) (view : View)
    (h : Dafny.IMap.Mem st.extra view) : Prop :=
  ∀ id : NodeID, NodeTimerSafeAt st view id h

def RegionAt {P : Type} (st : State P) (view : View) : Prop :=
  ∃ h : Dafny.IMap.Mem st.extra view, ExtraAboutToCommitAt st.extra view ∧
    (Dafny.IMap.get st.extra view h).cstable = true ∧
    AbstractLogView.DelayOk st.delay (viewDuration st view h) ∧
    TimersSafe st view h

def SomeRegion {P : Type} (st : State P) : Prop :=
  ∃ view : View, RegionAt st view

theorem least_region_witness {P : Type} (st : State P)
    (w : View) (h : RegionAt st w) :
    ∃ v : View, RegionAt st v ∧ ∀ u : View, u < v → ¬ RegionAt st u :=
  ⟨Nat.find ⟨w, h⟩, Nat.find_spec ⟨w, h⟩, fun _ hu => Nat.find_min ⟨w, h⟩ hu⟩

noncomputable def regionViewOf {P : Type} (st : State P) : View :=
  if h : SomeRegion st then
    have hex : ∃ v : View, RegionAt st v ∧
        ∀ u : View, u < v → ¬ RegionAt st u := by
      obtain ⟨w, hw⟩ := h
      exact least_region_witness st w hw
    Classical.choose hex
  else
    0

theorem regionViewOf_spec {P : Type} (st : State P) :
    (SomeRegion st → RegionAt st (regionViewOf st)) ∧
    (SomeRegion st → ∀ u : View, u < regionViewOf st → ¬ RegionAt st u) := by
  constructor <;> intro h <;> simp only [regionViewOf, h, ↓reduceDIte]
  · generalize_proofs hex; exact (Classical.choose_spec hex).1
  · generalize_proofs hex; exact (Classical.choose_spec hex).2

noncomputable def firstDormantView {P : Type} (st : State P) : View :=
  pickFirstDormantView st.nodes 0 (anyDormantView st.nodes)

def startSlack (delay : Time) : Time :=
  delay + delay + delay + 3

def NodeStartBoundAt {P : Type} (st : State P) (cview : View)
    (vd : Time) (id : NodeID) : Prop :=
  (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem st.nodes[id]!.get! cview)
  →
  if (st.nodes[id]!.get! cview).get!.vcproof.isSome = true then
    vd ≤ (st.nodes[id]!.get! cview).get!.start + startSlack st.delay
  else
    vd ≤ (st.nodes[id]!.get! cview).get!.time + startSlack st.delay

def NodeStartBound {P : Type} (st : State P) (cview : View)
    (vd : Time) : Prop :=
  ∀ id : NodeID, NodeStartBoundAt st cview vd id

def viewLeader {P : Type} (st : State P) (view : View)
    (h : Dafny.IMap.Mem st.extra view) : NodeID :=
  AbstractLogView.leader (Dafny.IMap.get st.extra view h).params st.nodes.length

def Pending {P : Type} (st : State P) (cview : View) : Prop :=
  cview ≥ 1 ∧
  ∃ (hc : Dafny.IMap.Mem st.extra cview)
    (hp : Dafny.IMap.Mem st.extra (cview - 1)),
    let pview : View := cview - 1
    let leader := viewLeader st cview hc
    leader < st.nodes.length ∧ st.nodes[leader]!.isSome = true ∧
    Dafny.IMap.Mem st.nodes[leader]!.get! pview ∧
    ¬ (st.nodes[leader]!.get! pview).get!.nvrecv = true ∧
    (Dafny.IMap.get st.extra cview hc).send.isNone = true ∧
    (Dafny.IMap.get st.extra cview hc).cstable = true ∧
    (Dafny.IMap.get st.extra pview hp).vstable = true ∧
    (Dafny.IMap.get st.extra pview hp).vdeadline.isSome = true ∧
    AbstractLogView.DelayOk st.delay (viewDuration st cview hc) ∧
    NodeStartBound st cview (Dafny.IMap.get st.extra pview hp).vdeadline.get!

noncomputable def measure_ {M1 M2 P : Type}
    (codec : Codec.Bytes (Message M1 M2)) (atask : AbstractLogMultiview.Task)
    (st : State P) : (Nat × Nat) × ProofBuilder.AbstractTask Task :=
  if SomeRegion st then
    let rview := regionViewOf st
    ((1, rview), .extraF (rview, .commitF atask.dest))
  else if ¬ st.stable = true then
    ((9, 0), .stabilizeF)
  else if ¬ ExistsDormantView st.nodes then
    ((0, 0), .stabilizeF)
  else
    let dview := firstDormantView st
    if dview = 0 then
      ((0, 0), .stabilizeF)
    else
      let cview : View := dview - 1
      let first := SeqUtil.find (AbstractLogView.seqHonest st.nodes)
      if ¬ SyncOk st then
        ((8, 0), .tickF)
      else if h : ¬ Dafny.IMap.Mem st.extra cview then
        ((0, 0), .stabilizeF)
      else
        have hc : Dafny.IMap.Mem st.extra cview := Classical.not_not.mp h
        if ¬ (Dafny.IMap.get st.extra cview hc).vstable = true then
          ((6, 0), .extraF (cview, .terminateF first))
        else if ¬ AbstractLogView.DelayOk st.delay
              (viewDuration st cview hc) then
          ((5, delayOkMeasure st cview), .extraF (cview, .terminateF first))
        else if Pending st cview then
          let pview : View := cview - 1
          ((2, 0), .extraF (pview, .terminateF (viewLeader st cview hc)))
        else
          ((3, countdownMeasure st cview hc),
              .extraF (cview, .terminateF first))

def ViewsInState {P : Type} (st : State P) : Prop :=
  ∀ view : View, Dafny.IMap.Mem st.extra view

def ViewsInNodes {P : Type} (st : State P) : Prop :=
  ∀ (id : NodeID) (view : View),
    id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
      Dafny.IMap.Mem st.nodes[id]!.get! view

def ViewParamsOk {P : Type} (st : State P) : Prop :=
  ∀ (view : View) (h : Dafny.IMap.Mem st.extra view),
    (Dafny.IMap.get st.extra view h).params.view = view

def HonestSendsNonNull {P : Type} (st : State P) : Prop :=
  ∀ (view : View) (h : Dafny.IMap.Mem st.extra view),
    (Dafny.IMap.get st.extra view h).send.isSome = true ∧
    (Dafny.IMap.get st.extra view h).send.get!.2.isSome = true
    → (Dafny.IMap.get st.extra view h).send.get!.1.isSome = true

def ViewLeaderOk {P : Type} (st : State P) (view : View)
    (h : Dafny.IMap.Mem st.extra view) : Prop :=
  let leader := AbstractLogView.leader (Dafny.IMap.get st.extra view h).params
    st.nodes.length
  leader < st.nodes.length ∧ st.nodes[leader]!.isSome = true

def ViewCertsConsistentAt {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P) (view : View) : Prop :=
  ∀ h : Dafny.IMap.Mem st.extra view,
    AbstractLogView.CheckPrepareCertificateConsistent
      (AbstractLogView.privateCertificateValue
        (pcall0 (JoinProgram.codecAt codec view)).pcertx
        (earlierCertProxy pcall0 codec st.extra view)
        (Dafny.IMap.get st.extra view h).priv view)
      (Dafny.IMap.get st.extra view h).pcerts

def ViewCertsConsistent {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P) : Prop :=
  ∀ view : View, ViewCertsConsistentAt pcall0 codec st view

def ViewParamsShared {P : Type} (st : State P) : Prop :=
  ∀ h0 : Dafny.IMap.Mem st.extra 0,
    ∀ (view : View) (h : Dafny.IMap.Mem st.extra view),
      (Dafny.IMap.get st.extra view h).params.leader0 =
        (Dafny.IMap.get st.extra 0 h0).params.leader0 ∧
      (Dafny.IMap.get st.extra view h).params.duration0 =
        (Dafny.IMap.get st.extra 0 h0).params.duration0

def InvarAt {P : Type} (st : State P) : Prop :=
  ViewsInState st ∧
  ViewsInNodes st ∧
  ViewParamsOk st ∧
  ViewParamsShared st

theorem abstractNextExtra_cases {ES ET Node Ctx Nonce : Type}
    (tickOk : ProofBuilder.AbstractState ES Node → Prop)
    (nextExtra : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → ES)
    (nextNode : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Node → Node)
    (st : ProofBuilder.AbstractState ES Node)
    (tr : AbstractNetwork.Transition Ctx Nonce ET) :
    (ProofBuilder.next tickOk nextExtra nextNode st tr).extra = st.extra ∨
    (ProofBuilder.next tickOk nextExtra nextNode st tr).extra =
      nextExtra st tr := by
  unfold ProofBuilder.next
  split_ifs
  · exact .inl rfl
  · rcases tr with ⟨b, a⟩
    rcases b with g | ⟨d, c, l⟩
    · cases g <;> simp
    · simp

theorem abstract_next_facts {ES ET Node Ctx Nonce : Type}
    (tickOk : ProofBuilder.AbstractState ES Node → Prop)
    (nextExtra : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → ES)
    (nextNode : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Node → Node)
    (st : ProofBuilder.AbstractState ES Node)
    (tr : AbstractNetwork.Transition Ctx Nonce ET) :
    let st' := ProofBuilder.next tickOk nextExtra nextNode st tr
    (st.stable = true → st'.stable = true) ∧ st'.delay = st.delay ∧
    (st'.nodes = st.nodes ∨
      st'.nodes = ProofBuilder.nextNodes nextNode st tr) := by
  unfold ProofBuilder.next
  split_ifs
  · exact ⟨id, rfl, .inl rfl⟩
  · rcases tr with ⟨b, a⟩
    rcases b with g | ⟨d, c, l⟩
    · cases g <;> simp
    · simp

theorem nextNodes_length {ES ET Node Ctx Nonce : Type}
    (nextNode : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Node → Node)
    (st : ProofBuilder.AbstractState ES Node)
    (tr : AbstractNetwork.Transition Ctx Nonce ET) :
    (ProofBuilder.nextNodes nextNode st tr).length = st.nodes.length := by
  simp [ProofBuilder.nextNodes]

theorem nextNodes_is_some {ES ET Node Ctx Nonce : Type}
    (nextNode : ProofBuilder.AbstractState ES Node →
      AbstractNetwork.Transition Ctx Nonce ET → NodeID → Node → Node)
    (st : ProofBuilder.AbstractState ES Node)
    (tr : AbstractNetwork.Transition Ctx Nonce ET)
    (id : Nat) (h : id < st.nodes.length) :
    (ProofBuilder.nextNodes nextNode st tr)[id]!.isSome =
      st.nodes[id]!.isSome := by
  have h' : id < (ProofBuilder.nextNodes nextNode st tr).length := by
    rw [nextNodes_length]; exact h
  rw [getElem!_pos (ProofBuilder.nextNodes nextNode st tr) id h',
    getElem!_pos st.nodes id h]
  simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
  split <;> simp_all

theorem interruptImpl_send_val {M1 M2 : Type} (codec : Codec.Bytes
        (View × LogMultiviewImplementation.Message2 M1 M2))
    (qy : ProgramBuilder.NatQuery LogViewAPI.Query) (view : View)
    (ctx : LogMultiviewAPI.Context) (num : SeqNum)
    (val : ViewValue) (pay : ViewProof) (ocert : Option ValueCertificate)
    (h : LogMultiviewImplementation.interruptImpl codec qy view ctx () =
      .send num val pay ocert) : val.isSome = true := by
  unfold LogMultiviewImplementation.interruptImpl at h
  simp only at h
  split_ifs at h <;> (try split at h) <;> (try split_ifs at h) <;>
    (cases h; try (first | assumption | simp_all))

theorem impl_context_kctx {M1 M2 : Type} (codec : Codec.Bytes
        (View × LogMultiviewImplementation.Message2 M1 M2))
    (evt : Event) (qy : ProgramBuilder.NatQuery LogViewAPI.Query)
    (ctx : LogMultiviewAPI.Context) (view : View) :
    ((LogMultiviewImplementation.context codec evt qy ctx).kctx
      view).interrupt =
      LogMultiviewImplementation.interruptImpl codec qy view ctx := by
  unfold LogMultiviewImplementation.context
  cases evt
  all_goals (simp only; try split)
  all_goals rfl

theorem baseTransitionAt_ctx {K M C NN : Type} [DecidableEq K]
    (codec : Codec.Bytes (K × M)) (dest : Nat) (c : JoinProgram.MapContext K C)
    (l : EnumeratedNetwork.LocalTransition NN) (k : K)
    (d' : Nat) (c' : C) (l' : EnumeratedNetwork.LocalTransition NN)
    (h : JoinNetwork.baseTransitionAt codec (.local_ dest c l) k =
        .local_ d' c' l') : d' = dest ∧ c' = c.kctx k := by
  unfold JoinNetwork.baseTransitionAt at h
  cases l <;> simp only at h <;> (repeat' split at h) <;>
                            (try simp only [reduceCtorEq] at h) <;>
    (injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩)

theorem stepState_extra_cases {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    (stepState pcall0 cparams crypto codec st tr qy).extra = st.extra ∨
    (stepState pcall0 cparams crypto codec st tr qy).extra =
      ProofBuilder.treeOverNatVertexExtra
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
        Nonce) crypto codec pcall0 st
        { base := ProofBuilder.restrictTransition
            LogMultiviewImplementation.context crypto codec
              (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0
                qy
              tr.base,
          abs := tr.abs } :=
  abstractNextExtra_cases _ _ _ _ _

theorem treeOverNatVertexExtra_mem_iff {PP M PC NN : Type}
    {S : ProofBuilder.Sig PP PC M} (vx : ProofBuilder.Vertex S NN)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes (Nat × M)) (pcall : PC)
    (st : ProofBuilder.AbstractState (Nat → Option S.ExtraState)
        (Nat → Option S.Node))
    (tr : AbstractNetwork.Transition (JoinProgram.MapContext Nat S.Context) NN
        (Nat → S.ExtraTransition)) (key : Nat) : Dafny.IMap.Mem
      (ProofBuilder.treeOverNatVertexExtra vx crypto codec pcall st tr)
      key ↔ Dafny.IMap.Mem st.extra key := by
  simp only [Dafny.IMap.Mem, ProofBuilder.treeOverNatVertexExtra]
  by_cases h : (st.extra key).isSome = true <;> simp [h]

theorem stepState_extra_mem {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (view : View) :
    Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra view ↔
      Dafny.IMap.Mem st.extra view := by
  rcases stepState_extra_cases pcall0 cparams crypto codec st tr
      qy with e | e <;> rw [e]
  exact treeOverNatVertexExtra_mem_iff _ _ _ _ _ _ _

noncomputable def stepTrk {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) : AbstractLogView.Transition P Nonce :=
  JoinNetwork.transitionAt codec
    { base := ProofBuilder.wrapTransition crypto codec
        ({ iter := [], kctx := ProofBuilder.overNatContext0
            (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
            Nonce) } : Context) st
        (ProofBuilder.restrictTransition LogMultiviewImplementation.context
          crypto codec
          (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0 qy
            tr.base),
      abs := tr.abs } view

theorem stepState_view_cases {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h : Dafny.IMap.Mem st.extra view)
    (h' : Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
        view) :
    Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra view
      h' = Dafny.IMap.get st.extra view h ∨
    Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra view
      h' =
      AbstractLogView.nextExtra (pcall0 (JoinProgram.codecAt codec view)) crypto
        (JoinProgram.codecAt codec view)
        ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view h,
          ProofBuilder.nodesOverNat st.nodes view⟩
        (stepTrk pcall0 cparams crypto codec st tr qy view) := by
  have key : ∀ (m : ExtraState P)
      (e : (stepState pcall0 cparams crypto codec st tr qy).extra = m)
      (hm : Dafny.IMap.Mem m view),
      Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra view
        h' = Dafny.IMap.get m view hm := by
    intro m e hm; subst e; rfl
  rcases stepState_extra_cases pcall0 cparams crypto codec st tr qy with e | e
  · exact .inl (key _ e h)
  · have hm := h'
    rw [e] at hm
    rw [key _ e hm]
    have hg : Dafny.IMap.get _ view hm = ProofBuilder.treeOverNatVertexExtraKey
          (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
          Nonce) crypto codec pcall0 st
          { base := ProofBuilder.restrictTransition
              LogMultiviewImplementation.context crypto codec
                (childVertex (M1 := M1) (M2 := M2) (P := P)
                    (Nonce := Nonce)).ctx0
                qy tr.base,
            abs := tr.abs } (Dafny.IMap.get st.extra view h) view := by
      apply Option.some_injective
      rw [← Dafny.IMap.get_eq]
      simp only [ProofBuilder.treeOverNatVertexExtra, h, dite_true]
    rw [hg]
    unfold ProofBuilder.treeOverNatVertexExtraKey
    simp only
    split
    · exact .inl rfl
    · simp only [AbstractLogView.spec, AbstractLogView.nextBase_old]
      split_ifs
      · exact .inl rfl
      · exact .inr rfl

theorem nextExtra_send {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (st : AbstractLogView.State Pr) (tr : AbstractLogView.Transition Pr Nonce) :
    (AbstractLogView.nextExtra (pcall codec) crypto codec st tr).send =
      AbstractLogView.nextSend st tr ∧
    (AbstractLogView.nextExtra (pcall codec) crypto codec st tr).params =
      st.extra.params ∧
    (AbstractLogView.nextExtra (pcall codec) crypto codec st tr).sentry =
      (if (AbstractLogView.nextSend st tr).isSome then
          some st.extra.params.entry else none) :=
  ⟨rfl, rfl, rfl⟩

theorem nodesOverNat_bang {N : Type} (nodes : List (Option (Nat → Option N)))
    (k i : Nat) : (ProofBuilder.nodesOverNat nodes k)[i]! =
      (match nodes[i]! with
       | some m => if h :
           Dafny.IMap.Mem m k then some (Dafny.IMap.get m k h) else none
       | none => none) := by
  by_cases hi : i < nodes.length
  · rw [getElem!_pos _ i (by simpa [ProofBuilder.nodesOverNat] using hi),
        getElem!_pos nodes i hi]
    simp only [ProofBuilder.nodesOverNat, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    rcases nodes[i] with _ | m
    · rfl
    · by_cases hk : Dafny.IMap.Mem m k <;> simp [hk]
  · rw [getElem!_neg _ i (by simpa [ProofBuilder.nodesOverNat] using hi),
        getElem!_neg nodes i hi]
    rfl

theorem nodesOverNat_honest {P : Type} (st : State P) (h1 : ViewsInNodes st)
    (view : View) (i : Nat) :
    (ProofBuilder.nodesOverNat st.nodes view).length = st.nodes.length ∧
    (i < st.nodes.length →
      (ProofBuilder.nodesOverNat st.nodes view)[i]!.isSome =
        st.nodes[i]!.isSome) := by
  refine ⟨by simp [ProofBuilder.nodesOverNat], fun hi => ?_⟩
  rw [nodesOverNat_bang]
  rcases hm : st.nodes[i]! with _ | m
  · rfl
  · have hk : Dafny.IMap.Mem m view := by
      have := h1 i view ⟨hi, by rw [hm]; rfl⟩
      rwa [hm] at this
    simp [hk]

theorem stepTrk_interrupt {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (view : View)
    (d : Nat) (c : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (htr : (stepTrk pcall0 cparams crypto codec st tr qy view).base =
        .local_ d c l) :
    ∃ (c0 : LogMultiviewAPI.Context) (l0 : EnumeratedNetwork.LocalTransition Nonce),
      tr.base = .local_ d c0 l0 ∧ ∀ q : Query, qy = some q →
      (d < st.nodes.length ∧ st.nodes[d]!.isSome = true →
        c.interrupt = LogMultiviewImplementation.interruptImpl codec
          q view c0) := by
  unfold stepTrk JoinNetwork.transitionAt at htr
  simp only at htr
  rcases hb : tr.base with g | ⟨dest, c0, l0⟩
  · rw [hb] at htr
    simp [ProofBuilder.restrictTransition, ProofBuilder.wrapTransition,
      JoinNetwork.baseTransitionAt] at htr
  · rw [hb] at htr
    simp only [ProofBuilder.restrictTransition] at htr
    unfold ProofBuilder.wrapTransition at htr
    dsimp only at htr
    split_ifs at htr with hd hs
    · cases l0 <;>
      · obtain ⟨e1, e2⟩ := baseTransitionAt_ctx _ _ _ _ _ _ _ _ htr
        subst e1
        refine ⟨c0, _, rfl, fun q hq _ => ?_⟩
        subst hq
        rw [e2]; exact impl_context_kctx _ _ _ _ _
    · cases l0 <;>
      · obtain ⟨e1, _⟩ := baseTransitionAt_ctx _ _ _ _ _ _ _ _ htr
        subst e1
        refine ⟨c0, _, rfl, fun q _ hh => absurd ?_ hs⟩
        rw [getElem!_pos st.nodes _ hd] at hh; exact hh.2
    · cases l0 <;>
      · obtain ⟨e1, _⟩ := baseTransitionAt_ctx _ _ _ _ _ _ _ _ htr
        subst e1
        exact ⟨c0, _, rfl, fun q _ hh => absurd hh.1 hd⟩

theorem stepState_nodes {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    (st.stable = true → st'.stable = true) ∧ st'.delay = st.delay ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ id : NodeID, id < st.nodes.length →
      st'.nodes[id]!.isSome = st.nodes[id]!.isSome) := by
  intro st'
  obtain ⟨hs, hd, hn⟩ := abstract_next_facts
    (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Tickp
    ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).extra'
        crypto codec pcall0)
    ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).node' crypto
        codec pcall0) st
    { base := ProofBuilder.restrictTransition LogMultiviewImplementation.context
        crypto codec
        (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0 qy
          tr.base, abs := tr.abs }
  refine ⟨hs, hd, ?_, ?_⟩
  · rcases hn with e | e
    · exact congrArg List.length e
    · exact (congrArg List.length e).trans (nextNodes_length _ _ _)
  · intro id hid
    rcases hn with e | e
    · exact congrArg (fun l : List (Option Node) => l[id]!.isSome) e
    · exact (congrArg (fun l : List (Option Node) => l[id]!.isSome) e).trans
        (nextNodes_is_some _ _ _ id hid)

theorem leaderOk_projection {P : Type} (st : State P) (h1 : ViewsInNodes st)
    (view : View) (h : Dafny.IMap.Mem st.extra view)
    (stk : AbstractLogView.State P)
    (he : stk.extra = Dafny.IMap.get st.extra view h)
    (hn : stk.nodes = ProofBuilder.nodesOverNat st.nodes view) :
    AbstractLogView.LeaderOk stk ↔ ViewLeaderOk st view h := by
  have hl := (nodesOverNat_honest st h1 view 0).1
  simp only [AbstractLogView.leaderOk_iff, ViewLeaderOk, he, hn, hl]
  constructor
  · rintro ⟨a, b⟩; exact
        ⟨a, by rw [← (nodesOverNat_honest st h1 view _).2 a]; exact b⟩
  · rintro ⟨a, b⟩; exact
        ⟨a, by rw [(nodesOverNat_honest st h1 view _).2 a]; exact b⟩

theorem view_step_frozen {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h : Dafny.IMap.Mem st.extra view)
    (h' : Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
        view) :
    let ex := Dafny.IMap.get st.extra view h
    let ex' :=
      Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra view
      h'
    ex'.params = ex.params ∧
    (ex.send.isSome = true → ex'.send = ex.send) ∧
    (ex.send.isSome = true ∧ ex.sentry.isSome = true →
        ex'.sentry.isSome = true) := by
  intro ex ex'
  rcases stepState_view_cases pcall0 cparams crypto codec st tr qy view
      h h' with e | e
  · simp only [ex', ex, e]
    exact ⟨trivial, fun _ => trivial, fun hh => hh.2⟩
  · simp only [ex', ex, e]
    obtain ⟨es, ep, en⟩ :=
      nextExtra_send pcall0 crypto (JoinProgram.codecAt codec view)
      ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view h,
        ProofBuilder.nodesOverNat st.nodes view⟩
      (stepTrk pcall0 cparams crypto codec st tr qy view)
    have hfz : (Dafny.IMap.get st.extra view h).send.isSome = true →
        AbstractLogView.nextSend
          ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view h,
            ProofBuilder.nodesOverNat st.nodes view⟩
          (stepTrk pcall0 cparams crypto codec st tr qy view) =
        (Dafny.IMap.get st.extra view h).send := by
      intro hs
      simp only [AbstractLogView.nextSend, hs, ↓reduceIte]
    refine ⟨ep, fun hs => es.trans (hfz hs), fun hh => ?_⟩
    rw [en, hfz hh.1]
    simp [hh.1]

theorem view_send_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st)
    (h4 : (match tr.base with
           | .local_ dest _ _ => dest < st.nodes.length ∧
               st.nodes[dest]!.isSome = true
           | .global _ => False) → qy.isSome = true)
    (view : View)
    (h : Dafny.IMap.Mem st.extra view)
    (h' : Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
        view) :
    let ex := Dafny.IMap.get st.extra view h
    let ex' :=
        Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
        view h'
    ex'.send = ex.send ∨
    (∃ v p, ex'.send = some (v, some p) ∧ v.isSome = true) ∨
    (∃ v, ex'.send = some (v, none)) := by
  intro ex ex'
  rcases stepState_view_cases pcall0 cparams crypto codec st tr qy view
      h h' with e | e
  · exact .inl (by simp only [ex', ex, e])
  · simp only [ex', ex, e, (nextExtra_send _ _ _ _ _).1]
    generalize hstk :
        (⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view h,
        ProofBuilder.nodesOverNat st.nodes view⟩ : AbstractLogView.State P) =
          stk
    have hse : stk.extra = Dafny.IMap.get st.extra view h := by rw [← hstk]
    have hsn :
        stk.nodes = ProofBuilder.nodesOverNat st.nodes view := by rw [← hstk]
    unfold AbstractLogView.nextSend
    split_ifs with hs hh hm
    · exact .inl (by rw [hse])
    · right; left
      have hh' := hh
      rw [AbstractLogView.honestSendTransitionOk_old] at hh'
      rcases hb : (stepTrk pcall0 cparams crypto codec st tr qy
          view).base with g | ⟨d, c, l⟩
      · rw [hb] at hh'; exact absurd hh' id
      · rw [hb] at hh'
        obtain ⟨_, hd, hds, _, _, _, hsend, _⟩ := hh'
        obtain ⟨c0, l0, htb, hint⟩ :=
          stepTrk_interrupt pcall0 cparams crypto codec st tr qy view d c l hb
        have hlen := (nodesOverNat_honest st h1.2.1 view d).1
        rw [hsn, hlen] at hd
        have hds' : st.nodes[d]!.isSome = true := by
          rw [hsn, (nodesOverNat_honest st h1.2.1 view d).2 hd]
              at hds; exact hds
        have hq : qy.isSome = true := h4 (by rw [htb]; exact ⟨hd, hds'⟩)
        obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
        have hci := hint q rfl ⟨hd, hds'⟩
        dsimp only
        rcases hc : c.interrupt () with ⟨num, val, pay, oc⟩ | ⟨_, _, _⟩ | _
        · refine ⟨val, pay, rfl, ?_⟩
          rw [hci] at hc
          exact interruptImpl_send_val _ _ _ _ _ _ _ _ hc
        · rw [hc] at hsend; exact absurd hsend id
        · rw [hc] at hsend; exact absurd hsend id
    · right; right
      split
      · exact ⟨_, rfl⟩
      · exfalso
        unfold AbstractLogView.MaliciousSendTransitionOk at hm
        split at hm <;> simp_all
    · exact .inl (by rw [hse])

theorem send_invars_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : HonestSendsNonNull st)
    (h4 : (match tr.base with
           | .local_ dest _ _ => dest < st.nodes.length ∧
               st.nodes[dest]!.isSome = true
           | .global _ => False) → qy.isSome = true) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    HonestSendsNonNull st' := by
  intro st' view h' hs
  have h := h1.1 view
  rcases view_send_step pcall0 cparams crypto codec st tr qy h1
      h4 view h h' with
    e | ⟨v, p, e, hv⟩ | ⟨v, e⟩
  · rw [e] at hs ⊢; exact h2 view h hs
  · rw [e]; exact hv
  · rw [e] at hs; simp at hs

def NodeClockAt {P : Type} (st : State P) (id : NodeID) (view : View) : Prop :=
  (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
      Dafny.IMap.Mem st.nodes[id]!.get! view)
  → (st.nodes[id]!.get! view).get!.time ≤ st.time

def VoteStartedAt {P : Type} (st : State P) (id : NodeID)
    (view : View) : Prop :=
  (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
   Dafny.IMap.Mem st.nodes[id]!.get! view ∧
   (st.nodes[id]!.get! view).get!.vcsent = true)
  → (st.nodes[id]!.get! view).get!.vcproof.isSome = true

def VoteCertVotedAt {P : Type} (st : State P) (id : NodeID)
    (view : View) : Prop :=
  (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
   Dafny.IMap.Mem st.nodes[id]!.get! view ∧
   (st.nodes[id]!.get! view).get!.vccert.isSome = true)
  → (st.nodes[id]!.get! view).get!.vcsent = true

def NodeTimerExpiredAt {P : Type} (st : State P) (j : NodeID)
    (view : View) (h : Dafny.IMap.Mem st.extra view) : Prop :=
  j < st.nodes.length ∧ st.nodes[j]!.isSome = true ∧
    Dafny.IMap.Mem st.nodes[j]!.get! view ∧
  (st.nodes[j]!.get! view).get!.vcproof.isSome = true ∧
  (st.nodes[j]!.get! view).get!.start + viewDuration st view h < st.time

def VoteTimedOutAt {P : Type} (st : State P) (id : NodeID)
    (view : View) : Prop :=
  ∀ h : Dafny.IMap.Mem st.extra view,
    (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
     Dafny.IMap.Mem st.nodes[id]!.get! view ∧
     (st.nodes[id]!.get! view).get!.vcsent = true)
    → ∃ j : NodeID, NodeTimerExpiredAt st j view h

def ViewDeadlineOkAt {P : Type} (st : State P) (view : View) : Prop :=
  ∀ h : Dafny.IMap.Mem st.extra view,
    (Dafny.IMap.get st.extra view h).vdeadline.isSome = true
    → st.time ≤ (Dafny.IMap.get st.extra view h).vdeadline.get! + 1 ∧
      (Dafny.IMap.get st.extra view h).vdeadline.get! ≤ st.time +
        (st.delay + 1) + (st.delay + 1) ∧
      AbstractLogView.MajorityViewChangeSent
        (ProofBuilder.nodesOverNat st.nodes view)

def TimingInvar {P : Type} (st : State P) : Prop :=
  (∀ (id : NodeID) (view : View), NodeClockAt st id view) ∧
  (∀ (id : NodeID) (view : View), VoteStartedAt st id view) ∧
  (∀ (id : NodeID) (view : View), VoteCertVotedAt st id view) ∧
  (∀ (id : NodeID) (view : View), VoteTimedOutAt st id view) ∧
  (∀ view : View, ViewDeadlineOkAt st view)

def NvrecvStartedAt {P : Type} (st : State P) (id : NodeID) (w : View) : Prop :=
  (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
   Dafny.IMap.Mem st.nodes[id]!.get! w ∧
     Dafny.IMap.Mem st.nodes[id]!.get! (w + 1) ∧
   (st.nodes[id]!.get! w).get!.nvrecv = true)
  → (st.nodes[id]!.get! (w + 1)).get!.vcproof.isSome = true

def StartedMajorityAt {P : Type} (st : State P) (id : NodeID)
    (w : View) : Prop :=
  (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
   Dafny.IMap.Mem st.nodes[id]!.get! (w + 1) ∧
   (st.nodes[id]!.get! (w + 1)).get!.vcproof.isSome = true)
  → AbstractLogView.MajorityViewChangeSent
    (ProofBuilder.nodesOverNat st.nodes w)

def ChangeInvar {P : Type} (st : State P) : Prop :=
  (∀ (id : NodeID) (w : View), NvrecvStartedAt st id w) ∧
  (∀ (id : NodeID) (w : View), StartedMajorityAt st id w)

def PrepareCertifiedAt {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P) (id : NodeID)
    (view : View) : Prop :=
  ∀ h : Dafny.IMap.Mem st.extra view,
    (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
     Dafny.IMap.Mem st.nodes[id]!.get! view ∧
     (st.nodes[id]!.get! view).get!.pcert.isSome = true)
    →
    let pc := (st.nodes[id]!.get! view).get!.pcert.get!
    (pcall0 (JoinProgram.codecAt codec view)).pcertx
      (Dafny.IMap.get st.extra view h).priv pc.1 = some pc.2

def VoteProofCheckedAt {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P) (id : NodeID)
    (view : View) : Prop :=
  (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
   Dafny.IMap.Mem st.nodes[id]!.get! view ∧
   (st.nodes[id]!.get! view).get!.vcproof.isSome = true)
  →
  let vp := (st.nodes[id]!.get! view).get!.vcproof.get!
  (view = 0 → vp.2.2.isNone = true) ∧
  (view > 0 →
    (viewProofCheck pcall0 codec st.extra (view - 1) vp.1).isSome = true ∧
    (vp.2.2.isSome = true →
      viewCertValue pcall0 codec st.extra (view - 1) vp.2.2.get! = some vp.2.1))

def CertAcceptedAt {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (extra : ExtraState P) (view : View)
    (cert : ValueCertificate) (val : ViewValue) : Prop :=
  ∀ h : Dafny.IMap.Mem extra view,
    if cert.view = view then
      (pcall0 (JoinProgram.codecAt codec view)).pcertx
        (Dafny.IMap.get extra view h).priv cert = some val
    else
      cert.view < view ∧
          earlierCertProxy pcall0 codec extra view cert = some val

def VoteCertAcceptedAt {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P) (id : NodeID)
    (view : View) : Prop :=
  (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
   Dafny.IMap.Mem st.nodes[id]!.get! view ∧
   (st.nodes[id]!.get! view).get!.vccert.isSome = true)
  →
  let vc := (st.nodes[id]!.get! view).get!.vccert.get!
  CertAcceptedAt pcall0 codec st.extra view vc.1 vc.2

def CertInvar {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P) : Prop :=
  (∀ (id : NodeID) (view : View), PrepareCertifiedAt pcall0 codec st id view) ∧
  (∀ (id : NodeID) (view : View), VoteProofCheckedAt pcall0 codec st id view) ∧
  (∀ (id : NodeID) (view : View), VoteCertAcceptedAt pcall0 codec st id view)

def DormantInvar {P : Type} (st : State P) : Prop :=
  ExistsDormantView st.nodes

def Invar {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) : Prop :=
  InvarAt st ∧
  ViewCertsConsistent pcall0 codec st ∧
  HonestSendsNonNull st ∧
  AbstractLogView.InitCheckMonotonic pcall0 ∧
  TimingInvar st ∧
  ChangeInvar st ∧
  CertInvar pcall0 codec st ∧
  DormantInvar st ∧
  AllProofsCertified pcall0 codec st ∧
  AllCertsPinned st ∧
  AllCertsLinked st ∧
  DormantViewsPristine st

theorem viewZeroSend_frozen {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    ∀ (h : Dafny.IMap.Mem st.extra view) (h' : Dafny.IMap.Mem st'.extra view),
      (Dafny.IMap.get st.extra view h).send.isSome = true
      →
      (Dafny.IMap.get st'.extra view h').send =
        (Dafny.IMap.get st.extra view h).send := by
  intro st' h h' hs
  exact (view_step_frozen pcall0 cparams crypto codec st tr qy view h h').2.1 hs

theorem view_sentry_frozen {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (h1 : InvarAt st) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    ∀ (h : Dafny.IMap.Mem st.extra view) (h' : Dafny.IMap.Mem st'.extra view),
      (Dafny.IMap.get st.extra view h).send.isSome = true ∧
      (Dafny.IMap.get st.extra view h).sentry.isSome = true
      →
      (Dafny.IMap.get st'.extra view h').sentry.isSome = true := by
  intro st' h h' hs
  exact (view_step_frozen pcall0 cparams crypto codec st tr qy view h h').2.2 hs

noncomputable def refinement {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (aparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) : Edge P (Message M1 M2) Nonce :=
  let cparams := ProofBuilder.mapParams Function_.identity aparams
  { pfx0 := (0, 0),
    Less := Orders.NatNat,
    refst := interpretExtra pcall0,
    refn := interpretNode,
    reftr := interpretTransition pcall0 cparams,
    measure := measure_,
    Invar := Invar pcall0 }

noncomputable def proof {M1 M2 P Nonce : Type} :
    ProofBuilder.Edge Nonce (Nat × Nat)
          (sig (PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P) P
          (Message M1 M2)) (AbstractLogMultiview.sig
          (Codec.Bytes (Message M1 M2) → AbstractLogMultiview.PrivateCall
          (Private P)) (Private P) (Message M1 M2)) :=
  let spec :=
    @AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2) Nonce
  { ref := refinement,
    cspec :=
      { ParamsOk := ProofBuilder.TreeOverNatParamsOk
          (ProofBuilder.Params.Agree LogViewAPI.Parameters.toPublicParameters)
          LogMultiviewImplementation.pp,
        vx :=
          ProofBuilder.treeOverNatVertex LogMultiviewImplementation.pp spec },
    aspec := AbstractLogMultiview.proofSpec,
    apcall := interpretPrivateCall,
    prog := LogMultiviewImplementation.edge,
    cContextStep := ProofBuilder.treeOverNatContextStep spec
      AbstractLogView.contextStep,
    aContextStep := AbstractLogMultiview.contextStep }

end LogMultiviewRestriction
