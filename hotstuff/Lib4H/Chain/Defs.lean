import Framework.Link.Spec
import Lib4H.Chain.Guards
import Lib4H.HotStuffView.Guards

open Runtime (NodeID Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open Classical

namespace ChainRestriction

abbrev ExtraState (P : Type) :=
    View → Option (AbstractHotStuffView.ExtraState P)

abbrev Node := View → Option AbstractHotStuffView.Node

abbrev State (P : Type) := ProofBuilder.AbstractState (ExtraState P) Node

abbrev ExtraTransition (P : Type) :=
    View → AbstractHotStuffView.ExtraTransition P

abbrev Context :=
    JoinProgram.MapContext View HotStuffViewAPI.Context

abbrev Transition (P Nonce : Type) :=
  AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)

abbrev Query := ProgramBuilder.NatQuery HotStuffViewAPI.Query

abbrev Task := View × AbstractHotStuffView.Task

abbrev Message (M : Type) := View × M

abbrev PrePrivateCall (M P : Type) :=
    Codec.Bytes M → AbstractHotStuffView.PrivateCall P

structure Private (P : Type) where
  extra : ExtraState P
  nodes : List (Option Node)

def interpretPrivate {P : Type} (st : State P) : Private P :=
  { extra := st.extra, nodes := st.nodes }

def viewNodes (nodes : List (Option Node)) (w : View) :
    List (Option AbstractHotStuffView.Node) :=
  nodes.map fun o => o.map fun n => (n w).getD AbstractHotStuffView.initNode

def viewNode (n : Node) (w : View) : AbstractHotStuffView.Node :=
  (n w).getD AbstractHotStuffView.initNode

def pcallAt {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (w : View) :
    AbstractHotStuffView.PrivateCall P :=
  pcall0 (JoinProgram.codecAt codec w)

def checkAt {P : Type} (ex : ExtraState P) (w : View)
    (f : P → ValueCertificate → Option ViewValue)
    (cert : ValueCertificate) : Option ViewValue :=
  match ex w with
  | some e => f e.priv cert
  | none => none

def privateCheckAny {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (priv : Private P)
    (cert : ValueCertificate) : Option ViewValue :=
  checkAt priv.extra cert.view
    (AbstractHotStuffView.anyCertx (pcallAt pcall0 codec cert.view)) cert

def privateCheckPhase {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (phase : AbstractHotStuffView.PrivateCall P → P → ValueCertificate →
      Option ViewValue)
    (priv : Private P) (cert : ValueCertificate) : Option ViewValue :=
  checkAt priv.extra cert.view (phase (pcallAt pcall0 codec cert.view)) cert

def routedAt {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (priv : Private P) :
    ValueCertificate → Option ViewValue :=
  privateCheckAny pcall0 codec priv

def privateHighQCOf {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (priv : Private P) (w : View)
    (p : ViewProof) : Option (Option AbstractChain.QC) :=
  match priv.extra w with
  | none => none
  | some e =>
    ((pcallAt pcall0 codec w).vcertx e.priv (routedAt pcall0 codec priv)
        p).map fun oc =>
      oc.bind fun c => (privateCheckAny pcall0 codec priv c).map fun v => (c, v)

def privateCheckEntry {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (priv : Private P) (w : View)
    (p : ViewProof) : Bool :=
  match HotStuffBlock.decodeEntry p with
  | none => false
  | some .genesis => decide (w = 0)
  | some (.viewChange vc) =>
    decide (w ≠ 0) && (privateHighQCOf pcall0 codec priv (w-1) vc).isSome
  | some (.commit c) =>
    decide (w ≠ 0) && decide (c.view = w - 1) &&
      (privateCheckPhase pcall0 codec (·.ccertx) priv c).isSome

def privateCommit {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (w : View)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : Private P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Option AbstractChain.QC :=
  match priv.extra w with
  | none => none
  | some e =>
    (pcallAt pcall0 codec w).commit (HotStuffRoundAPI.checkViewProof unseal_)
      e.priv id msg sigs

def privatePhase {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (phase : AbstractHotStuffView.PrivateCall P →
      HotStuffRoundAPI.CheckViewProofQ → P → NodeID → Runtime.Message →
      List Signature → Option (ValueCertificate × ViewValue))
    (w : View) (unseal_ : PreprepareAPI.UnsealQ) (priv : Private P)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    Option AbstractChain.QC :=
  match priv.extra w with
  | none => none
  | some e =>
    phase (pcallAt pcall0 codec w) (HotStuffRoundAPI.checkViewProof unseal_)
      e.priv id msg sigs

def privateProposal {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (w : View)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : Private P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Option ViewProof :=
  match priv.extra w with
  | none => none
  | some e =>
    AbstractHotStuffView.messageViewProof (pcallAt pcall0 codec w) unseal_
      false e.priv id msg sigs

def privateVProof {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (w : View)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : Private P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Option ViewProof :=
  match priv.extra w with
  | none => none
  | some e => (pcallAt pcall0 codec w).vproof unseal_ e.priv id msg sigs

def privatePProof {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (w : View)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : Private P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Option ViewProof :=
  match priv.extra w with
  | none => none
  | some e => (pcallAt pcall0 codec w).pproof unseal_ e.priv id msg sigs

def viewState {P : Type} (priv : Private P) (w : View)
    (e : AbstractHotStuffView.ExtraState P) : AbstractHotStuffView.State P :=
  { stable := false, delay := 0, time := 0, extra := e,
    nodes := viewNodes priv.nodes w }

def earlierAt {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (priv : Private P) (w : View) :
    HSViewChangeVoteAPI.CheckPrepareCertificateQ :=
  fun c => RuntimeLibrary.FutureOption.of fun () =>
    if c.view = w then none else privateCheckAny pcall0 codec priv c

noncomputable def privateViewChange {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) (w : View)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : Private P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Bool :=
  match priv.extra w with
  | none => false
  | some e =>
    let vst := viewState priv w e
    decide (∃ n : Node, HonestNode priv.nodes id n ∧
      AbstractHotStuffView.NewViewReceiveTransitionOk
        (JoinProgram.codecAt codec w) (pcallAt pcall0 codec w)
        (AbstractHotStuffView.proxy vst (viewNode n w)) id
        (.message msg sigs) unseal_
        (fun p => Runtime.Future.of fun () => privateCheckEntry pcall0 codec priv w p)
        (earlierAt pcall0 codec priv w))

def privateEntry {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (w : View) (priv : Private P)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    Option ViewProof :=
  match priv.extra w with
  | none => none
  | some e => (pcallAt pcall0 codec w).eproof e.priv id msg sigs

noncomputable def interpretPrivateCall {M P : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) :
    AbstractChain.PrivateCall (Private P) :=
  { msgView := fun msg => (codec.dec msg).map (·.1),
    checkAny := privateCheckAny pcall0 codec,
    checkPrepare := privateCheckPhase pcall0 codec (·.pcertx),
    checkPrecommit := privateCheckPhase pcall0 codec (·.pccertx),
    checkCommit := privateCheckPhase pcall0 codec (·.ccertx),
    checkEntry := privateCheckEntry pcall0 codec,
    highQCOf := privateHighQCOf pcall0 codec,
    proposal := privateProposal pcall0 codec,
    vproof := privateVProof pcall0 codec,
    pproof := privatePProof pcall0 codec,
    prepare := privatePhase pcall0 codec (·.prepare),
    precommit := privatePhase pcall0 codec (·.precommit),
    commit := privateCommit pcall0 codec,
    entry := privateEntry pcall0 codec,
    viewChange := privateViewChange pcall0 codec }

noncomputable def interpretCertified {P : Type} (st : State P) :
    View → Option AbstractChain.Block :=
  fun w =>
    (AbstractHotStuffView.computePrepareSend (viewNodes st.nodes w)).bind
      AbstractChain.blockOf

noncomputable def interpretPrecommitted {P : Type} (st : State P) :
    View → Bool :=
  fun w =>
    (AbstractHotStuffView.computePrecommitSend (viewNodes st.nodes w)).isSome

noncomputable def interpretCommitted {P : Type} (st : State P) :
    View → Bool :=
  fun w =>
    (AbstractHotStuffView.computeCommitSend (viewNodes st.nodes w)).isSome

noncomputable def interpretExtra {P : Type} (st : State P) :
    AbstractChain.ExtraState (Private P) :=
  { params := match st.extra 0 with
      | some e => { leader0 := e.params.leader0,
                    duration0 := e.params.duration0 }
      | none => ⟨0, 0⟩,
    priv := interpretPrivate st,
    send := fun w => (st.extra w).bind (·.send),
    certified := interpretCertified st,
    precommitted := interpretPrecommitted st,
    committed := interpretCommitted st,
    committing := fun w => match st.extra w with
      | some e => e.committing
      | none => false }

def interpretViewNode (n : AbstractHotStuffView.Node) :
    AbstractChain.ViewNode :=
  { start := n.start,
    entry := n.eproof,
    accepted := n.vproof.bind fun v => AbstractChain.proposalBlock v.1,
    voted := n.pvote.isSome,
    prepared := n.pcert,
    locked := n.lock,
    commit := n.ccert,
    left := n.vcsent,
    payload := n.payload,
    changed := n.nvrecv,
    vote := n.pvote.map (·.2) }

def interpretNode (n : Node) : AbstractChain.Node :=
  { time := (viewNode n 0).time,
    views := fun w => interpretViewNode (viewNode n w) }

noncomputable def ChainInvar {P : Type} (st : State P) : Prop :=
  AbstractChain.ChainWellFormed (interpretCertified st) ∧
  AbstractChain.CommitsExtended (interpretCertified st)
    (interpretCommitted st) ∧
  AbstractChain.MajoritiesCertified (interpretCertified st)
    (interpretPrecommitted st) (interpretCommitted st)

def VoteSoundAt {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (u : View)
    (n : AbstractHotStuffView.Node) : Prop :=
  ∀ val pay, n.pvote = some (val, pay) →
    ∃ prop, HotStuffBlock.decodeProposal pay = some prop ∧
      val = some (HotStuffBlock.encodeBlock prop.block) ∧
      AbstractChain.extendsHighQC u prop.block prop.highQC = true ∧
      AbstractChain.parentOkAt (interpretPrivateCall pcall0 codec)
        (interpretPrivate st) prop.block prop.highQC = true

def VotedAboveAt (n : Node) : Prop :=
  ∀ v u val pay, v < u → (viewNode n v).cvote = true →
    (viewNode n u).pvote = some (val, pay) →
    ∃ prop c, HotStuffBlock.decodeProposal pay = some prop ∧
      prop.highQC = some c ∧ v ≤ c.view

def CommitVoteLockedAt (n : Node) : Prop :=
  ∀ v, (viewNode n v).cvote = true → (viewNode n v).lock.isSome = true

noncomputable def EdgeInvar {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ChainInvar st ∧
  ∀ id n, HonestNode st.nodes id n →
    (∀ u, VoteSoundAt pcall0 codec st u (viewNode n u)) ∧
    VotedAboveAt n ∧
    CommitVoteLockedAt n

end ChainRestriction
