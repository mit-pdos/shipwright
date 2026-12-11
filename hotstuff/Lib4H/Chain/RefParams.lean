import Lib4H.Chain.VotedAbove
import Lib4H.Chain.EdgeInit
import Lib4H.Chain.RefStep
import Lib4H.Chain.EdgeStep
import Lib4H.Chain.InvarMore
import Lib4H.Chain.VotedInvar
import Lib4H.Chain.RefExtraFull
import Lib4H.Chain.InvarCtxDefs
import Lib4H.Chain.LiveDefs
import Lib4H.HotStuff.HotStuffViewImplementation
import Framework.Linkaux.OkFrom
import Framework.Link.ParamsProof
import Framework.HonestNodeProof

open Runtime (NodeID Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open ProofBuilderImplementation ProofBuilder.Params
open Classical

namespace ChainRestriction

abbrev viewSig (M P : Type) :=
  AbstractHotStuffView.sig (PrePrivateCall M P) P M

abbrev sig (M P : Type) :=
  ProofBuilder.overNat (viewSig M P) ChainAPI.Parameters

abbrev aSig (M P : Type) :=
  AbstractChain.sig (Codec.Bytes (View × M) → AbstractChain.PrivateCall (Private P))
    (Private P) (View × M)

noncomputable abbrev viewSpec (M P Nonce : Type) :=
  AbstractHotStuffView.proofSpec (Private := P) (Message := M) (Nonce := Nonce)

noncomputable def childSpec {M P Nonce : Type} :
    ProofBuilder.Spec (sig M P) Nonce :=
  { ParamsOk := ProofBuilder.TreeOverNatParamsOk (viewSpec M P Nonce).ParamsOk
      ChainImplementation.pp,
    vx := ProofBuilder.treeOverNatVertex ChainImplementation.pp
      (viewSpec M P Nonce).vx }

noncomputable def childContextStep {M P Nonce : Type} : (sig M P).ContextStep Nonce :=
  ProofBuilder.treeOverNatContextStep (MPP := ChainAPI.Parameters)
    (viewSpec M P Nonce).vx
    (AbstractHotStuffView.contextStep (Private := P) (Message := M)
      (Nonce := Nonce))

noncomputable def rTr {M P Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) :
    AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
  { base := ProofBuilder.restrictTransition ChainImplementation.context crypto
      codec (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.ctx0 qy tr.base,
    abs := tr.abs }

noncomputable def nextState {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : State P :=
  let cvx := (childSpec (M := M) (P := P) (Nonce := Nonce)).vx
  ProofBuilder.next cvx.Tickp (cvx.extra' crypto codec pcall0)
    (cvx.node' crypto codec pcall0) st (rTr crypto codec tr qy)

def ProofsDecode {P : Type} (st : State P) : Prop :=
  ∀ id n, HonestNode st.nodes id n → ∀ u, ProofDecodes (viewNode n u)

def CtxEntryChecked {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ id n w, HonestNode st.nodes id n → (viewNode n w).eproof.isSome = true →
    privateCheckEntry pcall0 codec (interpretPrivate st) w
      (viewNode n w).eproof.get! = true

def CtxPayloadChecked {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ id n w e, HonestNode st.nodes id n → st.extra w = some e →
    (viewNode n w).vcsent = true ∧ (viewNode n w).payload.isSome = true →
    AbstractHotStuffView.checkCertificate
      (AbstractHotStuffView.anyCertx (pcallAt pcall0 codec w))
      (earlierAt pcall0 codec (interpretPrivate st) w) w e.priv
      (viewNode n w).payload.get!.1 = some (viewNode n w).payload.get!.2

def CtxJustifyVoted {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ id n u val pay prop c, HonestNode st.nodes id n →
    (viewNode n u).pvote = some (val, pay) →
    HotStuffBlock.decodeProposal pay = some prop →
    prop.highQC = some c →
    ∃ cv, privateCheckAny pcall0 codec (interpretPrivate st) c = some cv ∧
      AbstractHotStuffView.computePrepareSend (viewNodes st.nodes c.view) =
        some cv

def ViewLeaders {P : Type} (st : State P) : Prop :=
  ∀ w e, st.extra w = some e → (interpretExtra st).params.leader0 = e.params.leader0

def DurationsAgree {P : Type} (st : State P) : Prop :=
  ∀ w e e0, st.extra w = some e → st.extra 0 = some e0 →
    e.params.duration0 = e0.params.duration0

def EntriesBounded {P : Type} (st : State P) : Prop :=
  ∃ B, ∀ id n u, HonestNode st.nodes id n →
    (viewNode n u).eproof.isSome = true → u ≤ B

def ClocksBehind {P : Type} (st : State P) : Prop :=
  ∀ id n, HonestNode st.nodes id n → (viewNode n 0).time ≤ st.time

def DeadlineMsent {P : Type} (st : State P) : Prop :=
  ∀ w e, st.extra w = some e → e.vdeadline.isSome →
    AbstractHotStuffView.MajoritySent (viewNodes st.nodes w)

def SendNoneByzInvar {P : Type} (st : State P) : Prop :=
  ∀ w e v, st.extra w = some e → e.send = some (v, none) →
    ¬ ∃ id, (st.extra w).map (fun ex =>
        AbstractHotStuffView.leader ex.params st.nodes.length) = some id ∧
      ∃ node, HonestNode st.nodes id node

def LockSent {P : Type} (st : State P) : Prop :=
  ∀ id n w, HonestNode st.nodes id n → (viewNode n w).lock.isSome = true →
    ∀ e, st.extra w = some e → e.send.isSome = true

def PcertSend {P : Type} (st : State P) : Prop :=
  ∀ id n w c, HonestNode st.nodes id n → (viewNode n w).pcert = some c →
    ∀ e, st.extra w = some e → e.send.map Prod.fst = some c.2

def UnenteredVStableF {P : Type} (st : State P) : Prop :=
  ∀ u, (∀ id n, HonestNode st.nodes id n → (viewNode n u).eproof.isNone = true) →
    ∀ ex, st.extra u = some ex → ex.vstable = true

def UnenteredCleanF {P : Type} (st : State P) : Prop :=
  ∀ u, honestLeader st u →
    (∀ id n, HonestNode st.nodes id n → (viewNode n u).eproof.isNone = true) →
    ∀ ex, st.extra u = some ex → ex.cstable = true ∧ ex.send = none

def ConsecutiveHonestN {N : Type} (nodes : List (Option N)) : Prop :=
  ∃ i a b, HonestNode nodes i a ∧ HonestNode nodes ((i + 1) % nodes.length) b

theorem honestNode_transfer {N1 N2 : Type} {a : List (Option N1)}
    {b : List (Option N2)}
    (h : EnumeratedNetwork.honestNodes a = EnumeratedNetwork.honestNodes b)
    {i : Nat} {x : N2} (hx : HonestNode b i x) : ∃ y, HonestNode a i y := by
  have h1 := congrArg (fun l => l[i]?) h
  simp only [EnumeratedNetwork.honestNodes, List.getElem?_map] at h1
  have hx' : b[i]? = some (some x) := hx
  rw [hx'] at h1
  cases ha : a[i]? with
  | none => rw [ha] at h1; cases h1
  | some o =>
    rw [ha] at h1
    cases o with
    | none => cases h1
    | some y => exact ⟨y, ha⟩

theorem consecutiveHonestN_transfer {N1 N2 : Type} {a : List (Option N1)}
    {b : List (Option N2)}
    (h : EnumeratedNetwork.honestNodes a = EnumeratedNetwork.honestNodes b)
    (hb : ConsecutiveHonestN b) : ConsecutiveHonestN a := by
  obtain ⟨i, x, y, hx, hy⟩ := hb
  have hl : a.length = b.length := by
    have := congrArg List.length h
    simpa [EnumeratedNetwork.honestNodes] using this
  obtain ⟨x', hx'⟩ := honestNode_transfer h hx
  rw [← hl] at hy
  obtain ⟨y', hy'⟩ := honestNode_transfer h hy
  exact ⟨i, x', y', hx', hy'⟩

theorem consecutiveHonestN_map {N1 N2 : Type} (f : N1 → N2)
    {b : List (Option N1)} (hb : ConsecutiveHonestN b) :
    ConsecutiveHonestN (b.map (Option.map f)) :=
  consecutiveHonestN_transfer (by
    simp only [EnumeratedNetwork.honestNodes, List.map_map]
    congr 1; funext o; cases o <;> rfl) hb

def PcommitCoversF {P : Type} (st : State P) : Prop :=
  ∀ id n w, HonestNode st.nodes id n → (viewNode n w).pcommit = true →
    AbstractChain.CoversFrom (interpretNode n) w

def ViewStaticLaws {M P : Type} (pcall0 : PrePrivateCall M P) : Prop :=
  AbstractHotStuffView.InitVcertxRefl pcall0 ∧
  AbstractHotStuffView.InitPhasesAgree pcall0 ∧
  AbstractHotStuffView.InitVcertxAnswers pcall0

structure ChainMoreInvar {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop where
  decodes : ProofsDecode st
  clauses : ∀ id n, HonestNode st.nodes id n → NodeClauses pcall0 codec st n
  clocks : ClocksAgree st
  params : ViewParams st
  pcerts : PcertsConsistent pcall0 codec st
  entry : CtxEntryChecked pcall0 codec st
  payload : CtxPayloadChecked pcall0 codec st
  certsVoted : VotedInvar.NodeCertsVoted st
  justify : CtxJustifyVoted pcall0 codec st
  payChecked : RefExtraFull.VcertxPayloadChecked pcall0 codec st
  held : InvarCtx.HeldOk pcall0 codec st
  sendOk : InvarCtx.SendOk pcall0 codec st
  payloadOk : InvarCtx.PayloadOk pcall0 codec st
  leaders : ViewLeaders st
  laws : ViewStaticLaws pcall0
  durations : DurationsAgree st
  entriesBounded : EntriesBounded st
  clocksBehind : ClocksBehind st
  deadlineMsent : DeadlineMsent st
  sendNoneByz : SendNoneByzInvar st
  lockSent : LockSent st
  pcertSend : PcertSend st
  unenteredVStable : UnenteredVStableF st
  unenteredClean : UnenteredCleanF st
  consecutive : ConsecutiveHonestN st.nodes
  covers : PcommitCoversF st

noncomputable def ChainEdgeInvar {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  EdgeInvar pcall0 codec st ∧ VotesInvar pcall0 codec st ∧
  NodeCertsChecked pcall0 codec st ∧ LiveViews st ∧
  ChainMoreInvar pcall0 codec st

noncomputable def measureAt {M P : Type} (codec : Codec.Bytes (View × M))
    (task : AbstractChain.Task) (st : State P) :
    (Nat × Nat) × ProofBuilder.AbstractTask Task :=
  match task with
  | .decideF _ => ChainRestriction.measure codec task st
  | .decideP _ p => ChainRestriction.measureP codec p task st
  | .advanceF _ => ChainRestriction.measureAdv codec st

noncomputable def measureOld {M P : Type} (codec : Codec.Bytes (View × M))
    (task : AbstractChain.Task) (st : State P) :
    (Nat × Nat) × ProofBuilder.AbstractTask Task :=
  ChainRestriction.measure codec task st

def fairOldA {Pr Nonce : Type} (pcall : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (atask : AbstractChain.Task)
    (st : AbstractChain.State Pr) (tr : AbstractChain.Transition Pr Nonce) : Prop :=
  match atask with
  | .decideF w => AbstractChain.Fair pcall crypto (.decideF w) st tr
  | _ => True

abbrev Edge (M P Nonce : Type) := ProofBuilder.AbstractEdge (ExtraState P)
  (AbstractChain.ExtraState (Private P)) (ExtraTransition P)
  (AbstractChain.ExtraTransition (Private P)) Node AbstractChain.Node (View × M)
  Query ChainAPI.Context Nonce Task AbstractChain.Task (Nat × Nat)

noncomputable def refinement {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (_params : List (Option ChainAPI.Parameters)) (_crypto : Cryptosystem Nonce) :
    Edge M P Nonce :=
  { pfx0 := 0,
    Less := Orders.NatNat,
    refst := fun _ st => interpretExtra st,
    refn := fun _ _ _ n => interpretNode n,
    reftr := fun crypto codec st tr qy =>
      RefStep.interpretTransition pcall0 crypto codec st
        (nextState pcall0 crypto codec st tr qy) tr,
    measure := measureAt,
    Invar := fun _ codec st => ChainEdgeInvar pcall0 codec st }

def ChainLeaderNamed (params : List (Option ChainAPI.Parameters)) : Prop :=
  ∀ (i : Nat) (p : ChainAPI.Parameters), HonestNode params i p →
    p.leader0 < p.size

def ChainFrom (dir : Runtime.Directory)
    (p : List (Option ChainAPI.Parameters)) : Prop :=
  UI dir p ∧ ChainLeaderNamed p ∧ ConsecutiveHonestN p

def ViewLeaderNamed (params : List (Option HotStuffViewAPI.Parameters)) : Prop :=
  ∀ (i : Nat) (p : HotStuffViewAPI.Parameters), HonestNode params i p →
    p.leader0 < p.size

def ViewFrom (dir : Runtime.Directory)
    (p : List (Option HotStuffViewAPI.Parameters)) : Prop :=
  UI dir p ∧ ViewLeaderNamed p

def ViewsJoinFrom (dir : Runtime.Directory) :
    List (Option ChainAPI.Parameters) → Prop :=
  ProofBuilder.TreeOverNatParamsOk (ViewFrom dir) ChainImplementation.pp

noncomputable def proof {M P Nonce : Type} :
    ProofBuilder.Edge Nonce (Nat × Nat) (sig M P) (aSig M P) :=
  { ref := fun pcall0 params crypto => refinement pcall0 params crypto,
    cspec := childSpec,
    aspec := AbstractChain.proofSpec,
    apcall := interpretPrivateCall,
    prog := ChainImplementation.edge,
    ImplParamsOk := ChainFrom,
    cContextStep := childContextStep,
    aContextStep := AbstractChain.contextStep }

theorem chainFrom_own (dir : Runtime.Directory)
    (params : List (Option ChainAPI.Parameters)) (h : ChainFrom dir params) :
    ChainFrom dir params :=
  h

theorem chainFrom_views (dir : Runtime.Directory)
    (params : List (Option ChainAPI.Parameters)) (h : ChainFrom dir params) :
    ViewsJoinFrom dir (ProofBuilder.mapParams Function_.identity params) := by
  intro k
  refine ⟨ChainImplementation.pp_ui h.1 k, fun i q hq => ?_⟩
  rw [computeParams_map, mapParams_map, List.map_map, Option.map_comp_map] at hq
  obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
  exact h.2.1 i a ha

theorem childParamsOk {M P Nonce : Type}
    (params : List (Option ChainAPI.Parameters))
    (h : (AbstractChain.proofSpec (Private := Private P) (Message := View × M)
      (Nonce := Nonce)).ParamsOk params) :
    (childSpec (M := M) (P := P) (Nonce := Nonce)).ParamsOk
      (ProofBuilder.mapParams Function_.identity params) := by
  obtain ⟨pub, hpub⟩ := h
  intro k
  refine ⟨{ leader0 := pub.leader0, duration0 := pub.duration0, view := k },
    fun i q hq => ?_⟩
  rw [computeParams_map, mapParams_map, List.map_map, Option.map_comp_map] at hq
  obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
  have h1 : a.toPublicParameters = pub := hpub i a ha
  subst h1
  rfl

end ChainRestriction
