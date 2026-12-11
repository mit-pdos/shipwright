import Lib4H.HotStuffLogService.SrcPick
import Lib4H.HotStuffLogService.PhaseLearnDecide

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LearnOpenOf

open LiveRef LiveGlue LiveTaskLS LiveClosedLS
open Measure MeasureV3 PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts PhaseFetchT
open LearnTargets LagTargets PhaseCover PhaseGhost PhaseLearnCover PhaseLearnFetch
  PhaseLearnDecide PhaseViews

variable {M CS P1 P2 Nonce : Type}

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem fetchOpenL_of (x : NodeID)
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hcv : VotedStored.CertVotedLS st) (hvo : VotedStored.VotedOk st)
    (hR : FetchDecideFacts.RetargetInv st) :
    ∀ node node', HonestNode st.nodes x node →
      HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes x node' →
      FetchOpenL wf pcall0 crypto codec st tr qy holderC holderRankC x node node' := by
  intro node node' hn hn'
  exact
    { viewUnique := IndepFacts.viewUnique_of hI
      fetchEnabled := fun v hv hs => fetchEnabled_of_stored wf pcall0 crypto codec st tr qy x
        hI hq hn v hv hs (StoredInv.stored_of_missing hI.1.1 hn v hv
          (VotedStored.certParentStored_of hcv hvo))
      retargetOk := hR x node hn
      missingMoved := fun v hv htc hne => FetchDecideFacts2.missingMoved_of wf pcall0 crypto codec
        st tr qy x hI.1.1 (invarLive_next wf pcall0 crypto codec st tr qy hI hq).1.1 hn hn'
        (IndepFacts.viewUnique_of hI) hv htc hne
      holderStable := fun v _ _ => holderKept_C (fun h hs =>
        IndepFacts.storesView_next wf pcall0 crypto codec st tr qy hI hq h v hs) }

theorem decidedSome_at (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy)
    {x : NodeID} {node : Node} (hn : HonestNode st.nodes x node) {t : Nat}
    (hD : DecidedSome.DCInv st)
    (hdc : PhaseFetchT.DecidedCovers node.first.second t)
    (hfh : node.first.second.frontier ≤ t) :
    ∀ ctx l, (JoinStep.csTr wf crypto codec st tr qy).base = .local_ x ctx l →
    (∀ t, l ≠ .timeout t) → ctx.runs () = true →
    (AbstractChainState.nowDecided node.first.second
      (EnumeratedNetwork.transitionEvent crypto (JoinStep.csTr wf crypto codec st tr qy).base)
      (ctx.committed ())).isSome = true := by
  intro ctx l hb hl _
  have hinv := hI.1.1
  have hNI := hinv.2.2.2 x node hn
  have hcl := DecidedSome.ctxLearns_cs wf pcall0 crypto codec st tr qy hq hn hb
  have hA := AbstractChainState.applyOpt_inv (f := AbstractChainState.applyCommitted)
    (n := node.first.second) (a := ctx.committed ())
    (fun c => CertP (chainPC pcall0 codec) st.extra.first.first c.2 ∧
      CertPL st.extra.first.first c.2 ∧ CertPC st.extra.first.first c.2)
    (fun m x hm hx => AbstractChainState.applyCommitted_inv hm hx) hNI.1
    (fun x hx => hcl.committed x hx)
  have hcert : ∀ v b, (AbstractChainState.applyOpt AbstractChainState.applyCommitted
      node.first.second (ctx.committed ())).store.get? v = some b →
      st.extra.first.first.certified v = some b := by
    intro v b h
    obtain ⟨cv, hP, hv, hb'⟩ := hA.1.2.store v b h
    have e := hP.2.2
    rw [hv] at e
    exact e.trans hb'
  have hstabA : ∀ v b, node.first.second.store.get? v = some b →
      (AbstractChainState.applyOpt AbstractChainState.applyCommitted
        node.first.second (ctx.committed ())).store.get? v = some b := by
    intro v b h
    have h1 := hA.2.stored v (by rw [h]; rfl)
    cases h2 : (AbstractChainState.applyOpt AbstractChainState.applyCommitted
        node.first.second (ctx.committed ())).store.get? v with
    | none => rw [h2] at h1; cases h1
    | some b' =>
      have e1 := hcert v b' h2
      rw [storeCert hNI h] at e1
      rw [Option.some.inj e1]
  have hdcA := (hD x node hn).1.mono
    (AbstractChainState.applyOpt_td AbstractChainState.applyCommitted_td _ _).2 hstabA
    (by rw [AbstractChainState.applyCommitted_frontier])
  refine PhaseDecide.decidedSome_of crypto hdc hfh hb hl ⟨hdcA,
    FetchDecideFacts2.storeOk_of_cert _ _ hcert hinv.1.1, fun y cb hy hcb =>
      FetchDecideFacts2.blockOk_of_cert _ _ hcert hinv.1.1 (w := y.1.view) ?_⟩
  have e := (hNI.1.2.decided.2.1 y hy).1.2.2
  exact e.trans hcb

theorem decideOpenL_of (x : NodeID) (t : Nat)
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hD : DecidedSome.DCInv st) (hf : FetchedAt st x t) :
    ∀ node, HonestNode st.nodes x node → DecideOpenL wf crypto codec st tr qy x t node := by
  intro node hn
  obtain ⟨n0, hn0, hdc⟩ := hf
  have e := HonestNode.unique hn0 hn
  rw [e] at hdc
  exact
    { msgRuns := FetchDecideFacts.msgRuns_of wf pcall0 crypto codec st tr qy hq hn
      decidedSome := fun hfh =>
        decidedSome_at wf pcall0 crypto codec st tr qy hI hq hn hD hdc hfh }

end Steps

section Ghost

variable {value : ViewProof → ProtocolDefinitions.Value} {wf : Runtime.Message → Bool}
  {size : NodeID}

theorem tStar_mem' {st : State P1 P2} {k0 : RClientsAPI.Key}
    (hp : 0 < pend value wf size st k0) :
    ∃ n, nodeAt st (nStar value wf size st k0) = some n ∧
      tStar value wf size st k0 ∈ targets value wf size (Ex st) n.second k0 := by
  have hex : ∃ id, 0 < nodePend value wf size st k0 id := by
    refine Classical.byContradiction fun hne => ?_
    have h0 : nodePend value wf size st k0 = fun _ => 0 :=
      funext fun i => Nat.eq_zero_of_not_pos fun h => hne ⟨i, h⟩
    unfold pend at hp
    rw [h0] at hp
    simp at hp
  have hs : nStar value wf size st k0 = Nat.find hex := by unfold nStar; rw [dif_pos hex]
  have hpos := Nat.find_spec hex
  rw [← hs] at hpos
  unfold nodePend at hpos
  cases hn : nodeAt st (nStar value wf size st k0) with
  | none => rw [hn] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
  | some n =>
    rw [hn] at hpos
    dsimp only at hpos
    refine ⟨n, rfl, ?_⟩
    unfold tStar
    rw [hn]
    dsimp only
    unfold pendCount at hpos
    cases hm : (targets value wf size (Ex st) n.second k0).min? with
    | none =>
      rw [List.min?_eq_none_iff] at hm
      rw [hm] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
    | some m => exact List.min?_mem hm

theorem vgOk_of_decidedBlock {st : State P1 P2}
    (hwf : AbstractChain.ChainWellFormed (Ex st).certified) {s : Nat} {b}
    (hD : DecidedBlock (Ex st) s b) : ∃ v, VgOk st s v := by
  obtain ⟨v, bv, u, hc, hcv, hcu, hext, hh⟩ := hD
  have hle := LogFacts.extends_height hwf hext hcv b hcu
  exact ⟨v, hc, bv, hcv, by omega⟩

theorem vgOk_tStar {pcall0 : PrePrivateCall M CS CL P1 P2} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2} {k0 : RClientsAPI.Key}
    (hI : InvarLive wf pcall0 crypto codec st) (hdr : SrcPick.DecRecKey value st)
    (hp : 0 < pend value wf size st k0) (hl : lag value wf size st k0 = 0) :
    ∃ v, VgOk st (tStar value wf size st k0) v := by
  have hwf : AbstractChain.ChainWellFormed (Ex st).certified := hI.1.1.1.1
  obtain ⟨n, hn, hmem⟩ := tStar_mem' hp
  have hH : HonestNode st.nodes (nStar value wf size st k0) n := nodeAt_iff.mp hn
  unfold targets at hmem
  rcases List.mem_append.mp hmem with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    ·
      unfold PendI at h1
      obtain ⟨y, hy, hye⟩ := List.mem_map.mp h1
      have hyx : ExecKey.ExecKey value wf size (Ex st) y := by
        simpa using (List.mem_filter.mp hy).2
      have hspec := Nat.find_spec hyx
      have he : execHeight value wf size (Ex st) y = Nat.find hyx := by
        unfold execHeight; rw [dif_pos hyx]
      rw [← hye, he]
      exact CoverFacts2.vgOk_of_execAt value wf size hwf hspec
    ·
      rw [lag_zero_pendII hl _ n hH] at h2
      simp at h2
  ·
    unfold PendIII at h3
    cases hs : n.second.decided.get? k0 with
    | none => rw [hs] at h3; simp at h3
    | some s =>
      rw [hs] at h3
      have hts : tStar value wf size st k0 = s := by
        dsimp only at h3
        split at h3
        · simpa using h3
        · simp at h3
      obtain ⟨b, hb, -⟩ := hdr _ n hH k0 s hs
      rw [hts]
      exact vgOk_of_decidedBlock hwf hb

theorem vgExists_tStar {pcall0 : PrePrivateCall M CS CL P1 P2} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2} {k0 : RClientsAPI.Key}
    (h src : NodeID)
    (hI : InvarLive wf pcall0 crypto codec st) (hdr : SrcPick.DecRecKey value st)
    (hp : 0 < pend value wf size st k0) (hl : lag value wf size st k0 = 0) :
    ∃ v, VgOk st (hK (tStar value wf size st k0) st h src) v :=
  vgOk_tStar hI hdr hp hl

end Ghost

end LearnOpenOf

end HotStuffLogServiceRestriction
