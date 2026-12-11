import Lib4H.HotStuffLogService.PhaseViewsLag
import Lib4H.HotStuffLogService.PhaseViewsAhead
import Lib4H.HotStuffLogService.LiveClosedP
import Lib4H.HotStuffLogService.LearnOpenOf
import Lib4H.HotStuffLogService.ExtraL2
import Lib4H.HotStuffLogService.SrcPickOf2
import Lib4H.HotStuffLogService.PrecommitCovers
import Lib4H.HotStuffLogService.DecidedAuth

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseViewsL

open LiveRef LiveGlue LiveTaskLS LiveClosedLS
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap PhaseViews ViewsHyps ViewsResidue JoinFacts StoreFacts MeasureV4 LiveViews
  PhaseViewsX TimelyBase MeasureV5
open PhaseFetchT LearnTargets LagTargets PhaseCover PhaseGhost PhaseGhostP PhaseLearnCover
  PhaseLearnFetch PhaseLearnDecide MeasureV6 PhaseViewsP PhaseViewsLag PhaseViewsAhead
  LearnOpenOf ExtraLFacts AheadFacts

variable {M CS P1 P2 Nonce : Type}

def xsL (pcall0 : PrePrivateCall M CS CL P1 P2) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2) : Prop :=
  ExtraL pcall0 codec reqValue st ∧ ExtraL2Facts.ExtraL2 st

noncomputable def lsVGL (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (codec : Codec.Bytes (Message M CS CL)) :
    LsParams P1 P2 :=
  { lsPX wf (fun _ => 0) (fun _ => .tickF) (fun st => xsP st ∧ xsL pcall0 codec st) pcall0
      codec with
    vkey := fun value st h src cnt =>
      MeasureV6.keyViewsL value wf (lenC st) pcall0 codec holderRankC st h src cnt
    vkey_pA := fun _ _ _ _ _ => MeasureV6.pA_keyViewsL
    vkey_phase := fun _ _ _ _ _ => MeasureV6.pPhase_keyViewsL
    vtask := fun st h src =>
      MeasureV6.ctaskViewsL reqValue wf (lenC st) pcall0 codec holderC .tickF st h src
    gkey := fun value st h src cnt => PhaseGhostP.keyGhostP (h0X wf value) st h src cnt
    gkey_pA := fun _ _ _ _ _ => rfl
    gkey_phase := fun _ _ _ _ _ => rfl
    gtask := fun st h _ => PhaseGhostP.ctaskGhostP st h }

noncomputable def lsPXL (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (codec : Codec.Bytes (Message M CS CL)) :
    LsParams P1 P2 :=
  lsPXWith (lsVGL wf pcall0 codec) wf (fun _ => 0) (fun _ => .tickF)
    (fun st => xsP st ∧ xsL pcall0 codec st) pcall0 codec

abbrev ExtraLL (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) : Prop :=
  ExtraX reqValue wf st ∧ CoverFacts.CommitBound st ∧
    CoverFacts.HonestCommitLearned st ∧ CoverFacts4.AccInv (chainPC pcall0 codec) st ∧
    PendingAcc.PendingAccInv pcall0 codec st ∧ FetchDecideFacts.RetargetInv st ∧
    DecidedSome.ExecGeFrontier st ∧ DecidedSome.DCInv st ∧ (xsP st ∧ xsL pcall0 codec st)

theorem extraLL_of {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
    {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2}
    (h : (lsPXL wf pcall0 codec).extra reqValue st) : ExtraLL wf pcall0 codec st := h

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem hsz_of {h src : NodeID} {ns : Node} (hxL : ExtraL pcall0 codec reqValue st)
    (hall : AllHold st (nextKey st h src)) (hsrc : HonestNode st.nodes h ns) :
    src < lenC st :=
  HeldFacts.heldSrc_lt (heldInv_of hxL) hsrc (hall h ns hsrc)

theorem sendCoversLock_of (hxL : ExtraL pcall0 codec reqValue st)
    (hL2 : ExtraL2Facts.ExtraL2 st) : LiveCtxCore.SendCoversLock st :=
  SendCovers.sendCoversLock_holds st (lockPrecommitted_of hxL)
    (PrecommitCovers.precommitQuorumCovers_of st (ExtraL2Facts.precommitQ_of hL2))
    (ExtraL2Facts.sendFreshTop_of hL2)

theorem srcPickExp_of (h src : NodeID)
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hx : ExtraX reqValue wf st) (hxL : ExtraL pcall0 codec reqValue st)
    (hL2 : ExtraL2Facts.ExtraL2 st)
    (hK : nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src) :
    SrcPick.SrcPickExp (M := M) (CS := CS) h src wf crypto codec st tr qy :=
  SrcPickOf2.srcPickExp_of' h src wf pcall0 crypto codec st tr qy hI.1.1 hq (execLeInv_of hxL)
    (frontierLeDecided_of hxL) (prepGeCommit_of hxL) hx.2.2.2.2.2.2.1
    (LiveCtxInv.votedEntered_of hx.2.2.2.2.2.2.2.2.2.1) (ExtraL2Facts.votedSentHL_of hL2) hK

theorem srcProposes_of (h src : NodeID)
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hx : ExtraX reqValue wf st) (hT : xsP st) (hxL : ExtraL pcall0 codec reqValue st)
    (hall : AllHold st (nextKey st h src))
    (hd : ¬ ExecKey.ExecKey reqValue wf (lenC st) (Ex st) (nextKey st h src))
    (hsz : src < lenC st)
    (hE : SrcPick.SrcPickExp (M := M) (CS := CS) h src wf crypto codec st tr qy) :
    ProposalGuardAt h wf pcall0 crypto codec st tr qy :=
  proposalGuardAt_of h wf pcall0 crypto codec st tr qy
    (srcStepView_of h wf pcall0 crypto codec st tr qy hq.1
      (srcStepViewMsg_holds h wf pcall0 crypto codec st tr qy hq.1))
    (srcGuardRest_of h src wf pcall0 crypto codec st tr qy hq.1 hT.2.2.2.2.2 hall
      hI.2.2.2.2.2.1
      (DecidedAuth.srcPickRest_of_wf h src wf crypto codec st tr qy hI.1.1 (decRecKey_of hxL)
        hT.2.2.2.2.2.2.1 hx.1 hd hsz hE))

theorem newDecided_of (h src : NodeID)
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hxL : ExtraL pcall0 codec reqValue st) (hsz : src < lenC st) :
    ∀ id n n', nodeAt st id = some n →
      nodeAt (nextState wf pcall0 crypto codec st tr qy) id = some n' →
      NewDecidedExec reqValue wf (lenC st)
        (Ex (nextState wf pcall0 crypto codec st tr qy)) n.second n'.second (nextKey st h src) := by
  have hxL' := extraL_next wf pcall0 crypto codec st tr qy hI hq hxL
  have hI' := invarLive_next wf pcall0 crypto codec st tr qy hI hq
  exact newDecided_field (nextKey st h src) (decRecKey_of hxL')
    (DecidedAuth.decidedKeyExec_of hI'.1.1) hsz

theorem pend_le_freeze (h src : NodeID)
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hx : ExtraX reqValue wf st) (hxL : ExtraL pcall0 codec reqValue st)
    (hall : AllHold st (nextKey st h src))
    (hd : ¬ ExecKey.ExecKey reqValue wf (lenC st) (Ex st) (nextKey st h src))
    {ns : Node} (hsrc : HonestNode st.nodes h ns)
    (hD : ¬ ExecKey.ExecKey reqValue wf (lenC st)
      (Ex (nextState wf pcall0 crypto codec st tr qy)) (nextKey st h src)) :
    aheadSumX reqValue wf (lenC st) (nextState wf pcall0 crypto codec st tr qy)
        (nextKey st h src) = aheadSumX reqValue wf (lenC st) st (nextKey st h src) →
      pend reqValue wf (lenC st) (nextState wf pcall0 crypto codec st tr qy)
        (nextKey st h src) ≤ pend reqValue wf (lenC st) st (nextKey st h src) := by
  intro heq
  have hcan : ExecKey.ExpectedCanon reqValue wf (lenC st) st := hx.1
  have harr : AllArrived st (nextKey st h src) :=
    allArrived_of hI.2.2.2.2.2.1 (fun id n hn => hall id n hn)
  have hlen := nodesLen_next wf pcall0 crypto codec st tr qy
  have hrelH := noReleaseK0X_edge wf pcall0 crypto codec st tr qy (lenC st) hI.1.1 hq rfl hcan hd
  have hns := nodesStepX_next wf pcall0 crypto codec st tr qy (nextKey st h src) hI.2.2.1 hrelH
    harr hlen
  have hdown : LiveClosedLS.DecidedDownClosed (Ex st) := LiveClosedLS.decidedDownClosed_of hI
  have hledger := ledgerMono_next wf pcall0 crypto codec st tr qy
  have hF' := freezeHyps_of (value := reqValue) (wf := wf) (size := lenC st)
    wf pcall0 crypto codec st tr qy hI.1.1 hdown hsrc hcan hns heq hD hledger
    (newDecided_of wf pcall0 crypto codec st tr qy h src hI hq hxL
      (hsz_of pcall0 codec st hxL hall hsrc))
  exact pend_le_of_step hF'

theorem ghostOpen_of (h src : NodeID) (t : Nat)
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hX : ExtraLL wf pcall0 codec st)
    (hall : AllHold st (nextKey st h src))
    (hd : ¬ ExecKey.ExecKey reqValue wf (lenC st) (Ex st) (nextKey st h src))
    (hent : ∃ w, EnteredJ st w)
    {ns : Node} (hsrc : HonestNode st.nodes h ns)
    (hKy : nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src)
    (hvg : ∃ v, VgOk st (hK t st h src) v) :
    GhostOpenP wf pcall0 crypto codec st tr qy (hK t) h src := by
  obtain ⟨hx, -, hcl, -, -, -, -, -, hT, hxL, hL2⟩ := hX
  have hcl' := CoverFacts2.honestCommitLearned_next wf pcall0 crypto codec st tr qy hI.1.1 hq.1
    hcl
  exact
    { h0Kept := fun _ => rfl
      vgExists := hvg
      commitLearned := hcl'
      entryLearned := EntryLearned2.honestEntryLearned_next wf pcall0 crypto codec st tr qy
        hI.1.1 hq hT.2.1 hcl'
        (EntryArms3.enterReportsStep_holds wf pcall0 crypto codec st tr qy hI.1.1 hq hI.1.2.2
          hT.1)
      noGapFrom0 := hx.2.2.2.2.1
      chainStable := chainStable_C st
      core := LiveCtxLinks.liveStepCore_final_q wf pcall0 crypto codec st tr qy hq
          (LiveCtxStep.anyEntered_of hent) hx.2.2.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.1
          (LiveCtxInv.votedEntered_of hx.2.2.2.2.2.2.2.2.2.1) hx.2.2.2.2.2.2.2.2.2.2
          (sendCoversLock_of pcall0 codec st hxL hL2)
      srcProposes := fun _ => srcProposes_of wf pcall0 crypto codec st tr qy h src hI hq hx hT hxL
        hall hd (hsz_of pcall0 codec st hxL hall hsrc)
        (srcPickExp_of wf pcall0 crypto codec st tr qy h src hI hq hx hxL hL2 hKy)
      timelyAt := fun _ hw => TimelyParams.timelyAt_final' wf pcall0 crypto codec st tr qy hI hq
        hT.2.2.2.1 hT.2.2.1 hT.2.2.2.2.1 hent hw
      entriesFinite := entriesFinite_of_below
        (TimelyFacts.entryBelowCur_next wf pcall0 crypto codec st tr qy hq hT.2.2.1)
      hent := hent
      srcHonest := ⟨_, PhaseViews.honest_chainSt hsrc⟩ }

theorem k0Proposable_of (h src : NodeID)
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hx : ExtraX reqValue wf st) (hT : xsP st) (hxL : ExtraL pcall0 codec reqValue st)
    (hall : AllHold st (nextKey st h src))
    (hd : ¬ ExecKey.ExecKey reqValue wf (lenC st) (Ex st) (nextKey st h src))
    {ns : Node} (hsrc : HonestNode st.nodes h ns)
    (hl0 : lag reqValue wf (lenC st) st (nextKey st h src) = 0)
    (hl' : lag reqValue wf (lenC st) (nextState wf pcall0 crypto codec st tr qy)
      (nextKey st h src) = 0)
    (hD : ¬ ExecKey.ExecKey reqValue wf (lenC st)
      (Ex (nextState wf pcall0 crypto codec st tr qy)) (nextKey st h src)) :
    K0Proposable wf pcall0 crypto codec st tr qy (nextKey st h src) := by
  have hcan : ExecKey.ExpectedCanon reqValue wf (lenC st) st := hx.1
  have hcan' := ExecKey.expectedCanon_next wf (lenC st) pcall0 crypto codec st tr qy hI.1.1 hq.1
    rfl hcan
  have hpred' : 0 < (nextKey st h src).2 → ExecKey.ExecKey reqValue wf (lenC st)
      (Ex (nextState wf pcall0 crypto codec st tr qy)) (predKey (nextKey st h src)) :=
    fun hpos => execKept_next (value := reqValue) (wf := wf) (size := lenC st)
      wf pcall0 crypto codec st tr qy hI.1.1 (LiveClosedLS.decidedDownClosed_of hI) _
      (pred_execKey_src hcan hsrc hpos)
  refine SrcPickOf.k0Proposable_of_lag (size := lenC st) wf pcall0 crypto codec st tr qy hq hall
    hI.2.2.2.2.2.1 hT.2.2.2.2.2.1 hl0 (decRecKey_of hxL) hT.2.2.2.2.2.2.1
    (DecidedAuth.decidedKeyExec_of hI.1.1) (hsz_of pcall0 codec st hxL hall hsrc)
    (fun hpos => pred_execKey_src hcan hsrc hpos) hd ?_
  intro d n q trctx l0 c l hn hq2 htb hl
  obtain ⟨q3, trctx3, l3, hq3, htb3, -, -, -, hcl⟩ :=
    JoinStep.chainCtx_at wf pcall0 crypto codec st tr qy hq.1 hl hn
  obtain rfl : q = q3 := Option.some.inj (hq2.symm.trans hq3)
  rw [htb] at htb3
  cases htb3
  subst hq2
  exact SrcPickOf.readingsExpected_of wf pcall0 crypto codec st tr q htb hn hq.1 hcl hl' hcan'
    hpred' hD

theorem aheadOpen_of (h src : NodeID)
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hX : ExtraLL wf pcall0 codec st)
    (hall : AllHold st (nextKey st h src))
    (hd : ¬ ExecKey.ExecKey reqValue wf (lenC st) (Ex st) (nextKey st h src))
    (hent : ∃ w, EnteredJ st w)
    {ns : Node} (hsrc : HonestNode st.nodes h ns)
    (hKy : nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src)
    (hl0 : lag reqValue wf (lenC st) st (nextKey st h src) = 0)
    (ha : IsAhead reqValue wf (lenC st) st (nextKey st h src)) :
    AheadOpen wf pcall0 crypto codec st tr qy holderC holderRankC (lenC st) h src := by
  have hX' := hX
  obtain ⟨hx, hcb, -, hacc, hpa, hR, hEG, hDC, hT, hxL, -⟩ := hX'
  exact
    { newDecided := newDecided_of wf pcall0 crypto codec st tr qy h src hI hq hxL
        (hsz_of pcall0 codec st hxL hall hsrc)
      targetsAbove := targetsAboveExec_next wf pcall0 crypto codec st tr qy (lenC st)
        (nextKey st h src) hI.1.1 hq rfl hx.1 hT.2.2.2.2.2.2.1
        (arrivalsAboveExpected_of (extraL_next wf pcall0 crypto codec st tr qy hI hq hxL))
      srcHonest := ⟨ns, hsrc⟩
      stage :=
        { commitBound := hcb
          accInv := hacc
          pendingAcc := hpa _
          fetchOpen := fetchOpenL_of wf pcall0 crypto codec st tr qy _ hI hq
            hx.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.1 hR
          decideOpen := fun hf => decideOpenL_of wf pcall0 crypto codec st tr qy _ _ hI hq hDC hf
          ledgerCovers := hx.2.2.1
          execGeFrontier := hEG
          ghostOpen := fun _ => ghostOpen_of wf pcall0 crypto codec st tr qy h src _ hI hq hX
            hall hd hent hsrc hKy
            (vgExists_tStar h src hI (decRecKey_of hxL) ha hl0) } }

end Steps

theorem viewsStepL {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
    {params : List (Option ImplParameters)} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (Message M CS CL)} :
    ViewsStepAt (lsPXL wf pcall0 codec) wf pcall0 params crypto codec := by
  intro st tr qy h src cnt hp hd
  have hI := hp.1
  have hX : ExtraLL wf pcall0 codec st := hp.2.1
  obtain ⟨hx, -, -, -, -, -, -, -, hT, hxL, hL2⟩ := hX
  have hq : StepQueryValid pcall0 crypto codec st tr qy := ⟨hp.2.2.1, hp.2.2.2.1⟩
  have hdel : DeliverCase st h src := hp.2.2.2.2.1
  have hall : AllHold st (nextKey st h src) := hdel.2
  have hcnt : Task.frontierOf st h src ≤ cnt := Nat.le_of_eq hp.2.2.2.2.2.symm
  have hd' : ¬ ExecKey.ExecKey reqValue wf (lenC st) (Ex st) (nextKey st h src) := hd
  have hcan : ExecKey.ExpectedCanon reqValue wf (lenC st) st := hx.1
  show _ ∨ _ ∨
    (Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt = Task.aComp st h src cnt ∧
      nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src ∧
      ExecKey.ExecKey reqValue wf (lenC (nextState wf pcall0 crypto codec st tr qy))
        (Ex (nextState wf pcall0 crypto codec st tr qy)) (nextKey st h src)) ∨
    lsLess (keyViewsL reqValue wf (lenC (nextState wf pcall0 crypto codec st tr qy)) pcall0 codec
        holderRankC (nextState wf pcall0 crypto codec st tr qy) h src cnt)
      (keyViewsL reqValue wf (lenC st) pcall0 codec holderRankC st h src cnt) ∨
    (keyViewsL reqValue wf (lenC (nextState wf pcall0 crypto codec st tr qy)) pcall0 codec
        holderRankC (nextState wf pcall0 crypto codec st tr qy) h src cnt =
        keyViewsL reqValue wf (lenC st) pcall0 codec holderRankC st h src cnt ∧
      ctaskViewsL reqValue wf (lenC (nextState wf pcall0 crypto codec st tr qy)) pcall0 codec
          holderC .tickF (nextState wf pcall0 crypto codec st tr qy) h src =
        ctaskViewsL reqValue wf (lenC st) pcall0 codec holderC .tickF st h src ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy
        (ctaskViewsL reqValue wf (lenC st) pcall0 codec holderC .tickF st h src))
  rw [lenC_next wf pcall0 crypto codec st tr qy]
  by_cases hA : Task.aComp st h src cnt = 0
  · exact Or.inl (absFair_of_aComp_zero wf pcall0 params crypto codec h src cnt st tr qy hcnt hA)
  obtain ⟨ns, hsrc⟩ := honest_of_aComp_pos (Nat.pos_of_ne_zero hA)
  rcases absFair_or_entered wf pcall0 params crypto codec st tr qy h src cnt hcnt
    hx.2.2.2.2.2.1 hall with hf | hent
  · exact Or.inl hf
  have hl0 : lag reqValue wf (lenC st) st (nextKey st h src) = 0 :=
    lag_zero_of_canon hcan hdel.1
  by_cases hK : nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src
  swap
  · exact Or.inr (Or.inl (aComp_lt_of_nextKey_change wf pcall0 crypto codec st tr qy h src cnt
      (Nat.pos_of_ne_zero hA) hK))
  have hAe := aComp_eq_of_key wf pcall0 crypto codec st tr qy h src cnt (Nat.pos_of_ne_zero hA) hK
  by_cases hD : ExecKey.ExecKey reqValue wf (lenC st)
      (Ex (nextState wf pcall0 crypto codec st tr qy)) (nextKey st h src)
  · exact Or.inr (Or.inr (Or.inl ⟨hAe, hK, hD⟩))
  have hl' : lag reqValue wf (lenC st) (nextState wf pcall0 crypto codec st tr qy)
      (nextKey st h src) = 0 := by
    have := lag_le_next wf pcall0 crypto codec st tr qy (lenC st) h src hI hcan hsrc
    omega
  by_cases ha : IsAhead reqValue wf (lenC st) st (nextKey st h src)
  ·
    exact step_viewsL_ahead wf pcall0 params crypto codec st tr qy holderC .tickF holderRankC
      (lenC st) h src cnt hcnt hI hq rfl hall hcan hl0 ha hd'
      (aheadOpen_of wf pcall0 crypto codec st tr qy h src hI hq hp.2.1 hall hd' hent hsrc hK
        hl0 ha)
  have hp0 : pend reqValue wf (lenC st) st (nextKey st h src) = 0 := by
    by_contra hc; exact ha (show 0 < _ by omega)
  have hpend := pend_le_freeze wf pcall0 crypto codec st tr qy h src hI hq hx hxL hall hd' hsrc hD
  have hv : VPreX wf pcall0 crypto codec st tr qy h src := ⟨hI, hq, hx.1, hall, hd'⟩
  rcases step_views_runP wf pcall0 params crypto codec st tr qy (fun _ => 0) (fun _ => .tickF)
      (lenC st) h src cnt hcnt hI hq rfl hcan hall hd'
    { honestSendOrigin := by
        have hs := SendOrigin.sendOriginInv_next wf (lenC st) pcall0 crypto codec st tr qy hI.1.1
          hq.1 rfl hx.1
          (SendOriginStep.newSendOriginStep_holds wf pcall0 crypto codec st tr qy hI hq)
          hx.2.2.2.1
        exact SendOrigin.honestSendOrigin_of
          (InvarAuthStep.decidedUnique_next wf pcall0 crypto codec st tr qy hI.1.1).2 hs
      decidedNonBatch := RunExec.decidedNonBatch_next wf pcall0 crypto codec st tr qy hI.1 hq
      leaderBehind := SrcPick.leaderBehind_of_pend hp0
      k0Proposable := k0Proposable_of wf pcall0 crypto codec st tr qy h src hI hq hx hT hxL hall
        hd' hsrc hl0 hl' hD
      learnPhase := ⟨fun _ => pend_zero_noExec hp0, fun _ => Nat.le_refl 0⟩
      learnFair := fun h => absurd h (Nat.lt_irrefl 0)
      learnTaskKept := fun _ _ => rfl
      noGapFrom0 := hx.2.2.2.2.1
      chainStable := chainStable_C st
      core := LiveCtxInv.liveStepCore_inv wf pcall0 crypto codec st tr qy h src hv hent
          hx.2.2.2.2.2.2.2.2 hx.2.2.2.2.2.2.1 (sendCoversLock_of pcall0 codec st hxL hL2)
      srcProposes := fun _ _ => srcProposes_of wf pcall0 crypto codec st tr qy h src hI hq hx hT
        hxL hall hd' (hsz_of pcall0 codec st hxL hall hsrc)
        (srcPickExp_of wf pcall0 crypto codec st tr qy h src hI hq hx hxL hL2 hK)
      timelyAt := fun _ hw => TimelyParams.timelyAt_final' wf pcall0 crypto codec st tr qy hI hq
        hT.2.2.2.1 hT.2.2.1 hT.2.2.2.2.1 hent hw
      entriesFinite := entriesFinite_of_below
        (TimelyFacts.entryBelowCur_next wf pcall0 crypto codec st tr qy hq hT.2.2.1)
      hent := hent
      srcHonest := ⟨_, PhaseViews.honest_chainSt hsrc⟩ } with r | r | r | r | ⟨e1, e2, e3⟩
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  · exact Or.inr (Or.inr (Or.inl r))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (keyViewsL_lt_of_P hAe hK hl0 ha hl' hpend r))))
  · have hna' := notAhead_of_P_eq hK ha hpend e1
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨keyViewsL_eq_of_P hK hl0 ha hl' hpend e1,
      ctaskViewsL_eq_of_P hK hl0 ha hl' hna' e2, ?_⟩)))
    rw [ctaskViewsL_P hl0 ha]; exact e3

end PhaseViewsL

end HotStuffLogServiceRestriction
