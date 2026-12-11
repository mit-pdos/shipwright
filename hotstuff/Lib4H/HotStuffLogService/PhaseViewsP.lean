import Lib4H.HotStuffLogService.LiveStepP
import Lib4H.HotStuffLogService.MeasureV5
import Lib4H.HotStuffLogService.TimelyParams
import Lib4H.HotStuffLogService.CoverFacts
import Lib4H.HotStuffLogService.ViewsHyps

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseViewsP

open LiveRef LiveGlue
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap PhaseViews ViewsHyps ViewsResidue JoinFacts StoreFacts MeasureV4 LiveViews
open PhaseViewsX MeasureV5 TimelyBase

variable {M CS P1 P2 Nonce : Type}

theorem J_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) : J (nextState wf pcall0 crypto codec st tr qy) = J st :=
  J_congr (TimelyParams.nN_next wf pcall0 crypto codec st tr qy)
    (CoverFacts.delayKept_next wf pcall0 crypto codec st tr qy).1
    (by rw [TimelyParams.params_next])

theorem wJ_next_of_baseC (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hb : baseC (nextState wf pcall0 crypto codec st tr qy) = baseC st) :
    wJ (nextState wf pcall0 crypto codec st tr qy) = wJ st :=
  wJ_eq_of hb (J_next wf pcall0 crypto codec st tr qy)

theorem advReads_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (w : View)
    (hA : AbstractChain.AConclusionAdv (chainPC pcall0 codec) crypto w (chainSt st)
      (JoinStep.chainTr wf crypto codec st tr qy)) :
    ∃ u, w < u ∧ EnteredJ (nextState wf pcall0 crypto codec st tr qy) u := by
  unfold AbstractChain.AConclusionAdv at hA
  revert hA
  cases hb : (JoinStep.chainTr wf crypto codec st tr qy).base with
  | global g => intro hA; exact hA.elim
  | local_ dest ctx l =>
    intro hA
    obtain ⟨m, hm, u, hwu, -, hsome⟩ := hA
    have hloc : AbstractChain.nextNode (chainPC pcall0 codec) crypto (chainSt st)
        (JoinStep.chainTr wf crypto codec st tr qy) dest m =
        AbstractChain.nextNodeLocal (chainPC pcall0 codec) crypto (chainSt st) m
          (JoinStep.chainTr wf crypto codec st tr qy) := by
      unfold AbstractChain.nextNode; simp only [hb]; simp
      intro hl; exact absurd hl (Nat.not_le.mpr (HonestNode.lt hm))
    obtain ⟨n, hn, rfl⟩ := honest_of_chainSt hm
    obtain ⟨n', hn'⟩ := PhaseViews.honest_fwd wf pcall0 crypto codec st tr qy hn
    obtain ⟨n0, hn0, e1, -, -⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
    have h0 : n0 = n := by
      unfold HonestNode at hn hn0
      rw [hn] at hn0
      simpa using hn0.symm
    subst h0
    refine ⟨u, hwu, dest, n', hn', ?_⟩
    rw [e1, hloc]; exact hsome

theorem chainFairAdv (pcall : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    {st st' : State P1 P2} (T : AbstractChain.Transition P1 Nonce)
    (hf : EntriesFinite st) (hent : ∃ w, EnteredJ st w) (hf' : EntriesFinite st')
    (hwJ : wJ st' = wJ st) (hpos : 0 < advC st)
    {b : View} (hgap : ChainNoGapFrom st b) (hb : b ≤ topE st)
    (hfair : AbstractChain.Fair pcall crypto (.advanceF (topE st)) (chainSt st) T)
    (hstable : (chainSt st).stable = true)
    (hcore : AbstractChain.LiveStepCore pcall crypto (chainSt st) T)
    (hread : AbstractChain.AConclusionAdv pcall crypto (topE st) (chainSt st) T →
      ∃ u, topE st < u ∧ EnteredJ st' u) :
    advC st' < advC st := by
  have hprem : AbstractChain.APremiseAdv pcall crypto (topE st) (chainSt st) T := by
    obtain ⟨id, n, hn, he⟩ := topE_entered hf hent
    refine ⟨⟨id, _, honest_chainSt hn, he⟩, fun u hu ⟨id', m, hm, he'⟩ => ?_,
      (noGapFrom_of_chainNoGapFrom hgap).mono hb, hstable, hcore⟩
    obtain ⟨n', hn', rfl⟩ := honest_of_chainSt hm
    exact absurd (topE_max hf ⟨id', n', hn', he'⟩) (Nat.not_le.mpr hu)
  obtain ⟨u, hu, hj⟩ := hread (hfair hprem)
  exact adv_lt_of_new_entry hwJ hpos hu hj hf'

theorem fairPremises_at {st : State P1 P2} (hf : CommitsFinite st) {w : View}
    (hbw : baseC st ≤ w) (hent : EnteredJ st w) {b : View} (hgap : ChainNoGapFrom st b)
    (hb : b ≤ baseC st) :
    (∀ id node, HonestNode (chainSt st).nodes id node → ∀ u, w ≤ u →
      AbstractChain.HonestSend (chainSt st).extra u →
        ((node.views u).commit).isNone = true) ∧
    (∀ id node, HonestNode (chainSt st).nodes id node → ∀ u, w ≤ u →
      AbstractChain.HonestSend (chainSt st).extra u → ∀ p,
        (node.views (u + 1)).entry = some p → ¬ AbstractChain.CommitEntry p u) ∧
    AbstractChain.SomeEntered (chainSt st).nodes w ∧
    AbstractChain.NoGapFrom (chainSt st).nodes w := by
  obtain ⟨id, n, hn, he⟩ := hent
  have hp := fairPremise_of_baseC hf hbw
  refine ⟨fun id m hm u hu hs => ?_, fun id m hm u hu hs => ?_,
    ⟨id, _, honest_chainSt hn, he⟩,
    (noGapFrom_of_chainNoGapFrom hgap).mono (Nat.le_trans hb hbw)⟩
  · obtain ⟨n, hn, rfl⟩ := honest_of_chainSt hm
    exact (hp id n hn u hu hs).1
  · obtain ⟨n, hn, rfl⟩ := honest_of_chainSt hm
    exact (hp id n hn u hu hs).2

theorem chainFairP_views (pcall : AbstractChain.PrivateCall P1) (crypto : Cryptosystem Nonce)
    {st st' : State P1 P2} (T : AbstractChain.Transition P1 Nonce)
    (hf : CommitsFinite st) (hf' : CommitsFinite st') (hsk : SendsKept (Ex st) (Ex st'))
    {w : View} (hbw : baseC st ≤ w) (hent : EnteredJ st w) {b : View}
    (hgap : ChainNoGapFrom st b) (hb : b ≤ baseC st) {q : NodeID}
    (hfair : AbstractChain.Fair pcall crypto (.decideP w q) (chainSt st) T)
    (hstable : (chainSt st).stable = true)
    (hsrc : ∃ node, HonestNode (chainSt st).nodes q node)
    (hlive : AbstractChain.LiveStepP q pcall crypto (chainSt st) T)
    (htimely : AbstractChain.TimelyAt w (chainSt st) T)
    (hread : FairReads pcall crypto st st' T w) :
    baseC st < baseC st' := by
  obtain ⟨p1, p2, p3, p4⟩ := fairPremises_at hf hbw hent hgap hb
  obtain ⟨u, hu, ⟨v, pf, hs⟩, hit⟩ :=
    hread (hfair ⟨p1, p2, p3, p4, hstable, hsrc, hlive, htimely⟩)
  have hcs : CommittedSend st' u := ⟨⟨v, pf, hsk _ _ hs⟩, hit⟩
  rcases Nat.lt_or_ge (baseC st) (baseC st') with h | h
  · exact h
  · exact absurd hcs (baseOf_spec hf' u (Nat.le_trans h (Nat.le_trans hbw hu)))

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)
  (learn : State P1 P2 → Nat)
  (learnTask : State P1 P2 → ProofBuilder.AbstractTask Task)

structure ViewsOpenP (size : NodeID) (h src : NodeID) : Prop where
  honestSendOrigin : HonestSendOrigin reqValue wf size
    (nextState wf pcall0 crypto codec st tr qy)
  decidedNonBatch : ExecKey.DecidedNonBatch reqValue
    (Ex (nextState wf pcall0 crypto codec st tr qy))
  leaderBehind : LeaderBehind reqValue wf size st
    (nextState wf pcall0 crypto codec st tr qy) (nextKey st h src)
  k0Proposable : K0Proposable wf pcall0 crypto codec st tr qy (nextKey st h src)
  learnPhase : LearnPhaseX reqValue wf size learn st
    (nextState wf pcall0 crypto codec st tr qy) (nextKey st h src)
  learnFair : 0 < learn st → ChildFair wf pcall0 crypto codec st tr qy (learnTask st) →
    aheadSumX reqValue wf size (nextState wf pcall0 crypto codec st tr qy)
        (nextKey st h src) = aheadSumX reqValue wf size st (nextKey st h src) →
    learn (nextState wf pcall0 crypto codec st tr qy) < learn st
  learnTaskKept : nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src →
    learn (nextState wf pcall0 crypto codec st tr qy) = learn st →
    learnTask (nextState wf pcall0 crypto codec st tr qy) = learnTask st
  noGapFrom0 : ChainNoGapFrom st 0
  chainStable : st.stable = true → (chainSt st).stable = true
  core : LiveClosedLS.LiveStepCore (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy)
  srcProposes : learn st = 0 → advC st = 0 →
    LiveClosedLS.ProposalGuardAt h wf pcall0 crypto codec st tr qy
  timelyAt : ∀ w, wJ st ≤ w →
    AbstractChain.TimelyAt w (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy)
  entriesFinite : EntriesFinite (nextState wf pcall0 crypto codec st tr qy)
  hent : ∃ w, EnteredJ st w
  srcHonest : ∃ node, HonestNode (chainSt st).nodes h node

theorem step_views_runP (size : NodeID) (h src : NodeID) (cnt : ProtocolDefinitions.Counter)
    (hcnt : Task.frontierOf st h src ≤ cnt)
    (hinv : InvarLive wf pcall0 crypto codec st)
    (hqv : StepQueryValid pcall0 crypto codec st tr qy)
    (hsize : (clSt st).extra.params.issuers = size)
    (hcan : ExecKey.ExpectedCanon reqValue wf size st)
    (hall : AllHold st (nextKey st h src))
    (hk0 : ¬ ExecKey.ExecKey reqValue wf size (Ex st) (nextKey st h src))
    (ho : ViewsOpenP wf pcall0 crypto codec st tr qy learn learnTask size h src) :
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
    Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt < Task.aComp st h src cnt ∨
    (Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt = Task.aComp st h src cnt ∧
      nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src ∧
      ExecKey.ExecKey reqValue wf size
        (Ex (nextState wf pcall0 crypto codec st tr qy)) (nextKey st h src)) ∨
    lsLess (keyViewsP reqValue wf size learn
        (nextState wf pcall0 crypto codec st tr qy) h src cnt)
      (keyViewsP reqValue wf size learn st h src cnt) ∨
    (keyViewsP reqValue wf size learn
        (nextState wf pcall0 crypto codec st tr qy) h src cnt =
        keyViewsP reqValue wf size learn st h src cnt ∧
      ctaskViewsP learn learnTask (nextState wf pcall0 crypto codec st tr qy) h =
        ctaskViewsP learn learnTask st h ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (ctaskViewsP learn learnTask st h)) := by
  by_cases hs : st.stable = false
  · exact Or.inl (absFair_of_not_stable wf pcall0 params crypto codec _ st tr qy hs)
  have hs' : st.stable = true := by simpa using hs
  by_cases hA : Task.aComp st h src cnt = 0
  · exact Or.inl (absFair_of_aComp_zero wf pcall0 params crypto codec h src cnt st tr qy
      hcnt hA)
  right
  by_cases hK : nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src
  swap
  · exact Or.inl (aComp_lt_of_nextKey_change wf pcall0 crypto codec st tr qy h src cnt
      (Nat.pos_of_ne_zero hA) hK)
  right
  have hAe := aComp_eq_of_key wf pcall0 crypto codec st tr qy h src cnt (Nat.pos_of_ne_zero hA) hK
  by_cases hD : ExecKey.ExecKey reqValue wf size
      (Ex (nextState wf pcall0 crypto codec st tr qy)) (nextKey st h src)
  · exact Or.inl ⟨hAe, hK, hD⟩
  right
  have hinv' := invarLive_next wf pcall0 crypto codec st tr qy hinv hqv
  have hheld : ∀ d n, HonestNode st.nodes d n → HeldOk wf n :=
    fun d n hn => (hinv.1.1.2.2.2 d n hn).2.2.2.2.2.2
  have harr : AllArrived st (nextKey st h src) :=
    allArrived_of hinv.2.2.2.2.2.1 (fun id n hn => hall id n hn)
  have hlen := nodesLen_next wf pcall0 crypto codec st tr qy
  have hrelH := noReleaseK0X_edge wf pcall0 crypto codec st tr qy size hinv.1.1 hqv hsize hcan hk0
  have hns := nodesStepX_next wf pcall0 crypto codec st tr qy (nextKey st h src) hinv.2.2.1 hrelH
    harr hlen
  have hdown : LiveClosedLS.DecidedDownClosed (Ex st) := LiveClosedLS.decidedDownClosed_of hinv
  have hdk : ExecKeptX reqValue wf size (Ex st)
      (Ex (nextState wf pcall0 crypto codec st tr qy)) :=
    execKept_next wf pcall0 crypto codec st tr qy hinv.1.1 hdown
  have hsc : HonestSendCanon reqValue wf size
      (nextState wf pcall0 crypto codec st tr qy) :=
    honestSendCanon_of (LogFacts.decided_unique hinv'.1.1.1) ho.decidedNonBatch
      ho.honestSendOrigin
  have hstale := staleStepX_next wf pcall0 crypto codec st tr qy size hqv hheld
    (nextKey st h src)
    hinv.2.2.2.1 hdk hns ho.leaderBehind ho.k0Proposable
  have hfin' := commitsFinite_of (sendsFiniteH_next wf pcall0 crypto codec st tr qy hinv.2.2.2.1)
  obtain ⟨hAle, hBle, hB2, hL, -⟩ := views_stepX wf pcall0 crypto codec st tr qy learn size
    (nextKey st h src) hinv.1 hinv'.1.1 hqv hinv.2.1 hdown hfin' hinv.2.2.2.1 hinv'.2.2.2.1
    (commitHitKept_next wf pcall0 crypto codec st tr qy) hns hsc ho.learnPhase hstale
  have ek : keyViewsP reqValue wf size learn st h src cnt =
      mk8 (Task.aComp st h src cnt) 4 0
        (aheadSumX reqValue wf size st (nextKey st h src))
        (learn st) (staleCountX reqValue wf size st (nextKey st h src))
        (advC st) (gapP st) := rfl
  have ek' : keyViewsP reqValue wf size learn
      (nextState wf pcall0 crypto codec st tr qy) h src cnt =
      mk8 (Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt) 4 0
        (aheadSumX reqValue wf size (nextState wf pcall0 crypto codec st tr qy)
          (nextKey st h src))
        (learn (nextState wf pcall0 crypto codec st tr qy))
        (staleCountX reqValue wf size (nextState wf pcall0 crypto codec st tr qy)
          (nextKey st h src))
        (advC (nextState wf pcall0 crypto codec st tr qy))
        (gapP (nextState wf pcall0 crypto codec st tr qy)) := by
    rw [keyViewsP, hK]
  rw [ek, ek', hAe]
  rcases Nat.lt_or_ge (aheadSumX reqValue wf size
      (nextState wf pcall0 crypto codec st tr qy) (nextKey st h src))
      (aheadSumX reqValue wf size st (nextKey st h src)) with h1 | h1
  · exact Or.inl (lex_lt_at3 rfl rfl rfl h1)
  have ea : aheadSumX reqValue wf size (nextState wf pcall0 crypto codec st tr qy)
      (nextKey st h src) = aheadSumX reqValue wf size st (nextKey st h src) :=
    Nat.le_antisymm hAle h1
  obtain ⟨hl, hsl⟩ := hL ea hD
  rcases Nat.lt_or_ge (learn (nextState wf pcall0 crypto codec st tr qy)) (learn st) with h2 | h2
  · exact Or.inl (lex_lt_at4 rfl rfl rfl ea h2)
  have el : learn (nextState wf pcall0 crypto codec st tr qy) = learn st := by omega
  rcases Nat.lt_or_ge (staleCountX reqValue wf size
      (nextState wf pcall0 crypto codec st tr qy) (nextKey st h src))
      (staleCountX reqValue wf size st (nextKey st h src)) with h3 | h3
  · exact Or.inl (lex_lt_at5 rfl rfl rfl ea el h3)
  have es : staleCountX reqValue wf size
      (nextState wf pcall0 crypto codec st tr qy) (nextKey st h src) =
      staleCountX reqValue wf size st (nextKey st h src) := by omega
  have eb : baseC (nextState wf pcall0 crypto codec st tr qy) = baseC st := by
    rcases Nat.lt_or_ge (baseC st) (baseC (nextState wf pcall0 crypto codec st tr qy)) with hb | hb
    · rcases hB2 hb with x | x | x
      · omega
      · exact absurd x hD
      · omega
    · exact Nat.le_antisymm hb hBle
  have hwJ := wJ_next_of_baseC wf pcall0 crypto codec st tr qy eb
  have hek := entriesKept_next wf pcall0 crypto codec st tr qy
  have hf := entriesFinite_of hek ho.entriesFinite
  obtain ⟨hf1, hf2, hf3⟩ := measure_stepP h hwJ hek ho.entriesFinite
  rcases Nat.lt_or_ge (advC (nextState wf pcall0 crypto codec st tr qy)) (advC st) with h4 | h4
  · exact Or.inl (lex_lt_at6 rfl rfl rfl ea el es h4)
  have ef : advC (nextState wf pcall0 crypto codec st tr qy) = advC st := by omega
  have hg := hf2 ef
  rcases Nat.lt_or_ge (gapP (nextState wf pcall0 crypto codec st tr qy)) (gapP st) with h5 | h5
  · exact Or.inl (lex_lt_at7 rfl rfl rfl ea el es ef h5)
  have eg : gapP (nextState wf pcall0 crypto codec st tr qy) = gapP st := by omega
  have ew := hf3 ef eg
  right
  have ec : ctaskViewsP learn learnTask st h =
      if 0 < learn st then learnTask st else chainTask (awaitedV5 st h) := rfl
  have ec' : ctaskViewsP learn learnTask (nextState wf pcall0 crypto codec st tr qy) h =
      if 0 < learn st then learnTask st else chainTask (awaitedV5 st h) := by
    rw [ctaskViewsP, el, ew, ho.learnTaskKept hK el]
  refine ⟨by rw [ea, el, es, ef, eg], by rw [ec, ec'], ?_⟩
  rw [ec]
  intro hcf
  by_cases hlp : 0 < learn st
  · rw [if_pos hlp] at hcf
    have := ho.learnFair hlp hcf ea
    omega
  rw [if_neg hlp] at hcf
  have hwake := LiveClosedLS.wakeCovered_of wf pcall0 crypto codec st tr qy hinv hqv
  by_cases h0 : advC st = 0
  · have haw : awaitedV5 st h = .decideP (wPOf st) h := by
      unfold awaitedV5; rw [if_pos h0]
    rw [haw] at hcf
    have hcf' := (childFair_chain wf pcall0 crypto codec st tr qy _).1 hcf
    obtain ⟨hwle, hwent, -⟩ := wPOf_spec_of_adv_zero hf h0
    have hbw : baseC st ≤ wPOf st := Nat.le_trans (Nat.le_add_right (baseC st) (J st)) hwle
    have := chainFairP_views (chainPC pcall0 codec) crypto
      (JoinStep.chainTr wf crypto codec st tr qy) (commitsFinite_of hinv.2.2.2.1) hfin'
      (sendsKept_next wf pcall0 crypto codec st tr qy) hbw hwent ho.noGapFrom0 (Nat.zero_le _)
      hcf' (ho.chainStable hs') ho.srcHonest
      (LiveClosedLS.liveStepP_of h wf pcall0 crypto codec st tr qy ho.core
        (ho.srcProposes (by omega) h0) hwake)
      (ho.timelyAt _ hwle) (fairReads_next wf pcall0 crypto codec st tr qy _)
    exact absurd eb (Nat.ne_of_lt this).symm
  · have haw : awaitedV5 st h = .advanceF (topE st) := by
      unfold awaitedV5; rw [if_neg h0]
    rw [haw] at hcf
    have hcf' := (childFair_chain wf pcall0 crypto codec st tr qy _).1 hcf
    have := chainFairAdv (chainPC pcall0 codec) crypto
      (JoinStep.chainTr wf crypto codec st tr qy) hf ho.hent ho.entriesFinite hwJ
      (Nat.pos_of_ne_zero h0) ho.noGapFrom0 (Nat.zero_le _) hcf' (ho.chainStable hs')
      (LiveClosedLS.chainCore_of wf pcall0 crypto codec st tr qy ho.core hwake)
      (advReads_next wf pcall0 crypto codec st tr qy _)
    omega

end Steps

end PhaseViewsP

end HotStuffLogServiceRestriction
