import Lib4H.HotStuffLogService.MeasureV4
import Lib4H.HotStuffLogService.IndepFacts2
import Lib4H.HotStuffLogService.StoreFacts
import Lib4H.HotStuffLogService.ViewsHyps
import Lib4H.HotStuffLogService.LiveViews

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseViewsX

open LiveRef LiveGlue
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap PhaseViews ViewsHyps ViewsResidue JoinFacts StoreFacts MeasureV4 LiveViews

variable {M CS P1 P2 Nonce : Type}

section Generic

variable (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool)
  (size : NodeID)

theorem staleCountX_eq {st : State P1 P2} {k0 : RClientsAPI.Key} (hsf : SendsFiniteH st)
    {N : Nat} (hN : sendTop st ≤ N) :
    staleCountX value wf size st k0 =
      (List.range N).countP fun u => decide (StaleSendX value wf size st k0 u) := by
  unfold staleCountX
  rw [← List.countP_eq_length_filter]
  exact (countP_range_eq _ (fun u hu => stale_lt_sendTopX hsf (of_decide_eq_true hu)) N hN).symm

theorem staleCountX_le {st st' : State P1 P2} {k0 : RClientsAPI.Key} (hsf : SendsFiniteH st)
    (hsf' : SendsFiniteH st') (htop : sendTop st ≤ sendTop st')
    (himp : ∀ u, StaleSendX value wf size st' k0 u → StaleSendX value wf size st k0 u) :
    staleCountX value wf size st' k0 ≤ staleCountX value wf size st k0 := by
  rw [staleCountX_eq value wf size hsf htop, staleCountX_eq value wf size hsf' (Nat.le_refl _)]
  exact PhaseViews.countP_le_of_imp _ _ _ fun u hu => decide_eq_true (himp u (of_decide_eq_true hu))

theorem staleCountX_lt {st st' : State P1 P2} {k0 : RClientsAPI.Key} (hsf : SendsFiniteH st)
    (hsf' : SendsFiniteH st') (htop : sendTop st ≤ sendTop st')
    (himp : ∀ u, StaleSendX value wf size st' k0 u → StaleSendX value wf size st k0 u)
    {u : View} (hs : StaleSendX value wf size st k0 u)
    (hns : ¬ StaleSendX value wf size st' k0 u) :
    staleCountX value wf size st' k0 < staleCountX value wf size st k0 := by
  rw [staleCountX_eq value wf size hsf htop, staleCountX_eq value wf size hsf' (Nat.le_refl _)]
  exact PhaseViews.countP_lt_of_imp _ _ _
    (fun u hu => decide_eq_true (himp u (of_decide_eq_true hu)))
    (List.mem_range.mpr (Nat.lt_of_lt_of_le (stale_lt_sendTopX hsf hs) htop))
    (decide_eq_true hs) (decide_eq_false hns)

def StaleStepX (st st' : State P1 P2) (k0 : RClientsAPI.Key) : Prop :=
  aheadSumX value wf size st' k0 = aheadSumX value wf size st k0 →
    ¬ ExecKey.ExecKey value wf size (Ex st') k0 →
    ∀ u, StaleSendX value wf size st' k0 u → StaleSendX value wf size st k0 u

def AheadPersistsX (st st' : State P1 P2) (k0 : RClientsAPI.Key) : Prop :=
  aheadSumX value wf size st' k0 = aheadSumX value wf size st k0 →
    ∀ k, AheadAtX st k0 k → ¬ ExecKey.ExecKey value wf size (Ex st) k →
      ¬ ExecKey.ExecKey value wf size (Ex st') k ∧ AheadAtX st' k0 k

def LeaderBehind (st st' : State P1 P2) (k0 : RClientsAPI.Key) : Prop :=
  ∀ u val pf b k, (Ex st).send u = none → (Ex st').send u = some (val, some pf) →
    AbstractChain.blockOf val = some b → blockKey value b = some k → AheadAtX st k0 k →
    ¬ ExecKey.ExecKey value wf size (Ex st) k

theorem aheadPersistsX_of {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (hd : ExecKeptX value wf size (Ex st) (Ex st')) (hns : NodesStepX st st' k0)
    (hfwd : ∀ id n, HonestNode st.nodes id n → ∃ n', HonestNode st'.nodes id n') :
    AheadPersistsX value wf size st st' k0 := by
  rintro heq k ⟨id, n, hn, hk⟩ hnd
  obtain ⟨n', hn'⟩ := hfwd id n hn
  by_cases hx : ExecKey.ExecKey value wf size (Ex st') k
  · have := aheadSumX_lt hd hns (HonestNode.lt hn) (nodeAt_iff.mpr hn) (nodeAt_iff.mpr hn') hk
      (Or.inl ⟨hnd, hx⟩)
    omega
  by_cases hm : k ∈ aheadOf n'.second k0
  · exact ⟨hx, id, n', hn', hm⟩
  · have := aheadSumX_lt hd hns (HonestNode.lt hn) (nodeAt_iff.mpr hn) (nodeAt_iff.mpr hn') hk
      (Or.inr hm)
    omega

noncomputable def keyViewsX (learn : State P1 P2 → Nat) (st : State P1 P2)
    (h src : NodeID) (cnt : ProtocolDefinitions.Counter) : LsPrefix :=
  mk8 (Task.aComp st h src cnt) 4 0
    (aheadSumX value wf size st (nextKey st h src)) (learn st)
    (staleCountX value wf size st (nextKey st h src)) (flagC st) (gapC st)

end Generic

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)
  (learn : State P1 P2 → Nat)
  (learnTask : State P1 P2 → ProofBuilder.AbstractTask Task)

theorem noReleaseK0X_edge (size : NodeID) (hinv : Invar wf pcall0 crypto codec st)
    (hqv : StepQueryValid pcall0 crypto codec st tr qy)
    (hsize : (clSt st).extra.params.issuers = size)
    (hcan : ExecKey.ExpectedCanon reqValue wf size st)
    {k0 : RClientsAPI.Key}
    (hk0 : ¬ ExecKey.ExecKey reqValue wf size (Ex st) k0) :
    NoReleaseK0H wf crypto codec st tr qy k0 :=
  fun _ _ hn _ _ _ hb hr =>
    hk0 (ExecKey.execKey_of_executed wf size pcall0 crypto codec st tr qy hinv hqv.1
      hsize hcan
      hb hn hr)

theorem nodesStepX_next (k0 : RClientsAPI.Key)
    (hheld : HeldOfArrivals st) (hrel : NoReleaseK0H wf crypto codec st tr qy k0)
    (harr : AllArrived st k0)
    (hlen : NodesLen st (nextState wf pcall0 crypto codec st tr qy)) :
    NodesStepX st (nextState wf pcall0 crypto codec st tr qy) k0 := by
  refine ⟨hlen, fun id n' hn' => ?_⟩
  obtain ⟨n, hn, hsub⟩ := IndepFacts2.aheadOf_nextState_sublistH wf pcall0 crypto codec st tr qy
    k0 hheld hrel (nodeAt_iff.mp hn')
  exact ⟨n, nodeAt_iff.mpr hn, hsub (harr id n hn)⟩

theorem views_stepX (size : NodeID) (k0 : RClientsAPI.Key)
    (hinvE : InvarE wf pcall0 crypto codec st)
    (hinv' : Invar wf pcall0 crypto codec (nextState wf pcall0 crypto codec st tr qy))
    (hqv : StepQueryValid pcall0 crypto codec st tr qy)
    (hvi : ViewsInv st)
    (hdown : LiveClosedLS.DecidedDownClosed (Ex st))
    (hf' : CommitsFinite (nextState wf pcall0 crypto codec st tr qy))
    (hsf : SendsFiniteH st) (hsf' : SendsFiniteH (nextState wf pcall0 crypto codec st tr qy))
    (hck : CommitHitKept st (nextState wf pcall0 crypto codec st tr qy))
    (hns : NodesStepX st (nextState wf pcall0 crypto codec st tr qy) k0)
    (hsc : HonestSendCanon reqValue wf size
      (nextState wf pcall0 crypto codec st tr qy))
    (hlearn : LearnPhaseX reqValue wf size learn st
      (nextState wf pcall0 crypto codec st tr qy) k0)
    (hstale : StaleStepX reqValue wf size st
      (nextState wf pcall0 crypto codec st tr qy) k0) :
    let st' := nextState wf pcall0 crypto codec st tr qy
    let V := reqValue
    aheadSumX V wf size st' k0 ≤ aheadSumX V wf size st k0 ∧ baseC st ≤ baseC st' ∧
    (baseC st < baseC st' →
      aheadSumX V wf size st' k0 < aheadSumX V wf size st k0 ∨
      ExecKey.ExecKey V wf size (Ex st') k0 ∨
      (aheadSumX V wf size st' k0 = aheadSumX V wf size st k0 ∧
        staleCountX V wf size st' k0 < staleCountX V wf size st k0)) ∧
    (aheadSumX V wf size st' k0 = aheadSumX V wf size st k0 →
      ¬ ExecKey.ExecKey V wf size (Ex st') k0 →
      learn st' ≤ learn st ∧ staleCountX V wf size st' k0 ≤ staleCountX V wf size st k0) ∧
    (baseC st' = baseC st →
      flagC st' ≤ flagC st ∧ (flagC st' = flagC st → gapC st' ≤ gapC st) ∧
      (flagC st' = flagC st → gapC st' = gapC st → awaitedV3 st' = awaitedV3 st)) := by
  intro st' V
  have hvi' : ViewsInv st' :=
    viewsInv_next wf pcall0 crypto codec st tr qy hinvE hqv.1 hqv.2 hvi
  have hsk : SendsKept (Ex st) (Ex st') := sendsKept_next wf pcall0 crypto codec st tr qy
  have hk : CommitKept st st' := commitKept_next wf pcall0 crypto codec st tr qy hck
  have hdk : ExecKeptX V wf size (Ex st) (Ex st') :=
    execKept_next wf pcall0 crypto codec st tr qy hinvE.1 hdown
  have hle : aheadSumX V wf size st' k0 ≤ aheadSumX V wf size st k0 := aheadSumX_le hdk hns
  have htop : sendTop st ≤ sendTop st' := sendTop_mono hsk hsf'
  have hSle : aheadSumX V wf size st' k0 = aheadSumX V wf size st k0 →
      ¬ ExecKey.ExecKey V wf size (Ex st') k0 →
      staleCountX V wf size st' k0 ≤ staleCountX V wf size st k0 :=
    fun he hd => staleCountX_le V wf size hsf hsf' htop (hstale he hd)
  refine ⟨hle, baseC_mono hk hf', fun hlt => ?_,
    fun he hd => ⟨hlearn.2 he, hSle he hd⟩,
    fun hb => wOfC_step hb (entriesKept_next wf pcall0 crypto codec st tr qy)⟩
  have hsb : SendBeforeCommit st st' :=
    sendBeforeCommit_next wf pcall0 crypto codec st tr qy hinvE hqv.1 hqv.2 hvi.1 hvi.2.1
      hinvE.1.1 hvi.2.2 hsk
  obtain ⟨u, -, -, -, hns', hor⟩ := commit_step_casesX k0 hk hf' hlt
    (commitHitCommitted_of hvi'.1) hvi'.2.1 hinv'.1 hvi'.2.2 hsb hsk hsc
  rcases hor with hst | ⟨k, hnd, hdk', hk0 | ⟨id, n, hn, hx⟩⟩
  · by_cases hd0 : ExecKey.ExecKey V wf size (Ex st') k0
    · exact Or.inr (Or.inl hd0)
    rcases Nat.lt_or_ge (aheadSumX V wf size st' k0) (aheadSumX V wf size st k0) with hl | hge
    · exact Or.inl hl
    have heq : aheadSumX V wf size st' k0 = aheadSumX V wf size st k0 := Nat.le_antisymm hle hge
    exact Or.inr (Or.inr ⟨heq,
      staleCountX_lt V wf size hsf hsf' htop (hstale heq hd0) hst hns'⟩)
  · subst hk0; exact Or.inr (Or.inl hdk')
  · obtain ⟨n', hn'⟩ := honest_fwd wf pcall0 crypto codec st tr qy hn
    exact Or.inl (aheadSumX_lt hdk hns (HonestNode.lt hn) (nodeAt_iff.mpr hn)
      (nodeAt_iff.mpr hn') hx (Or.inl ⟨hnd, hdk'⟩))

theorem staleStepX_next (size : NodeID)
    (hqv : StepQueryValid pcall0 crypto codec st tr qy)
    (hheld : ∀ d n, HonestNode st.nodes d n → HeldOk wf n)
    (k0 : RClientsAPI.Key) (hfin : SendsFiniteH st)
    (hdk : ExecKeptX reqValue wf size (Ex st)
      (Ex (nextState wf pcall0 crypto codec st tr qy)))
    (hns : NodesStepX st (nextState wf pcall0 crypto codec st tr qy) k0)
    (hlb : LeaderBehind reqValue wf size st
      (nextState wf pcall0 crypto codec st tr qy) k0)
    (hk0 : K0Proposable wf pcall0 crypto codec st tr qy k0) :
    StaleStepX reqValue wf size st
      (nextState wf pcall0 crypto codec st tr qy) k0 := by
  have hap := aheadPersistsX_of reqValue wf size hdk hns
    (fun _ _ hn => honest_fwd wf pcall0 crypto codec st tr qy hn)
  intro ha hd u ⟨hb, hs, hng⟩
  have hsk := sendsKept_next wf pcall0 crypto codec st tr qy
  have hck := commitKept_next wf pcall0 crypto codec st tr qy
    (commitHitKept_next wf pcall0 crypto codec st tr qy)
  have hf' := commitsFinite_of (sendsFiniteH_next wf pcall0 crypto codec st tr qy hfin)
  by_cases hs0 : AbstractChain.HonestSend (Ex st) u
  · refine ⟨le_trans (baseC_mono hck hf') hb, hs0, fun hg0 => hng ?_⟩
    obtain ⟨val, pf, b, k, h1, h2, h3, h4, h5⟩ := hg0
    refine ⟨val, pf, b, k, hsk _ _ h1, h2, h3, ?_⟩
    rcases h5 with rfl | h5
    · exact ⟨hd, Or.inl rfl⟩
    · obtain ⟨a1, a2⟩ := hap ha k h5 h4
      exact ⟨a1, Or.inr a2⟩
  · exfalso
    apply hng
    obtain ⟨val, pf, h1⟩ := hs
    have h0 : (Ex st).send u = none := by
      cases e : (Ex st).send u with
      | none => rfl
      | some x =>
        exfalso
        have := h1.symm.trans (hsk _ _ e)
        obtain rfl := Option.some.inj this
        exact hs0 ⟨val, pf, e⟩
    obtain ⟨d, n, q, trctx, l0, b, k, c, l, hn, hq, htb, hl, hb', hk, hu, hc⟩ :=
      ViewsHyps.newSend_cases_local wf pcall0 crypto codec st tr qy hqv.1 hheld k0
        h0 h1
    rcases hc with rfl | hc | hc
    · exact ⟨val, pf, b, k, h1, hb', hk, hd, Or.inl rfl⟩
    · have hA : AheadAtX st k0 k := ⟨d, n, hn, hc⟩
      obtain ⟨a1, a2⟩ := hap ha k hA (hlb u val pf b k h0 h1 hb' hk hA)
      exact ⟨val, pf, b, k, h1, hb', hk, a1, Or.inr a2⟩
    · exact absurd hc (hk0 u val pf h0 h1 d n q trctx l0 c l hn hq htb hl hu)

end Steps

end PhaseViewsX

end HotStuffLogServiceRestriction
