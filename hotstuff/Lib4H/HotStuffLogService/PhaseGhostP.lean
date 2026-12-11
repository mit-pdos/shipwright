import Lib4H.HotStuffLogService.PhaseGhost
import Lib4H.HotStuffLogService.PhaseViewsP

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseGhostP

open LiveRef LiveGlue LiveTaskLS
open Measure MeasureV2 MeasureV3 LiveCommitHit LiveGap PhaseViews ViewsHyps LiveViews
open PhaseCover CoverFacts IndepFacts
open PhaseViewsX MeasureV5 TimelyBase PhaseGhost PhaseViewsP

variable {M CS P1 P2 Nonce : Type}

noncomputable def keyGhostP (h0 : State P1 P2 → NodeID → NodeID → Nat) (st : State P1 P2)
    (h src : NodeID) (cnt : ProtocolDefinitions.Counter) : LsPrefix :=
  mk8 (Task.aComp st h src cnt) 3 (vgOf st (h0 st h src) - baseC st) (advC st) (gapP st) 0 0 0

noncomputable def ctaskGhostP (st : State P1 P2) (h : NodeID) :
    ProofBuilder.AbstractTask Task :=
  chainTask (awaitedV5 st h)

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

structure GhostOpenP (h0 : State P1 P2 → NodeID → NodeID → Nat) (h src : NodeID) : Prop where
  h0Kept : nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src →
    h0 (nextState wf pcall0 crypto codec st tr qy) h src = h0 st h src
  vgExists : ∃ v, VgOk st (h0 st h src) v
  commitLearned : HonestCommitLearned (nextState wf pcall0 crypto codec st tr qy)
  entryLearned : HonestEntryLearned (nextState wf pcall0 crypto codec st tr qy)
  noGapFrom0 : ChainNoGapFrom st 0
  chainStable : st.stable = true → (chainSt st).stable = true
  core : LiveClosedLS.LiveStepCore (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy)
  srcProposes : advC st = 0 → LiveClosedLS.ProposalGuardAt h wf pcall0 crypto codec st tr qy
  timelyAt : ∀ w, wJ st ≤ w →
    AbstractChain.TimelyAt w (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy)
  entriesFinite : EntriesFinite (nextState wf pcall0 crypto codec st tr qy)
  hent : ∃ w, EnteredJ st w
  srcHonest : ∃ node, HonestNode (chainSt st).nodes h node

theorem step_ghostP (h0 : State P1 P2 → NodeID → NodeID → Nat) (h src : NodeID)
    (cnt : ProtocolDefinitions.Counter)
    (hcnt : Task.frontierOf st h src ≤ cnt)
    (hinv : InvarLive wf pcall0 crypto codec st)
    (hqv : StepQueryValid pcall0 crypto codec st tr qy)
    (ho : GhostOpenP wf pcall0 crypto codec st tr qy h0 h src) :
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
    Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt < Task.aComp st h src cnt ∨
    (Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt = Task.aComp st h src cnt ∧
      nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src ∧
      ∃ n, CoverHolds (nextState wf pcall0 crypto codec st tr qy)
        (h0 (nextState wf pcall0 crypto codec st tr qy) h src) n) ∨
    lsLess (keyGhostP h0 (nextState wf pcall0 crypto codec st tr qy) h src cnt)
      (keyGhostP h0 st h src cnt) ∨
    (keyGhostP h0 (nextState wf pcall0 crypto codec st tr qy) h src cnt = keyGhostP h0 st h src cnt ∧
      ctaskGhostP (nextState wf pcall0 crypto codec st tr qy) h = ctaskGhostP st h ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (ctaskGhostP st h)) := by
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
  have hh := ho.h0Kept hK
  by_cases hX : ∃ n, CoverHolds (nextState wf pcall0 crypto codec st tr qy)
      (h0 (nextState wf pcall0 crypto codec st tr qy) h src) n
  · exact Or.inl ⟨hAe, hK, hX⟩
  right
  rw [hh] at hX
  have hinv' := invarLive_next wf pcall0 crypto codec st tr qy hinv hqv
  have hvg := vgOf_spec ho.vgExists
  have hvg' := vgOk_next wf pcall0 crypto codec st tr qy hvg
  have hle' : (vgOf (nextState wf pcall0 crypto codec st tr qy) (h0 st h src) : Nat) ≤
      vgOf st (h0 st h src) := vgOf_le hvg'
  have hcov : ∀ u, vgOf st (h0 st h src) ≤ u →
      ¬ CommitHit (nextState wf pcall0 crypto codec st tr qy) u := fun u hu hit =>
    hX (coverHolds_of_hit hinv' ho.commitLearned ho.entryLearned hvg' hu hit)
  have hk : CommitKept st (nextState wf pcall0 crypto codec st tr qy) := by
    rintro u ⟨⟨v, pf, hsd⟩, hit⟩
    exact ⟨⟨v, pf, sendsKept_next wf pcall0 crypto codec st tr qy _ _ hsd⟩,
      commitHitKept_next wf pcall0 crypto codec st tr qy u hit⟩
  have hfin' : CommitsFinite (nextState wf pcall0 crypto codec st tr qy) :=
    commitsFinite_of (sendsFiniteH_next wf pcall0 crypto codec st tr qy hinv.2.2.2.1)
  have hbm := baseC_mono hk hfin'
  have ek' : keyGhostP h0 (nextState wf pcall0 crypto codec st tr qy) h src cnt =
      mk8 (Task.aComp st h src cnt) 3
        (vgOf (nextState wf pcall0 crypto codec st tr qy) (h0 st h src) -
          baseC (nextState wf pcall0 crypto codec st tr qy))
        (advC (nextState wf pcall0 crypto codec st tr qy))
        (gapP (nextState wf pcall0 crypto codec st tr qy)) 0 0 0 := by
    rw [keyGhostP, hh, hAe]
  rw [ek', keyGhostP]
  rcases Nat.lt_or_ge (baseC st) (baseC (nextState wf pcall0 crypto codec st tr qy)) with hb | hb
  ·
    obtain ⟨-, hcs, -⟩ := baseC_change hk hfin' hb
    have hlt : (baseC (nextState wf pcall0 crypto codec st tr qy) : Nat) - 1 <
        vgOf st (h0 st h src) := by
      by_contra hc
      exact hcov _ (Nat.le_of_not_lt hc) hcs.2
    have hcle : baseC (nextState wf pcall0 crypto codec st tr qy) ≤ vgOf st (h0 st h src) :=
      Nat.le_of_pred_lt hlt
    have hlt2 : vgOf (nextState wf pcall0 crypto codec st tr qy) (h0 st h src) -
        baseC (nextState wf pcall0 crypto codec st tr qy) < vgOf st (h0 st h src) - baseC st :=
      Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hle' _)
        (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hb hcle) hb)
    exact Or.inl (lex_lt_at2 rfl rfl hlt2)
  have eb : baseC (nextState wf pcall0 crypto codec st tr qy) = baseC st :=
    Nat.le_antisymm hb hbm
  rcases Nat.lt_or_ge (vgOf (nextState wf pcall0 crypto codec st tr qy) (h0 st h src) -
      baseC (nextState wf pcall0 crypto codec st tr qy))
      (vgOf st (h0 st h src) - baseC st) with h1 | h1
  · exact Or.inl (lex_lt_at2 rfl rfl h1)
  have e1 : vgOf (nextState wf pcall0 crypto codec st tr qy) (h0 st h src) -
      baseC (nextState wf pcall0 crypto codec st tr qy) = vgOf st (h0 st h src) - baseC st :=
    Nat.le_antisymm (by rw [eb]; exact Nat.sub_le_sub_right hle' _) h1
  have hwJ := wJ_next_of_baseC wf pcall0 crypto codec st tr qy eb
  have hek := entriesKept_next wf pcall0 crypto codec st tr qy
  have hf := entriesFinite_of hek ho.entriesFinite
  obtain ⟨hf1, hf2, hf3⟩ := measure_stepP h hwJ hek ho.entriesFinite
  rcases Nat.lt_or_ge (advC (nextState wf pcall0 crypto codec st tr qy)) (advC st) with h4 | h4
  · exact Or.inl (lex_lt_at3 rfl rfl e1 h4)
  have ef : advC (nextState wf pcall0 crypto codec st tr qy) = advC st := by omega
  have hg := hf2 ef
  rcases Nat.lt_or_ge (gapP (nextState wf pcall0 crypto codec st tr qy)) (gapP st) with h5 | h5
  · exact Or.inl (lex_lt_at4 rfl rfl e1 ef h5)
  have eg : gapP (nextState wf pcall0 crypto codec st tr qy) = gapP st := by omega
  have ew := hf3 ef eg
  right
  refine ⟨by rw [e1, ef, eg], by rw [ctaskGhostP, ctaskGhostP, ew], ?_⟩
  intro hcf
  rw [ctaskGhostP] at hcf
  have hwake := LiveClosedLS.wakeCovered_of wf pcall0 crypto codec st tr qy hinv hqv
  by_cases hz : advC st = 0
  · have haw : awaitedV5 st h = .decideP (wPOf st) h := by
      unfold awaitedV5; rw [if_pos hz]
    rw [haw] at hcf
    have hcf' := (childFair_chain wf pcall0 crypto codec st tr qy _).1 hcf
    obtain ⟨hwle, hwent, -⟩ := wPOf_spec_of_adv_zero hf hz
    have hbw : baseC st ≤ wPOf st := Nat.le_trans (Nat.le_add_right (baseC st) (J st)) hwle
    have := chainFairP_views (chainPC pcall0 codec) crypto
      (JoinStep.chainTr wf crypto codec st tr qy) (commitsFinite_of hinv.2.2.2.1) hfin'
      (sendsKept_next wf pcall0 crypto codec st tr qy) hbw hwent ho.noGapFrom0 (Nat.zero_le _)
      hcf' (ho.chainStable hs') ho.srcHonest
      (LiveClosedLS.liveStepP_of h wf pcall0 crypto codec st tr qy ho.core
        (ho.srcProposes hz) hwake)
      (ho.timelyAt _ hwle) (fairReads_next wf pcall0 crypto codec st tr qy _)
    exact absurd eb (Nat.ne_of_lt this).symm
  · have haw : awaitedV5 st h = .advanceF (topE st) := by
      unfold awaitedV5; rw [if_neg hz]
    rw [haw] at hcf
    have hcf' := (childFair_chain wf pcall0 crypto codec st tr qy _).1 hcf
    have := chainFairAdv (chainPC pcall0 codec) crypto
      (JoinStep.chainTr wf crypto codec st tr qy) hf ho.hent ho.entriesFinite hwJ
      (Nat.pos_of_ne_zero hz) ho.noGapFrom0 (Nat.zero_le _) hcf' (ho.chainStable hs')
      (LiveClosedLS.chainCore_of wf pcall0 crypto codec st tr qy ho.core hwake)
      (advReads_next wf pcall0 crypto codec st tr qy _)
    omega

end Steps

end PhaseGhostP

end HotStuffLogServiceRestriction
