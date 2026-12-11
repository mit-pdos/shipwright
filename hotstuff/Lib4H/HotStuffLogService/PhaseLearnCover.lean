import Lib4H.HotStuffLogService.PendingKept
import Lib4H.HotStuffLogService.LearnArms2

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseLearnCover

open LiveRef LiveGlue LiveViews LiveTaskLS PhaseCover CoverFacts MeasureV3 Measure InvarChain
open PendingKept LearnArms

variable {M CS P1 P2 Nonce : Type}

abbrev hK (t : Nat) : State P1 P2 → NodeID → NodeID → Nat := fun _ _ _ => t

noncomputable def coverKey (pcall0 : PrePrivateCall M CS CL P1 P2)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) (x : NodeID) (t : Nat) : Nat :=
  coverM (CoverFacts4.PCa (chainPC pcall0 codec) st) (hK t) st x x 0

noncomputable def coverTaskL (pcall0 : PrePrivateCall M CS CL P1 P2)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) (x : NodeID) (t : Nat) :
    ProofBuilder.AbstractTask Task :=
  coverTask (CoverFacts4.PCa (chainPC pcall0 codec) st) (hK t) st x x 0

theorem cover_coreN (PC : AbstractChainState.QC → Prop)
    (h0 : State P1 P2 → NodeID → NodeID → Nat) (st st' : State P1 P2) (h src : NodeID)
    (Fair : ProofBuilder.AbstractTask Task → Prop)
    (hh : h0 st' h src = h0 st h src)
    (hex : ∃ n, CoverHolds st (h0 st h src) n)
    (hkept : ∀ n, CoverHolds st (h0 st h src) n → CoverHolds st' (h0 st h src) n)
    (hD : delayN st' = delayN st) (hTm : timeN st ≤ timeN st')
    (hbound : ∀ t : Nat, PendingCover PC h0 st' h src t → t ≤ timeN st' + delayN st')
    (hpk : ∀ t : Nat, PendingCover PC h0 st h src t → ∃ t' : Nat, t' ≤ t ∧ PendingCover PC h0 st' h src t')
    (htick : ∀ t : Nat, PendingCover PC h0 st h src t → Fair .tickF →
      ∃ t' : Nat, t' ≤ t ∧ t' + 1 - timeN st' < t + 1 - timeN st ∧
        PendingCover PC h0 st' h src t')
    (hlearn : Fair (.extraF (.first (.second
      (AbstractChainState.Task.learnF h (holderCover h0 st h src))))) →
      ∃ t, PendingCover PC h0 st' h src t) :
    coverM PC h0 st' h src 0 < coverM PC h0 st h src 0 ∨
    (coverM PC h0 st' h src 0 = coverM PC h0 st h src 0 ∧
      coverTask PC h0 st' h src 0 = coverTask PC h0 st h src 0 ∧
      ¬ Fair (coverTask PC h0 st h src 0)) := by
  by_cases hp : ∃ t, PendingCover PC h0 st h src t
  · have hMst : coverM PC h0 st h src 0 = Nat.find hp + 1 - timeN st := by
      simp only [coverM, dif_pos hp]
    have hTst : coverTask PC h0 st h src 0 = .tickF := by simp only [coverTask, if_pos hp]
    obtain ⟨t', ht'le, hp'⟩ := hpk _ (Nat.find_spec hp)
    have ht'N : @LE.le Nat _ t' (Nat.find hp) := ht'le
    have hp2 : ∃ t, PendingCover PC h0 st' h src t := ⟨t', hp'⟩
    have hMst' : coverM PC h0 st' h src 0 = Nat.find hp2 + 1 - timeN st' := by
      simp only [coverM, dif_pos hp2]
    have hTst' : coverTask PC h0 st' h src 0 = .tickF := by simp only [coverTask, if_pos hp2]
    have hle : Nat.find hp2 ≤ t' := Nat.find_min' hp2 hp'
    by_cases hlt : Nat.find hp2 + 1 - timeN st' < Nat.find hp + 1 - timeN st
    · left; rw [hMst, hMst']; exact hlt
    · right
      have hMe : Nat.find hp2 + 1 - timeN st' = Nat.find hp + 1 - timeN st := by
        omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hMst, hMst', hMe]
      · rw [hTst, hTst']
      · intro hf
        rw [hTst] at hf
        obtain ⟨t'', h1, h2, h3⟩ := htick _ (Nat.find_spec hp) hf
        have h4 : Nat.find hp2 ≤ t'' := Nat.find_min' hp2 h3
        have h1N : @LE.le Nat _ t'' (Nat.find hp) := h1
        omega
  · have hMst : coverM PC h0 st h src 0 = delayN st + 2 + holderCover h0 st h src := by
      simp only [coverM, dif_neg hp]
    have hTst : coverTask PC h0 st h src 0 = .extraF (.first (.second
        (AbstractChainState.Task.learnF h (holderCover h0 st h src)))) := by
      simp only [coverTask, if_neg hp]
    by_cases hp2 : ∃ t, PendingCover PC h0 st' h src t
    · have hMst' : coverM PC h0 st' h src 0 = Nat.find hp2 + 1 - timeN st' := by
        simp only [coverM, dif_pos hp2]
      have hb : @LE.le Nat _ (Nat.find hp2) (timeN st' + delayN st') :=
        hbound _ (Nat.find_spec hp2)
      left; rw [hMst, hMst']; omega
    · have hMst' : coverM PC h0 st' h src 0 =
          delayN st' + 2 + holderCover h0 st' h src := by
        simp only [coverM, dif_neg hp2]
      have hTst' : coverTask PC h0 st' h src 0 = .extraF (.first (.second
          (AbstractChainState.Task.learnF h (holderCover h0 st' h src)))) := by
        simp only [coverTask, if_neg hp2]
      have hn : CoverHolds st' (h0 st' h src) (holderCover h0 st h src) := by
        rw [hh]; exact hkept _ (holderCover_spec hex)
      have hhold : @LE.le Nat _ (holderCover h0 st' h src) (holderCover h0 st h src) :=
        holderCover_le hn
      by_cases hlt : @LT.lt Nat _ (holderCover h0 st' h src) (holderCover h0 st h src)
      · left; rw [hMst, hMst']; omega
      · right
        have hHe : @Eq Nat (holderCover h0 st' h src) (holderCover h0 st h src) := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [hMst, hMst', hHe, hD]
        · rw [hTst, hTst', hHe]
        · intro hf
          rw [hTst] at hf
          exact hp2 (hlearn hf)

theorem cover_coreSN (PC PC' : AbstractChainState.QC → Prop)
    (h0 : State P1 P2 → NodeID → NodeID → Nat) (st st' : State P1 P2) (h src : NodeID)
    (hmono : ∀ cv, PC cv → PC' cv)
    (Fair : ProofBuilder.AbstractTask Task → Prop)
    (hh : h0 st' h src = h0 st h src)
    (hex : ∃ n, CoverHolds st (h0 st h src) n)
    (hkept : ∀ n, CoverHolds st (h0 st h src) n → CoverHolds st' (h0 st h src) n)
    (hD : delayN st' = delayN st) (hTm : timeN st ≤ timeN st')
    (hbound : ∀ t : Nat, PendingCover PC h0 st' h src t → t ≤ timeN st' + delayN st')
    (hbound' : ∀ t : Nat, PendingCover PC' h0 st' h src t → t ≤ timeN st' + delayN st')
    (hpk : ∀ t : Nat, PendingCover PC h0 st h src t → ∃ t' : Nat, t' ≤ t ∧ PendingCover PC h0 st' h src t')
    (htick : ∀ t : Nat, PendingCover PC h0 st h src t → Fair .tickF →
      ∃ t' : Nat, t' ≤ t ∧ t' + 1 - timeN st' < t + 1 - timeN st ∧
        PendingCover PC h0 st' h src t')
    (hlearn : Fair (.extraF (.first (.second
      (AbstractChainState.Task.learnF h (holderCover h0 st h src))))) →
      ∃ t, PendingCover PC h0 st' h src t) :
    coverM PC' h0 st' h src 0 < coverM PC h0 st h src 0 ∨
    (coverM PC' h0 st' h src 0 = coverM PC h0 st h src 0 ∧
      coverTask PC' h0 st' h src 0 = coverTask PC h0 st h src 0 ∧
      ¬ Fair (coverTask PC h0 st h src 0)) := by
  have R := cover_coreN PC h0 st st' h src Fair hh hex hkept hD hTm hbound hpk htick hlearn
  rcases CoverFacts3.coverM_mono hmono h0 st' h src 0 hbound' with hl | ⟨he, het⟩
  · left
    rcases R with hR | ⟨he1, _, _⟩
    · omega
    · omega
  · rw [he, het]; exact R

theorem pendingKept_x (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h0 : State P1 P2 → NodeID → NodeID → Nat) (h src : NodeID) {t : Time}
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hsrc : ∃ n, HonestNode st.nodes h n)
    (hnc' : ¬ CoveredAt h0 (nextState wf pcall0 crypto codec st tr qy) h src)
    (hh0 : h0 (nextState wf pcall0 crypto codec st tr qy) h src = h0 st h src)
    (hacc : PendingAcc pcall0 codec st h)
    (hp : PendingCover (CoverFacts4.PCa (chainPC pcall0 codec) st) h0 st h src t) :
    ∃ t', t' ≤ t ∧ PendingCover (CoverFacts4.PCa (chainPC pcall0 codec) st) h0 (nextState wf pcall0 crypto codec st tr qy) h src t' := by
  obtain ⟨c, hr, hcov⟩ := hp
  obtain ⟨n, hn⟩ := hsrc
  rcases reach_step (csPC pcall0 codec) crypto (csSt st) (JoinStep.csTr wf crypto codec st tr qy)
      h c ⟨_, CoverFacts.honest_cs_fwd hn⟩ hr with ⟨t', hle, hr'⟩ | ⟨ctx, l, msg, x, hb, he, hc⟩
  · refine ⟨t', hle, c, ?_, ?_⟩
    · rw [LearnArms.cs_extra_eq wf pcall0 crypto codec st tr qy]; exact hr'
    · rw [hh0]
      exact hcov
  · exfalso
    apply hnc'
    obtain ⟨v, hpca⟩ := hacc c t hr
    have hck := CoverFacts4.commitCheckComplete_pca wf pcall0 crypto codec st tr qy hq hn hb c v hpca
    obtain ⟨n', hn'⟩ := IndepFacts.honest_next wf pcall0 crypto codec st tr qy hn
    have e2 := (JoinFacts.node_join wf pcall0 crypto codec st tr qy hn hn').1
    obtain ⟨cv', hcv', hle⟩ := cs_pushed_commitQC (csPC pcall0 codec) crypto (csSt st)
      (JoinStep.csTr wf crypto codec st tr qy) h n.first.second hb he hc hck
    rw [← e2] at hcv'
    have hI' := LiveRef.invarLive_next wf pcall0 crypto codec st tr qy hI hq
    have hP' := LearnArms2.honestCommitPCs_of hI' h _ cv' (CoverFacts.honest_cs_fwd hn') hcv'
    obtain ⟨cv, hcv, hv, b, hb0, hle0⟩ := hcov
    have hP := CoverFacts3.pcs_next wf pcall0 crypto codec st tr qy hcv.1
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hP'.1
    refine ⟨n', hn', b'.height, ?_, ?_⟩
    · show (n'.first.second.commitQC.bind fun q => (HotStuffBlock.blockOfValue q.2).map (·.height)) = _
      rw [hcv']
      show (HotStuffBlock.blockOfValue cv'.2).map (·.height) = _
      rw [show HotStuffBlock.blockOfValue cv'.2 = some b' from hb']
      rfl
    · rw [hh0]
      exact Nat.le_trans hle0 (commitHeight_mono_at hI'.1.1.1 hP.2.2 (hP.2.1.trans hb0)
        (hP'.2.1.trans hb') (Nat.le_trans hv hle))

theorem learnArms_x (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h0 : State P1 P2 → NodeID → NodeID → Nat) (h src : NodeID)
    (hsrc : ∃ n, HonestNode st.nodes h n) (hnc : ¬ CoveredAt h0 st h src) (hs : st.stable = true)
    (hh : ∃ n, CoverHolds st (h0 st h src) n)
    (hh0 : h0 (nextState wf pcall0 crypto codec st tr qy) h src = h0 st h src)
    (hmono : HonestCommitMono st) {PC : AbstractChainState.QC → Prop}
    (hpcs : ∀ id n cv, HonestNode (csSt st).nodes id n → n.commitQC = some cv → PC cv)
    (hsh : SendsHonest wf crypto codec st tr qy)
    (hf : ChildFair wf pcall0 crypto codec st tr qy (.extraF (.first (.second
      (AbstractChainState.Task.learnF h (holderCover h0 st h src)))))) :
    ∃ t, PendingCover PC h0 (nextState wf pcall0 crypto codec st tr qy) h src t := by
  obtain ⟨hnode, cv, hH, hq, ⟨b, hb, hle⟩, hLE⟩ :=
    learnEnabled_cover h0 st (JoinStep.csTr wf crypto codec st tr qy) h src hsrc hnc hh hmono hs
  obtain ⟨c, hsc, hge⟩ := ((childFair_cs wf pcall0 crypto codec st tr qy _).1 hf) cv hLE
  obtain ⟨n, hn⟩ := hsrc
  obtain ⟨t, ht⟩ := arms_of_sends (csPC pcall0 codec) crypto (csSt st) _ h c
    ⟨_, CoverFacts.honest_cs_fwd hn⟩ (hsh _ hsc) hs hsc
  refine ⟨t, c, ?_, ?_⟩
  · rw [cs_extra_eq]; exact ht
  · rw [hh0]; exact ⟨cv, hpcs _ _ _ hH hq, hge, b, hb, hle⟩

theorem cover_core (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (x : NodeID) (t : Nat)
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hs : st.stable = true)
    (hCB : CommitBound st) (hAcc : CoverFacts4.AccInv (chainPC pcall0 codec) st)
    (hacc : PendingAcc pcall0 codec st x)
    (hxH : ∃ n, HonestNode st.nodes x n)
    (hex : ∃ n, CoverHolds st t n) (hnc : ¬ CoveredAt (hK t) st x x) :
    CoveredAt (hK t) (nextState wf pcall0 crypto codec st tr qy) x x ∨
    coverKey pcall0 codec (nextState wf pcall0 crypto codec st tr qy) x t <
      coverKey pcall0 codec st x t ∨
    (coverKey pcall0 codec (nextState wf pcall0 crypto codec st tr qy) x t =
        coverKey pcall0 codec st x t ∧
      coverTaskL pcall0 codec (nextState wf pcall0 crypto codec st tr qy) x t =
        coverTaskL pcall0 codec st x t ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (coverTaskL pcall0 codec st x t)) := by
  by_cases hc' : CoveredAt (hK t) (nextState wf pcall0 crypto codec st tr qy) x x
  · exact Or.inl hc'
  right
  obtain ⟨hD, hTm⟩ := CoverFacts.delayKept_next wf pcall0 crypto codec st tr qy
  have hbnd : ∀ PC : AbstractChainState.QC → Prop, ∀ u : Nat,
      PendingCover PC (hK t) (nextState wf pcall0 crypto codec st tr qy) x x u →
      u ≤ timeN (nextState wf pcall0 crypto codec st tr qy) +
        delayN (nextState wf pcall0 crypto codec st tr qy) := by
    intro PC u hp
    obtain ⟨c, hcr, -⟩ := hp
    exact commitBound_next wf pcall0 crypto codec st tr qy hCB _ _ hcr
  exact cover_coreSN (CoverFacts4.PCa (chainPC pcall0 codec) st)
    (CoverFacts4.PCa (chainPC pcall0 codec) (nextState wf pcall0 crypto codec st tr qy)) (hK t)
    st (nextState wf pcall0 crypto codec st tr qy) x x
    (fun _ h => CoverFacts4.pca_next wf pcall0 crypto codec st tr qy h)
    (ChildFair wf pcall0 crypto codec st tr qy) rfl hex
    (fun n hn => CoverFacts.coverKept_next wf pcall0 crypto codec st tr qy hI hq _ n hn) hD hTm
    (hbnd _) (hbnd _)
    (fun u hu => pendingKept_x wf pcall0 crypto codec st tr qy (hK t) x x hI hq hxH hc' rfl hacc hu)
    (fun u hu hf => CoverFacts3.tickDrops_of wf pcall0 crypto codec st tr qy _ _ x x u rfl hu hf hs)
    (fun hf => learnArms_x wf pcall0 crypto codec st tr qy (hK t) x x hxH hnc hs hex rfl
      (LearnArms2.honestCommitMono_of hI) (CoverFacts4.honestCommitPCa_of hI hAcc)
      (LearnArms2.sendsHonest_of wf crypto codec st tr qy) hf)

end PhaseLearnCover

end HotStuffLogServiceRestriction
