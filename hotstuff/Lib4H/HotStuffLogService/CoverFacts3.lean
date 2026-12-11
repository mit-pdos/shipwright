import Lib4H.HotStuffLogService.CoverFacts2

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace CoverFacts3

open LiveRef LiveGlue LiveViews LiveTaskLS PhaseCover CoverFacts MeasureV3

variable {M CS P1 P2 Nonce : Type}

def PCs (st : State P1 P2) (cv : AbstractChainState.QC) : Prop :=
  (AbstractChain.blockOf cv.2).isSome = true ∧
  (Ex st).certified cv.1.view = AbstractChain.blockOf cv.2 ∧
  (Ex st).committed cv.1.view = true

theorem pcs_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) {cv : AbstractChainState.QC} (h : PCs st cv) :
    PCs (nextState wf pcall0 crypto codec st tr qy) cv := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, LiveCommitHit.committed_mono_next wf pcall0 crypto codec st tr qy _ h3⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h1
  rw [hb] at h2 ⊢
  exact ViewsHyps.certKept_next wf pcall0 crypto codec st tr qy _ _ h2

theorem pending_mono {PC PC' : AbstractChainState.QC → Prop} (hm : ∀ cv, PC cv → PC' cv)
    {h0 : State P1 P2 → NodeID → NodeID → Nat} {st : State P1 P2} {h src : NodeID} {t : Time}
    (hpc : PendingCover PC h0 st h src t) : PendingCover PC' h0 st h src t := by
  obtain ⟨c, hc, cv, hp, hv, hb⟩ := hpc
  exact ⟨c, hc, cv, hm _ hp, hv, hb⟩

theorem coverM_mono {PC PC' : AbstractChainState.QC → Prop} (hm : ∀ cv, PC cv → PC' cv)
    (h0 : State P1 P2 → NodeID → NodeID → Nat) (st : State P1 P2) (h src : NodeID)
    (cnt : ProtocolDefinitions.Counter)
    (hb : ∀ t : Nat, PendingCover PC' h0 st h src t → t ≤ timeN st + delayN st) :
    coverM PC' h0 st h src cnt < coverM PC h0 st h src cnt ∨
    (coverM PC' h0 st h src cnt = coverM PC h0 st h src cnt ∧
      coverTask PC' h0 st h src cnt = coverTask PC h0 st h src cnt) := by
  by_cases hp : ∃ t, PendingCover PC h0 st h src t
  · have hp' : ∃ t, PendingCover PC' h0 st h src t :=
      let ⟨t, ht⟩ := hp; ⟨t, pending_mono hm ht⟩
    have hle : Nat.find hp' ≤ Nat.find hp :=
      Nat.find_min' hp' (pending_mono hm (Nat.find_spec hp))
    have e1 : coverM PC h0 st h src cnt = Nat.find hp + 1 - timeN st := by
      simp only [coverM, dif_pos hp]
    have e2 : coverM PC' h0 st h src cnt = Nat.find hp' + 1 - timeN st := by
      simp only [coverM, dif_pos hp']
    rcases Nat.lt_or_ge (Nat.find hp' + 1 - timeN st) (Nat.find hp + 1 - timeN st) with hl | hl
    · left; rw [e1, e2]; exact hl
    · right; refine ⟨by rw [e1, e2]; omega, ?_⟩
      simp only [coverTask, if_pos hp, if_pos hp']
  · by_cases hp' : ∃ t, PendingCover PC' h0 st h src t
    · left
      have := hb _ (Nat.find_spec hp')
      simp only [coverM, dif_pos hp', dif_neg hp]
      omega
    · right
      exact ⟨by simp only [coverM, dif_neg hp, dif_neg hp'],
        by simp only [coverTask, if_neg hp, if_neg hp']⟩

theorem cover_coreS (P : LsParams P1 P2) (PC PC' : AbstractChainState.QC → Prop)
    (h0 : State P1 P2 → NodeID → NodeID → Nat) (st st' : State P1 P2) (h src : NodeID)
    (cnt : ProtocolDefinitions.Counter)
    (hM : P.coverM st = coverM PC h0 st) (hT : P.coverTask st = coverTask PC h0 st)
    (hM' : P.coverM st' = coverM PC' h0 st') (hT' : P.coverTask st' = coverTask PC' h0 st')
    (hmono : ∀ cv, PC cv → PC' cv)
    (Fair : ProofBuilder.AbstractTask Task → Prop)
    (hAle : Task.aComp st' h src cnt ≤ Task.aComp st h src cnt)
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
    lsLess (keyCover P st' h src cnt) (keyCover P st h src cnt) ∨
    (keyCover P st' h src cnt = keyCover P st h src cnt ∧
      P.coverTask st' h src cnt = P.coverTask st h src cnt ∧ ¬ Fair (P.coverTask st h src cnt)) := by
  have R := cover_core { P with coverM := coverM PC h0, coverTask := coverTask PC h0 } PC h0
    st st' h src cnt rfl rfl Fair hAle hh hex hkept hD hTm hbound hpk htick hlearn
  simp only [keyCover] at R ⊢
  rw [hM, hT, hM', hT']
  rcases coverM_mono hmono h0 st' h src cnt hbound' with hl | ⟨he, het⟩
  · left
    rcases R with hR | ⟨he1, _, _⟩
    · have hR' := (lsLess_mk8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hR
      refine (lsLess_mk8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ?_; omega
    · simp only [mk8, Prod.mk.injEq] at he1
      refine (lsLess_mk8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ?_; omega
  · rw [he, het]; exact R

section Tick

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem tick_base (hf : ChildFair wf pcall0 crypto codec st tr qy .tickF) :
    (rTr (M := M) (CS := CS) wf crypto codec tr qy).base = .global .tick := by
  obtain ⟨hb, _⟩ := hf
  revert hb
  cases (rTr (M := M) (CS := CS) wf crypto codec tr qy).base with
  | global g => cases g <;> simp
  | local_ d c l => simp

theorem tick_time (hf : ChildFair wf pcall0 crypto codec st tr qy .tickF) :
    (csSt (nextState wf pcall0 crypto codec st tr qy)).time = (csSt st).time + 1 := by
  have hb := tick_base wf pcall0 crypto codec st tr qy hf
  obtain ⟨_, hok⟩ := hf
  show (nextState wf pcall0 crypto codec st tr qy).time = st.time + 1
  unfold nextState ProofBuilder.next
  simp only [hb]
  rw [if_neg (fun h => h.2 hok)]

theorem global_commitreach (g : _)
    (hg : (rTr (M := M) (CS := CS) wf crypto codec tr qy).base = .global g) :
    (csSt (nextState wf pcall0 crypto codec st tr qy)).extra.commitreach =
      (csSt st).extra.commitreach := by
  rcases JoinStep.cs_extra_cases wf pcall0 crypto codec st tr qy with e | e
  · have e' : (csSt (nextState wf pcall0 crypto codec st tr qy)).extra = (csSt st).extra := e
    rw [e']
  · have e' : (csSt (nextState wf pcall0 crypto codec st tr qy)).extra =
        AbstractChainState.nextBase (csPC pcall0 codec) crypto (csSt st)
          (JoinStep.csTr wf crypto codec st tr qy) := e
    have hcs := (JoinStep.global_components wf crypto codec st tr qy g hg).2.1
    rw [e']
    simp only [AbstractChainState.nextBase, hcs]

theorem tickDrops_of (PC : AbstractChainState.QC → Prop) (h0 : State P1 P2 → NodeID → NodeID → Nat)
    (h src : NodeID) (t : Nat)
    (hh : h0 (nextState wf pcall0 crypto codec st tr qy) h src = h0 st h src)
    (hp : PendingCover PC h0 st h src t)
    (hf : ChildFair wf pcall0 crypto codec st tr qy .tickF) (hs : st.stable = true) :
    ∃ t', t' ≤ t ∧ t' + 1 - (csSt (nextState wf pcall0 crypto codec st tr qy)).time <
        t + 1 - (csSt st).time ∧
      PendingCover PC h0 (nextState wf pcall0 crypto codec st tr qy) h src t' := by
  have hT := tick_time wf pcall0 crypto codec st tr qy hf
  have hR := global_commitreach wf pcall0 crypto codec st tr qy _
    (tick_base wf pcall0 crypto codec st tr qy hf)
  have hok := CoverFacts2.csTickOk_of_fair wf pcall0 crypto codec st tr qy hf
  obtain ⟨c, hc, hcov⟩ := hp
  have hle : (csSt st).time ≤ t := (hok hs).2.2.2 _ _ hc
  refine ⟨t, le_refl _, by rw [hT]; exact Nat.sub_lt_sub_left (Nat.lt_succ_of_le hle) (Nat.lt_succ_self _), c, ?_, ?_⟩
  · rw [hR]; exact hc
  · rw [hh]; exact hcov

end Tick

end CoverFacts3

end HotStuffLogServiceRestriction
