import Lib4H.HotStuffLogService.LiveTaskLS

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseCover

open LiveRef LiveGlue LiveViews LiveTaskLS
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit

variable {M CS P1 P2 Nonce : Type}

def CertCovers (PC : AbstractChainState.QC → Prop) (h : Nat) (c : ValueCertificate) : Prop :=
  ∃ cv : AbstractChainState.QC, PC cv ∧ cv.1.view ≤ c.view ∧
    ∃ b, HotStuffBlock.blockOfValue cv.2 = some b ∧ h ≤ b.height

def CommitCheckComplete (PC : AbstractChainState.QC → Prop) (ctx : ChainStateAPI.Context) :
    Prop :=
  ∀ c v0, PC (c, v0) → ctx.checkCommit c () = some v0

def CoverHolds (st : State P1 P2) (h : Nat) (n : NodeID) : Prop :=
  ∃ hnode, HonestNode (csSt st).nodes n hnode ∧ Covered hnode h

noncomputable def holderCover (h0 : State P1 P2 → NodeID → NodeID → Nat) (st : State P1 P2)
    (h src : NodeID) : NodeID :=
  if hx : ∃ n, CoverHolds st (h0 st h src) n then Nat.find hx else h

theorem holderCover_spec {h0 : State P1 P2 → NodeID → NodeID → Nat} {st : State P1 P2}
    {h src : NodeID} (hx : ∃ n, CoverHolds st (h0 st h src) n) :
    CoverHolds st (h0 st h src) (holderCover h0 st h src) := by
  unfold holderCover; rw [dif_pos hx]; exact Nat.find_spec hx

theorem holderCover_le {h0 : State P1 P2 → NodeID → NodeID → Nat} {st : State P1 P2}
    {h src n : NodeID} (hn : CoverHolds st (h0 st h src) n) : holderCover h0 st h src ≤ n := by
  have hx : ∃ n, CoverHolds st (h0 st h src) n := ⟨n, hn⟩
  unfold holderCover; rw [dif_pos hx]; exact Nat.find_min' hx hn

def PendingCover (PC : AbstractChainState.QC → Prop) (h0 : State P1 P2 → NodeID → NodeID → Nat)
    (st : State P1 P2) (h src : NodeID) (t : Time) : Prop :=
  ∃ c, (csSt st).extra.commitreach (h, c) = some t ∧ CertCovers PC (h0 st h src) c

def timeN (st : State P1 P2) : Nat := (csSt st).time
def delayN (st : State P1 P2) : Nat := (csSt st).delay

noncomputable def coverM (PC : AbstractChainState.QC → Prop)
    (h0 : State P1 P2 → NodeID → NodeID → Nat) (st : State P1 P2) (h src : NodeID)
    (_cnt : ProtocolDefinitions.Counter) : Nat :=
  if hx : ∃ t, PendingCover PC h0 st h src t then Nat.find hx + 1 - timeN st
  else delayN st + 2 + holderCover h0 st h src

noncomputable def coverTask (PC : AbstractChainState.QC → Prop)
    (h0 : State P1 P2 → NodeID → NodeID → Nat) (st : State P1 P2) (h src : NodeID)
    (_cnt : ProtocolDefinitions.Counter) : ProofBuilder.AbstractTask Task :=
  if ∃ t, PendingCover PC h0 st h src t then .tickF
  else .extraF (.first (.second (AbstractChainState.Task.learnF h (holderCover h0 st h src))))

section Open

variable (P : LsParams P1 P2) (PC : AbstractChainState.QC → Prop)
  (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL))

def CoverCtx (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h src : NodeID) (cnt : ProtocolDefinitions.Counter) : Prop :=
  InvarLive wf pcall0 crypto codec st ∧ P.extra reqValue st ∧
    StepQueryValid pcall0 crypto codec st tr qy ∧ 0 < Task.aComp st h src cnt ∧
    nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src ∧
    P.done reqValue st (nextKey st h src) ∧
    ¬ CoveredAt (P.h0 reqValue) st h src ∧ st.stable = true ∧
    ¬ CoveredAt (P.h0 reqValue) (nextState wf pcall0 crypto codec st tr qy) h src

end Open

theorem aComp_le (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h src : NodeID) (cnt : ProtocolDefinitions.Counter)
    (hA : 0 < Task.aComp st h src cnt) :
    Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt ≤ Task.aComp st h src cnt := by
  obtain ⟨n, hn⟩ := honest_of_aComp_pos hA
  obtain ⟨n', hn'⟩ := PhaseViews.honest_fwd wf pcall0 crypto codec st tr qy hn
  rw [aComp_honest hn src cnt, aComp_honest hn' src cnt]
  have := expectedAt_mono wf pcall0 crypto codec st tr qy h src
  omega

theorem cover_core (P : LsParams P1 P2) (PC : AbstractChainState.QC → Prop)
    (h0 : State P1 P2 → NodeID → NodeID → Nat) (st st' : State P1 P2) (h src : NodeID)
    (cnt : ProtocolDefinitions.Counter)
    (hM : P.coverM = coverM PC h0) (hT : P.coverTask = coverTask PC h0)
    (Fair : ProofBuilder.AbstractTask Task → Prop)
    (hAle : Task.aComp st' h src cnt ≤ Task.aComp st h src cnt)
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
    lsLess (keyCover P st' h src cnt) (keyCover P st h src cnt) ∨
    (keyCover P st' h src cnt = keyCover P st h src cnt ∧
      P.coverTask st' h src cnt = P.coverTask st h src cnt ∧ ¬ Fair (P.coverTask st h src cnt)) := by
  by_cases hp : ∃ t, PendingCover PC h0 st h src t
  · have hMst : coverM PC h0 st h src cnt = Nat.find hp + 1 - timeN st := by
      simp only [coverM, dif_pos hp]
    have hTst : coverTask PC h0 st h src cnt = .tickF := by simp only [coverTask, if_pos hp]
    obtain ⟨t', ht'le, hp'⟩ := hpk _ (Nat.find_spec hp)
    have ht'N : @LE.le Nat _ t' (Nat.find hp) := ht'le
    have hp2 : ∃ t, PendingCover PC h0 st' h src t := ⟨t', hp'⟩
    have hMst' : coverM PC h0 st' h src cnt = Nat.find hp2 + 1 - timeN st' := by
      simp only [coverM, dif_pos hp2]
    have hTst' : coverTask PC h0 st' h src cnt = .tickF := by simp only [coverTask, if_pos hp2]
    have hle : Nat.find hp2 ≤ t' := Nat.find_min' hp2 hp'
    by_cases hlt : Task.aComp st' h src cnt < Task.aComp st h src cnt ∨
        Nat.find hp2 + 1 - timeN st' < Nat.find hp + 1 - timeN st
    · left; unfold keyCover; rw [hM, hMst, hMst', lsLess_mk8]; omega
    · right
      have hAe : Task.aComp st' h src cnt = Task.aComp st h src cnt := by omega
      have hMe : Nat.find hp2 + 1 - timeN st' = Nat.find hp + 1 - timeN st := by
        omega
      refine ⟨?_, ?_, ?_⟩
      · unfold keyCover; rw [hM, hMst, hMst', hAe, hMe]
      · rw [hT, hTst, hTst']
      · intro hf
        rw [hT, hTst] at hf
        obtain ⟨t'', h1, h2, h3⟩ := htick _ (Nat.find_spec hp) hf
        have h4 : Nat.find hp2 ≤ t'' := Nat.find_min' hp2 h3
        have h1N : @LE.le Nat _ t'' (Nat.find hp) := h1
        omega
  · have hMst : coverM PC h0 st h src cnt = delayN st + 2 + holderCover h0 st h src := by
      simp only [coverM, dif_neg hp]
    have hTst : coverTask PC h0 st h src cnt = .extraF (.first (.second
        (AbstractChainState.Task.learnF h (holderCover h0 st h src)))) := by
      simp only [coverTask, if_neg hp]
    by_cases hp2 : ∃ t, PendingCover PC h0 st' h src t
    · have hMst' : coverM PC h0 st' h src cnt = Nat.find hp2 + 1 - timeN st' := by
        simp only [coverM, dif_pos hp2]
      have hb : @LE.le Nat _ (Nat.find hp2) (timeN st' + delayN st') :=
        hbound _ (Nat.find_spec hp2)
      left; unfold keyCover; rw [hM, hMst, hMst', lsLess_mk8]; omega
    · have hMst' : coverM PC h0 st' h src cnt =
          delayN st' + 2 + holderCover h0 st' h src := by
        simp only [coverM, dif_neg hp2]
      have hTst' : coverTask PC h0 st' h src cnt = .extraF (.first (.second
          (AbstractChainState.Task.learnF h (holderCover h0 st' h src)))) := by
        simp only [coverTask, if_neg hp2]
      have hn : CoverHolds st' (h0 st' h src) (holderCover h0 st h src) := by
        rw [hh]; exact hkept _ (holderCover_spec hex)
      have hhold : @LE.le Nat _ (holderCover h0 st' h src) (holderCover h0 st h src) :=
        holderCover_le hn
      by_cases hlt : Task.aComp st' h src cnt < Task.aComp st h src cnt ∨
          @LT.lt Nat _ (holderCover h0 st' h src) (holderCover h0 st h src)
      · left; unfold keyCover; rw [hM, hMst, hMst', lsLess_mk8]; omega
      · right
        have hAe : Task.aComp st' h src cnt = Task.aComp st h src cnt := by omega
        have hHe : @Eq Nat (holderCover h0 st' h src) (holderCover h0 st h src) := by omega
        refine ⟨?_, ?_, ?_⟩
        · unfold keyCover; rw [hM, hMst, hMst', hAe, hHe, hD]
        · rw [hT, hTst, hTst', hHe]
        · intro hf
          rw [hT, hTst] at hf
          exact hp2 (hlearn hf)

end PhaseCover

end HotStuffLogServiceRestriction
