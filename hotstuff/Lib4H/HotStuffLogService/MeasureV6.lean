import Lib4H.HotStuffLogService.MeasureV5
import Lib4H.HotStuffLogService.LagTargets
import Lib4H.HotStuffLogService.PhaseLearnDecide
import Lib4H.HotStuffLogService.PhaseGhostP

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace MeasureV6

open LiveRef LiveGlue LiveTaskLS
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap PhaseViews ViewsHyps ViewsResidue JoinFacts StoreFacts MeasureV4 LiveViews
  PhaseViewsX TimelyBase MeasureV5
open PhaseFetchT LearnTargets LagTargets PhaseCover PhaseGhost PhaseGhostP PhaseLearnCover PhaseLearnFetch
  PhaseLearnDecide

variable {M CS P1 P2 Nonce : Type}

set_option linter.unusedSimpArgs false

theorem lsLess_iff' (x y : LsPrefix) : lsLess x y ↔
    pA x < pA y ∨ (pA x = pA y ∧ (pPhase x < pPhase y ∨ (pPhase x = pPhase y ∧ (pC1 x < pC1 y ∨
    (pC1 x = pC1 y ∧ (pC2 x < pC2 y ∨ (pC2 x = pC2 y ∧ (pC3 x < pC3 y ∨ (pC3 x = pC3 y ∧
    (pC4 x < pC4 y ∨ (pC4 x = pC4 y ∧ (pC5 x < pC5 y ∨ (pC5 x = pC5 y ∧ pC6 x < pC6 y))))))))))))) :=
  Iff.rfl

local macro "lsx" : tactic => `(tactic| simp only [pA, pPhase, pC1, pC2, pC3, pC4, pC5, pC6,
  mk8, true_and, Nat.lt_irrefl, false_or, and_true, or_false])

def Lt5 (a b : Nat × Nat × Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ Lt4 a.2 b.2)

abbrev lagKeyOf (A C : Nat) (s : Nat × Nat × Nat × Nat × Nat) : LsPrefix :=
  mk8 A 4 C s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2

abbrev aheadKeyOf (A S P : Nat) (a : Nat × Nat × Nat × Nat) : LsPrefix :=
  mk8 A 4 0 S (8 * P + a.1) a.2.1 a.2.2.1 a.2.2.2

theorem lsLess_lagKeyOf {A C : Nat} {s s' : Nat × Nat × Nat × Nat × Nat} (h : Lt5 s' s) :
    lsLess (lagKeyOf A C s') (lagKeyOf A C s) := by
  obtain ⟨a, b, c, d, e⟩ := s
  obtain ⟨a', b', c', d', e'⟩ := s'
  simp only [Lt5, Lt4] at h
  rw [lsLess_iff']; simp only [lagKeyOf]; lsx; omega

theorem lsLess_aheadKeyOf {A S P : Nat} {s s' : Nat × Nat × Nat × Nat} (h : Lt4 s' s) :
    lsLess (aheadKeyOf A S P s') (aheadKeyOf A S P s) := by
  obtain ⟨a, b, c, d⟩ := s
  obtain ⟨a', b', c', d'⟩ := s'
  simp only [Lt4] at h
  rw [lsLess_iff']; simp only [aheadKeyOf]; lsx; omega

section Defs

variable (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool)
  (size : NodeID) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (codec : Codec.Bytes (Message M CS CL)) (hr : State P1 P2 → NodeID → View → Nat × Nat)
  (holderOf : State P1 P2 → NodeID → View → NodeID) (idle : ProofBuilder.AbstractTask Task)

noncomputable def hpOf (st : State P1 P2) (k0 : RClientsAPI.Key) : Nat :=
  execHeight value wf size (Ex st) (predKey k0)

def IsAhead (st : State P1 P2) (k0 : RClientsAPI.Key) : Prop :=
  0 < pend value wf size st k0

noncomputable def lagSlots (st : State P1 P2) (x : NodeID) (t : Nat) :
    Nat × Nat × Nat × Nat × Nat :=
  if FetchedAt st x t then (1, dM1 st x t, dM2 st x t, dM3 st x t, 0)
  else if CoveredAt (hK t) st x x then (2, fM1 hr st x t, fM2 hr st x t, fM3 hr st x t, fM4 hr st x t)
  else (3, coverKey pcall0 codec st x t, 0, 0, 0)

noncomputable def lagTask (st : State P1 P2) (x : NodeID) (t : Nat) :
    ProofBuilder.AbstractTask Task :=
  if FetchedAt st x t then decideTaskL st x t
  else if CoveredAt (hK t) st x x then fetchTaskL holderOf idle st x
  else coverTaskL pcall0 codec st x t

noncomputable def aheadSlots (st : State P1 P2) (x : NodeID) (t : Nat) :
    Nat × Nat × Nat × Nat :=
  if FetchedAt st x t then (1, dM1 st x t, dM2 st x t, dM3 st x t)
  else if CoveredAt (hK t) st x x then (2 + fM1 hr st x t, fM2 hr st x t, fM3 hr st x t, fM4 hr st x t)
  else if ∃ n, CoverHolds st t n then (4, coverKey pcall0 codec st x t, 0, 0)
  else (5, vgOf st t - baseC st, advC st, gapP st)

noncomputable def aheadTask (st : State P1 P2) (h : NodeID) (x : NodeID) (t : Nat) :
    ProofBuilder.AbstractTask Task :=
  if FetchedAt st x t then decideTaskL st x t
  else if CoveredAt (hK t) st x x then fetchTaskL holderOf idle st x
  else if ∃ n, CoverHolds st t n then coverTaskL pcall0 codec st x t
  else ctaskGhostP st h

noncomputable def keyViewsL (st : State P1 P2) (h src : NodeID)
    (cnt : ProtocolDefinitions.Counter) : LsPrefix :=
  if 0 < lag value wf size st (nextKey st h src) then
    lagKeyOf (Task.aComp st h src cnt) (st.nodes.length + lag value wf size st (nextKey st h src))
      (lagSlots pcall0 codec hr st (nLag value wf size st (nextKey st h src))
        (hpOf value wf size st (nextKey st h src)))
  else if IsAhead value wf size st (nextKey st h src) then
    aheadKeyOf (Task.aComp st h src cnt) (aheadSumX value wf size st (nextKey st h src))
      (pend value wf size st (nextKey st h src))
      (aheadSlots pcall0 codec hr st (nStar value wf size st (nextKey st h src))
        (tStar value wf size st (nextKey st h src)))
  else keyViewsP value wf size (fun _ => 0) st h src cnt

noncomputable def ctaskViewsL (st : State P1 P2) (h src : NodeID) :
    ProofBuilder.AbstractTask Task :=
  if 0 < lag value wf size st (nextKey st h src) then
    lagTask pcall0 codec holderOf idle st (nLag value wf size st (nextKey st h src))
      (hpOf value wf size st (nextKey st h src))
  else if IsAhead value wf size st (nextKey st h src) then
    aheadTask pcall0 codec holderOf idle st h (nStar value wf size st (nextKey st h src))
      (tStar value wf size st (nextKey st h src))
  else ctaskViewsP (fun _ => 0) (fun _ => idle) st h

end Defs

section Lemmas

variable {value : ViewProof → ProtocolDefinitions.Value} {wf : Runtime.Message → Bool}
  {size : NodeID} {pcall0 : PrePrivateCall M CS CL P1 P2}
  {codec : Codec.Bytes (Message M CS CL)} {hr : State P1 P2 → NodeID → View → Nat × Nat}
  {holderOf : State P1 P2 → NodeID → View → NodeID} {idle : ProofBuilder.AbstractTask Task}

theorem keyViewsL_ahead {st : State P1 P2} {h src : NodeID} {cnt : ProtocolDefinitions.Counter}
    (hl : lag value wf size st (nextKey st h src) = 0)
    (ha : IsAhead value wf size st (nextKey st h src)) :
    keyViewsL value wf size pcall0 codec hr st h src cnt =
      aheadKeyOf (Task.aComp st h src cnt) (aheadSumX value wf size st (nextKey st h src))
        (pend value wf size st (nextKey st h src))
        (aheadSlots pcall0 codec hr st (nStar value wf size st (nextKey st h src))
          (tStar value wf size st (nextKey st h src))) := by
  unfold keyViewsL; rw [if_neg (by omega), if_pos ha]

theorem keyViewsL_P {st : State P1 P2} {h src : NodeID} {cnt : ProtocolDefinitions.Counter}
    (hl : lag value wf size st (nextKey st h src) = 0)
    (hna : ¬ IsAhead value wf size st (nextKey st h src)) :
    keyViewsL value wf size pcall0 codec hr st h src cnt =
      keyViewsP value wf size (fun _ => 0) st h src cnt := by
  unfold keyViewsL; rw [if_neg (by omega), if_neg hna]

theorem keyViewsL_run {st : State P1 P2} {h src : NodeID} {cnt : ProtocolDefinitions.Counter}
    (hl : lag value wf size st (nextKey st h src) = 0)
    (hp : pend value wf size st (nextKey st h src) = 0) :
    keyViewsL value wf size pcall0 codec hr st h src cnt =
      mk8 (Task.aComp st h src cnt) 4 0 (aheadSumX value wf size st (nextKey st h src)) 0
        (staleCountX value wf size st (nextKey st h src)) (advC st) (gapP st) := by
  rw [keyViewsL_P hl (fun ha => by unfold IsAhead at ha; omega)]; rfl

theorem ctaskViewsL_ahead {st : State P1 P2} {h src : NodeID}
    (hl : lag value wf size st (nextKey st h src) = 0)
    (ha : IsAhead value wf size st (nextKey st h src)) :
    ctaskViewsL value wf size pcall0 codec holderOf idle st h src =
      aheadTask pcall0 codec holderOf idle st h (nStar value wf size st (nextKey st h src))
        (tStar value wf size st (nextKey st h src)) := by
  unfold ctaskViewsL; rw [if_neg (by omega), if_pos ha]

theorem ctaskViewsL_P {st : State P1 P2} {h src : NodeID}
    (hl : lag value wf size st (nextKey st h src) = 0)
    (hna : ¬ IsAhead value wf size st (nextKey st h src)) :
    ctaskViewsL value wf size pcall0 codec holderOf idle st h src =
      ctaskViewsP (fun _ => 0) (fun _ => idle) st h := by
  unfold ctaskViewsL; rw [if_neg (by omega), if_neg hna]

theorem pA_keyViewsL {st : State P1 P2} {h src : NodeID} {cnt : ProtocolDefinitions.Counter} :
    pA (keyViewsL value wf size pcall0 codec hr st h src cnt) = Task.aComp st h src cnt := by
  unfold keyViewsL; split
  · rfl
  · split
    · rfl
    · exact pA_keyViewsP value wf size

theorem pPhase_keyViewsL {st : State P1 P2} {h src : NodeID} {cnt : ProtocolDefinitions.Counter} :
    pPhase (keyViewsL value wf size pcall0 codec hr st h src cnt) = 4 := by
  unfold keyViewsL; split
  · rfl
  · split
    · rfl
    · exact pPhase_keyViewsP value wf size

theorem fM1_le_one (st : State P1 P2) (x : NodeID) (t : Nat) : fM1 hr st x t ≤ 1 := by
  unfold fM1 fetchKey; split
  · simp only [fetchKeyAt, c2T]; split <;> omega
  · exact Nat.zero_le _

theorem aheadSlots_code_lt (st : State P1 P2) (x : NodeID) (t : Nat) :
    (aheadSlots pcall0 codec hr st x t).1 < 8 := by
  have := fM1_le_one (hr := hr) st x t
  unfold aheadSlots; split
  · simp
  · split
    · simp; omega
    · split <;> simp

theorem lagSlots_lt_cover {st st' : State P1 P2} {x : NodeID} {t : Nat}
    (hf : ¬ FetchedAt st x t) (hc : ¬ CoveredAt (hK t) st x x)
    (h : FetchedAt st' x t ∨ CoveredAt (hK t) st' x x ∨
      coverKey pcall0 codec st' x t < coverKey pcall0 codec st x t) :
    Lt5 (lagSlots pcall0 codec hr st' x t) (lagSlots pcall0 codec hr st x t) := by
  unfold lagSlots; rw [if_neg hf, if_neg hc]
  by_cases hf' : FetchedAt st' x t
  · rw [if_pos hf']; exact Or.inl (by dsimp only; omega)
  rw [if_neg hf']
  by_cases hc' : CoveredAt (hK t) st' x x
  · rw [if_pos hc']; exact Or.inl (by dsimp only; omega)
  rw [if_neg hc']
  have hk : coverKey pcall0 codec st' x t < coverKey pcall0 codec st x t := by
    rcases h with h | h | h
    · exact absurd h hf'
    · exact absurd h hc'
    · exact h
  exact Or.inr ⟨rfl, lt4_1 hk⟩

theorem lagSlots_lt_fetch {st st' : State P1 P2} {x : NodeID} {t : Nat}
    (hf : ¬ FetchedAt st x t) (hc : CoveredAt (hK t) st x x) (hc' : CoveredAt (hK t) st' x x)
    (h : FetchedAt st' x t ∨ Lt4 (fetchKey hr st' x t) (fetchKey hr st x t)) :
    Lt5 (lagSlots pcall0 codec hr st' x t) (lagSlots pcall0 codec hr st x t) := by
  unfold lagSlots; rw [if_neg hf, if_pos hc]
  by_cases hf' : FetchedAt st' x t
  · rw [if_pos hf']; exact Or.inl (by dsimp only; omega)
  rw [if_neg hf', if_pos hc']
  rcases h with h | h
  · exact absurd h hf'
  · exact Or.inr ⟨rfl, h⟩

theorem lagSlots_lt_decide {st st' : State P1 P2} {x : NodeID} {t : Nat}
    (hf : FetchedAt st x t) (hf' : FetchedAt st' x t)
    (h : Lt3 (decideKey st' x t) (decideKey st x t)) :
    Lt5 (lagSlots pcall0 codec hr st' x t) (lagSlots pcall0 codec hr st x t) := by
  unfold lagSlots; rw [if_pos hf, if_pos hf']
  rw [decideKey_eq, decideKey_eq] at h
  refine Or.inr ⟨rfl, ?_⟩
  simp only [Lt4, true_and, Nat.lt_irrefl, false_or]; simp only [Lt3] at h; omega

theorem aheadSlots_lt_ghost {st st' : State P1 P2} {x : NodeID} {t : Nat}
    (hf : ¬ FetchedAt st x t) (hc : ¬ CoveredAt (hK t) st x x) (hg : ¬ ∃ n, CoverHolds st t n)
    (h : FetchedAt st' x t ∨ CoveredAt (hK t) st' x x ∨ (∃ n, CoverHolds st' t n) ∨
      Lt3 (vgOf st' t - baseC st', advC st', gapP st') (vgOf st t - baseC st, advC st, gapP st)) :
    Lt4 (aheadSlots pcall0 codec hr st' x t) (aheadSlots pcall0 codec hr st x t) := by
  have h1 := fM1_le_one (hr := hr) st' x t
  unfold aheadSlots; rw [if_neg hf, if_neg hc, if_neg hg]
  by_cases hf' : FetchedAt st' x t
  · rw [if_pos hf']; exact Or.inl (by dsimp only; omega)
  rw [if_neg hf']
  by_cases hc' : CoveredAt (hK t) st' x x
  · rw [if_pos hc']; exact Or.inl (by dsimp only; omega)
  rw [if_neg hc']
  by_cases hg' : ∃ n, CoverHolds st' t n
  · rw [if_pos hg']; exact Or.inl (by dsimp only; omega)
  rw [if_neg hg']
  rcases h with h | h | h | h
  · exact absurd h hf'
  · exact absurd h hc'
  · exact absurd h hg'
  · simp only [Lt4, true_and, Nat.lt_irrefl, false_or]; simp only [Lt3] at h; omega

theorem aheadSlots_lt_cover {st st' : State P1 P2} {x : NodeID} {t : Nat}
    (hf : ¬ FetchedAt st x t) (hc : ¬ CoveredAt (hK t) st x x) (hg : ∃ n, CoverHolds st t n)
    (hg' : ∃ n, CoverHolds st' t n)
    (h : FetchedAt st' x t ∨ CoveredAt (hK t) st' x x ∨
      coverKey pcall0 codec st' x t < coverKey pcall0 codec st x t) :
    Lt4 (aheadSlots pcall0 codec hr st' x t) (aheadSlots pcall0 codec hr st x t) := by
  have h1 := fM1_le_one (hr := hr) st' x t
  unfold aheadSlots; rw [if_neg hf, if_neg hc, if_pos hg]
  by_cases hf' : FetchedAt st' x t
  · rw [if_pos hf']; exact Or.inl (by dsimp only; omega)
  rw [if_neg hf']
  by_cases hc' : CoveredAt (hK t) st' x x
  · rw [if_pos hc']; exact Or.inl (by dsimp only; omega)
  rw [if_neg hc', if_pos hg']
  rcases h with h | h | h
  · exact absurd h hf'
  · exact absurd h hc'
  · exact lt4_2 h

theorem aheadSlots_lt_fetch {st st' : State P1 P2} {x : NodeID} {t : Nat}
    (hf : ¬ FetchedAt st x t) (hc : CoveredAt (hK t) st x x) (hc' : CoveredAt (hK t) st' x x)
    (h : FetchedAt st' x t ∨ Lt4 (fetchKey hr st' x t) (fetchKey hr st x t)) :
    Lt4 (aheadSlots pcall0 codec hr st' x t) (aheadSlots pcall0 codec hr st x t) := by
  unfold aheadSlots; rw [if_neg hf, if_pos hc]
  by_cases hf' : FetchedAt st' x t
  · rw [if_pos hf']; exact Or.inl (by dsimp only; omega)
  rw [if_neg hf', if_pos hc']
  rcases h with h | h
  · exact absurd h hf'
  · rw [fetchKey_eq, fetchKey_eq] at h
    simp only [Lt4, true_and, Nat.lt_irrefl, false_or] at h ⊢; omega

theorem aheadSlots_lt_decide {st st' : State P1 P2} {x : NodeID} {t : Nat}
    (hf : FetchedAt st x t) (hf' : FetchedAt st' x t)
    (h : Lt3 (decideKey st' x t) (decideKey st x t)) :
    Lt4 (aheadSlots pcall0 codec hr st' x t) (aheadSlots pcall0 codec hr st x t) := by
  unfold aheadSlots; rw [if_pos hf, if_pos hf']
  rw [decideKey_eq, decideKey_eq] at h
  simp only [Lt4, true_and, Nat.lt_irrefl, false_or]; simp only [Lt3] at h; omega

theorem keyViewsL_shape0 {st : State P1 P2} {h src : NodeID} {cnt : ProtocolDefinitions.Counter}
    (hl : lag value wf size st (nextKey st h src) = 0) :
    pC1 (keyViewsL value wf size pcall0 codec hr st h src cnt) = 0 ∧
    pC2 (keyViewsL value wf size pcall0 codec hr st h src cnt) =
      aheadSumX value wf size st (nextKey st h src) ∧
    (pend value wf size st (nextKey st h src) = 0 →
      pC3 (keyViewsL value wf size pcall0 codec hr st h src cnt) = 0) ∧
    pC3 (keyViewsL value wf size pcall0 codec hr st h src cnt) <
      8 * pend value wf size st (nextKey st h src) + 8 := by
  by_cases hp : pend value wf size st (nextKey st h src) = 0
  · rw [keyViewsL_run hl hp]; exact ⟨rfl, rfl, fun _ => rfl, by lsx; omega⟩
  · rw [keyViewsL_ahead hl (show 0 < _ by omega)]
    have := aheadSlots_code_lt (pcall0 := pcall0) (codec := codec) (hr := hr) st
      (nStar value wf size st (nextKey st h src)) (tStar value wf size st (nextKey st h src))
    exact ⟨rfl, rfl, fun h => absurd h hp, by simp only [aheadKeyOf]; lsx; omega⟩

theorem keyViewsL_lt_of_aheadSum {st st' : State P1 P2} {h src : NodeID}
    {cnt : ProtocolDefinitions.Counter}
    (hA : Task.aComp st' h src cnt = Task.aComp st h src cnt) (hk : nextKey st' h src = nextKey st h src)
    (hl : lag value wf size st (nextKey st h src) = 0)
    (ha : IsAhead value wf size st (nextKey st h src))
    (hl' : lag value wf size st' (nextKey st h src) = 0)
    (hs : aheadSumX value wf size st' (nextKey st h src) <
      aheadSumX value wf size st (nextKey st h src)) :
    lsLess (keyViewsL value wf size pcall0 codec hr st' h src cnt)
      (keyViewsL value wf size pcall0 codec hr st h src cnt) := by
  obtain ⟨c1', c2', -, -⟩ := keyViewsL_shape0 (pcall0 := pcall0) (codec := codec) (hr := hr)
    (cnt := cnt) (by rw [hk]; exact hl')
  obtain ⟨c1, c2, -, -⟩ := keyViewsL_shape0 (pcall0 := pcall0) (codec := codec) (hr := hr)
    (cnt := cnt) hl
  rw [hk] at c2'
  exact lex_lt_at3 (by rw [pA_keyViewsL, pA_keyViewsL, hA])
    (by rw [pPhase_keyViewsL, pPhase_keyViewsL]) (by rw [c1, c1']) (by rw [c2, c2']; exact hs)

theorem keyViewsL_lt_of_pend {st st' : State P1 P2} {h src : NodeID}
    {cnt : ProtocolDefinitions.Counter}
    (hA : Task.aComp st' h src cnt = Task.aComp st h src cnt) (hk : nextKey st' h src = nextKey st h src)
    (hl : lag value wf size st (nextKey st h src) = 0)
    (ha : IsAhead value wf size st (nextKey st h src))
    (hl' : lag value wf size st' (nextKey st h src) = 0)
    (hS : aheadSumX value wf size st' (nextKey st h src) =
      aheadSumX value wf size st (nextKey st h src))
    (hp : pend value wf size st' (nextKey st h src) < pend value wf size st (nextKey st h src)) :
    lsLess (keyViewsL value wf size pcall0 codec hr st' h src cnt)
      (keyViewsL value wf size pcall0 codec hr st h src cnt) := by
  obtain ⟨c1', c2', -, c3'⟩ := keyViewsL_shape0 (pcall0 := pcall0) (codec := codec) (hr := hr)
    (cnt := cnt) (by rw [hk]; exact hl')
  rw [hk] at c2' c3'
  have c3 : pC3 (keyViewsL value wf size pcall0 codec hr st h src cnt) =
      8 * pend value wf size st (nextKey st h src) +
        (aheadSlots pcall0 codec hr st (nStar value wf size st (nextKey st h src))
          (tStar value wf size st (nextKey st h src))).1 := by
    rw [keyViewsL_ahead hl ha]
  obtain ⟨c1, c2, -, -⟩ := keyViewsL_shape0 (pcall0 := pcall0) (codec := codec) (hr := hr)
    (cnt := cnt) hl
  exact lex_lt_at4 (by rw [pA_keyViewsL, pA_keyViewsL, hA])
    (by rw [pPhase_keyViewsL, pPhase_keyViewsL]) (by rw [c1, c1']) (by rw [c2, c2', hS])
    (by rw [c3]; omega)

theorem keyViewsL_lt_ahead {st st' : State P1 P2} {h src : NodeID}
    {cnt : ProtocolDefinitions.Counter}
    (hA : Task.aComp st' h src cnt = Task.aComp st h src cnt) (hk : nextKey st' h src = nextKey st h src)
    (hl : lag value wf size st (nextKey st h src) = 0)
    (ha : IsAhead value wf size st (nextKey st h src))
    (hl' : lag value wf size st' (nextKey st h src) = 0)
    (hS : aheadSumX value wf size st' (nextKey st h src) =
      aheadSumX value wf size st (nextKey st h src))
    (hp : pend value wf size st' (nextKey st h src) = pend value wf size st (nextKey st h src))
    (hx : nStar value wf size st' (nextKey st h src) = nStar value wf size st (nextKey st h src))
    (ht : tStar value wf size st' (nextKey st h src) = tStar value wf size st (nextKey st h src))
    (hs : Lt4 (aheadSlots pcall0 codec hr st' (nStar value wf size st (nextKey st h src))
          (tStar value wf size st (nextKey st h src)))
        (aheadSlots pcall0 codec hr st (nStar value wf size st (nextKey st h src))
          (tStar value wf size st (nextKey st h src)))) :
    lsLess (keyViewsL value wf size pcall0 codec hr st' h src cnt)
      (keyViewsL value wf size pcall0 codec hr st h src cnt) := by
  have ha' : IsAhead value wf size st' (nextKey st' h src) := by
    rw [hk]; show 0 < _; rw [hp]; exact ha
  rw [keyViewsL_ahead hl ha, keyViewsL_ahead (by rw [hk]; exact hl') ha', hk, hS, hp, hx, ht, hA]
  exact lsLess_aheadKeyOf hs

theorem keyViewsL_eq_ahead {st st' : State P1 P2} {h src : NodeID}
    {cnt : ProtocolDefinitions.Counter}
    (hA : Task.aComp st' h src cnt = Task.aComp st h src cnt) (hk : nextKey st' h src = nextKey st h src)
    (hl : lag value wf size st (nextKey st h src) = 0)
    (ha : IsAhead value wf size st (nextKey st h src))
    (hl' : lag value wf size st' (nextKey st h src) = 0)
    (hS : aheadSumX value wf size st' (nextKey st h src) =
      aheadSumX value wf size st (nextKey st h src))
    (hp : pend value wf size st' (nextKey st h src) = pend value wf size st (nextKey st h src))
    (hx : nStar value wf size st' (nextKey st h src) = nStar value wf size st (nextKey st h src))
    (ht : tStar value wf size st' (nextKey st h src) = tStar value wf size st (nextKey st h src))
    (hs : aheadSlots pcall0 codec hr st' (nStar value wf size st (nextKey st h src))
          (tStar value wf size st (nextKey st h src)) =
        aheadSlots pcall0 codec hr st (nStar value wf size st (nextKey st h src))
          (tStar value wf size st (nextKey st h src))) :
    keyViewsL value wf size pcall0 codec hr st' h src cnt =
      keyViewsL value wf size pcall0 codec hr st h src cnt := by
  have ha' : IsAhead value wf size st' (nextKey st' h src) := by
    rw [hk]; show 0 < _; rw [hp]; exact ha
  rw [keyViewsL_ahead hl ha, keyViewsL_ahead (by rw [hk]; exact hl') ha', hk, hS, hp, hx, ht, hA,
    hs]

theorem ctaskViewsL_eq_ahead {st st' : State P1 P2} {h src : NodeID}
    (hk : nextKey st' h src = nextKey st h src)
    (hl : lag value wf size st (nextKey st h src) = 0)
    (ha : IsAhead value wf size st (nextKey st h src))
    (hl' : lag value wf size st' (nextKey st h src) = 0)
    (hp : pend value wf size st' (nextKey st h src) = pend value wf size st (nextKey st h src))
    (hx : nStar value wf size st' (nextKey st h src) = nStar value wf size st (nextKey st h src))
    (ht : tStar value wf size st' (nextKey st h src) = tStar value wf size st (nextKey st h src))
    (hs : aheadTask pcall0 codec holderOf idle st' h (nStar value wf size st (nextKey st h src))
          (tStar value wf size st (nextKey st h src)) =
        aheadTask pcall0 codec holderOf idle st h (nStar value wf size st (nextKey st h src))
          (tStar value wf size st (nextKey st h src))) :
    ctaskViewsL value wf size pcall0 codec holderOf idle st' h src =
      ctaskViewsL value wf size pcall0 codec holderOf idle st h src := by
  have ha' : IsAhead value wf size st' (nextKey st' h src) := by
    rw [hk]; show 0 < _; rw [hp]; exact ha
  rw [ctaskViewsL_ahead hl ha, ctaskViewsL_ahead (by rw [hk]; exact hl') ha', hk, hx, ht, hs]

theorem keyViewsL_lt_of_P {st st' : State P1 P2} {h src : NodeID}
    {cnt : ProtocolDefinitions.Counter}
    (hA : Task.aComp st' h src cnt = Task.aComp st h src cnt) (hk : nextKey st' h src = nextKey st h src)
    (hl : lag value wf size st (nextKey st h src) = 0)
    (hna : ¬ IsAhead value wf size st (nextKey st h src))
    (hl' : lag value wf size st' (nextKey st h src) = 0)
    (hpend : aheadSumX value wf size st' (nextKey st h src) =
        aheadSumX value wf size st (nextKey st h src) →
      pend value wf size st' (nextKey st h src) ≤ pend value wf size st (nextKey st h src))
    (hlt : lsLess (keyViewsP value wf size (fun _ => 0) st' h src cnt)
      (keyViewsP value wf size (fun _ => 0) st h src cnt)) :
    lsLess (keyViewsL value wf size pcall0 codec hr st' h src cnt)
      (keyViewsL value wf size pcall0 codec hr st h src cnt) := by
  rw [keyViewsL_P hl hna]
  by_cases ha' : IsAhead value wf size st' (nextKey st h src)
  · rw [keyViewsL_ahead (by rw [hk]; exact hl') (by rw [hk]; exact ha')]
    revert hlt
    unfold keyViewsP
    rw [hk]
    have hp' : 0 < pend value wf size st' (nextKey st h src) := ha'
    have hp : pend value wf size st (nextKey st h src) = 0 := by
      by_contra hc; exact hna (show 0 < _ by omega)
    rw [hA]
    intro hl0
    rw [lsLess_iff'] at hl0 ⊢; simp only [aheadKeyOf] at hl0 ⊢
    simp only [pA, pPhase, pC1, pC2, pC3, pC4, pC5, pC6, mk8, true_and, Nat.lt_irrefl, false_or,
      and_true, or_false] at hl0 ⊢
    by_cases hS : aheadSumX value wf size st' (nextKey st h src) =
      aheadSumX value wf size st (nextKey st h src)
    · have := hpend hS; omega
    · omega
  · rw [keyViewsL_P (by rw [hk]; exact hl') (by rw [hk]; exact ha')]; exact hlt

theorem notAhead_of_P_eq {st st' : State P1 P2} {h src : NodeID}
    {cnt : ProtocolDefinitions.Counter} (hk : nextKey st' h src = nextKey st h src)
    (hna : ¬ IsAhead value wf size st (nextKey st h src))
    (hpend : aheadSumX value wf size st' (nextKey st h src) =
        aheadSumX value wf size st (nextKey st h src) →
      pend value wf size st' (nextKey st h src) ≤ pend value wf size st (nextKey st h src))
    (heq : keyViewsP value wf size (fun _ => 0) st' h src cnt =
      keyViewsP value wf size (fun _ => 0) st h src cnt) :
    ¬ IsAhead value wf size st' (nextKey st h src) := by
  intro ha'
  have e2 := congrArg pC2 heq
  have hp : pend value wf size st (nextKey st h src) = 0 := by
    by_contra hc; exact hna (show 0 < _ by omega)
  have ha2 : 0 < pend value wf size st' (nextKey st h src) := ha'
  have e2' : aheadSumX value wf size st' (nextKey st h src) =
      aheadSumX value wf size st (nextKey st h src) := by
    have : pC2 (keyViewsP value wf size (fun _ => 0) st' h src cnt) =
        aheadSumX value wf size st' (nextKey st' h src) := rfl
    rw [this, hk] at e2; exact e2
  have := hpend e2'
  omega

theorem keyViewsL_eq_of_P {st st' : State P1 P2} {h src : NodeID}
    {cnt : ProtocolDefinitions.Counter} (hk : nextKey st' h src = nextKey st h src)
    (hl : lag value wf size st (nextKey st h src) = 0)
    (hna : ¬ IsAhead value wf size st (nextKey st h src))
    (hl' : lag value wf size st' (nextKey st h src) = 0)
    (hpend : aheadSumX value wf size st' (nextKey st h src) =
        aheadSumX value wf size st (nextKey st h src) →
      pend value wf size st' (nextKey st h src) ≤ pend value wf size st (nextKey st h src))
    (heq : keyViewsP value wf size (fun _ => 0) st' h src cnt =
      keyViewsP value wf size (fun _ => 0) st h src cnt) :
    keyViewsL value wf size pcall0 codec hr st' h src cnt =
      keyViewsL value wf size pcall0 codec hr st h src cnt := by
  have hna' := notAhead_of_P_eq hk hna hpend heq
  rw [keyViewsL_P hl hna, keyViewsL_P (by rw [hk]; exact hl') (by rw [hk]; exact hna'), heq]

theorem ctaskViewsL_eq_of_P {st st' : State P1 P2} {h src : NodeID}
    (hk : nextKey st' h src = nextKey st h src)
    (hl : lag value wf size st (nextKey st h src) = 0)
    (hna : ¬ IsAhead value wf size st (nextKey st h src))
    (hl' : lag value wf size st' (nextKey st h src) = 0)
    (hna' : ¬ IsAhead value wf size st' (nextKey st h src))
    (heq : ctaskViewsP (fun _ => 0) (fun _ => idle) st' h =
      ctaskViewsP (fun _ => 0) (fun _ => idle) st h) :
    ctaskViewsL value wf size pcall0 codec holderOf idle st' h src =
      ctaskViewsL value wf size pcall0 codec holderOf idle st h src := by
  rw [ctaskViewsL_P hl hna, ctaskViewsL_P (by rw [hk]; exact hl') (by rw [hk]; exact hna'), heq]

end Lemmas

end MeasureV6

end HotStuffLogServiceRestriction
