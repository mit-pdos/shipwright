import Lib4H.HotStuffLogService.TimelyBase
import Lib4H.HotStuffLogService.MeasureV4
import Lib4H.HotStuffLogService.PhaseViews
import Lib4H.HotStuffLogService.PhaseViewsX

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace MeasureV5

open LiveRef LiveGlue
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap PhaseViews ViewsHyps ViewsResidue JoinFacts StoreFacts MeasureV4 LiveViews
  PhaseViewsX TimelyBase

variable {M CS P1 P2 Nonce : Type}

local macro "vomega" : tactic => `(tactic| ((try unfold View at *) <;> omega))

def EntriesFinite (st : State P1 P2) : Prop := ∃ B, ∀ u, B ≤ u → ¬ EnteredJ st u

noncomputable def entB (st : State P1 P2) : View := baseOf (EnteredJ st)

noncomputable def topE (st : State P1 P2) : View := entB st - 1

noncomputable def advC (st : State P1 P2) : Nat := wJ st - topE st

noncomputable def wPOf (st : State P1 P2) : View :=
  if h : ∃ w, wJ st ≤ w ∧ EnteredJ st w then Nat.find h else wJ st

noncomputable def gapP (st : State P1 P2) : Nat := wPOf st - wJ st

noncomputable def awaitedV5 (st : State P1 P2) (h : NodeID) : AbstractChain.Task :=
  if advC st = 0 then .decideP (wPOf st) h else .advanceF (topE st)

section Generic

variable (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool)
  (size : NodeID)

noncomputable def keyViewsP (learn : State P1 P2 → Nat) (st : State P1 P2)
    (h src : NodeID) (cnt : ProtocolDefinitions.Counter) : LsPrefix :=
  mk8 (Task.aComp st h src cnt) 4 0 (aheadSumX value wf size st (nextKey st h src))
    (learn st) (staleCountX value wf size st (nextKey st h src)) (advC st) (gapP st)

theorem pA_keyViewsP {learn : State P1 P2 → Nat} {st : State P1 P2} {h src : NodeID}
    {cnt : ProtocolDefinitions.Counter} :
    pA (keyViewsP value wf size learn st h src cnt) = Task.aComp st h src cnt := rfl

theorem pPhase_keyViewsP {learn : State P1 P2 → Nat} {st : State P1 P2} {h src : NodeID}
    {cnt : ProtocolDefinitions.Counter} :
    pPhase (keyViewsP value wf size learn st h src cnt) = 4 := rfl

end Generic

noncomputable def ctaskViewsP (learn : State P1 P2 → Nat)
    (learnTask : State P1 P2 → ProofBuilder.AbstractTask Task)
    (st : State P1 P2) (h : NodeID) : ProofBuilder.AbstractTask Task :=
  if 0 < learn st then learnTask st else chainTask (awaitedV5 st h)

theorem wJ_pos (st : State P1 P2) : 0 < wJ st := by
  unfold wJ J; vomega

theorem entB_mono {st st' : State P1 P2} (he : EntriesKept st st')
    (hf' : EntriesFinite st') : entB st ≤ entB st' :=
  baseOf_mono he hf'

theorem topE_max {st : State P1 P2} (hf : EntriesFinite st) {u : View}
    (hu : EnteredJ st u) : u ≤ topE st := by
  have hlt : u < entB st := Nat.lt_of_not_le fun hle => baseOf_spec hf u hle hu
  unfold topE; vomega

theorem topE_entered {st : State P1 P2} (hf : EntriesFinite st)
    (hent : ∃ w, EnteredJ st w) : EnteredJ st (topE st) := by
  obtain ⟨w, hw⟩ := hent
  have hpos : 0 < entB st := Nat.lt_of_not_le fun hle =>
    baseOf_spec hf w (Nat.le_trans hle (Nat.zero_le _)) hw
  exact baseOf_pred hf hpos

theorem adv_pos_no_entry {st : State P1 P2} (hf : EntriesFinite st) (hpos : 0 < advC st)
    {u : View} (hu : wJ st ≤ u) : ¬ EnteredJ st u := by
  intro h
  have := topE_max hf h
  unfold advC at hpos; vomega

theorem gapP_zero_of_adv {st : State P1 P2} (hf : EntriesFinite st) (hpos : 0 < advC st) :
    gapP st = 0 := by
  unfold gapP wPOf
  rw [dif_neg (fun ⟨w, hw, hj⟩ => adv_pos_no_entry hf hpos hw hj)]
  exact Nat.sub_self _

theorem wJ_le_wPOf (st : State P1 P2) : wJ st ≤ wPOf st := by
  unfold wPOf
  split
  · rename_i h; exact (Nat.find_spec h).1
  · exact Nat.le_refl _

theorem wPOf_spec {st : State P1 P2} (h : ∃ w, wJ st ≤ w ∧ EnteredJ st w) :
    wJ st ≤ wPOf st ∧ EnteredJ st (wPOf st) ∧ ∀ v, wJ st ≤ v → EnteredJ st v → wPOf st ≤ v := by
  unfold wPOf
  rw [dif_pos h]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun v hv hj => Nat.find_min' h ⟨hv, hj⟩⟩

theorem exists_of_adv_zero {st : State P1 P2} (hf : EntriesFinite st) (h0 : advC st = 0) :
    ∃ w, wJ st ≤ w ∧ EnteredJ st w := by
  have hpos := wJ_pos st
  have hle : wJ st ≤ topE st := by unfold advC at h0; vomega
  have hent : ∃ w, EnteredJ st w := by
    refine Classical.byContradiction fun hn => ?_
    have hn' : ∀ u, ¬ EnteredJ st u := fun u hu => hn ⟨u, hu⟩
    have hb : entB st = 0 := by
      have := Nat.le_antisymm (Nat.le_of_not_lt fun hlt =>
        hn' _ (baseOf_pred hf hlt)) (Nat.zero_le _)
      exact this
    unfold topE at hle; rw [hb] at hle; vomega
  exact ⟨topE st, hle, topE_entered hf hent⟩

theorem wPOf_spec_of_adv_zero {st : State P1 P2} (hf : EntriesFinite st) (h0 : advC st = 0) :
    wJ st ≤ wPOf st ∧ EnteredJ st (wPOf st) ∧ ∀ v, wJ st ≤ v → EnteredJ st v → wPOf st ≤ v :=
  wPOf_spec (exists_of_adv_zero hf h0)

theorem entriesFinite_of {st st' : State P1 P2} (he : EntriesKept st st')
    (hf' : EntriesFinite st') : EntriesFinite st :=
  let ⟨B, hB⟩ := hf'
  ⟨B, fun u hu hj => hB u hu (he u hj)⟩

theorem measure_stepP {st st' : State P1 P2} (h : NodeID) (hwJ : wJ st' = wJ st)
    (he : EntriesKept st st') (hf' : EntriesFinite st') :
    advC st' ≤ advC st ∧ (advC st' = advC st → gapP st' ≤ gapP st) ∧
    (advC st' = advC st → gapP st' = gapP st → awaitedV5 st' h = awaitedV5 st h) := by
  have hf := entriesFinite_of he hf'
  have hm := entB_mono he hf'
  have ht : topE st ≤ topE st' := by unfold topE; vomega
  refine ⟨by unfold advC; vomega, fun ha => ?_, fun ha hg => ?_⟩
  · by_cases h0 : advC st = 0
    · obtain ⟨hw, hj, -⟩ := wPOf_spec_of_adv_zero hf h0
      obtain ⟨-, -, hmin'⟩ := wPOf_spec_of_adv_zero hf' (ha.trans h0)
      have := hmin' (wPOf st) (by rw [hwJ]; exact hw) (he _ hj)
      unfold gapP; rw [hwJ]; vomega
    · rw [gapP_zero_of_adv hf' (by vomega)]; exact Nat.zero_le _
  · unfold awaitedV5
    by_cases h0 : advC st = 0
    · rw [if_pos (ha.trans h0), if_pos h0]
      have h1 := wJ_le_wPOf st
      have h2 := wJ_le_wPOf st'
      unfold gapP at hg
      have : wPOf st' = wPOf st := by vomega
      rw [this]
    · rw [if_neg (by vomega), if_neg h0]
      unfold advC at ha h0
      have : topE st' = topE st := by vomega
      rw [this]

theorem adv_lt_of_new_entry {st st' : State P1 P2} (hwJ : wJ st' = wJ st)
    (hpos : 0 < advC st) {u : View} (hu : topE st < u) (h : EnteredJ st' u)
    (hf' : EntriesFinite st') : advC st' < advC st := by
  have := topE_max hf' h
  unfold advC at hpos ⊢; vomega

theorem delayAt_congr {st st' : State P1 P2} (hn : nN st' = nN st)
    (hd : (chainSt st').delay = (chainSt st).delay)
    (hp : (chainSt st').extra.params.duration0 = (chainSt st).extra.params.duration0) :
    DelayAt st' = DelayAt st := by
  funext F
  unfold DelayAt
  rw [hd, hp, hn]

theorem Fstar_congr {st st' : State P1 P2} (hD : DelayAt st' = DelayAt st) :
    Fstar st' = Fstar st := by
  unfold Fstar
  apply Nat.le_antisymm
  · exact Nat.find_min' _ (by rw [hD]; exact Nat.find_spec (delayAt_exists st))
  · exact Nat.find_min' _ (by rw [← hD]; exact Nat.find_spec (delayAt_exists st'))

theorem J_congr {st st' : State P1 P2} (hn : nN st' = nN st)
    (hd : (chainSt st').delay = (chainSt st).delay)
    (hp : (chainSt st').extra.params.duration0 = (chainSt st).extra.params.duration0) :
    J st' = J st := by
  unfold J
  rw [Fstar_congr (delayAt_congr hn hd hp), hn]

theorem wJ_eq_of {st st' : State P1 P2} (hb : baseC st' = baseC st) (hJ : J st' = J st) :
    wJ st' = wJ st := by
  unfold wJ; rw [hb, hJ]

end MeasureV5

end HotStuffLogServiceRestriction
