import Lib4H.HotStuffLogService.MeasureV6
import Lib4H.HotStuffLogService.PhaseViewsP
import Lib4H.HotStuffLogService.QcLedgerStep

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseViewsLag

open LiveRef LiveGlue LiveTaskLS
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap PhaseViews ViewsHyps ViewsResidue JoinFacts StoreFacts MeasureV4 LiveViews
  PhaseViewsX TimelyBase MeasureV5
open PhaseFetchT LearnTargets LagTargets PhaseCover PhaseGhost PhaseGhostP PhaseLearnCover
  PhaseLearnFetch PhaseLearnDecide MeasureV6 PhaseViewsP

variable {M CS P1 P2 Nonce : Type}

theorem covered_of_qcNext {cs : AbstractChainState.Node} {h : Nat}
    (hq : h < SrcGuardFacts.qcNext cs.commitQC) : Covered cs h := by
  unfold Covered commitHeight
  unfold SrcGuardFacts.qcNext at hq
  rcases hc : cs.commitQC with _ | ⟨v, val⟩
  · rw [hc] at hq; simp at hq
  · rw [hc] at hq
    rcases hb : HotStuffBlock.blockOfValue val with _ | b
    · simp [hb] at hq
    · refine ⟨b.height, by simp [hb], ?_⟩
      simp [hb] at hq; omega

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem lagAt_le_next (size h src : NodeID)
    (hinv : InvarLive wf pcall0 crypto codec st)
    (hcan : ExecKey.ExpectedCanon reqValue wf size st)
    {ns : Node} (hsrc : HonestNode st.nodes h ns) (id : NodeID) :
    lagAt reqValue wf size (nextState wf pcall0 crypto codec st tr qy)
        (nextKey st h src) id ≤
      lagAt reqValue wf size st (nextKey st h src) id := by
  unfold lagAt
  cases hn' : nodeAt (nextState wf pcall0 crypto codec st tr qy) id with
  | none => exact Nat.zero_le _
  | some n' =>
    have hh' := nodeAt_iff.mp hn'
    obtain ⟨n, hn, -⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hh'
    rw [nodeAt_iff.mpr hn]
    dsimp only
    by_cases hc : 0 < (nextKey st h src).2 ∧ n'.second.ledger.exec ≤
        execHeight reqValue wf size
          (Ex (nextState wf pcall0 crypto codec st tr qy)) (predKey (nextKey st h src))
    · obtain ⟨hpos, hle⟩ := hc
      have hp := pred_execKey_src hcan hsrc hpos
      have he := execHeight_stable (LiveClosedLS.decided_stab wf pcall0 crypto codec st tr qy)
        (LogFacts.decided_unique hinv.1.1.1)
        (InvarAuthStep.decidedUnique_next wf pcall0 crypto codec st tr qy hinv.1.1).2
        (LiveClosedLS.decidedDownClosed_of hinv) hp
      have hm : n.second.ledger.exec ≤ n'.second.ledger.exec := by
        rw [JoinFacts.ledger_join wf pcall0 crypto codec st tr qy hn hh']
        exact DecidedSome.clients_exec_le _ _ _ _ _ _
      rw [if_pos ⟨hpos, hle⟩, if_pos ⟨hpos, Nat.le_trans hm (he ▸ hle)⟩]
    · rw [if_neg hc]; exact Nat.zero_le _

theorem lag_le_next (size h src : NodeID)
    (hinv : InvarLive wf pcall0 crypto codec st)
    (hcan : ExecKey.ExpectedCanon reqValue wf size st)
    {ns : Node} (hsrc : HonestNode st.nodes h ns) :
    lag reqValue wf size (nextState wf pcall0 crypto codec st tr qy)
        (nextKey st h src) ≤
      lag reqValue wf size st (nextKey st h src) := by
  unfold lag
  rw [nodesLen_next wf pcall0 crypto codec st tr qy]
  exact sum_le_pw _ _ _ (fun i _ => lagAt_le_next wf pcall0 crypto codec st tr qy size h src hinv
    hcan hsrc i)

end Steps

theorem lag_zero_of_canon {value : ViewProof → ProtocolDefinitions.Value}
    {wf : Runtime.Message → Bool} {size : NodeID} {st : State P1 P2} {k0 : RClientsAPI.Key}
    (hc : ExecKey.ExpectedCanon value wf size st)
    (hall : ∀ m n, HonestNode st.nodes m n →
      ExecutionLedger.expected n.second.ledger k0.1 = k0.2) :
    lag value wf size st k0 = 0 := by
  have hz : ∀ id, lagAt value wf size st k0 id = 0 := by
    intro id
    unfold lagAt
    cases hn : nodeAt st id with
    | none => rfl
    | some n =>
      dsimp only
      rw [if_neg]
      rintro ⟨hpos, hle⟩
      have hh := nodeAt_iff.mp hn
      have he : k0.2 ≤ ExecKey.canonExpected value wf size (Ex st) n.second.ledger.exec k0.1 := by
        rw [← (hc id n hh).1 k0.1, hall id n hh]
      exact absurd hle (Nat.not_le.mpr (hp_lt_exec_of_canon he hpos))
  unfold lag
  rw [show lagAt value wf size st k0 = fun _ => 0 from funext hz]
  simp

section Main

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)
  (hr : State P1 P2 → NodeID → View → Nat × Nat)
  (holderOf : State P1 P2 → NodeID → View → NodeID) (idle : ProofBuilder.AbstractTask Task)

theorem lagPipe_core (x : NodeID) (t : Nat) {nx : Node}
    (hinv : InvarLive wf pcall0 crypto codec st)
    (hqv : StepQueryValid pcall0 crypto codec st tr qy) (hs : st.stable = true)
    (hCB : CoverFacts.CommitBound st) (hAcc : CoverFacts4.AccInv (chainPC pcall0 codec) st)
    (hPA : PendingAcc.PendingAccInv pcall0 codec st)
    (hLC : LedgerCover.LedgerCovers st) (hEG : DecidedSome.ExecGeFrontier st)
    (hxH : HonestNode st.nodes x nx) (hex : ∃ n, CoverHolds st t n)
    (hfo : ∀ node node', HonestNode st.nodes x node →
      HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes x node' →
      FetchOpenL wf pcall0 crypto codec st tr qy holderOf hr x node node')
    (hdo : FetchedAt st x t → ∀ node, HonestNode st.nodes x node →
      DecideOpenL wf crypto codec st tr qy x t node) :
    DoneAt (nextState wf pcall0 crypto codec st tr qy) x t ∨
    Lt5 (lagSlots pcall0 codec hr (nextState wf pcall0 crypto codec st tr qy) x t)
      (lagSlots pcall0 codec hr st x t) ∨
    (lagSlots pcall0 codec hr (nextState wf pcall0 crypto codec st tr qy) x t =
        lagSlots pcall0 codec hr st x t ∧
      lagTask pcall0 codec holderOf idle (nextState wf pcall0 crypto codec st tr qy) x t =
        lagTask pcall0 codec holderOf idle st x t ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (lagTask pcall0 codec holderOf idle st x t)) := by
  obtain ⟨nx', hnx'⟩ := IndepFacts.honest_next wf pcall0 crypto codec st tr qy hxH
  have hI' := invarLive_next wf pcall0 crypto codec st tr qy hinv hqv
  by_cases hf : FetchedAt st x t
  · have hf' := fetchedAt_kept wf pcall0 crypto codec st tr qy x t hinv hI' hf
    rcases decide_core_done wf pcall0 crypto codec st tr qy x t hinv hqv hLC hEG hs hxH hnx' hf
        (hdo hf nx hxH) with h | h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (lagSlots_lt_decide hf hf' h))
    · right; right
      simp only [lagSlots, lagTask, hf, hf', if_true]
      exact ⟨by simp only [dM1, dM2, dM3, h1], h2, h3⟩
  by_cases hc : CoveredAt (hK t) st x x
  · have hc' := coveredAt_kept wf pcall0 crypto codec st tr qy x t hinv hqv hc
    rcases fetch_core wf pcall0 crypto codec st tr qy holderOf idle hr x t hinv hI' hqv hs hxH
        hnx' hc hf (hfo nx nx' hxH hnx') with h | h | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl (lagSlots_lt_fetch hf hc hc' (Or.inl h)))
    · exact Or.inr (Or.inl (lagSlots_lt_fetch hf hc hc' (Or.inr h)))
    · by_cases hf' : FetchedAt (nextState wf pcall0 crypto codec st tr qy) x t
      · exact Or.inr (Or.inl (lagSlots_lt_fetch hf hc hc' (Or.inl hf')))
      right; right
      simp only [lagSlots, lagTask, hf, hf', hc, hc', if_true, if_false]
      exact ⟨by simp only [fM1, fM2, fM3, fM4, h1], h2, h3⟩
  rcases cover_core wf pcall0 crypto codec st tr qy x t hinv hqv hs hCB hAcc (hPA x) ⟨nx, hxH⟩
      hex hc with h | h | ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl (lagSlots_lt_cover hf hc (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inl (lagSlots_lt_cover hf hc (Or.inr (Or.inr h))))
  · by_cases hf' : FetchedAt (nextState wf pcall0 crypto codec st tr qy) x t
    · exact Or.inr (Or.inl (lagSlots_lt_cover hf hc (Or.inl hf')))
    by_cases hc' : CoveredAt (hK t) (nextState wf pcall0 crypto codec st tr qy) x x
    · exact Or.inr (Or.inl (lagSlots_lt_cover hf hc (Or.inr (Or.inl hc'))))
    right; right
    simp only [lagSlots, lagTask, hf, hf', hc, hc', if_false]
    exact ⟨by rw [h1], h2, h3⟩

end Main

end PhaseViewsLag

end HotStuffLogServiceRestriction
