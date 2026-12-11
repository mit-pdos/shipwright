import Lib4.ReplicatedLogService.Live

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum)
open Classical

namespace ReplicatedLogServiceRestriction

theorem runs_ready {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID) (h1 : NodesOk wf st)
    (hs : src < issuers st) (hr : Runs wf st src at_) :
    FetchReady wf st src at_ ∧
      st.nodes[at_]!.get!.first.second.first.ledger.exec ≤ nStar wf st src at_ := by
  obtain ⟨hx1, hx2, hrun⟩ := hr
  have hok : ExecOk wf st.extra.first.first.log (issuers st)
      st.nodes[at_]!.get!.first.second.first.ledger := (h1 at_ ⟨hx1, hx2⟩).1
  set xn := st.nodes[at_]!.get!.first.second.first.ledger with hxn
  simp only [exec0, ExecutionLedger.run] at hrun
  generalize hB : ExecutionLedger.boundary xn.exec (period st) xn.log.size = B at hrun
  obtain ⟨hok0, -, -⟩ := execute_ok wf st.extra.first.first.log (issuers st) xn
    xn.log.size B hok
  obtain ⟨-, -, -, -, a5⟩ := execute_gap wf (issuers st) xn xn.log.size B (pending_bound xn)
  generalize (ExecutionLedger.execute wf (issuers st) xn xn.log.size B).1 = e0 at hok0 a5 hrun
  have hj := hok.2.2.2.2.2.2 src hs
  rw [hok0.2.2.2.2.2.2 src hs, hj] at hrun
  have hex : ∃ k, ((fold wf st.extra.first.first.log (issuers st) xn.exec).done[src]!).length <
      ((fold wf st.extra.first.first.log (issuers st) k).done[src]!).length := ⟨_, hrun⟩
  obtain ⟨k, hk, hmin⟩ := least_witness _ hex
  try simp only at hk hmin
  have hke : k ≤ e0.exec := Nat.le_of_not_lt fun hc => hmin _ hc hrun
  have hk0 : xn.exec < k := by
    by_contra hc
    have := ((fold_monotone wf st.extra.first.first.log (issuers st) _ xn.exec
      (Nat.le_of_not_lt hc)).2.2 src hs).1
    omega
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by unfold SeqNum at *; omega⟩
  have hnP := hmin n (Nat.lt_succ_self n)
  have hmem : Dafny.IMap.Mem st.extra.first.first.log n :=
    hok0.2.2.2.2.2.1 n (by unfold SeqNum at *; omega)
  rw [fold_step, ite_eq_left hmem] at hk
  have happ : AppliesKey wf (issuers st) (fold wf st.extra.first.first.log (issuers st) n)
      (st.extra.first.first.log n).get! src (ExecutionLedger.expected xn src) := by
    rw [hj]
    generalize (st.extra.first.first.log n).get! = v at hk ⊢
    cases v with
    | none => exact absurd hk hnP
    | some x =>
      obtain ⟨pre, cv, post, hcvs, hsrc, hcnt, hA⟩ :=
        batch_crossing wf (issuers st) src _
          (ClientValueCodec.decodeBatch x) _ (Nat.le_of_not_lt hnP) hk
      exact ⟨x, pre, cv, post, rfl, hcvs, hsrc, hcnt, hA⟩
  have hrec : ∀ m : SeqNum, m ≤ n → RecordedSomewhere st m := by
    intro m hm
    refine ⟨at_, hx1, hx2, ?_⟩
    show m ∈ xn.log ∨ m < xn.low
    by_cases hl : m < xn.low
    · exact Or.inr hl
    · left
      by_cases he : m < xn.exec
      · exact hok.2.2.2.2.1 m ⟨Nat.le_of_not_lt hl, he⟩
      · exact a5 m ⟨Nat.le_of_not_lt he, by unfold SeqNum at *; omega⟩
  have hfr : FetchReady wf st src at_ := ⟨hx1, hx2, n, hrec, hmem, happ⟩
  exact ⟨hfr, exec_below_ready wf st src at_ _ h1 ⟨hx1, hx2⟩ (nStar_spec wf st src at_ hfr).1⟩

end ReplicatedLogServiceRestriction
