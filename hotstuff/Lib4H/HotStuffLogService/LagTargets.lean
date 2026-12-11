import Lib4H.HotStuffLogService.LearnTargets

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LagTargets

open LiveRef LiveGlue
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap PhaseViews ViewsHyps ViewsResidue JoinFacts StoreFacts MeasureV4 LiveViews
open LearnTargets

variable {M CS P1 P2 Nonce : Type}

section Defs

variable (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool)
  (size : NodeID)

noncomputable def lagAt (st : State P1 P2) (k0 : RClientsAPI.Key) (id : NodeID) : Nat :=
  match nodeAt st id with
  | some n => if 0 < k0.2 ∧ n.second.ledger.exec ≤ execHeight value wf size (Ex st) (predKey k0)
      then 1 else 0
  | none => 0

noncomputable def lag (st : State P1 P2) (k0 : RClientsAPI.Key) : Nat :=
  ((List.range st.nodes.length).map (lagAt value wf size st k0)).sum

noncomputable def nLag (st : State P1 P2) (k0 : RClientsAPI.Key) : NodeID :=
  if h : ∃ id, 0 < lagAt value wf size st k0 id then Nat.find h else 0

end Defs

section Lemmas

variable {value : ViewProof → ProtocolDefinitions.Value} {wf : Runtime.Message → Bool}
  {size : NodeID}

theorem lag_zero_exec {st : State P1 P2} {k0 : RClientsAPI.Key}
    (h0 : lag value wf size st k0 = 0) :
    ∀ id n, HonestNode st.nodes id n → 0 < k0.2 →
      execHeight value wf size (Ex st) (predKey k0) < n.second.ledger.exec := by
  intro id n hn hpos
  have hn' := nodeAt_iff.mpr hn
  have hid := lt_length_of_nodeAt hn'
  have hz : lagAt value wf size st k0 id = 0 := by
    unfold lag at h0
    have := le_sum_of_mem' (List.mem_map_of_mem (f := lagAt value wf size st k0)
      (List.mem_range.mpr hid))
    omega
  unfold lagAt at hz
  rw [hn'] at hz
  dsimp only at hz
  apply Nat.lt_of_not_le
  intro hle
  rw [if_pos ⟨hpos, hle⟩] at hz
  exact absurd hz Nat.one_ne_zero

theorem hp_lt_exec_of_canon {ex : AbstractChain.ExtraState P1} {k0 : RClientsAPI.Key} {e : Nat}
    (he : k0.2 ≤ ExecKey.canonExpected value wf size ex e k0.1) (hpos : 0 < k0.2) :
    execHeight value wf size ex (predKey k0) < e := by
  have h3 : k0.2 - 1 < ExecKey.canonRun wf size (ExecKey.decLog value ex) e k0.1 := by
    exact Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) he
  obtain ⟨j, -, hj, hx⟩ := MeasureV4.canon_passes wf size (ExecKey.decLog value ex) k0.1
    (k0.2 - 1) 0 e (Nat.zero_le _) (by simp only [ExecKey.canonRun]; exact Nat.zero_le _) h3
  have hk : ExecKey.ExecKey value wf size ex (predKey k0) := ⟨j, hx⟩
  unfold execHeight
  rw [dif_pos hk]
  exact Nat.lt_of_le_of_lt (Nat.find_min' hk hx) hj

theorem lag_zero_expected {st : State P1 P2} {k0 : RClientsAPI.Key}
    (h0 : lag value wf size st k0 = 0) (hc : ExecKey.ExpectedCanon value wf size st)
    (hpred : 0 < k0.2 → ExecKey.ExecKey value wf size (Ex st) (predKey k0))
    (hnot : ¬ ExecKey.ExecKey value wf size (Ex st) k0) :
    ∀ id n, HonestNode st.nodes id n →
      ExecutionLedger.expected n.second.ledger k0.1 = k0.2 := by
  intro id n hn
  rw [(hc id n hn).1 k0.1]
  unfold ExecKey.canonExpected
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro hlt
    obtain ⟨j, -, -, hx⟩ := MeasureV4.canon_passes wf size (ExecKey.decLog value (Ex st)) k0.1
      k0.2 0 _ (Nat.zero_le _) (by simp only [ExecKey.canonRun]; exact Nat.zero_le _) hlt
    exact hnot ⟨j, hx⟩
  · by_cases hpos : 0 < k0.2
    · have hp := hpred hpos
      have hlt := lag_zero_exec h0 id n hn hpos
      have hfs : ExecKey.ExecAt wf size (ExecKey.decLog value (Ex st))
          (execHeight value wf size (Ex st) (predKey k0)) (predKey k0) := by
        unfold execHeight; rw [dif_pos hp]; exact Nat.find_spec hp
      have hcnt := (ExecKey.execAt_counter wf size hfs).2
      have hmono := ExecKey.canonRun_mono wf size (ExecKey.decLog value (Ex st)) k0.1
        (Nat.succ_le_of_lt hlt)
      have h4 : k0.2 - 1 < ExecKey.canonRun wf size (ExecKey.decLog value (Ex st))
          (execHeight value wf size (Ex st) (predKey k0) + 1) k0.1 := hcnt
      have h5 : k0.2 - 1 + 1 ≤ ExecKey.canonRun wf size (ExecKey.decLog value (Ex st))
          n.second.ledger.exec k0.1 := Nat.le_trans h4 hmono
      rwa [Nat.sub_add_cancel hpos] at h5
    · rw [Nat.eq_zero_of_not_pos hpos]; exact Nat.zero_le _

theorem lag_zero_pendII {st : State P1 P2} {k0 : RClientsAPI.Key}
    (h0 : lag value wf size st k0 = 0) :
    ∀ id n, HonestNode st.nodes id n → PendII value wf size (Ex st) n.second k0 = [] := by
  intro id n hn
  unfold PendII
  by_cases hpos : 0 < k0.2
  · have hlt := lag_zero_exec h0 id n hn hpos
    rw [if_neg (fun hh => absurd hh.2.2 (Nat.not_le.mpr hlt))]
  · rw [if_neg (fun hh => hpos hh.1)]

end Lemmas

end LagTargets

end HotStuffLogServiceRestriction
