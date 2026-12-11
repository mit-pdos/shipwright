import Lib4H.HotStuffLogService.ExecKey
import Lib4H.HotStuffLogService.CertifiedPre
import Lib4H.HotStuffLogService.NodeCond

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)

namespace HotStuffLogServiceRestriction
namespace RunExec

theorem execute_reach (wf : Runtime.Message → Bool) (size : NodeID) (stop : SeqNum) (f : Nat) :
    ∀ (b : Nat) (l : ExecutionLedger.Ledger),
    (∀ k, l.exec ≤ k → k < f → k ∈ l.log) →
    ExecutionLedger.above l.log l.exec ≤ b →
    l.exec + ExecutionLedger.above l.log l.exec < stop →
    max l.exec f ≤ (ExecutionLedger.execute wf size l b stop).1.exec := by
  intro b
  induction b with
  | zero =>
    intro l hc hb hs
    unfold ExecutionLedger.execute
    simp only [true_or, dite_true]
    refine max_le (Nat.le_refl _) (Nat.le_of_not_lt fun hlt => ?_)
    have hm := hc _ (Nat.le_refl _) hlt
    have := ExecutionLedger.above_succ l.log l.exec hm
    omega
  | succ b ih =>
    intro l hc hb hs
    unfold ExecutionLedger.execute
    split
    · rename_i hstop
      refine max_le (Nat.le_refl _) (Nat.le_of_not_lt fun hlt => ?_)
      have hm := hc _ (Nat.le_refl _) hlt
      have := ExecutionLedger.above_succ l.log l.exec hm
      rcases hstop with h | h | h
      · omega
      · exact h hm
      · dsimp only [SeqNum] at *; omega
    · rename_i hstop
      have hm : l.exec ∈ l.log :=
        Classical.byContradiction fun hn => hstop (Or.inr (Or.inl hn))
      have hf := ExecutionLedger.executeOne_fields wf size l
      have hab := ExecutionLedger.above_succ l.log l.exec hm
      rcases e : ExecutionLedger.executeOne wf size l with ⟨l1, cs, ks⟩
      rw [e] at hf
      obtain ⟨hlog, -, hex, -, -⟩ := hf
      simp only [Nat.add_sub_cancel]
      have hb' : ExecutionLedger.above l1.log l1.exec ≤ b := by
        rw [hlog, hex]; rw [← hab] at hb; exact Nat.le_of_succ_le_succ hb
      have hs' : l1.exec + ExecutionLedger.above l1.log l1.exec < stop := by
        rw [hlog, hex]; rw [← hab] at hs; dsimp only [SeqNum] at *; omega
      have hc' : ∀ k, l1.exec ≤ k → k < f → k ∈ l1.log := by
        intro k hk hkf; rw [hlog]; rw [hex] at hk; exact hc k (Nat.le_of_succ_le hk) hkf
      have h2 := ih l1 hc' hb' hs'
      rcases e2 : ExecutionLedger.execute wf size l1 b stop with ⟨l2, cs', ks'⟩
      rw [e2] at h2
      simp only at h2 ⊢
      rw [hex] at h2
      exact le_trans (max_le_max (Nat.le_succ _) (le_refl _)) h2

theorem step_reach (wf : Runtime.Message → Bool) (size : NodeID)
    (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (f : Nat)
    (hc : ∀ k, k < f →
      ((ExecutionLedger.step wf size 0 l d true).1.log.get? k).isSome = true) :
    f ≤ (ExecutionLedger.step wf size 0 l d true).1.exec := by
  have hlog := LedgerCover.step_log_eq wf size 0 l d true
  rw [hlog] at hc
  have h := execute_reach wf size
    (ExecutionLedger.boundary (ExecutionLedger.record l d).exec 0
      (ExecutionLedger.record l d).log.size) f
    (ExecutionLedger.record l d).log.size (ExecutionLedger.record l d)
    (fun k _ hk => (Dafny.Map.mem_iff_get?_isSome _ _).2 (hc k hk))
    (ExecutionLedger.above_le_size _ _)
    (by
      have := ExecutionLedger.above_le_size (ExecutionLedger.record l d).log
        (ExecutionLedger.record l d).exec
      unfold ExecutionLedger.boundary; rw [if_pos rfl]
      dsimp only [SeqNum] at *; omega)
  simp only [ExecutionLedger.step, ite_true, ExecutionLedger.run]
  exact le_trans (le_max_right _ _) h

variable {M CS P1 P2 Nonce : Type}

theorem ledger_msg (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy) {src : NodeID} {node node' : Node}
    (hn : HonestNode st.nodes src node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes src node')
    (hm : PhaseRunsFetch2.EdgeMsgAt tr.base src) :
    ∃ (wf' : Runtime.Message → Bool) (size : NodeID) (d : ExecutionLedger.Decision),
      node'.second.ledger = (ExecutionLedger.step wf' size 0 node.second.ledger d true).1 := by
  obtain ⟨trctx, cr, s, m, o, htb⟩ := hm
  obtain ⟨c, l', hcb, -⟩ := NodeCond.clTr_dest wf crypto codec st tr qy htb
  obtain ⟨C, l0, hb0, rfl⟩ := JoinStep.transition2_local _ _ _ _ hcb hn
  obtain ⟨trctx', q, htb', rfl⟩ :=
    LogFacts.honestStep_of_rTr wf pcall0 crypto codec st tr qy hqv hb0 hn
  rw [htb] at htb'
  cases htb'
  obtain ⟨trctx'', htb'', hC⟩ := InvarChain.rTr_ctx wf crypto codec tr q hb0
  rw [htb] at htb''
  cases htb''
  have hcb0 : (JoinStep.clTr wf crypto codec st tr (some q)).base = .local_ src C.second l' :=
    hcb
  clear hcb
  obtain ⟨l'', hcb', hl⟩ := LedgerCover.transition2_fwd codec _ _ _ hb0 hn
  have hcb2 : (JoinStep.clTr wf crypto codec st tr (some q)).base = .local_ src C.second l'' :=
    hcb'
  rw [hcb0] at hcb2
  cases hcb2
  have hR : ∀ t, l' ≠ .timeout t := by
    intro t ht
    rcases hl with h | ⟨h, _⟩ <;> (rw [ht] at h; cases h)
  refine ⟨C.second.wellformed, (clSt st).extra.params.issuers,
    C.second.record (), ?_⟩
  rw [JoinFacts.ledger_join wf pcall0 crypto codec st tr (some q) hn hn']
  unfold AbstractRClients.nextNode
  rw [hcb0]
  dsimp only
  rw [if_pos rfl, NodeStep.rc_ledger _ crypto _ _ node.second hcb0 hR]
  have hrun : C.second.run () = true := by
    rw [hC, htb]; rfl
  unfold AbstractRClients.stepped
  rw [hrun]

theorem exec_ge_frontier_of_msg (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy) {src : NodeID} {node node' : Node}
    (hn : HonestNode st.nodes src node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes src node')
    (hm : PhaseRunsFetch2.EdgeMsgAt tr.base src)
    (hcov : LedgerCover.LedgerCovers (nextState wf pcall0 crypto codec st tr qy)) :
    node'.first.second.frontier ≤ node'.second.ledger.exec := by
  obtain ⟨wf', size, d, he⟩ := ledger_msg wf pcall0 crypto codec st tr qy hqv hn hn' hm
  have hc := (hcov src node' hn').2
  rw [he] at hc ⊢
  exact step_reach wf' size _ d _ hc

theorem decidedNonBatch_of {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M CS CL P1 P2} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2}
    (hinv : Invar wf pcall0 crypto codec st) :
    ExecKey.DecidedNonBatch reqValue (MeasureV3.Ex st) := by
  intro h b w hbd hbw
  obtain ⟨_, _, u, -, -, hcert, -, -⟩ := id hbd
  unfold HotStuffBlock.valueOf at hbw
  obtain ⟨rq, hrq, hrw⟩ := Option.map_eq_some_iff.1 hbw
  obtain ⟨p, v, hun, -, -, hvb⟩ := hinv.2.2.1.1 u b rq hcert hrq
  have hv : reqValue rq = v := by
    simp [reqValue, RClientsImplementation.valueOfRequest, hun]
  rw [← hrw, hv]
  exact hvb

theorem decidedNonBatch_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinvE : InvarE wf pcall0 crypto codec st)
    (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy) :
    ExecKey.DecidedNonBatch reqValue
      (MeasureV3.Ex (nextState wf pcall0 crypto codec st tr qy)) :=
  decidedNonBatch_of (invar_next wf pcall0 crypto codec st tr qy hinvE hq.1 hq.2)

theorem msg_past_key_false (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (value : ViewProof → ProtocolDefinitions.Value) (size : NodeID)
    (hinv : Invar wf pcall0 crypto codec st) (hqv : LogFacts.QV pcall0 crypto codec st tr qy)
    (hcov : LedgerCover.LedgerCovers st)
    (hc' : ExecKey.ExpectedCanon value wf size (nextState wf pcall0 crypto codec st tr qy))
    {h src : NodeID} {node node' : Node} (hn : HonestNode st.nodes h node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes h node')
    (hm : PhaseRunsFetch2.EdgeMsgAt tr.base h) {h0 : Nat}
    (hx' : ExecKey.ExecAt wf size
      (ExecKey.decLog value (MeasureV3.Ex (nextState wf pcall0 crypto codec st tr qy))) h0
      (Measure.nextKey (nextState wf pcall0 crypto codec st tr qy) h src))
    (hlt : h0 < node'.first.second.frontier) : False := by
  have hcov' := LedgerCover.cover_next wf pcall0 crypto codec st tr qy hinv hqv hcov
  have hge := exec_ge_frontier_of_msg wf pcall0 crypto codec st tr qy hqv hn hn' hm hcov'
  have heq := ExecKey.expected_eq_canon (value := value) (wf := wf) (size := size) (src := src) hc' hn'
  have hct := (ExecKey.execAt_counter (wf := wf) (size := size) hx').2
  have hmono := ExecKey.canonRun_mono (wf := wf) (size := size)
    (ExecKey.decLog value (MeasureV3.Ex (nextState wf pcall0 crypto codec st tr qy))) src
    (show h0 + 1 ≤ node'.second.ledger.exec by omega)
  dsimp only [Measure.nextKey] at hct
  unfold ExecKey.canonExpected at heq
  have h1 := lt_of_lt_of_le hct hmono
  rw [← heq] at h1
  exact lt_irrefl _ h1

end RunExec
end HotStuffLogServiceRestriction
