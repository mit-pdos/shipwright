import Lib4H.HotStuffLogService.QcLedger
import Lib4H.HotStuffLogService.LiveCtxLinks

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace QcLedgerStep

open LiveRef LiveGlue QcLedger

theorem execute_exec_bound (wf : Runtime.Message → Bool) (size : NodeID) (stop : SeqNum)
    (F : Nat) : ∀ (b : Nat) (l : ExecutionLedger.Ledger),
      (∀ k v, l.log.get? k = some v → k < F) → l.exec ≤ F →
      (ExecutionLedger.execute wf size l b stop).1.exec ≤ F := by
  intro b
  induction b with
  | zero =>
    intro l _ hex
    unfold ExecutionLedger.execute
    simpa using hex
  | succ b ih =>
    intro l hlog hex
    unfold ExecutionLedger.execute
    split
    · exact hex
    · rename_i hc
      have hmem : l.exec ∈ l.log := by
        by_contra hm; exact hc (Or.inr (Or.inl hm))
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((Dafny.Map.mem_iff_get?_isSome _ _).1 hmem)
      have hlt := hlog _ _ hv
      have h1 := ExecutionLedger.executeOne_fields wf size l
      rcases hE : ExecutionLedger.executeOne wf size l with ⟨l1, cs, ks⟩
      rw [hE] at h1
      simp only [Nat.add_sub_cancel]
      have h2 := ih l1 (by rw [h1.1]; exact hlog) (by rw [h1.2.2.1]; exact hlt)
      rcases hE2 : ExecutionLedger.execute wf size l1 b stop with ⟨l2, c2, k2⟩
      rw [hE2] at h2
      exact h2

theorem step_exec_bound (wf : Runtime.Message → Bool) (size : NodeID) (period : SeqNum)
    (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool) (F : Nat)
    (hlog : ∀ k v, (ExecutionLedger.step wf size period l d run).1.log.get? k = some v → k < F)
    (hex : l.exec ≤ F) : (ExecutionLedger.step wf size period l d run).1.exec ≤ F := by
  rw [LedgerCover.step_log_eq] at hlog
  unfold ExecutionLedger.step
  cases run
  · show (ExecutionLedger.record l d).exec ≤ F
    rw [DecidedSome.record_exec]; exact hex
  · show (ExecutionLedger.run wf size period (ExecutionLedger.record l d)).1.exec ≤ F
    unfold ExecutionLedger.run
    exact execute_exec_bound wf size _ F _ _ hlog (by rw [DecidedSome.record_exec]; exact hex)

theorem clients_exec_bound {Nonce : Type} (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractRClients.State)
    (T : AbstractRClients.Transition Nonce) (id : NodeID) (n : AbstractRClients.Node) (F : Nat)
    (hlog : ∀ k v, (AbstractRClients.nextNode pcall crypto S T id n).ledger.log.get? k = some v →
      k < F)
    (hex : n.ledger.exec ≤ F) :
    (AbstractRClients.nextNode pcall crypto S T id n).ledger.exec ≤ F := by
  revert hlog
  unfold AbstractRClients.nextNode
  rcases hb : T.base with g | ⟨dest, ctx, l⟩
  · intro _; exact hex
  · dsimp only
    split
    · cases l with
      | timeout t =>
        rw [NodeStep.rc_timeout pcall crypto S T n hb]
        intro _; exact hex
      | interrupt =>
        rw [NodeStep.rc_ledger pcall crypto S T n hb (by intro t h; cases h)]
        exact fun h => step_exec_bound _ _ _ _ _ _ F h hex
      | message a b c e =>
        rw [NodeStep.rc_ledger pcall crypto S T n hb (by intro t h; cases h)]
        exact fun h => step_exec_bound _ _ _ _ _ _ F h hex
    · intro _; exact hex

variable {M CS P1 P2 Nonce : Type}

theorem logBelow_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : LogBelowFrontier st := by
  intro src node hn k v hk
  rw [(node_init hi hn).2.2] at hk
  simp only [AbstractRClients.initNode, ExecutionLedger.init] at hk
  rw [show (Dafny.Map.empty : Dafny.Map SeqNum ViewValue) = ∅ from rfl] at hk
  simp at hk

theorem logBelow_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hinv : Invar wf pcall0 crypto codec st)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy) (hL : LogBelowFrontier st) :
    LogBelowFrontier (nextState wf pcall0 crypto codec st tr qy) := by
  intro id node' hn' k v hk
  obtain ⟨n, hn, -, e2, e3⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  have hmono : n.first.second.frontier ≤ node'.first.second.frontier := by
    rw [e2]
    rcases LogFacts.cs_nextNode_frontier (csPC pcall0 codec) crypto (csSt st)
        (JoinStep.csTr wf crypto codec st tr qy) id n.first.second with e | ⟨ctx, l2, hb2, e⟩
    · rw [e]
    · rw [e]; split_ifs <;> omega
  rw [e3] at hk
  rcases LedgerStep.cl_nextNode_log _ crypto _ _ id n.second k v hk with hold | ⟨c, l, hb, hrec⟩
  · exact lt_of_lt_of_le (hL id n hn k v hold) hmono
  obtain ⟨C, l0', hb0, hc0⟩ := JoinStep.transition2_local _ _ _ _ hb hn
  obtain ⟨q, trctx, l0, hq, htb, hc, hch, hcs, hcl⟩ :=
    LedgerStep.clCtx_at wf pcall0 crypto codec st tr qy hqv hb hn
  subst hq
  obtain ⟨l1, hb1, hl10⟩ := InvarCover.transition1_fwd codec _ _ _ hb0 hn
  obtain ⟨l2, hb2, hl21⟩ := LedgerCover.transition2_fwd (AbstractProtocol2Sum.codec1 codec) _
    (AbstractProtocol2Sum.state1 st) _ hb1 (by exact honest_nodes1 hn)
  have hb2' : (JoinStep.csTr wf crypto codec st tr (some q)).base = .local_ id C.first.second l2 :=
    hb2
  obtain ⟨q', trctx', l0'', hq', htb', hc', -, -, -⟩ :=
    JoinStep.csCtx_at wf pcall0 crypto codec st tr (some q) hqv hb2' hn
  cases hq'
  obtain ⟨trx, htbx⟩ := LogFacts.rTr_local wf crypto codec tr (some q) hb0
  rw [htb] at htbx
  cases htbx
  rw [htb] at htb'
  cases htb'
  generalize hevt : EnumeratedNetwork.transitionEvent crypto tr.base = evt at hc hc' hch hcs hcl
  have hnv := hinv.2.2.2 id n hn
  have hhon : HonestNode (chainSt st).nodes id n.first.first := honest_nodes1 (honest_nodes1 hn)
  subst hc
  have hd : (HotStuffLogServiceImplementation.readings wf codec evt q
      trctx.checkRequest).decision = some (k, v) :=
    hrec
  have hd2 := hd
  rw [decision_eq wf codec _ q trctx.checkRequest (chainPC pcall0 codec) (chainSt st)
    (clSt st) id n (hch.1 n.first.first hhon).1 hcs hcl] at hd2
  obtain ⟨hfr, -⟩ := decision_decided wf (chainPC pcall0 codec)
    (chainSt st) hch.2.2.2.2.1 n id _ trctx.checkRequest hnv.1 hd2
  have hrun : HotStuffLogServiceImplementation.run evt = true := by
    by_contra hr
    have : (HotStuffLogServiceImplementation.readings wf codec evt q
        trctx.checkRequest).decision = none := by
      show (if HotStuffLogServiceImplementation.run evt then _ else none) = none
      rw [if_neg hr]
    rw [this] at hd; cases hd
  have hsome : (AbstractChainState.nowDecided n.first.second evt
      (HotStuffLogServiceImplementation.readings wf codec evt q
        trctx.checkRequest).committed).isSome = true := by
    have h' : (if HotStuffLogServiceImplementation.run evt then
        (q.first.second.nowDecided
          (HotStuffLogServiceImplementation.readings wf codec evt q
        trctx.checkRequest).committed).map
          (fun (hb : Nat × HotStuffBlock.Block) =>
            (hb.1, HotStuffBlock.valueOf hb.2 q.second.requestValue))
        else none) = some (k, v) := hd
    rw [if_pos hrun, hcs.2.2.2.2.2.2.2.1] at h'
    revert h'
    cases AbstractChainState.nowDecided n.first.second evt
      (HotStuffLogServiceImplementation.readings wf codec evt q
        trctx.checkRequest).committed <;> simp
  have hfront : node'.first.second.frontier = n.first.second.frontier + 1 := by
    rw [e2]
    have e : AbstractChainState.nextNode (csPC pcall0 codec) crypto (csSt st)
        (JoinStep.csTr wf crypto codec st tr (some q)) id n.first.second =
        AbstractChainState.nextNodeLocal (csPC pcall0 codec) crypto (csSt st)
          (JoinStep.csTr wf crypto codec st tr (some q)) n.first.second := by
      simp [AbstractChainState.nextNode, hb2']
    rw [e, AbstractChainState.nextNodeLocal_frontier _ crypto _ _ n.first.second id _ _ hb2', hb2',
      hc', LogFacts.nowDecided_lstep crypto (hl21.trans hl10) id id _ trctx, ← htb, hevt]
    show (if (if HotStuffLogServiceImplementation.run evt then AbstractChainState.nowDecided
      n.first.second evt (HotStuffLogServiceImplementation.readings wf codec evt q
        trctx.checkRequest).committed
      else none).isSome then _ else _) = _
    rw [if_pos hrun, if_pos hsome]
  rw [hfront, hfr]
  exact Nat.lt_succ_self _

theorem execLeFrontier_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hinv : Invar wf pcall0 crypto codec st)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy) (hE : ExecLeFrontier st)
    (hL : LogBelowFrontier st) :
    ExecLeFrontier (nextState wf pcall0 crypto codec st tr qy) := by
  intro id node' hn'
  have hL' := logBelow_next wf pcall0 crypto codec st tr qy hinv hqv hL id node' hn'
  obtain ⟨n, hn, -, e2, e3⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  have hmono : n.first.second.frontier ≤ node'.first.second.frontier := by
    rw [e2]
    rcases LogFacts.cs_nextNode_frontier (csPC pcall0 codec) crypto (csSt st)
        (JoinStep.csTr wf crypto codec st tr qy) id n.first.second with e | ⟨ctx, l2, hb2, e⟩
    · rw [e]
    · rw [e]; split_ifs <;> omega
  rw [e3] at hL' ⊢
  exact clients_exec_bound _ crypto _ _ id n.second _ hL' (le_trans (hE id n hn) hmono)

def ExecLeInv (st : State P1 P2) : Prop := ExecLeFrontier st ∧ LogBelowFrontier st

theorem execLeInv_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : ExecLeInv st :=
  ⟨execLeFrontier_init hi, logBelow_init hi⟩

theorem execLeInv_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hinv : Invar wf pcall0 crypto codec st)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy) (h : ExecLeInv st) :
    ExecLeInv (nextState wf pcall0 crypto codec st tr qy) :=
  ⟨execLeFrontier_next wf pcall0 crypto codec st tr qy hinv hqv h.1 h.2,
    logBelow_next wf pcall0 crypto codec st tr qy hinv hqv h.2⟩

theorem srcQcBelow_of_top {st : State P1 P2} {chpc : AbstractChain.PrivateCall P1}
    (r : HotStuffLogServiceImplementation.Readings) (cs : AbstractChainState.Node)
    (hcert : ∀ p, cs.prepareQC = some p → CertP chpc (chainSt st).extra p)
    (hC : VotedStored.CertVotedLS st) (hV : LiveCtxLinks.VotedEntered st)
    (htop : ∀ v, r.pview < v → ¬ AbstractChain.SomeEntered (chainSt st).nodes v)
    (hsent : ((chainSt st).extra.certified r.pview).isSome = true →
      (chainSt st).extra.send r.pview ≠ none)
    (hnone : (chainSt st).extra.send r.pview = none) :
    SrcQcBelow r cs := by
  intro p hp
  obtain ⟨-, hsome, hcv⟩ := hcert p hp
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hsome
  have hc : (chainSt st).extra.certified p.1.view = some b := by rw [hcv, hb]
  obtain ⟨id, n, pay, hn, hvt, -, -⟩ := hC p.1.view b hc
  have hent : AbstractChain.SomeEntered (chainSt st).nodes p.1.view :=
    ⟨id, n, hn, hV id n p.1.view hn hvt⟩
  have hle : p.1.view ≤ r.pview := Nat.le_of_not_lt (fun h => htop _ h hent)
  rcases Nat.lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    rw [h] at hc
    exact hsent (by rw [hc]; rfl) hnone

end QcLedgerStep

end HotStuffLogServiceRestriction
