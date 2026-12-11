import Lib4H.HotStuffLogService.LogFacts
import Lib4H.HotStuffLogService.LedgerStep
import Lib4H.HotStuffLogService.JoinStep
import Lib4H.HotStuffLogService.Init

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LedgerCover

open LogFacts

theorem execute_low (wf : Runtime.Message → Bool) (size : NodeID)
    (stop : SeqNum) (b : Nat) : ∀ l : ExecutionLedger.Ledger,
    (ExecutionLedger.execute wf size l b stop).1.low = l.low := by
  induction b with
  | zero =>
    intro l
    unfold ExecutionLedger.execute
    simp
  | succ b ih =>
    intro l
    unfold ExecutionLedger.execute
    split
    · rfl
    · have h1 : (ExecutionLedger.executeOne wf size l).1.low = l.low :=
        (ExecutionLedger.executeOneWith_fields wf size l (l.log.get! l.exec)).2.2.2.2
      rcases e : ExecutionLedger.executeOne wf size l with ⟨l1, cs, ks⟩
      rw [e] at h1
      simp only [Nat.add_sub_cancel]
      have h2 := ih l1
      rcases e2 : ExecutionLedger.execute wf size l1 b stop with ⟨l2, cs', ks'⟩
      rw [e2] at h2
      simp only at h2 ⊢
      rw [h2, h1]

theorem record_low (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) :
    (ExecutionLedger.record l d).low = l.low := by
  unfold ExecutionLedger.record
  split <;> rfl

theorem step_low (wf : Runtime.Message → Bool) (size : NodeID) (period : SeqNum)
    (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool) :
    (ExecutionLedger.step wf size period l d run).1.low = l.low := by
  unfold ExecutionLedger.step
  split
  · simp only [ExecutionLedger.run]
    rw [execute_low, record_low]
  · exact record_low l d

theorem step_log_eq (wf : Runtime.Message → Bool) (size : NodeID) (period : SeqNum)
    (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool) :
    (ExecutionLedger.step wf size period l d run).1.log = (ExecutionLedger.record l d).log := by
  unfold ExecutionLedger.step
  split
  · exact LedgerStep.execute_log wf size _ _ _
  · rfl

theorem record_some (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (k : SeqNum)
    (h : (l.log.get? k).isSome = true) :
    ((ExecutionLedger.record l d).log.get? k).isSome = true := by
  unfold ExecutionLedger.record
  split
  · simp only
    rw [Dafny.Map.get?_insert_eq]
    split
    · rfl
    · exact h
  · exact h

theorem record_new (l : ExecutionLedger.Ledger) (k : SeqNum) (v : ViewValue)
    (hlow : l.low = 0) :
    ((ExecutionLedger.record l (some (k, v))).log.get? k).isSome = true := by
  unfold ExecutionLedger.record
  split
  · simp only
    rw [Dafny.Map.get?_insert_eq]
    simp
  · rename_i hc
    have hc' : l.log.contains k = true := by
      revert hc; simp [hlow]
    exact hc'

variable {M CS P1 P2 Nonce : Type}

def LedgerCovers (st : State P1 P2) : Prop :=
  ∀ id n, HonestNode st.nodes id n → n.second.ledger.low = 0 ∧
    ∀ k, k < n.first.second.frontier → (n.second.ledger.log.get? k).isSome = true

theorem cover_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : LedgerCovers st := by
  intro id n hn
  obtain ⟨-, h2, h3⟩ := node_init hi hn
  rw [h2, h3]
  refine ⟨rfl, ?_⟩
  intro k hk
  simp [AbstractChainState.initNode] at hk

theorem transition2_fwd {Nonce M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
      (JoinProgram2Sum.X2 N1 N2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce
      (JoinProgram2Sum.X2 T1 T2)) {d : NodeID} {C : JoinProgram2Sum.X2 C1 C2}
    {l0 : EnumeratedNetwork.LocalTransition Nonce}
    (h : tr.base = .local_ d C l0)
    {n : JoinProgram2Sum.X2 N1 N2} (hn : HonestNode st.nodes d n) :
    ∃ l', (AbstractProtocol2Sum.transition2 codec ctx0 st tr).base =
      .local_ d C.second l' ∧ InvarChain.LStep l' l0 := by
  rcases tr with ⟨base, abs⟩
  simp only at h
  subst h
  simp only [AbstractProtocol2Sum.transition2, AbstractProtocol2Sum.wrapTransition]
  rw [if_pos (show _ ∧ _ from ⟨HonestNode.lt hn, HonestNode.isSome hn⟩)]
  exact InvarChain.lockstep2_local codec d C l0

theorem cover_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st) (hqv : QV pcall0 crypto codec st tr qy)
    (hcov : LedgerCovers st) :
    LedgerCovers (nextState wf pcall0 crypto codec st tr qy) := by
  intro id node' hn'
  obtain ⟨n, hn, -, e2, e3⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  obtain ⟨hlow, hcv⟩ := hcov id n hn
  have hkeep : node'.second.ledger.low = 0 ∧ ∀ k, (n.second.ledger.log.get? k).isSome = true →
      (node'.second.ledger.log.get? k).isSome = true := by
    rw [e3]
    unfold AbstractRClients.nextNode
    split
    · rename_i dest c l hb
      split
      · by_cases hto : ∃ t, l = .timeout t
        · obtain ⟨t, rfl⟩ := hto
          rw [NodeStep.rc_timeout _ crypto _ _ n.second hb]
          exact ⟨hlow, fun k hk => hk⟩
        · rw [NodeStep.rc_ledger _ crypto _ _ n.second hb
            (fun t e => hto ⟨t, e⟩)]
          unfold AbstractRClients.stepped
          rw [step_low, step_log_eq]
          exact ⟨hlow, fun k hk => record_some _ _ k hk⟩
      · exact ⟨hlow, fun k hk => hk⟩
    · exact ⟨hlow, fun k hk => hk⟩
  refine ⟨hkeep.1, ?_⟩
  intro k hk
  rcases cs_nextNode_frontier (csPC pcall0 codec) crypto (csSt st)
      (JoinStep.csTr wf crypto codec st tr qy) id n.first.second with e | ⟨ctx, l2, hb2, e⟩
  · rw [e2, e] at hk; exact hkeep.2 k (hcv k hk)
  rw [e2, e] at hk
  by_cases hdg : (if ctx.runs () then AbstractChainState.nowDecided n.first.second
      (EnumeratedNetwork.transitionEvent crypto (JoinStep.csTr wf crypto codec st tr qy).base)
      (ctx.committed ()) else none).isSome = true
  swap
  · rw [if_neg hdg] at hk; exact hkeep.2 k (hcv k hk)
  rw [if_pos hdg] at hk
  have hd : (AbstractChainState.nowDecided n.first.second
      (EnumeratedNetwork.transitionEvent crypto (JoinStep.csTr wf crypto codec st tr qy).base)
      (ctx.committed ())).isSome = true := by
    revert hdg; split <;> simp
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
  · exact hkeep.2 k (hcv k hk)
  subst hk
  have hd0 := hd
  obtain ⟨C1, l1, hb1, hc1, hl21⟩ :=
    InvarChain.transition2_ctx _ _ _ _ hb2 (honest_nodes1 hn)
  obtain ⟨C, l0, hb0, hc0, hl10⟩ := InvarChain.transition1_ctx _ _ _ _ hb1 hn
  obtain ⟨l', hcl, hl'⟩ := transition2_fwd codec _ _ _ hb0 hn
  obtain ⟨trctx, q, htb, rfl⟩ :=
    honestStep_of_rTr wf pcall0 crypto codec st tr qy hqv hb0 hn
  have hclb : (JoinStep.clTr wf crypto codec st tr (some q)).base = .local_ id C.second l' :=
    hcl
  obtain ⟨trctx', htb', hC⟩ := InvarChain.rTr_ctx wf crypto codec tr q hb0
  rw [htb] at htb'
  cases htb'
  have hR : ∀ t, l' ≠ .timeout t := by
    intro t ht
    subst ht
    rcases hl' with h' | ⟨h', _⟩
    · subst h'
      rcases hl21.trans hl10 with h2' | ⟨h2', _, _, _, _, h3'⟩
      · subst h2'
        rw [hb2] at hd0
        simp [EnumeratedNetwork.transitionEvent,
          AbstractChainState.nowDecided] at hd0
      · cases h3'
    · cases h'
  have hQ := hqv.2 q rfl
  rw [htb] at hQ
  generalize hevt : EnumeratedNetwork.transitionEvent crypto
    (EnumeratedNetwork.Transition.local_ (Context := ReplicatedLogServiceAPI.Context)
      id trctx l0) = evt at hQ hC
  obtain ⟨⟨hqch, hqcs⟩, hqcl⟩ := hQ
  have hcs : AbstractChainState.QueryValidHelper evt q.first.second
      n.first.second := by
    have h : AbstractChainState.QueryValid (csSt st) id evt q.first.second := hqcs
    unfold AbstractChainState.QueryValid at h
    rwa [ifHonest_of_honestNode (show HonestNode (csSt st).nodes id n.first.second
      from honest_nodes2 (honest_nodes1 hn))] at h
  have hcl : AbstractRClients.QueryValidHelper (clSt st) id q.second
      n.second := by
    have h : AbstractRClients.QueryValid (clPC pcall0 codec) (clCodec codec)
        (clSt st) id q.second := hqcl
    unfold AbstractRClients.QueryValid at h
    rw [ifHonest_of_honestNode (show HonestNode (clSt st).nodes id n.second
      from honest_nodes2 hn)] at h
    exact h.1
  have hch : AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) id evt
      q.first.first := hqch
  have hcommit := (hch.1 n.first.first (honest_nodes1 (honest_nodes1 hn))).1
  have hsec : AbstractChain.CheckAnySecure (chainPC pcall0 codec) (chainSt st) :=
    hch.2.2.2.2.1
  have hnd : AbstractChainState.nowDecided n.first.second
      (EnumeratedNetwork.transitionEvent crypto (JoinStep.csTr wf crypto codec st tr (some q)).base)
      (ctx.committed ()) =
      AbstractChainState.nowDecided n.first.second evt
        (HotStuffLogServiceImplementation.readings wf codec evt q
          trctx.checkRequest).committed := by
    rw [hb2, nowDecided_lstep crypto (hl21.trans hl10) id id ctx trctx, hevt, hc1,
      hc0, hC]
    rfl
  have hrun : HotStuffLogServiceImplementation.run evt = true := by
    have e : ctx.runs () = HotStuffLogServiceImplementation.run evt := by
      rw [hc1, hc0, hC, htb, hevt]; rfl
    rw [← e]; revert hdg; split <;> simp_all
  rw [hnd] at hd
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hd
  have hdec := decision_eq wf codec evt q trctx.checkRequest
    (chainPC pcall0 codec) (chainSt st) (clSt st) id n hcommit hcs hcl
  have hr : (HotStuffLogServiceImplementation.readings wf codec evt q
      trctx.checkRequest).decision =
      some (x.1, HotStuffBlock.valueOf x.2 q.second.requestValue) := by
    show (if HotStuffLogServiceImplementation.run evt then
      (q.first.second.nowDecided
      (HotStuffLogServiceImplementation.readings wf codec evt q
          trctx.checkRequest).committed).map
        _ else none) = _
    rw [if_pos hrun, hcs.2.2.2.2.2.2.2.1, hx]
    rfl
  rw [hr] at hdec
  obtain ⟨hfr, -⟩ := decision_decided wf (chainPC pcall0 codec)
    (chainSt st) hsec n id evt trctx.checkRequest
    (hinv.2.2.2 id n hn).1 hdec.symm
  rw [e3]
  unfold AbstractRClients.nextNode
  rw [hclb]
  dsimp only
  simp only [↓reduceIte]
  rw [NodeStep.rc_ledger _ crypto _ _ n.second hclb hR]
  unfold AbstractRClients.stepped
  rw [step_log_eq, hC]
  simp only [htb, hevt]
  show ((ExecutionLedger.record _
    (HotStuffLogServiceImplementation.readings wf codec evt q
      trctx.checkRequest).decision).log.get? _).isSome = true
  rw [hr, ← hfr]
  exact record_new _ _ _ hlow

end LedgerCover

end HotStuffLogServiceRestriction
