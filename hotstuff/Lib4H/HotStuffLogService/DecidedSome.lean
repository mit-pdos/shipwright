import Lib4H.HotStuffLogService.FetchDecideFacts2

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace DecidedSome

open LiveRef LiveGlue
open Measure PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts PhaseFetchT PhaseCover PhaseDecide

theorem execute_exec_le (wf : Runtime.Message → Bool) (size : NodeID) (stop : SeqNum) :
    ∀ (b : Nat) (l : ExecutionLedger.Ledger),
      l.exec ≤ (ExecutionLedger.execute wf size l b stop).1.exec := by
  intro b
  induction b with
  | zero =>
    intro l
    unfold ExecutionLedger.execute
    simp
  | succ b ih =>
    intro l
    unfold ExecutionLedger.execute
    split
    · exact Nat.le_refl _
    · have h1 := (ExecutionLedger.executeOne_fields wf size l).2.2.1
      rcases hE : ExecutionLedger.executeOne wf size l with ⟨l1, cs, ks⟩
      rw [hE] at h1
      have h2 := ih l1
      simp only [Nat.add_sub_cancel]
      rcases hE2 : ExecutionLedger.execute wf size l1 b stop with ⟨l2, c2, k2⟩
      rw [hE2] at h2
      dsimp only at h1 h2 ⊢
      exact le_trans (by rw [h1]; exact Nat.le_succ _) h2

theorem record_exec (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) :
    (ExecutionLedger.record l d).exec = l.exec := by
  unfold ExecutionLedger.record; split <;> rfl

theorem step_exec_le (wf : Runtime.Message → Bool) (size : NodeID) (period : SeqNum)
    (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool) :
    l.exec ≤ (ExecutionLedger.step wf size period l d run).1.exec := by
  unfold ExecutionLedger.step
  cases run
  · show l.exec ≤ (ExecutionLedger.record l d).exec
    rw [record_exec]
  · show l.exec ≤ (ExecutionLedger.run wf size period (ExecutionLedger.record l d)).1.exec
    unfold ExecutionLedger.run
    exact le_trans (le_of_eq (record_exec l d).symm)
      (execute_exec_le wf size (ExecutionLedger.boundary (ExecutionLedger.record l d).exec
        period (ExecutionLedger.record l d).log.size) (ExecutionLedger.record l d).log.size
        (ExecutionLedger.record l d))

theorem clients_exec_le {Nonce : Type} (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractRClients.State)
    (T : AbstractRClients.Transition Nonce) (id : NodeID) (n : AbstractRClients.Node) :
    n.ledger.exec ≤ (AbstractRClients.nextNode pcall crypto S T id n).ledger.exec := by
  unfold AbstractRClients.nextNode
  rcases hb : T.base with g | ⟨dest, ctx, l⟩
  · exact Nat.le_refl _
  · dsimp only
    split
    · cases l with
      | timeout t =>
        rw [NodeStep.rc_timeout pcall crypto S T n hb]
      | interrupt =>
        rw [NodeStep.rc_ledger pcall crypto S T n hb (by intro t h; cases h)]
        exact step_exec_le _ _ _ _ _ _
      | message a b c e =>
        rw [NodeStep.rc_ledger pcall crypto S T n hb (by intro t h; cases h)]
        exact step_exec_le _ _ _ _ _ _
    · exact Nat.le_refl _

open AbstractChainState in
theorem dc_nextNodeLocal {Private Nonce : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractChainState.State Private)
    (T : AbstractChainState.Transition Private Nonce) (node : AbstractChainState.Node)
    (hS : AbstractChainState.Stored node) (h : AbstractChainState.DecidedComplete node)
    (hstab : ∀ v b, node.store.get? v = some b →
      (AbstractChainState.nextNodeLocal pcall crypto S T node).store.get? v = some b)
    (hf : node.frontier ≤ (AbstractChainState.nextNodeLocal pcall crypto S T node).frontier) :
    AbstractChainState.DecidedComplete (AbstractChainState.nextNodeLocal pcall crypto S T node) := by
  rcases nextNodeLocal_shape pcall crypto S T node with e | ⟨X, ⟨_, hd⟩, hs, hX⟩
  · rw [e]; exact h
  · have hXs : X.store = (nextNodeLocal pcall crypto S T node).store := by
      rw [hs.store]
      exact (retarget_pres (fun m => m.store) (fun _ _ _ => rfl) X).symm
    have hXf : X.frontier = (nextNodeLocal pcall crypto S T node).frontier := by
      rw [hs.frontier, retarget_frontier]
    have hdX : DecidedComplete X :=
      h.mono hd (by rw [hXs]; exact hstab) (by rw [hXf]; exact hf)
    exact hs.decidedComplete (retarget_decidedComplete hdX (hX hS))

theorem dc_nextNode {Private Nonce : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractChainState.State Private)
    (T : AbstractChainState.Transition Private Nonce) (id : NodeID)
    (node : AbstractChainState.Node)
    (hS : AbstractChainState.Stored node) (h : AbstractChainState.DecidedComplete node) :
    (∀ v b, node.store.get? v = some b →
      (AbstractChainState.nextNode pcall crypto S T id node).store.get? v = some b) →
    node.frontier ≤ (AbstractChainState.nextNode pcall crypto S T id node).frontier →
    AbstractChainState.DecidedComplete (AbstractChainState.nextNode pcall crypto S T id node) := by
  unfold AbstractChainState.nextNode
  split
  · split
    · exact dc_nextNodeLocal pcall crypto S T node hS h
    · intro _ _; exact h
  · intro _ _; exact h

variable {M CS P1 P2 Nonce : Type}

def ExecGeFrontier (st : State P1 P2) : Prop :=
  ∀ src node, HonestNode st.nodes src node →
    node.first.second.frontier ≤ node.second.ledger.exec

def DCInv (st : State P1 P2) : Prop :=
  ∀ src node, HonestNode st.nodes src node →
    AbstractChainState.DecidedComplete node.first.second ∧
      AbstractChainState.Stored node.first.second

theorem execGeFrontier_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : ExecGeFrontier st := by
  intro src node hn
  rw [(node_init hi hn).2.1]
  simp [AbstractChainState.initNode]

theorem dcInv_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : DCInv st := by
  intro src node hn
  rw [(node_init hi hn).2.1]
  exact ⟨AbstractChainState.decidedComplete_initNode, AbstractChainState.stored_initNode⟩

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem execGeFrontier_next (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy) (hcov : LedgerCover.LedgerCovers st)
    (hE : ExecGeFrontier st) : ExecGeFrontier (nextState wf pcall0 crypto codec st tr qy) := by
  intro src node' hn'
  obtain ⟨n, hn0, -, e2, -⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  by_cases hm : EdgeMsgAt tr.base src
  · exact RunExec.exec_ge_frontier_of_msg wf pcall0 crypto codec st tr qy hq.1 hn0 hn' hm
      (LedgerCover.cover_next wf pcall0 crypto codec st tr qy hI.1.1 hq.1 hcov)
  · have hf : node'.first.second.frontier = n.first.second.frontier := by
      rw [e2]
      rcases LogFacts.cs_nextNode_frontier _ crypto _ (JoinStep.csTr wf crypto codec st tr qy) src
        n.first.second with e | ⟨ctx, l, hb, e⟩
      · exact e
      · rw [e]
        have hr : ctx.runs () = false := by
          obtain ⟨q, trctx, l0, -, htb, hc, -⟩ :=
            JoinStep.csCtx_at wf pcall0 crypto codec st tr qy hq.1 hb hn0
          rw [hc]
          cases l0 with
          | message cr s m o => exact absurd ⟨trctx, cr, s, m, o, htb⟩ hm
          | _ => rw [htb]; rfl
        simp [hr]
    have hx := hE src n hn0
    rw [hf, JoinFacts.ledger_join wf pcall0 crypto codec st tr qy hn0 hn']
    exact le_trans hx (clients_exec_le _ _ _ _ _ _)

theorem storeStable_next' (src : NodeID) {node node' : Node}
    (hinv : Invar wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hn : HonestNode st.nodes src node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes src node') :
    ∀ u b, node.first.second.store.get? u = some b → node'.first.second.store.get? u = some b := by
  have hg := InvarChain.chainGrows_next wf pcall0 crypto codec st tr qy
  have hI := hinv.2.2.2 src node hn
  have hJ := InvarChain.csInv_next wf pcall0 crypto codec st tr qy hinv hq.1 hn'
  have hkv := storeKeptV_next wf pcall0 crypto codec st tr qy hinv hn hn'
  intro u b h
  have h1 := hkv u (by rw [h]; rfl)
  cases h2 : node'.first.second.store.get? u with
  | none => rw [h2] at h1; cases h1
  | some b' =>
    obtain ⟨cv, hP, hv, hb⟩ := hJ.2.store u b' h2
    have e0 := hP.2.2
    rw [hv] at e0
    have e1 := e0.trans hb
    rw [hg.2.1 u b (storeCert hI h)] at e1
    rw [Option.some.inj e1]

theorem dcInv_next (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy) (hD : DCInv st) :
    DCInv (nextState wf pcall0 crypto codec st tr qy) := by
  intro src node' hn'
  obtain ⟨n, hn0, -, e2, -⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  have hstab := storeStable_next' wf pcall0 crypto codec st tr qy src hI.1.1 hq hn0 hn'
  obtain ⟨n'', hn'', hle⟩ := LogFacts.frontier_fwd wf pcall0 crypto codec st tr qy hI.1.1 hq.1 hn0
  have e : n'' = node' := by
    have a : (nextState wf pcall0 crypto codec st tr qy).nodes[src]? = some (some n'') := hn''
    have b : (nextState wf pcall0 crypto codec st tr qy).nodes[src]? = some (some node') := hn'
    exact Option.some.inj (Option.some.inj (a.symm.trans b))
  subst e
  rw [e2] at hstab hle ⊢
  exact ⟨dc_nextNode _ crypto _ _ src _ (hD src n hn0).2 (hD src n hn0).1 hstab hle,
    AbstractChainState.nextNode_stored _ crypto _ _ src _ (hD src n hn0).2⟩

theorem ctxLearns_cs (hq : StepQueryValid pcall0 crypto codec st tr qy) {src : NodeID}
    {node : Node} (hn : HonestNode st.nodes src node) {ctx : ChainStateAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (JoinStep.csTr wf crypto codec st tr qy).base = .local_ src ctx l) :
    AbstractChainState.ContextLearns (CertP (chainPC pcall0 codec) (chainSt st).extra)
      (CertPL (chainSt st).extra) (CertPC (chainSt st).extra) ctx := by
  obtain ⟨q, trctx, l0, hqe, htb, hc, -⟩ := JoinStep.csCtx_at wf pcall0 crypto codec st tr qy hq.1 hb hn
  subst hqe
  have hQ := hq.1.2 q rfl
  rw [htb] at hQ
  have hchq : AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) src
      (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.first := by
    rw [htb]; exact hQ.1.1
  rw [hc]
  exact InvarChain.contextLearns_of_query wf codec (chainPC pcall0 codec) (chainSt st) src
    _ q trctx node.first.first (honest_nodes1 (honest_nodes1 hn)) hchq

theorem decidedSome_holds (value : ViewProof → ProtocolDefinitions.Value) (size : NodeID)
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hc : ExecKey.ExpectedCanon value wf size st)
    {h src : NodeID} {node : Node} (hn : HonestNode st.nodes h node) {h0 : Nat}
    (hx : ExecKey.ExecAt wf size (ExecKey.decLog value (MeasureV3.Ex st)) h0
      (Measure.nextKey st h src))
    (hE : ExecGeFrontier st) (hD : DCInv st)
    (hdc : PhaseFetchT.DecidedCovers node.first.second h0) :
    ∀ ctx l, (JoinStep.csTr wf crypto codec st tr qy).base = .local_ h ctx l →
    (∀ t, l ≠ .timeout t) → ctx.runs () = true →
    (AbstractChainState.nowDecided node.first.second
      (EnumeratedNetwork.transitionEvent crypto (JoinStep.csTr wf crypto codec st tr qy).base)
      (ctx.committed ())).isSome = true := by
  intro ctx l hb hl _
  have hfh : node.first.second.frontier ≤ h0 :=
    le_trans (hE h node hn)
      (ExecKey.nextKey_not_execAt_below (value := value) (wf := wf) (size := size) hc hn hx)
  have hinv := hI.1.1
  have hNI := hinv.2.2.2 h node hn
  have hcl := ctxLearns_cs wf pcall0 crypto codec st tr qy hq hn hb
  have hA := AbstractChainState.applyOpt_inv (f := AbstractChainState.applyCommitted)
    (n := node.first.second) (a := ctx.committed ())
    (fun c => CertP (chainPC pcall0 codec) st.extra.first.first c.2 ∧
      CertPL st.extra.first.first c.2 ∧ CertPC st.extra.first.first c.2)
    (fun m x hm hx => AbstractChainState.applyCommitted_inv hm hx) hNI.1
    (fun x hx => hcl.committed x hx)
  have hcert : ∀ v b, (AbstractChainState.applyOpt AbstractChainState.applyCommitted
      node.first.second (ctx.committed ())).store.get? v = some b →
      st.extra.first.first.certified v = some b := by
    intro v b h
    obtain ⟨cv, hP, hv, hb'⟩ := hA.1.2.store v b h
    have e := hP.2.2
    rw [hv] at e
    exact e.trans hb'
  have hstabA : ∀ v b, node.first.second.store.get? v = some b →
      (AbstractChainState.applyOpt AbstractChainState.applyCommitted
        node.first.second (ctx.committed ())).store.get? v = some b := by
    intro v b h
    have h1 := hA.2.stored v (by rw [h]; rfl)
    cases h2 : (AbstractChainState.applyOpt AbstractChainState.applyCommitted
        node.first.second (ctx.committed ())).store.get? v with
    | none => rw [h2] at h1; cases h1
    | some b' =>
      have e1 := hcert v b' h2
      rw [storeCert hNI h] at e1
      rw [Option.some.inj e1]
  have hdcA := (hD h node hn).1.mono
    (AbstractChainState.applyOpt_td AbstractChainState.applyCommitted_td _ _).2 hstabA
    (by rw [AbstractChainState.applyCommitted_frontier])
  refine PhaseDecide.decidedSome_of crypto hdc hfh hb hl ⟨hdcA,
    FetchDecideFacts2.storeOk_of_cert _ _ hcert hinv.1.1, fun y cb hy hcb =>
      FetchDecideFacts2.blockOk_of_cert _ _ hcert hinv.1.1 (w := y.1.view) ?_⟩
  have e := (hNI.1.2.decided.2.1 y hy).1.2.2
  exact e.trans hcb

end Steps

end DecidedSome

end HotStuffLogServiceRestriction
