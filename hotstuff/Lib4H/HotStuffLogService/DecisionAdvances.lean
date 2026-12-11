import Lib4H.HotStuffLogService.GhostOpenFacts

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace DecisionAdvancesP

open LiveRef LogFacts

variable {M CS P1 P2 Nonce : Type}

theorem transition1_fwd {Nonce M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
      (JoinProgram2Sum.X2 N1 N2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce
      (JoinProgram2Sum.X2 T1 T2)) {d : NodeID} {C : JoinProgram2Sum.X2 C1 C2}
    {l0 : EnumeratedNetwork.LocalTransition Nonce}
    (h : tr.base = .local_ d C l0)
    {n : JoinProgram2Sum.X2 N1 N2} (hn : HonestNode st.nodes d n) :
    ∃ l', (AbstractProtocol2Sum.transition1 codec ctx0 st tr).base = .local_ d C.first l' := by
  rcases tr with ⟨base, abs⟩
  simp only at h
  subst h
  simp only [AbstractProtocol2Sum.transition1, AbstractProtocol2Sum.wrapTransition]
  split_ifs with hc
  · exact JoinStep.lockstep1_local' codec d C l0
  · exact absurd ⟨HonestNode.lt hn, HonestNode.isSome hn⟩ hc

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
    ∃ l', (AbstractProtocol2Sum.transition2 codec ctx0 st tr).base = .local_ d C.second l' := by
  rcases tr with ⟨base, abs⟩
  simp only at h
  subst h
  simp only [AbstractProtocol2Sum.transition2, AbstractProtocol2Sum.wrapTransition]
  split_ifs with hc
  · exact JoinStep.lockstep2_local' codec d C l0
  · exact absurd ⟨HonestNode.lt hn, HonestNode.isSome hn⟩ hc

section Ctx

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem csTr_local_of_clTr {d : NodeID} {c : RClientsAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (JoinStep.clTr wf crypto codec st tr qy).base = .local_ d c l)
    {n : Node} (hn : HonestNode st.nodes d n) :
    ∃ ctx l2, (JoinStep.csTr wf crypto codec st tr qy).base = .local_ d ctx l2 := by
  obtain ⟨C, l0, hb0, -⟩ := JoinStep.transition2_local _ _ _ _ hb hn
  obtain ⟨l1, hb1⟩ := transition1_fwd _ _ _ _ hb0 hn
  obtain ⟨l2, hb2⟩ := transition2_fwd (st := AbstractProtocol2Sum.state1 st) _ _ _ hb1
    (honest_nodes1 hn)
  exact ⟨_, _, hb2⟩

theorem decisionAdvances_holds (hinv : Invar wf pcall0 crypto codec st)
    (hqv : StepQueryValid pcall0 crypto codec st tr qy) :
    GhostOpenFacts.DecisionAdvances wf pcall0 crypto codec st tr qy := by
  intro d c l hb n n' hn hn' s x hx
  obtain ⟨ctx, l2, hb2⟩ := csTr_local_of_clTr wf crypto codec st tr qy hb hn
  have e2 := (JoinFacts.node_join wf pcall0 crypto codec st tr qy hn hn').1
  obtain ⟨q, trctx, l0, hqy, htb, hc, hch, hcs, hcl⟩ :=
    LedgerStep.clCtx_at wf pcall0 crypto codec st tr qy hqv.1 hb hn
  subst hc hqy
  generalize hevt : EnumeratedNetwork.transitionEvent crypto tr.base = evt at hx hch hcs hcl
  have hx' : ((HotStuffLogServiceImplementation.readings wf codec evt q trctx.checkRequest).decision.map
      fun p => (p.1, (HotStuffLogServiceImplementation.readings wf codec evt q trctx.checkRequest).decisionKey))
      = some (s, some x) := hx
  obtain ⟨v, hv⟩ : ∃ v,
      (HotStuffLogServiceImplementation.readings wf codec evt q trctx.checkRequest).decision = some (s, v) := by
    revert hx'
    cases (HotStuffLogServiceImplementation.readings wf codec evt q trctx.checkRequest).decision with
    | none => intro h; simp at h
    | some p =>
      intro h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨p.2, by rw [← h.1]⟩
  have hhon : HonestNode (chainSt st).nodes d n.first.first :=
    honest_nodes1 (honest_nodes1 hn)
  have hde := decision_eq wf codec evt q trctx.checkRequest (chainPC pcall0 codec) (chainSt st)
    (clSt st) d n (hch.1 n.first.first hhon).1 hcs hcl
  rw [hv] at hde
  obtain ⟨hfr, -⟩ := decision_decided wf (chainPC pcall0 codec) (chainSt st)
    hch.2.2.2.2.1 n d evt trctx.checkRequest (hinv.2.2.2 d n hn).1 hde.symm
  have hrs : HotStuffLogServiceImplementation.run evt = true ∧
      (AbstractChainState.nowDecided n.first.second evt
        (HotStuffLogServiceImplementation.readings wf codec evt q trctx.checkRequest).committed).isSome = true := by
    have h : (if HotStuffLogServiceImplementation.run evt then
        (q.first.second.nowDecided
          (HotStuffLogServiceImplementation.readings wf codec evt q trctx.checkRequest).committed).map
          (fun hb => (hb.1, HotStuffBlock.valueOf hb.2 q.second.requestValue))
        else none) = some (s, v) := hv
    rw [hcs.2.2.2.2.2.2.2.1] at h
    by_cases hr : HotStuffLogServiceImplementation.run evt = true
    · rw [if_pos hr] at h
      refine ⟨hr, Option.isSome_iff_exists.2 ?_⟩
      obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.1 h
      exact ⟨a, ha⟩
    · rw [if_neg hr] at h; cases h
  have hnl : AbstractChainState.nextNode (csPC pcall0 codec) crypto (csSt st)
      (JoinStep.csTr wf crypto codec st tr (some q)) d n.first.second =
      AbstractChainState.nextNodeLocal (csPC pcall0 codec) crypto (csSt st)
        (JoinStep.csTr wf crypto codec st tr (some q)) n.first.second := by
    simp [AbstractChainState.nextNode, hb2]
  have e := AbstractChainState.nextNodeLocal_frontier (csPC pcall0 codec) crypto (csSt st)
    (JoinStep.csTr wf crypto codec st tr (some q)) n.first.second d ctx l2 hb2
  obtain ⟨C1, l1, hb1, hc1, hl21⟩ :=
    InvarChain.transition2_ctx _ _ _ _ hb2 (honest_nodes1 hn)
  obtain ⟨C, l0', hb0, hc0, hl10⟩ := InvarChain.transition1_ctx _ _ _ _ hb1 hn
  obtain ⟨trctx', htb', hC⟩ := InvarChain.rTr_ctx wf crypto codec tr q hb0
  rw [htb] at htb'
  cases htb'
  have hnd : AbstractChainState.nowDecided n.first.second
      (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l2)) (ctx.committed ()) =
      AbstractChainState.nowDecided n.first.second evt
        (HotStuffLogServiceImplementation.readings wf codec evt q trctx.checkRequest).committed := by
    rw [nowDecided_lstep crypto (hl21.trans hl10) d d ctx trctx, hc1, hc0, hC, ← htb, hevt]
    rfl
  have hrun : ctx.runs () = HotStuffLogServiceImplementation.run evt := by
    rw [hc1, hc0, hC, hevt]; rfl
  rw [e2, hnl, e, hb2, hnd, hrun, if_pos hrs.1, if_pos hrs.2]
  omega

theorem decRecCover_next' (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hinv' : Invar wf pcall0 crypto codec (nextState wf pcall0 crypto codec st tr qy))
    (hF' : QcLedger.FrontierLeCommit pcall0 codec (nextState wf pcall0 crypto codec st tr qy))
    (h : SrcPick.DecRecCover st) :
    SrcPick.DecRecCover (nextState wf pcall0 crypto codec st tr qy) :=
  GhostOpenFacts.decRecCover_next wf pcall0 crypto codec st tr qy hI hq hinv' hF'
    (decisionAdvances_holds wf pcall0 crypto codec st tr qy hI.1.1 hq) h

end Ctx

end DecisionAdvancesP

end HotStuffLogServiceRestriction
