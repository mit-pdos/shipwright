import Lib4H.HotStuffLogService.Decision

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

theorem chainReads_eq {M CS : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M CS CL)) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ) (clst : AbstractRClients.State)
    (id : NodeID) (cs : AbstractChainState.Node) (cl : AbstractRClients.Node)
    (hcs : AbstractChainState.QueryValidHelper evt qy.first.second cs)
    (hcl : AbstractRClients.QueryValidHelper clst id qy.second cl) :
    (HotStuffLogServiceImplementation.readings wf codec evt qy
      chk).chainReads =
      readsAt wf chk cs cl := by
  obtain ⟨hcv, hep, hpq, hlq, _, _, _, _, _, hfail⟩ := hcs
  obtain ⟨_, _, _, _, _, hholds, _⟩ := hcl
  simp only [HotStuffLogServiceImplementation.readings, readsAt]
  congr 1
  · funext u; cases u; exact hcv
  · funext w; exact hep w
  · funext u; cases u; exact hlq
  · funext u; cases u; exact hpq
  · funext u; cases u; rw [hholds, hcv]
  · funext u; cases u; rw [hfail]

theorem commitCert_some {P1 : Type} (pcall : AbstractChain.PrivateCall P1)
    (priv : P1) (r : ChainAPI.Reads) (id : NodeID) (evt : Event) (w : View)
    (qc : AbstractChain.QC)
    (h : AbstractChain.commitCert pcall priv r id evt w = some qc) :
    qc.1.view = w ∧
      ∃ c : ValueCertificate, c.view = w ∧ pcall.checkCommit priv c = some qc.2 := by
  unfold AbstractChain.commitCert at h
  split at h
  · split at h
    · split at h
      · split at h
        · rename_i hc
          cases h; exact ⟨rfl, hc⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem commitCertOf_some {P1 : Type} (pcall : AbstractChain.PrivateCall P1)
    (priv : P1) (w : View) (val : ViewValue)
    (h : ∃ c : ValueCertificate, c.view = w ∧ pcall.checkCommit priv c = some val) :
    ∃ c, commitCertOf pcall priv w val = some (w, (c, val)) ∧ c.view = w ∧
      pcall.checkCommit priv c = some val := by
  refine ⟨Classical.choose h, ?_, (Classical.choose_spec h).1,
    (Classical.choose_spec h).2⟩
  unfold commitCertOf
  rw [dif_pos h]

theorem decision_eq {M CS P1 : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M CS CL)) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (chpc : AbstractChain.PrivateCall P1) (chst : AbstractChain.State P1)
    (clst : AbstractRClients.State) (id : NodeID) (node : Node)
    (hch : AbstractChain.NowCommitOk chpc chst node.first.first id evt
      qy.first.first.nowCommit)
    (hcs : AbstractChainState.QueryValidHelper evt qy.first.second
      node.first.second)
    (hcl : AbstractRClients.QueryValidHelper clst id qy.second node.second) :
    (HotStuffLogServiceImplementation.readings wf codec evt qy chk).decision =
      decisionOf wf chpc chst.extra node id evt chk := by
  have hr := chainReads_eq wf codec evt qy chk clst id _ _ hcs hcl
  have hdec := hcs.2.2.2.2.2.2.2.1
  have hval : qy.second.requestValue = reqValue :=
    funext hcl.2.2.1
  have key : AbstractChainState.nowDecided node.first.second evt
      (qy.first.first.nowCommit
        (readsAt wf chk node.first.second node.second)) =
      AbstractChainState.nowDecided node.first.second evt
        (committedAt chpc chst.extra
          (readsAt wf chk node.first.second node.second)
          node.first.first id evt) := by
    set r := readsAt wf chk node.first.second node.second
    obtain ⟨hiff, hsound⟩ := hch r
    cases hn : qy.first.first.nowCommit r with
    | none =>
      have hno : ¬ ∃ w, AbstractChain.msgViewOf chpc evt = some w ∧
          AbstractChain.CommitStep chpc chst.extra r
            (node.first.first.views w) id evt w := by
        intro hx; have := hiff.2 hx; rw [hn] at this; cases this
      unfold committedAt
      split
      · rename_i w hw
        rw [if_neg (fun hc => hno ⟨w, hw, hc⟩)]
      · rfl
    | some x =>
      obtain ⟨w, c, val⟩ := x
      obtain ⟨hw, hcv, _, _, _, hcert⟩ := hsound w c val hn
      have hstep : AbstractChain.CommitStep chpc chst.extra r
          (node.first.first.views w) id evt w := by
        obtain ⟨w', hw', hs⟩ := hiff.1 (by rw [hn]; rfl)
        rw [hw] at hw'; cases hw'; exact hs
      obtain ⟨_, _, ⟨qc, hqc, hbq, _⟩, _⟩ := hstep
      obtain ⟨-, hex⟩ := commitCert_some _ _ _ _ _ _ _ hqc
      obtain ⟨c0, hc0, hc0v, -⟩ := commitCertOf_some chpc chst.extra.priv w qc.2 hex
      have hca : committedAt chpc chst.extra r node.first.first id evt =
          some (w, (c0, qc.2)) := by
        unfold committedAt
        rw [hw]
        simp only
        rw [if_pos ⟨‹_›, ‹_›, ⟨qc, hqc, hbq, ‹_›⟩, ‹_›⟩, hqc]
        exact hc0
      rw [hca]
      exact nowDecided_congr _ _ w c c0 val qc.2 (hcv.trans hc0v.symm)
        (show AbstractChain.blockOf val = AbstractChain.blockOf qc.2 by
          rw [← hcert, hbq])
  have e : (HotStuffLogServiceImplementation.readings wf codec evt qy
      chk).decision
      = if HotStuffLogServiceImplementation.run evt then
        (qy.first.second.nowDecided (qy.first.first.nowCommit
          (HotStuffLogServiceImplementation.readings wf codec evt
            qy chk).chainReads)).map
        (fun hb => (hb.1, HotStuffBlock.valueOf hb.2 qy.second.requestValue))
        else none :=
    rfl
  rw [e, hr, hdec, key, hval]
  rfl

theorem query_helper {M CS P1 P2 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (codec : Codec.Bytes (Message M CS CL)) (ast :
      HSLedgerLogService.State (Private P1 P2))
    (clst : AbstractRClients.State) (id : NodeID) (evt : Event)
    (qy : Query) (node : Node)
    (hiss : clst.extra.params.issuers = ast.extra.params.issuers)
    (hcl : AbstractRClients.QueryValidHelper clst id qy.second node.second)
    (hrec : ∀ chk, (HotStuffLogServiceImplementation.readings wf codec evt
        qy chk).decision = HSLedgerLogService.recorded
        ((interpretPrivateCall wf pcall0) codec) ast id evt chk) :
    HSLedgerLogService.QueryValidHelper wf
      ((interpretPrivateCall wf pcall0) codec) ast id evt
      (HotStuffLogServiceImplementation.interface wf codec evt qy)
      { ledger := node.second.ledger, held := node.second.held.keys } := by
  obtain ⟨-, -, -, hled, -⟩ := hcl
  refine ⟨fun chk => ?_, fun _ => rfl⟩
  show (if HotStuffLogServiceImplementation.run evt then
      qy.second.delivered wf
        (HotStuffLogServiceImplementation.readings wf codec evt qy
          chk).decision
      else []) = _
  cases evt with
  | message msg sigs =>
    simp only [HotStuffLogServiceImplementation.run, ↓reduceIte]
    rw [hled.1, hrec chk, hiss]
    rfl
  | timeout t => rfl
  | interrupt => rfl

end HotStuffLogServiceRestriction
