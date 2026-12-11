import Lib4H.HotStuffLogService.Log

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

theorem committedAt_cert {P1 : Type} (chpc : AbstractChain.PrivateCall P1)
    (chst : AbstractChain.State P1)
    (hsec : AbstractChain.CheckAnySecure chpc chst) (r : ChainAPI.Reads)
    (node : AbstractChain.Node) (id : NodeID) (evt : Event)
    (x : View × AbstractChain.QC)
    (h : committedAt chpc chst.extra r node id evt = some x) :
    CertP chpc chst.extra x.2 ∧ CertPL chst.extra x.2 ∧ CertPC chst.extra x.2 := by
  unfold committedAt at h
  split at h
  · rename_i w _
    split at h
    · rename_i hc
      obtain ⟨qc, hq, hx⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨-, hex⟩ := commitCert_some _ _ _ _ _ _ _ hq
      obtain ⟨c0, hc0, hc0v, hchk⟩ := commitCertOf_some chpc chst.extra.priv w qc.2 hex
      rw [hc0] at hx; cases hx
      obtain ⟨_, _, ⟨qc', hq', hb, hbs⟩, _⟩ := hc
      rw [hq] at hq'; cases hq'
      obtain ⟨hany, hcom⟩ := hsec.2.2.2 c0 qc.2 hchk
      show CertP chpc chst.extra (c0, qc.2) ∧ CertPL chst.extra (c0, qc.2) ∧
        CertPC chst.extra (c0, qc.2)
      refine ⟨⟨hany, hbs, ?_⟩, Or.inr ?_, ?_⟩
      · show chst.extra.certified c0.view = _; rw [hc0v]; exact hb.symm
      · show chst.extra.committed c0.view = true; rw [hc0v] at hcom; rw [hc0v]; exact hcom
      · show chst.extra.committed c0.view = true; rw [hc0v] at hcom; rw [hc0v]; exact hcom
    · cases h
  · cases h

theorem store_certified {P1 : Type} {chpc : AbstractChain.PrivateCall P1}
    {extra : AbstractChain.ExtraState P1} {n : AbstractChainState.Node}
    (hn : AbstractChainState.Inv (CertP chpc extra) (CertPL extra)
      (CertPC extra) n) :
    ∀ v b, n.store.get? v = some b → extra.certified v = some b := by
  intro v b hs
  obtain ⟨cv, hp, hv, hb⟩ := hn.2.store v b hs
  rw [← hv, hp.2.2]
  exact hb

theorem decision_decided {P1 : Type} (wf : Runtime.Message → Bool)
    (chpc : AbstractChain.PrivateCall P1) (chst : AbstractChain.State P1)
    (hsec : AbstractChain.CheckAnySecure chpc chst)
    (node : Node) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (hinv : AbstractChainState.Inv (CertP chpc chst.extra)
      (CertPL chst.extra) (CertPC chst.extra) node.first.second)
    {h : Nat} {v : ViewValue}
    (hd : decisionOf wf chpc chst.extra node id evt chk = some (h, v)) :
    h = node.first.second.frontier ∧
    ∃ b, DecidedBlock chst.extra h b ∧ v = HotStuffBlock.valueOf b reqValue := by
  unfold decisionOf at hd
  dsimp only at hd
  split at hd
  rotate_left
  · cases hd
  obtain ⟨⟨h', b⟩, hnd, he⟩ := Option.map_eq_some_iff.1 hd
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  set comm := committedAt chpc chst.extra
    (readsAt wf chk node.first.second node.second) node.first.first id evt
    with hcomm
  have hinv' := (AbstractChainState.applyOpt_inv
    (P := CertP chpc chst.extra) (PL := CertPL chst.extra)
    (PC := CertPC chst.extra) (f := AbstractChainState.applyCommitted)
    (a := comm)
    (fun x => CertP chpc chst.extra x.2 ∧ CertPL chst.extra x.2 ∧
      CertPC chst.extra x.2)
    (fun m x hm hx => AbstractChainState.applyCommitted_inv hm hx) hinv
    (fun x hx => committedAt_cert chpc chst hsec _ _ _ _ x hx)).1
  obtain ⟨hfr, _, c, val, cb, w, hcq, hcb, _, hwalk, hstw⟩ :=
    AbstractChainState.nowDecided_some _ _ _ _ _ hnd
  refine ⟨hfr, ?_⟩
  have hst := store_certified hinv'
  obtain ⟨hp, _, hpc⟩ := hinv'.2.decided.2.1 (c, val) hcq
  have hcv : chst.extra.certified c.view = some cb := by
    rw [hp.2.2]; exact hcb
  obtain ⟨b', hb', hdec⟩ := decided_of_walk chst.extra _ hst c.view cb _ w
    hpc hcv hwalk
  have : b' = b := by
    rw [hst w b hstw] at hb'; cases hb'; rfl
  subst this
  rw [hfr]
  exact ⟨b', hdec, rfl⟩

theorem recorded_eq {M CS P1 P2 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters)) (st : State P1 P2)
    (hsec : AbstractChain.CheckAnySecure (chainPC pcall0 codec) (chainSt st))
    (huniq : ∀ n b b', DecidedBlock st.extra.first.first n b →
      DecidedBlock st.extra.first.first n b' → b = b')
    {id : NodeID} {node : Node} (hn : HonestNode st.nodes id node)
    (hinv : AbstractChainState.Inv (CertP (chainPC pcall0 codec)
      st.extra.first.first) (CertPL st.extra.first.first)
      (CertPC st.extra.first.first) node.first.second)
    (ast : HSLedgerLogService.State (Private P1 P2))
    (hast : ast.extra = interpretExtra pcall0 params codec st)
    (evt : Event) (chk : ReplicatedLogServiceAPI.CheckQ) :
    HSLedgerLogService.recorded ((interpretPrivateCall wf pcall0) codec) ast
        id evt chk =
      decisionOf wf (chainPC pcall0 codec) st.extra.first.first node id evt
        chk := by
  have hdec : ((interpretPrivateCall wf pcall0) codec).decision ast.extra.priv
      id evt chk = decisionOf wf (chainPC pcall0 codec) st.extra.first.first
        node id evt chk := by
    rw [hast]
    show decisionAt wf pcall0 codec (st.extra, st.nodes) id evt chk = _
    obtain ⟨hg, hget⟩ := honestNode_iff_get.1 hn
    unfold decisionAt
    rw [dif_pos hg]
    simp only [hget]
  unfold HSLedgerLogService.recorded
  simp only [hdec]
  cases hd : decisionOf wf (chainPC pcall0 codec) st.extra.first.first node
      id evt chk with
  | none => rfl
  | some dv =>
    obtain ⟨h, v⟩ := dv
    obtain ⟨hfr, b, hb, hv⟩ := decision_decided wf _ (chainSt st) hsec node
      id evt chk hinv hd
    subst hfr
    have hlog : ast.extra.log node.first.second.frontier = some v := by
      rw [hast, hv]
      exact logOf_at_frontier _ st huniq hn hb
    have hm : Dafny.IMap.Mem ast.extra.log node.first.second.frontier := by
      simp [Dafny.IMap.Mem, hlog]
    have hc : ∃ (h : Dafny.IMap.Mem ast.extra.log node.first.second.frontier),
        Dafny.IMap.get ast.extra.log node.first.second.frontier h = v :=
      ⟨hm, by simp [Dafny.IMap.get, hlog]⟩
    simp only [hc, ↓reduceIte]

end HotStuffLogServiceRestriction
