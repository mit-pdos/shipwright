import Lib4.ReplicatedLogService.CoreView.Obligations

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical
set_option linter.deprecated false

namespace CoreView

variable {Private Nonce : Type}

theorem proposables_mk (lm : LMNode) (cr : CRNode) (e : CoreAPI.ExpectedQ) (i : Nat) :
    AbstractCore.proposables (mk lm cr) e i = AbstractCoreReq.proposables cr e i := by
  induction h : cr.arrivals.length - i generalizing i with
  | zero =>
    rw [AbstractCore.proposables, AbstractCoreReq.proposables,
      dif_pos (show i ≥ (mk lm cr).arrivals.length by simp only [mk_arrivals]; omega),
      dif_pos (show i ≥ cr.arrivals.length by omega)]
  | succ k ih =>
    rw [AbstractCore.proposables, AbstractCoreReq.proposables, ih (i + 1) (by omega)]
    rfl

theorem honest_ex_iff (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private) (i : NodeID) :
    (∃ m, HonestNode (astOf codec st).nodes i m) ↔
      (∃ x, HonestNode (AbstractProtocol2Sum.state1 st).nodes i x) := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨n, hn, -⟩ := ast_honest_inv codec st i m hm
    exact ⟨_, honest_state1 hn⟩
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn, -⟩ := honest_state1_inv hx
    exact ⟨_, ast_honest codec st i n hn⟩

section generic

variable (pcall : AbstractCore.PrivateCall Private)
  (lp : AbstractLogManager.PrivateCall Private)
  (ast : AbstractCore.State Private) (st1 : AbstractLogManager.State Private)

theorem agreeing_eq
    (hhon : ∀ i, (∃ m, HonestNode ast.nodes i m) ↔ (∃ x, HonestNode st1.nodes i x)) :
    AbstractCore.agreeing ast = AbstractLogManager.agreeing st1 := by
  funext votes w
  unfold AbstractCore.agreeing AbstractLogManager.agreeing
  exact Finset.filter_congr (fun v _ => by rw [hhon v])

theorem ckcheckSecure_iff (hcc : pcall.ckcheck = lp.ckcheck)
    (hpriv : ast.extra.priv = st1.extra.priv) (hcast : ast.extra.ckcast = st1.extra.ckcast)
    (hhon : ∀ i, (∃ m, HonestNode ast.nodes i m) ↔ (∃ x, HonestNode st1.nodes i x)) :
    AbstractCore.CkcheckSecure pcall ast ↔ AbstractLogManager.CkcheckSecure lp st1 := by
  unfold AbstractCore.CkcheckSecure AbstractLogManager.CkcheckSecure
  rw [hcc, hpriv, hcast]
  simp only [hhon]

theorem ckvoteAuthentic_iff (hcv : pcall.ckvote = lp.ckvote)
    (hpriv : ast.extra.priv = st1.extra.priv) (hcast : ast.extra.ckcast = st1.extra.ckcast)
    (hhon : ∀ i, (∃ m, HonestNode ast.nodes i m) ↔ (∃ x, HonestNode st1.nodes i x))
    (lm : LMNode) (cr : CRNode) :
    AbstractCore.CkvoteAuthentic pcall ast (mk lm cr) ↔
      AbstractLogManager.CkvoteAuthentic lp st1 lm := by
  unfold AbstractCore.CkvoteAuthentic AbstractLogManager.CkvoteAuthentic
  rw [hcv, hpriv, hcast]
  simp only [hhon, mk_ckvotes]

theorem nowStableOk_iff (hcv : pcall.ckvote = lp.ckvote) (hcc : pcall.ckcheck = lp.ckcheck)
    (hsm : pcall.stablemsg = lp.stablemsg)
    (hpriv : ast.extra.priv = st1.extra.priv) (hpar : ast.extra.params = st1.extra.params)
    (hlen : ast.nodes.length = st1.nodes.length)
    (hhon : ∀ i, (∃ m, HonestNode ast.nodes i m) ↔ (∃ x, HonestNode st1.nodes i x))
    (lm : LMNode) (cr : CRNode) (evt : Event)
    (ns : Option (SeqNum × Runtime.Message × Runtime.Message)) :
    AbstractCore.NowStableOk pcall ast evt (mk lm cr) ns ↔
      AbstractLogManager.NowStableOk lp st1 evt lm ns := by
  unfold AbstractCore.NowStableOk AbstractLogManager.NowStableOk
    AbstractCore.StableUsable AbstractLogManager.StableUsable
    AbstractCore.HeldState AbstractLogManager.HeldState
  rw [countedVote_mk pcall lp hcv, agreeing_eq ast st1 hhon, hcc, hsm, hpriv, hpar, hlen]
  simp only [hhon]
  exact Iff.rfl

theorem heldCasts_iff (hcast : ast.extra.ckcast = st1.extra.ckcast) (id : NodeID)
    (lm : LMNode) (cr : CRNode) :
    AbstractCore.HeldCasts ast id (mk lm cr) ↔ AbstractLogManager.HeldCasts st1 id lm := by
  unfold AbstractCore.HeldCasts AbstractLogManager.HeldCasts
  rw [hcast]
  exact Iff.rfl

theorem certVoters_eq (cert : Runtime.Message) :
    AbstractCore.certVoters cert = AbstractLogManager.certVoters cert := rfl

theorem ckcheckVoters_iff (hcc : pcall.ckcheck = lp.ckcheck)
    (hpriv : ast.extra.priv = st1.extra.priv) (hcast : ast.extra.ckcast = st1.extra.ckcast)
    (hhon : ∀ i, (∃ m, HonestNode ast.nodes i m) ↔ (∃ x, HonestNode st1.nodes i x)) :
    AbstractCore.CkcheckVoters pcall ast ↔ AbstractLogManager.CkcheckVoters lp st1 := by
  unfold AbstractCore.CkcheckVoters AbstractLogManager.CkcheckVoters
  rw [hcc, hpriv, hcast]
  simp only [hhon, certVoters_eq]

end generic

theorem relay_reading {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage} {cp : AbstractCoreReq.PrivateCall}
    (h : ∀ msg, cp.relay msg = AbstractCoreReq.relayOf (AbstractProtocol2Sum.codec2 codec) msg)
    (msg : Runtime.Message) : cp.relay msg = AbstractCore.relayOf codec msg := by
  rw [h]
  unfold AbstractCore.relayOf AbstractCoreReq.relayOf
  simp only [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2, SumCodec2.decode2]
  rcases codec.dec msg with _ | (m | m) <;> (try cases m) <;> rfl

theorem epochcert_reading {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage} {cp : AbstractCoreReq.PrivateCall}
    (h : ∀ msg, cp.epochcert msg =
      AbstractCoreReq.epochCertOf (AbstractProtocol2Sum.codec2 codec) msg)
    (msg : Runtime.Message) :
    cp.epochcert msg = AbstractCore.epochCertOf codec msg := by
  rw [h]
  unfold AbstractCore.epochCertOf AbstractCoreReq.epochCertOf
  simp only [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2, SumCodec2.decode2]
  rcases codec.dec msg with _ | (m | m) <;> (try cases m) <;> rfl

theorem fetch_reading {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage}
    {lp : AbstractLogManager.PrivateCall Private}
    (h : ∀ msg, lp.fetch msg = AbstractLogManager.fetchOf (AbstractProtocol2Sum.codec1 codec) msg)
    (msg : Runtime.Message) : lp.fetch msg = AbstractCore.fetchOf codec msg := by
  rw [h]
  unfold AbstractCore.fetchOf AbstractLogManager.fetchOf
  simp only [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1, SumCodec2.decode1]
  rcases codec.dec msg with _ | (m | m) <;> (try cases m) <;> rfl

theorem decision_reading {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage}
    {lp : AbstractLogManager.PrivateCall Private}
    (h : ∀ msg, lp.decision msg =
      AbstractLogManager.decisionOf (AbstractProtocol2Sum.codec1 codec) msg)
    (msg : Runtime.Message) :
    lp.decision msg = AbstractCore.decisionOf codec msg := by
  rw [h]
  unfold AbstractCore.decisionOf AbstractLogManager.decisionOf
  simp only [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1, SumCodec2.decode1]
  rcases codec.dec msg with _ | (m | m) <;> (try cases m) <;> rfl

theorem stable_reading {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage}
    {lp : AbstractLogManager.PrivateCall Private}
    (h : ∀ msg, lp.stablemsg msg =
      AbstractLogManager.stableOf (AbstractProtocol2Sum.codec1 codec) msg)
    (msg : Runtime.Message) :
    lp.stablemsg msg = AbstractCore.stableOf codec msg := by
  rw [h]
  unfold AbstractCore.stableOf AbstractLogManager.stableOf
  simp only [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1, SumCodec2.decode1]
  rcases codec.dec msg with _ | (m | m) <;> (try cases m) <;> rfl

theorem checkpoint_not_fetch {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage} {msg : Runtime.Message}
    {voter : NodeID} {craw : Runtime.Message}
    (h : (AbstractProtocol2Sum.codec1 codec).dec msg = some (.checkpoint voter craw)) :
    AbstractCore.fetchOf codec msg = none := by
  unfold AbstractCore.fetchOf
  simp only [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1, SumCodec2.decode1] at h
  revert h
  rcases codec.dec msg with _ | (m | m) <;> intro h <;> cases h; rfl

theorem queryOk (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) :
    QueryOk pc crypto codec := by
  intro st id evt qy ⟨hinv, hq⟩
  obtain ⟨hq1, hq2⟩ := hq
  simp only [AbstractLogManager.spec, AbstractCoreReq.spec,
    ProofBuilder.Vertex.build] at hq1 hq2
  show AbstractCore.QueryValid (apcall pc codec) codec
    (astOf codec st) id evt (qyFn codec evt qy)
  by_cases hex : ∃ n, HonestNode st.nodes id n
  · obtain ⟨n, hn⟩ := hex
    have hpar : st.extra.first.params = st.extra.second.params := hinv.1 ⟨id, n, hn⟩
    unfold AbstractCore.QueryValid
    rw [ifHonest_of (ast_honest codec st id n hn)]
    unfold AbstractLogManager.QueryValid at hq1
    rw [ifHonest_of (honest_state1 hn)] at hq1
    unfold AbstractCoreReq.QueryValid at hq2
    rw [ifHonest_of (honest_state2 hn)] at hq2
    obtain ⟨hL, hC, hf, hckf, hckd, hd, hs⟩ := hq1
    obtain ⟨hH, hr, he⟩ := hq2
    obtain ⟨h1, h2, h3, h4, h5, hle, hw, hp, hb, hho, hre, had, hself, -, -,
      hwm, hwc⟩ := hH
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, -, -, -, c14⟩ := hC
    have hlen : (astOf codec st).nodes.length = (AbstractProtocol2Sum.state1 st).nodes.length :=
      (astOf_nodes_length codec st).trans (state1_nodes_length st).symm
    have hlen2 : (astOf codec st).nodes.length = (AbstractProtocol2Sum.state2 st).nodes.length :=
      (astOf_nodes_length codec st).trans (state2_nodes_length st).symm
    have hpar1 : (astOf codec st).extra.params = (AbstractProtocol2Sum.state1 st).extra.params :=
      hpar.symm
    have hhon := honest_ex_iff codec st
    refine ⟨⟨h1, h2, h3, h4, h5, ?_, hw, hp, ?_, hho, hre, had, ?_, ?_, hwm, hwc⟩,
      relay_reading hr, epochcert_reading he, fetch_reading hf, ?_,
      decision_reading hd, stable_reading hs⟩
    · intro e; show qy.second.leads e = _; rw [hle e, hlen2]; rfl
    · intro e; show qy.second.heldBatch e = _; rw [hb e, proposables_mk]
    · unfold AbstractCore.LedgerQueryValid
      unfold AbstractLogManager.LedgerQueryValid at hL
      rw [hpar1]; exact hL
    · refine ⟨c1, c2, c3, ?_, ?_, c6, hself, ?_, ?_, ?_, c10, ?_⟩
      · intro num cert
        refine (c4 num cert).trans ?_
        unfold AbstractCore.ckAt AbstractLogManager.ckAt AbstractCore.heldOrEmpty
          AbstractLogManager.heldOrEmpty AbstractCore.HeldState
          AbstractLogManager.HeldState
        rfl
      · rw [hpar1]; exact c5
      · exact (nowStableOk_iff (apcall pc codec) (lp pc codec) (astOf codec st)
          (AbstractProtocol2Sum.state1 st) rfl rfl rfl rfl hpar1 hlen hhon _ _ _ _).2 c7
      · exact (ckcheckSecure_iff (apcall pc codec) (lp pc codec) (astOf codec st)
          (AbstractProtocol2Sum.state1 st) rfl rfl rfl hhon).2 c8
      · exact (ckvoteAuthentic_iff (apcall pc codec) (lp pc codec) (astOf codec st)
          (AbstractProtocol2Sum.state1 st) rfl rfl rfl hhon _ _).2 c9
      · exact ⟨(heldCasts_iff (astOf codec st) (AbstractProtocol2Sum.state1 st) rfl id _ _).2
          c14.1,
          (ckcheckVoters_iff (apcall pc codec) (lp pc codec) (astOf codec st)
            (AbstractProtocol2Sum.state1 st) rfl rfl rfl hhon).2 c14.2⟩
    · intro msg sigs hv
      obtain ⟨v, c, hc⟩ := hckd msg sigs hv
      exact checkpoint_not_fetch hc
  · unfold AbstractCore.QueryValid ifHonest
    split
    · next m hm =>
      exfalso
      obtain ⟨n', h', -⟩ := ast_honest_inv codec st id m hm
      exact hex ⟨n', h'⟩
    · trivial

end CoreView
