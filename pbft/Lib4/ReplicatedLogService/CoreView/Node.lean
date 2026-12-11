import Lib4.ReplicatedLogService.CoreView.Pieces

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical
set_option linter.deprecated false

namespace CoreView

variable {Private Nonce : Type}

theorem honest_state1 {st : JState Private} {id : NodeID}
    {n : JoinProgram2Sum.X2 LMNode CRNode} (h : HonestNode st.nodes id n) :
    HonestNode (AbstractProtocol2Sum.state1 st).nodes id n.first := by
  have hi : id < st.nodes.length := (List.getElem?_eq_some_iff.1 h).1
  unfold HonestNode at h ⊢
  rw [List.getElem?_eq_getElem (by simpa [AbstractProtocol2Sum.state1] using hi)]
  rw [List.getElem?_eq_getElem hi] at h
  simp only [Option.some.injEq] at h
  simp only [AbstractProtocol2Sum.state1, AbstractProtocol2Sum.nodes1,
    Dafny.Seq.getElem_gen]
  split <;> simp_all

theorem honest_state2 {st : JState Private} {id : NodeID}
    {n : JoinProgram2Sum.X2 LMNode CRNode} (h : HonestNode st.nodes id n) :
    HonestNode (AbstractProtocol2Sum.state2 st).nodes id n.second := by
  have hi : id < st.nodes.length := (List.getElem?_eq_some_iff.1 h).1
  unfold HonestNode at h ⊢
  rw [List.getElem?_eq_getElem (by simpa [AbstractProtocol2Sum.state2] using hi)]
  rw [List.getElem?_eq_getElem hi] at h
  simp only [Option.some.injEq] at h
  simp only [AbstractProtocol2Sum.state2, AbstractProtocol2Sum.nodes2,
    Dafny.Seq.getElem_gen]
  split <;> simp_all

theorem ifHonest_of {T α : Type} {nodes : List (Option T)} {id : NodeID} {n : T}
    (h : HonestNode nodes id n) (f : T → α) (e : α) : ifHonest nodes id f e = f n := by
  unfold ifHonest; rw [h]

structure LMFacts (lp : AbstractLogManager.PrivateCall Private)
    (codec1 : Codec.Bytes LogManagerAPI.Message) (st1 : AbstractLogManager.State Private)
    (lm : LMNode) (lq : LMQuery) : Prop where
  installedAt : ∀ wf d run stable, lq.installedAt wf d run stable =
    AbstractLogManager.installedOver lp st1.extra.priv
      (ExecutionLedger.step wf st1.extra.params.issuers st1.extra.params.period
        lm.ledger d run).1 stable
  quiet : lq.quiet () = decide (lm.snaps.size = 0)
  initial : lq.initial () = decide (AbstractLogManager.Initial lm)
  fetch : ∀ msg, lp.fetch msg = AbstractLogManager.fetchOf codec1 msg
  ckvote : ∀ msg sigs, (lp.ckvote st1.extra.priv msg sigs).isSome = true →
    ∃ voter craw, codec1.dec msg = some (.checkpoint voter craw)

theorem lmFacts_of {lp : AbstractLogManager.PrivateCall Private}
    {codec1 : Codec.Bytes LogManagerAPI.Message} {st1 : AbstractLogManager.State Private}
    {id : NodeID} {evt : Event} {lm : LMNode} {lq : LMQuery}
    (hh : HonestNode st1.nodes id lm)
    (hq : AbstractLogManager.QueryValid lp codec1 st1 id evt lq) :
    LMFacts lp codec1 st1 lm lq := by
  unfold AbstractLogManager.QueryValid at hq
  rw [ifHonest_of hh] at hq
  obtain ⟨-, hc, hf, -, hck, -, -⟩ := hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hi, hqu, hin, -⟩ := hc
  exact ⟨hi, hqu, hin, hf, hck⟩

structure CRFacts (cp : AbstractCoreReq.PrivateCall)
    (codec2 : Codec.Bytes CoreReqAPI.Message) (st2 : AbstractCoreReq.State)
    (evt : Event) (cr : CRNode) (cq : CRQuery) : Prop where
  holding : cq.holding () = decide (cr.held.size > 0)
  initial : cq.initial () = decide (AbstractCoreReq.Initial cr)
  relay : ∀ msg, cp.relay msg = AbstractCoreReq.relayOf codec2 msg
  epochcert : ∀ msg, cp.epochcert msg = AbstractCoreReq.epochCertOf codec2 msg
  wm : cq.wm () = cr.wm
  wmcert : cq.wmCert () = cr.wmcert

theorem crFacts_of {cp : AbstractCoreReq.PrivateCall}
    {codec2 : Codec.Bytes CoreReqAPI.Message} {st2 : AbstractCoreReq.State}
    {id : NodeID} {evt : Event} {cr : CRNode} {cq : CRQuery}
    (hh : HonestNode st2.nodes id cr)
    (hq : AbstractCoreReq.QueryValid cp codec2 st2 id evt cq) :
    CRFacts cp codec2 st2 evt cr cq := by
  unfold AbstractCoreReq.QueryValid at hq
  rw [ifHonest_of hh] at hq
  obtain ⟨hh, hr, he⟩ := hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hho, hin, hwm, hwc⟩ := hh
  exact ⟨hho, hin, hr, he, hwm, hwc⟩

theorem CRFacts.rel {cp : AbstractCoreReq.PrivateCall}
    {codec2 : Codec.Bytes CoreReqAPI.Message} {st2 : AbstractCoreReq.State}
    {e evt : Event} {cr : CRNode} {cq : CRQuery}
    (h : CRFacts cp codec2 st2 e cr cq) (hr : EvtRel e evt) :
    CRFacts cp codec2 st2 evt cr cq := by
  exact ⟨h.holding, h.initial, h.relay, h.epochcert, h.wm, h.wmcert⟩

theorem ticks_iff (lm : LMNode) (cr : CRNode) (lq : LMQuery)
    (hqu : lq.quiet () = decide (lm.snaps.size = 0))
    (hin : lq.initial () = decide (AbstractLogManager.Initial lm))
    (evt : Event) (cctx : CoreAPI.Context)
    (hx1 : cr.awake = false →
      AbstractLogManager.Initial lm ∧ AbstractCoreReq.Initial cr) :
    AbstractCoreReq.Ticks cr (crCtx lq evt cctx) ↔
      (AbstractCore.Clocked (mk lm cr) ∨
        (cctx.behind = true ∧ mk lm cr ≠ AbstractCore.initNode)) := by
  unfold AbstractCoreReq.Ticks
  simp only [crCtx, hqu, hin, Clocked_mk, ne_eq, mk_eq_initNode]
  cases haw : cr.awake
  · obtain ⟨hl, hc⟩ := hx1 haw
    have h1 : cr.held.size = 0 := by
      have := congrArg AbstractCoreReq.Node.held hc
      simp [AbstractCoreReq.initNode] at this
      rw [this]; rfl
    have h2 : lm.snaps.size = 0 := by
      have := congrArg AbstractLogManager.Node.snaps hl
      simp [AbstractLogManager.initNode] at this
      rw [this]; rfl
    simp [h1, h2, hl, hc]
  · simp only [true_and, decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro (h | h | ⟨hb, hi⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (by omega))
      · exact Or.inr ⟨hb, fun ⟨a, b⟩ => hi ⟨b, a⟩⟩
    · rintro ((h | h) | ⟨hb, hi⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr ⟨hb, fun ⟨a, b⟩ => hi ⟨b, a⟩⟩)

@[simp] theorem astOf_nodes_length (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (st : JState Private) : (astOf codec st).nodes.length = st.nodes.length := by
  simp [astOf, ProofBuilder.semiInterpretStateExtra, ProofBuilder.semiInterpretNodes]

@[simp] theorem state1_nodes_length (st : JState Private) :
    (AbstractProtocol2Sum.state1 st).nodes.length = st.nodes.length := by
  simp [AbstractProtocol2Sum.state1]

@[simp] theorem state2_nodes_length (st : JState Private) :
    (AbstractProtocol2Sum.state2 st).nodes.length = st.nodes.length := by
  simp [AbstractProtocol2Sum.state2]

abbrev atrOf (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (st : JState Private)
    (tr : AbstractNetwork.Transition CoreAPI.Context Nonce
      (JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
        AbstractCoreReq.ExtraTransition))
    (q : Option (JoinProgram2Sum.X2 LMQuery CRQuery)) :
    AbstractCore.Transition Private Nonce :=
  { base := tr.base, abs := reftr crypto codec st tr q }

abbrev tr1Of (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (dest : NodeID)
    (c : JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractLogManager.ExtraTransition Private) :
    AbstractLogManager.Transition Private Nonce :=
  { base := AbstractProtocol2Sum.lockstep1 codec (.local_ dest c l), abs := abs }

abbrev tr2Of (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (dest : NodeID)
    (c : JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCoreReq.ExtraTransition) : AbstractCoreReq.Transition Nonce :=
  { base := AbstractProtocol2Sum.lockstep2 codec (.local_ dest c l), abs := abs }

theorem node_timeout (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (st : JState Private) (dest : NodeID) (n : JoinProgram2Sum.X2 LMNode CRNode)
    (hx1 : n.second.awake = false →
      AbstractLogManager.Initial n.first ∧ AbstractCoreReq.Initial n.second)
    (q : JoinProgram2Sum.X2 LMQuery CRQuery)
    (hqu : q.first.quiet () = decide (n.first.snaps.size = 0))
    (hin : q.first.initial () = decide (AbstractLogManager.Initial n.first))
    (cctx : CoreAPI.Context) (t : Time)
    (abs : JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
      AbstractCoreReq.ExtraTransition) :
    mk (AbstractLogManager.nextNodeLocal (pc.first (AbstractProtocol2Sum.codec1 codec))
          crypto (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st)
          (tr1Of codec dest (ctxFn codec (.timeout t) q cctx) (.timeout t) abs.first) n.first)
       (AbstractCoreReq.nextNodeLocal (pc.second (AbstractProtocol2Sum.codec2 codec))
          crypto (AbstractProtocol2Sum.codec2 codec) (AbstractProtocol2Sum.state2 st)
          (tr2Of codec dest (ctxFn codec (.timeout t) q cctx) (.timeout t) abs.second) n.second) =
      AbstractCore.nextNodeLocal (apcall pc codec) crypto codec (astOf codec st)
        (atrOf crypto codec st { base := .local_ dest cctx (.timeout t), abs := abs } (some q))
        (mk n.first n.second) := by
  have ht := ticks_iff n.first n.second q.first hqu hin (.timeout t) cctx hx1
  have hlm : ∀ X, mk (AbstractLogManager.nextNodeLocal
      (pc.first (AbstractProtocol2Sum.codec1 codec))
      crypto (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st)
      (tr1Of codec dest (ctxFn codec (.timeout t) q cctx) (.timeout t) abs.first)
      n.first) X = mk n.first X := by
    intro X
    simp only [AbstractProtocol2Sum.lockstep1, AbstractLogManager.nextNodeLocal]
    split <;> rfl
  rw [hlm]
  simp only [AbstractProtocol2Sum.lockstep1,
    AbstractProtocol2Sum.lockstep2,
    AbstractCoreReq.nextNodeLocal, AbstractCore.nextNodeLocal, ctxFn]
  by_cases hc : AbstractCoreReq.Ticks n.second (crCtx q.first (.timeout t) cctx) ∧
      ¬ t > st.time
  · have hc' : AbstractCore.Clocked (mk n.first n.second) ∨
        (cctx.behind = true ∧ mk n.first n.second ≠ AbstractCore.initNode) :=
      ht.1 hc.1
    rw [if_neg (show ¬ (¬ AbstractCoreReq.Ticks n.second (crCtx q.first (.timeout t) cctx)
        ∨ t > (AbstractProtocol2Sum.state2 st).time) from fun h => h.elim (· hc.1) hc.2)]
    rw [if_neg (show ¬ (¬ (AbstractCore.Clocked (mk n.first n.second) ∨
        (cctx.behind = true ∧ mk n.first n.second ≠ AbstractCore.initNode)) ∨
        t > (astOf codec st).time) from fun h => h.elim (· hc') hc.2)]
    have hl : (AbstractProtocol2Sum.state2 st).nodes.length =
        (astOf codec st).nodes.length := by
      rw [state2_nodes_length, astOf_nodes_length]
    rw [hl, suspect_mk]
    rfl
  · have hc2 : ¬ AbstractCoreReq.Ticks n.second (crCtx q.first (.timeout t) cctx) ∨
        t > (AbstractProtocol2Sum.state2 st).time := by
      by_cases h1 : AbstractCoreReq.Ticks n.second (crCtx q.first (.timeout t) cctx)
      · exact Or.inr (by by_contra h2; exact hc ⟨h1, h2⟩)
      · exact Or.inl h1
    rw [if_pos hc2]
    rw [if_pos (show ¬ (AbstractCore.Clocked (mk n.first n.second) ∨
        (cctx.behind = true ∧ mk n.first n.second ≠ AbstractCore.initNode)) ∨
        t > (astOf codec st).time from hc2.imp (fun h h' => h (ht.2 h')) id)]

theorem stepNow_lm (st : JState Private) (dest : NodeID) (cr : CRNode)
    (hclk : st.extra.first.clocks = st.extra.second.clocks) :
    AbstractLogManager.stepNow (AbstractProtocol2Sum.state1 st) dest cr.time =
      AbstractCoreReq.stepNow (AbstractProtocol2Sum.state2 st) dest cr := by
  unfold AbstractLogManager.stepNow AbstractCoreReq.stepNow
    AbstractLogManager.clockAt AbstractCoreReq.clockAt
  simp only [AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2, hclk]
  rfl

theorem state1_params (st : JState Private)
    (hpar : st.extra.first.params = st.extra.second.params) :
    (AbstractProtocol2Sum.state1 st).extra.params = st.extra.second.params := hpar

theorem with_ledger_mk (lm : LMNode) (cr : CRNode) (L : ExecutionLedger.Ledger) :
    ({ mk lm cr with ledger := L } : AbstractCore.Node) = mk { lm with ledger := L } cr :=
  rfl

theorem final_mk (lm : LMNode) (cr : CRNode) (X : Dafny.Map NodeID (SeqNum × Time)) :
    ({ mk lm cr with answered := X } : AbstractCore.Node) =
      mk { lm with answered := X, awake := true } { cr with awake := true } := rfl

theorem ctx_installed (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (evt : Event)
    (q : JoinProgram2Sum.X2 LMQuery CRQuery) (cctx : CoreAPI.Context) :
    (ctxFn codec evt q cctx).second.installed () =
      q.first.installedAt cctx.wellformed (cctx.record) (cctx.run) (cctx.stable) :=
  rfl

theorem ctx_decided (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (evt : Event)
    (q : JoinProgram2Sum.X2 LMQuery CRQuery) (cctx : CoreAPI.Context) :
    (ctxFn codec evt q cctx).second.decided = cctx.decided := rfl

theorem node_interrupt (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (st : JState Private) (dest : NodeID) (n : JoinProgram2Sum.X2 LMNode CRNode)
    (hpar : st.extra.first.params = st.extra.second.params)
    (hclk : st.extra.first.clocks = st.extra.second.clocks)
    (hts : n.first.time = n.second.time)
    (q : JoinProgram2Sum.X2 LMQuery CRQuery)
    (hl : LMFacts (pc.first (AbstractProtocol2Sum.codec1 codec))
      (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st) n.first q.first)
    (hc : CRFacts (pc.second (AbstractProtocol2Sum.codec2 codec))
      (AbstractProtocol2Sum.codec2 codec) (AbstractProtocol2Sum.state2 st) .interrupt
      n.second q.second)
    (cctx : CoreAPI.Context)
    (abs : JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
      AbstractCoreReq.ExtraTransition) :
    mk (AbstractLogManager.nextNodeLocal (pc.first (AbstractProtocol2Sum.codec1 codec))
          crypto (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st)
          (tr1Of codec dest (ctxFn codec .interrupt q cctx) .interrupt abs.first) n.first)
       (AbstractCoreReq.nextNodeLocal (pc.second (AbstractProtocol2Sum.codec2 codec))
          crypto (AbstractProtocol2Sum.codec2 codec) (AbstractProtocol2Sum.state2 st)
          (tr2Of codec dest (ctxFn codec .interrupt q cctx) .interrupt abs.second)
          n.second) =
      AbstractCore.nextNodeLocal (apcall pc codec) crypto codec (astOf codec st)
        (atrOf crypto codec st { base := .local_ dest cctx .interrupt, abs := abs } (some q))
        (mk n.first n.second) := by
  simp only [AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2,
    AbstractLogManager.nextNodeLocal, AbstractCoreReq.nextNodeLocal,
    AbstractCore.nextNodeLocal, EnumeratedNetwork.transitionEvent]
  rw [hts, stepNow_lm st dest n.second hclk, ctx_installed,
    hl.installedAt, state1_params st hpar]
  rw [adopt_mk, store_mk, release_mk, ctx_decided]
  cases hdd : cctx.decided <;> simp only <;> (try rw [unflight_mk]) <;>
  rw [admit_mk, mark_mk, track_mk, raise_mk, with_ledger_mk,
      snapshot_mk (tr1 := tr1Of codec dest (ctxFn codec .interrupt q cctx) .interrupt abs.first)
        (hb := rfl) (hb1 := rfl) (hs := rfl),
      stabilize_mk (lp := pc.first (AbstractProtocol2Sum.codec1 codec)) (hck := rfl),
      snapshot_ledger, final_mk] <;>
  rfl

abbrev lmTr (dest : NodeID) (c : LogManagerAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractLogManager.ExtraTransition Private) :
    AbstractLogManager.Transition Private Nonce := { base := .local_ dest c l, abs := abs }

abbrev crTr (dest : NodeID) (c : CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : AbstractCoreReq.ExtraTransition) :
    AbstractCoreReq.Transition Nonce := { base := .local_ dest c l, abs := abs }

theorem dec1_none {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage} {msg : Runtime.Message}
    (h : ∀ m, codec.dec msg ≠ some (.first m)) :
    (AbstractProtocol2Sum.codec1 codec).dec msg = none := by
  simp only [AbstractProtocol2Sum.codec1, AbstractProtocol2Sum.decode1, SumCodec2.decode1]

theorem dec2_none {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage} {msg : Runtime.Message}
    (h : ∀ m, codec.dec msg ≠ some (.second m)) :
    (AbstractProtocol2Sum.codec2 codec).dec msg = none := by
  simp only [AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2, SumCodec2.decode2]

theorem lm_none (lp : AbstractLogManager.PrivateCall Private)
    {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage} {st1 : AbstractLogManager.State Private}
    {lm : LMNode} {lq : LMQuery}
    (hl : LMFacts lp (AbstractProtocol2Sum.codec1 codec) st1 lm lq)
    {msg : Runtime.Message} (h : ∀ m, codec.dec msg ≠ some (.first m)) :
    lp.fetch msg = none ∧ ∀ sigs, lp.ckvote st1.extra.priv msg sigs = none := by
  have h1 := dec1_none h
  refine ⟨?_, fun sigs => ?_⟩
  · rw [hl.fetch]; unfold AbstractLogManager.fetchOf; rw [h1]
  · cases hv : lp.ckvote st1.extra.priv msg sigs with
    | none => rfl
    | some v =>
      obtain ⟨_, _, hc⟩ := hl.ckvote msg sigs (by rw [hv]; rfl)
      rw [h1] at hc; cases hc

theorem cr_none (cp : AbstractCoreReq.PrivateCall)
    {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage} {st2 : AbstractCoreReq.State} {evt : Event}
    {cr : CRNode} {cq : CRQuery}
    (hc : CRFacts cp (AbstractProtocol2Sum.codec2 codec) st2 evt cr cq)
    {msg : Runtime.Message} (h : ∀ m, codec.dec msg ≠ some (.second m)) :
    cp.relay msg = none ∧ cp.epochcert msg = none := by
  have h2 := dec2_none h
  refine ⟨?_, ?_⟩
  · rw [hc.relay]; unfold AbstractCoreReq.relayOf; rw [h2]
  · rw [hc.epochcert]; unfold AbstractCoreReq.epochCertOf; rw [h2]

theorem node_message (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (st : JState Private) (dest : NodeID) (n : JoinProgram2Sum.X2 LMNode CRNode)
    (hpar : st.extra.first.params = st.extra.second.params)
    (hclk : st.extra.first.clocks = st.extra.second.clocks)
    (hts : n.first.time = n.second.time)
    (q : JoinProgram2Sum.X2 LMQuery CRQuery)
    (created : Time) (src : NodeID) (msg : Runtime.Message)
    (presigs : List (Runtime.Message × Nonce))
    (hl : LMFacts (pc.first (AbstractProtocol2Sum.codec1 codec))
      (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st) n.first q.first)
    (hc : CRFacts (pc.second (AbstractProtocol2Sum.codec2 codec))
      (AbstractProtocol2Sum.codec2 codec) (AbstractProtocol2Sum.state2 st)
      (.message msg (EnumeratedNetwork.signMessages crypto presigs src)) n.second q.second)
    (cctx : CoreAPI.Context)
    (abs : JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
      AbstractCoreReq.ExtraTransition) :
    let evt : Event := .message msg (EnumeratedNetwork.signMessages crypto presigs src)
    let l : EnumeratedNetwork.LocalTransition Nonce := .message created src msg presigs
    mk (AbstractLogManager.nextNodeLocal (pc.first (AbstractProtocol2Sum.codec1 codec))
          crypto (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st)
          (tr1Of codec dest (ctxFn codec evt q cctx) l abs.first) n.first)
       (AbstractCoreReq.nextNodeLocal (pc.second (AbstractProtocol2Sum.codec2 codec))
          crypto (AbstractProtocol2Sum.codec2 codec) (AbstractProtocol2Sum.state2 st)
          (tr2Of codec dest (ctxFn codec evt q cctx) l abs.second) n.second) =
      AbstractCore.nextNodeLocal (apcall pc codec) crypto codec (astOf codec st)
        (atrOf crypto codec st { base := .local_ dest cctx l, abs := abs } (some q))
        (mk n.first n.second) := by
  intro evt l
  rcases hd : codec.dec msg with _ | (m | m)
  ·
    have hn1 : ∀ m, codec.dec msg ≠ some (.first m) := by intro m h; rw [hd] at h; cases h
    have hn2 : ∀ m, codec.dec msg ≠ some (.second m) := by intro m h; rw [hd] at h; cases h
    obtain ⟨hf, hv⟩ := lm_none _ hl hn1
    obtain ⟨hr, he⟩ := cr_none _ hc hn2
    simp only [evt, l, tr1Of, atrOf, AbstractProtocol2Sum.lockstep1,
      AbstractProtocol2Sum.lockstep2, hd,
      AbstractLogManager.nextNodeLocal, AbstractCoreReq.nextNodeLocal,
      AbstractCore.nextNodeLocal, EnumeratedNetwork.transitionEvent]
    rw [hts, stepNow_lm st dest n.second hclk, ctx_installed,
      hl.installedAt, state1_params st hpar]
    have hr' : (apcall pc codec).relay msg = none := hr
    have he' : (apcall pc codec).epochcert msg = none := he
    have hf' : (apcall pc codec).fetch msg = none := hf
    have hv' : ∀ sigs, (apcall pc codec).ckvote (astOf codec st).extra.priv msg sigs = none :=
      hv
    simp only [AbstractCore.offered, hr']
    rw [answered_none (hf := hf') (hv := hv' _), adopt_mk, store_mk, release_mk, ctx_decided]
    cases hdd : cctx.decided <;> simp only <;> (try rw [unflight_mk]) <;>
    rw [admit_mk] <;> rw [learn_none (h := he'), keepAnswer_none (h := hf'), count_none (h := hv' _)] <;> rw [mark_mk, track_mk, raise_mk, with_ledger_mk,
      snapshot_mk (tr1 := lmTr dest (ctxFn codec evt q cctx).first (.interrupt) abs.first) (hb := rfl) (hb1 := rfl) (hs := rfl),
      stabilize_mk (lp := pc.first (AbstractProtocol2Sum.codec1 codec)) (hck := rfl),
      snapshot_ledger, final_mk] <;>
    rfl
  ·
    have hn2 : ∀ m', codec.dec msg ≠ some (.second m') := by
      intro m' h; rw [hd] at h; cases h
    obtain ⟨hr, he⟩ := cr_none _ hc hn2
    simp only [evt, l, tr1Of, atrOf, AbstractProtocol2Sum.lockstep1,
      AbstractProtocol2Sum.lockstep2, hd,
      AbstractLogManager.nextNodeLocal, AbstractCoreReq.nextNodeLocal,
      AbstractCore.nextNodeLocal, EnumeratedNetwork.transitionEvent]
    rw [hts, stepNow_lm st dest n.second hclk, ctx_installed,
      hl.installedAt, state1_params st hpar]
    have hr' : (apcall pc codec).relay msg = none := hr
    have he' : (apcall pc codec).epochcert msg = none := he
    have hl1 : (AbstractProtocol2Sum.state1 st).nodes.length =
        (astOf codec st).nodes.length := by
      rw [state1_nodes_length, astOf_nodes_length]
    simp only [AbstractCore.offered, hr']
    rw [hl1]
    rw [answered_mk (lp := pc.first (AbstractProtocol2Sum.codec1 codec)) (hf := rfl)
      (hck := rfl), adopt_mk, store_mk, release_mk, ctx_decided]
    cases hdd : cctx.decided <;> simp only <;> (try rw [unflight_mk]) <;>
    rw [admit_mk] <;> rw [learn_none (h := he'),
      keepAnswer_mk (lp := pc.first (AbstractProtocol2Sum.codec1 codec)) (hf := rfl)
        (tr1 := lmTr dest (ctxFn codec evt q cctx).first (l) abs.first)
        (hb := rfl) (hb1 := rfl) (hd := rfl),
      count_mk (lp := pc.first (AbstractProtocol2Sum.codec1 codec)) (hck := rfl)] <;> rw [mark_mk, track_mk, raise_mk, with_ledger_mk,
      snapshot_mk (tr1 := lmTr dest (ctxFn codec evt q cctx).first (l) abs.first) (hb := rfl) (hb1 := rfl) (hs := rfl),
      stabilize_mk (lp := pc.first (AbstractProtocol2Sum.codec1 codec)) (hck := rfl),
      snapshot_ledger, final_mk] <;>
    rfl
  ·
    have hn1 : ∀ m', codec.dec msg ≠ some (.first m') := by
      intro m' h; rw [hd] at h; cases h
    obtain ⟨hf, hv⟩ := lm_none _ hl hn1
    simp only [evt, l, tr1Of, tr2Of, atrOf, AbstractProtocol2Sum.lockstep1,
      AbstractProtocol2Sum.lockstep2, hd,
      AbstractLogManager.nextNodeLocal, AbstractCoreReq.nextNodeLocal,
      AbstractCore.nextNodeLocal, EnumeratedNetwork.transitionEvent]
    rw [hts, stepNow_lm st dest n.second hclk, ctx_installed,
      hl.installedAt, state1_params st hpar]
    have hf' : (apcall pc codec).fetch msg = none := hf
    have hv' : ∀ sigs, (apcall pc codec).ckvote (astOf codec st).extra.priv msg sigs = none :=
      hv
    rw [answered_none (hf := hf') (hv := hv' _), adopt_mk, store_mk, release_mk, ctx_decided]
    cases hdd : cctx.decided <;> simp only <;> (try rw [unflight_mk]) <;>
    rw [admit_mk] <;> rw [learn_mk (cp := pc.second (AbstractProtocol2Sum.codec2 codec)) (he := rfl)
        (tr2 := crTr dest (ctxFn codec evt q cctx).second (l) abs.second)
        (hb := rfl) (hb2 := rfl) (hc := rfl),
      keepAnswer_none (h := hf'), count_none (h := hv' _)] <;> rw [mark_mk, track_mk, raise_mk, with_ledger_mk,
      snapshot_mk (tr1 := lmTr dest (ctxFn codec evt q cctx).first (.interrupt) abs.first) (hb := rfl) (hb1 := rfl) (hs := rfl),
      stabilize_mk (lp := pc.first (AbstractProtocol2Sum.codec1 codec)) (hck := rfl),
      snapshot_ledger, final_mk] <;>
    rfl

end CoreView
