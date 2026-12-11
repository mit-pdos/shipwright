import Lib4.ReplicatedLogService.CoreView.Query

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical
set_option linter.deprecated false

namespace CoreView

variable {Private Nonce : Type}

structure SH (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private) (dest : NodeID)
    (cctx : CoreAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (q : JoinProgram2Sum.X2 LMQuery CRQuery) (n : JoinProgram2Sum.X2 LMNode CRNode) :
    Prop where
  hn : HonestNode st.nodes dest n
  par : st.extra.first.params = st.extra.second.params
  clk : st.extra.first.clocks = st.extra.second.clocks
  aw : n.first.awake = n.second.awake ∧
    (n.second.awake = false → AbstractLogManager.Initial n.first ∧ AbstractCoreReq.Initial n.second)
  ts : n.first.time = n.second.time ∧ n.first.sent = n.second.sent
  lf : LMFacts (lp pc codec) (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st)
    n.first q.first
  lr : LMReadings (lp pc codec) (AbstractProtocol2Sum.codec1 codec)
    (AbstractProtocol2Sum.state1 st).extra.priv
  cf : CRFacts (cp pc codec) (AbstractProtocol2Sum.codec2 codec) (AbstractProtocol2Sum.state2 st)
    (EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l)) n.second q.second

section step

variable {pc : JoinProgram2Sum.X2 (LMPC Private) CRPC} {crypto : Cryptosystem Nonce}
  {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage} {st : JState Private} {dest : NodeID}
  {cctx : CoreAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
  {q : JoinProgram2Sum.X2 LMQuery CRQuery} {n : JoinProgram2Sum.X2 LMNode CRNode}

theorem SH.hpar1 (h : SH pc crypto codec st dest cctx l q n) :
    (astOf codec st).extra.params = (AbstractProtocol2Sum.state1 st).extra.params :=
  h.par.symm

theorem SH.len1 (_h : SH pc crypto codec st dest cctx l q n) :
    (astOf codec st).nodes.length = (AbstractProtocol2Sum.state1 st).nodes.length :=
  (astOf_nodes_length codec st).trans (state1_nodes_length st).symm

theorem SH.get1 (h : SH pc crypto codec st dest cctx l q n) :
    (AbstractProtocol2Sum.state1 st).nodes[dest]!.get! = n.first :=
  get!_of_honest (honest_state1 h.hn)

theorem SH.get2 (h : SH pc crypto codec st dest cctx l q n) :
    (AbstractProtocol2Sum.state2 st).nodes[dest]!.get! = n.second :=
  get!_of_honest (honest_state2 h.hn)

theorem SH.geta (h : SH pc crypto codec st dest cctx l q n) :
    (astOf codec st).nodes[dest]!.get! = CoreView.mk n.first n.second :=
  ast_get! codec st dest n h.hn

theorem SH.hon1 (_h : SH pc crypto codec st dest cctx l q n) (i : NodeID) :
    (∃ x, HonestNode (AbstractProtocol2Sum.state1 st).nodes i x) ↔
      (∃ m, HonestNode (astOf codec st).nodes i m) :=
  (honest_ex_iff codec st i).symm

end step

theorem honest_state2_inv {st : JState Private} {i : NodeID} {x : CRNode}
    (h : HonestNode (AbstractProtocol2Sum.state2 st).nodes i x) :
    ∃ n, HonestNode st.nodes i n ∧ x = n.second := by
  have hi : i < st.nodes.length := by
    have := (List.getElem?_eq_some_iff.1 h).1; simpa [AbstractProtocol2Sum.state2] using this
  unfold HonestNode at h ⊢
  rw [List.getElem?_eq_getElem (by simpa [AbstractProtocol2Sum.state2] using hi)] at h
  rw [List.getElem?_eq_getElem hi]
  simp only [Option.some.injEq] at h
  simp only [AbstractProtocol2Sum.state2, AbstractProtocol2Sum.nodes2,
    Dafny.Seq.getElem_gen] at h
  revert h
  split
  · next n hn => intro h; exact ⟨n, by simp only [Option.some.injEq]; exact hn, by simp_all⟩
  · intro h; cases h

theorem honest_ex_iff2 (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private) (i : NodeID) :
    (∃ x, HonestNode (AbstractProtocol2Sum.state2 st).nodes i x) ↔
      (∃ m, HonestNode (astOf codec st).nodes i m) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn, -⟩ := honest_state2_inv hx
    exact ⟨_, ast_honest codec st i n hn⟩
  · rintro ⟨m, hm⟩
    obtain ⟨n, hn, -⟩ := ast_honest_inv codec st i m hm
    exact ⟨_, honest_state2 hn⟩

theorem l1_cases (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (l : EnumeratedNetwork.LocalTransition Nonce) :
    l1Of codec l = l ∨ ∃ created src msg presigs, l = .message created src msg presigs ∧
      l1Of codec l = .interrupt ∧ ∀ m, codec.dec msg ≠ some (.first m) := by
  cases l with
  | interrupt => exact Or.inl rfl
  | timeout t => exact Or.inl rfl
  | message created src msg presigs =>
    rcases hd : codec.dec msg with _ | (m | m)
    · exact Or.inr ⟨created, src, msg, presigs, rfl, by simp [l1Of, hd], by intro m; rw [hd]; simp⟩
    · left; simp [l1Of, hd]
    · exact Or.inr ⟨created, src, msg, presigs, rfl, by simp [l1Of, hd], by intro m; rw [hd]; simp⟩

theorem l2_cases (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (l : EnumeratedNetwork.LocalTransition Nonce) :
    l2Of codec l = l ∨ ∃ created src msg presigs, l = .message created src msg presigs ∧
      l2Of codec l = .interrupt ∧ ∀ m, codec.dec msg ≠ some (.second m) := by
  cases l with
  | interrupt => exact Or.inl rfl
  | timeout t => exact Or.inl rfl
  | message created src msg presigs =>
    rcases hd : codec.dec msg with _ | (m | m)
    · exact Or.inr ⟨created, src, msg, presigs, rfl, by simp [l2Of, hd], by intro m; rw [hd]; simp⟩
    · exact Or.inr ⟨created, src, msg, presigs, rfl, by simp [l2Of, hd], by intro m; rw [hd]; simp⟩
    · left; simp [l2Of, hd]

theorem lm_reads_none {lp : AbstractLogManager.PrivateCall Private}
    {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage} {priv : Private}
    (hr : LMReadings lp (AbstractProtocol2Sum.codec1 codec) priv) {msg : Runtime.Message}
    (hm : ∀ m, codec.dec msg ≠ some (.first m)) :
    lp.fetch msg = none ∧ lp.decision msg = none ∧ lp.stablemsg msg = none ∧
      ∀ sigs, lp.ckvote priv msg sigs = none := by
  have h1 := dec1_none hm
  refine ⟨?_, ?_, ?_, fun sigs => ?_⟩
  · rw [hr.fetch]; unfold AbstractLogManager.fetchOf; rw [h1]
  · rw [hr.decision]; unfold AbstractLogManager.decisionOf; rw [h1]
  · rw [hr.stablemsg]; unfold AbstractLogManager.stableOf; rw [h1]
  · cases hv : lp.ckvote priv msg sigs with
    | none => rfl
    | some v =>
      obtain ⟨_, _, hc⟩ := hr.ckvote msg sigs (by rw [hv]; rfl)
      rw [h1] at hc; cases hc

theorem ev1_cases {lp : AbstractLogManager.PrivateCall Private}
    {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage} {priv : Private}
    (hr : LMReadings lp (AbstractProtocol2Sum.codec1 codec) priv) (crypto : Cryptosystem Nonce)
    (dest : NodeID) (c1 : LogManagerAPI.Context) (cctx : CoreAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    EnumeratedNetwork.transitionEvent crypto (.local_ dest c1 (l1Of codec l)) =
        EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l) ∨
      ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto (.local_ dest c1 (l1Of codec l)) =
          .interrupt ∧
        EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l) = .message msg sigs ∧
        lp.fetch msg = none ∧ lp.decision msg = none ∧ lp.stablemsg msg = none ∧
        ∀ sigs, lp.ckvote priv msg sigs = none := by
  rcases l1_cases codec l with hl | ⟨created, src, msg, presigs, rfl, hl, hm⟩
  · left; rw [hl]; cases l <;> rfl
  · right; rw [hl]
    exact ⟨msg, _, rfl, rfl, lm_reads_none hr hm⟩

theorem ev2_cases {cp : AbstractCoreReq.PrivateCall}
    {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage} {st2 : AbstractCoreReq.State} {evt : Event}
    {cr : CRNode} {cq : CRQuery}
    (hc : CRFacts cp (AbstractProtocol2Sum.codec2 codec) st2 evt cr cq) (crypto : Cryptosystem Nonce)
    (dest : NodeID) (c2 : CoreReqAPI.Context) (cctx : CoreAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    EnumeratedNetwork.transitionEvent crypto (.local_ dest c2 (l2Of codec l)) =
        EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l) ∨
      ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto (.local_ dest c2 (l2Of codec l)) =
          .interrupt ∧
        EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l) = .message msg sigs ∧
        cp.relay msg = none ∧ cp.epochcert msg = none := by
  rcases l2_cases codec l with hl | ⟨created, src, msg, presigs, rfl, hl, hm⟩
  · left; rw [hl]; cases l <;> rfl
  · right; rw [hl]
    exact ⟨msg, _, rfl, rfl, cr_none cp hc hm⟩

theorem voterAsked_mk (pcall : AbstractCore.PrivateCall Private)
    (lp : AbstractLogManager.PrivateCall Private) (hck : pcall.ckvote = lp.ckvote)
    (priv : Private) (params : AbstractCore.Parameters) (size : NodeID) (lm : LMNode)
    (cr : CRNode) (id : NodeID) (evt : Event) :
    AbstractCore.voterAsked pcall priv params size (mk lm cr) id evt =
      AbstractLogManager.voterAsked lp priv params size lm id evt := by
  unfold AbstractCore.voterAsked AbstractLogManager.voterAsked
  cases evt <;> simp only [hck]; rfl

theorem lm_ticks_iff (lm : LMNode) (cr : CRNode) (cq : CRQuery)
    (hho : cq.holding () = decide (cr.held.size > 0))
    (hin : cq.initial () = decide (AbstractCoreReq.Initial cr))
    (cctx : CoreAPI.Context)
    (hx : lm.awake = cr.awake ∧ (cr.awake = false →
      AbstractLogManager.Initial lm ∧ AbstractCoreReq.Initial cr)) :
    AbstractLogManager.Ticks lm (lmCtx cq cctx) ↔
      (AbstractCore.Clocked (mk lm cr) ∨
        (cctx.behind = true ∧ mk lm cr ≠ AbstractCore.initNode)) := by
  unfold AbstractLogManager.Ticks
  simp only [lmCtx, hho, hin, Clocked_mk, ne_eq, mk_eq_initNode, decide_eq_true_eq]
  cases haw : cr.awake
  · obtain ⟨hl, hc⟩ := hx.2 haw
    have h1 : cr.held.size = 0 := by
      have := congrArg AbstractCoreReq.Node.held hc
      simp [AbstractCoreReq.initNode] at this
      rw [this]; rfl
    have h2 : lm.snaps.size = 0 := by
      have := congrArg AbstractLogManager.Node.snaps hl
      simp [AbstractLogManager.initNode] at this
      rw [this]; rfl
    simp [h1, h2, hl, hc, hx.1, haw]
  · simp only [hx.1, haw, true_and]
    constructor
    · rintro (h | h | ⟨hb, hi⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨hb, fun ⟨a, b⟩ => hi ⟨b, a⟩⟩
    · rintro ((h | h) | ⟨hb, hi⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hb, fun ⟨a, b⟩ => hi ⟨b, a⟩⟩)

theorem castAt_eq (params : AbstractCore.Parameters) (size : NodeID) (lm : LMNode)
    (cr : CRNode) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (dest : NodeID) (cq : CRQuery)
    (cctx : CoreAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private) :
    AbstractLogManager.castAt params size lm
        ({ base := .local_ dest (lmCtx cq cctx) (l1Of codec l), abs := a1 } :
          AbstractLogManager.Transition Private Nonce) =
      AbstractCore.castAt params size (mk lm cr)
        ({ base := .local_ dest cctx l, abs := ra } : AbstractCore.Transition Private Nonce) := by
  rcases l1_cases codec l with hl | ⟨created, src, msg, presigs, rfl, hl, -⟩
  · rw [hl]; cases l <;> rfl
  · rw [hl]; rfl

section step

variable {pc : JoinProgram2Sum.X2 (LMPC Private) CRPC} {crypto : Cryptosystem Nonce}
  {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage} {st : JState Private} {dest : NodeID}
  {cctx : CoreAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
  {q : JoinProgram2Sum.X2 LMQuery CRQuery} {n : JoinProgram2Sum.X2 LMNode CRNode}

abbrev T1 (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (dest : NodeID) (q : JoinProgram2Sum.X2 LMQuery CRQuery)
    (cctx : CoreAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (a1 : AbstractLogManager.ExtraTransition Private) : AbstractLogManager.Transition Private Nonce :=
  { base := .local_ dest (lmCtx q.second cctx) (l1Of codec l), abs := a1 }

abbrev TA (dest : NodeID) (cctx : CoreAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (ra : AbstractCore.ExtraTransition Private) : AbstractCore.Transition Private Nonce :=
  { base := .local_ dest cctx l, abs := ra }

theorem ticksDue_lm (h : SH pc crypto codec st dest cctx l q n)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private) :
    AbstractLogManager.TicksDue (AbstractProtocol2Sum.state1 st) (T1 codec dest q cctx l a1)
        n.first ↔
      AbstractCore.TicksDue (astOf codec st) (TA dest cctx l ra) (mk n.first n.second) := by
  rcases l1_cases codec l with hl | ⟨created, src, msg, presigs, rfl, hl, -⟩
  · simp only [T1, hl]
    cases l with
    | timeout t =>
      simp only [AbstractLogManager.TicksDue, AbstractCore.TicksDue,
        AbstractLogManager.DueAt]
      rw [lm_ticks_iff n.first n.second q.second h.cf.holding h.cf.initial cctx h.aw,
        h.hpar1, h.ts.1, h.ts.2]
      exact Iff.rfl
    | interrupt => simp [AbstractLogManager.TicksDue, AbstractCore.TicksDue]
    | message => simp [AbstractLogManager.TicksDue, AbstractCore.TicksDue]
  · simp only [T1, hl]
    simp [AbstractLogManager.TicksDue, AbstractCore.TicksDue]

theorem deliversVote_iff (h : SH pc crypto codec st dest cctx l q n)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private)
    (k : NodeID × NodeID × SeqNum) :
    AbstractLogManager.DeliversVote (lp pc codec) crypto (AbstractProtocol2Sum.state1 st)
        (T1 codec dest q cctx l a1) k ↔
      AbstractCore.DeliversVote (apcall pc codec) crypto (astOf codec st) (TA dest cctx l ra) k := by
  simp only [AbstractLogManager.DeliversVote, AbstractCore.DeliversVote]
  rcases ev1_cases h.lr crypto dest (lmCtx q.second cctx) cctx l with
    he | ⟨msg, sigs, he1, he, -, -, -, hv⟩
  · rw [he]; exact Iff.rfl
  · rw [he1, he]
    have hv' : ∀ sigs, (apcall pc codec).ckvote (astOf codec st).extra.priv msg sigs = none := hv
    simp [hv']

theorem sendsVote_iff (h : SH pc crypto codec st dest cctx l q n)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private)
    (k : NodeID × NodeID × SeqNum) :
    AbstractLogManager.SendsVote (AbstractProtocol2Sum.state1 st) (T1 codec dest q cctx l a1) k ↔
      AbstractCore.SendsVote (astOf codec st) (TA dest cctx l ra) k := by
  have ht := ticksDue_lm h a1 ra
  simp only [AbstractLogManager.SendsVote, AbstractCore.SendsVote]
  rw [h.get1, h.geta, h.hpar1, castAt_eq _ _ n.first n.second codec dest q.second cctx l a1 ra]
  simp only [T1, TA] at ht
  rw [ht]
  exact Iff.rfl

theorem ckreachAt_eq (h : SH pc crypto codec st dest cctx l q n)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private)
    (hra : ra.ckreach = a1.ckreach) (k : NodeID × NodeID × SeqNum) :
    AbstractLogManager.ckreachAt (lp pc codec) crypto (AbstractProtocol2Sum.codec1 codec)
        (AbstractProtocol2Sum.state1 st) (T1 codec dest q cctx l a1) k =
      AbstractCore.ckreachAt (apcall pc codec) crypto codec (astOf codec st)
        (TA dest cctx l ra) k := by
  have hd := deliversVote_iff h a1 ra k
  have hs := sendsVote_iff h a1 ra k
  simp only [AbstractLogManager.ckreachAt, AbstractCore.ckreachAt]
  rw [h.hon1, hd, hs]
  simp only [TA, hra]
  rfl

theorem voterAsked_ev (h : SH pc crypto codec st dest cctx l q n) :
    AbstractLogManager.voterAsked (lp pc codec) (AbstractProtocol2Sum.state1 st).extra.priv
        (AbstractProtocol2Sum.state1 st).extra.params
        (AbstractProtocol2Sum.state1 st).nodes.length n.first dest
        (EnumeratedNetwork.transitionEvent crypto
          (.local_ dest (lmCtx q.second cctx) (l1Of codec l))) =
      AbstractCore.voterAsked (apcall pc codec) (astOf codec st).extra.priv
        (astOf codec st).extra.params (astOf codec st).nodes.length (mk n.first n.second) dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l)) := by
  rw [voterAsked_mk (apcall pc codec) (lp pc codec) rfl, h.hpar1, h.len1]
  rcases ev1_cases h.lr crypto dest (lmCtx q.second cctx) cctx l with
    he | ⟨msg, sigs, he1, he, -, -, -, hv⟩
  · rw [he]; rfl
  · rw [he1, he]
    have hv' : ∀ sigs, (lp pc codec).ckvote (astOf codec st).extra.priv msg sigs = none := hv
    simp [AbstractLogManager.voterAsked, hv']

theorem sendsFetch_iff (h : SH pc crypto codec st dest cctx l q n)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private)
    (k : NodeID × NodeID × SeqNum) :
    AbstractLogManager.SendsFetch (lp pc codec) crypto (AbstractProtocol2Sum.state1 st)
        (T1 codec dest q cctx l a1) k ↔
      AbstractCore.SendsFetch (apcall pc codec) crypto (astOf codec st) (TA dest cctx l ra) k := by
  have ht := ticksDue_lm h a1 ra
  have hv := voterAsked_ev (crypto := crypto) h
  simp only [AbstractLogManager.SendsFetch, AbstractCore.SendsFetch, T1, TA]
  rw [h.get1, h.geta, hv]
  simp only [T1, TA] at ht
  rw [ht]
  have : (lmCtx q.second cctx).holding () = q.second.holding () := rfl
  rw [this, h.cf.holding, decide_eq_true_eq]
  exact Iff.rfl

theorem fetchreachAt_eq (h : SH pc crypto codec st dest cctx l q n)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private)
    (hra : ra.fetchreach = a1.fetchreach) (k : NodeID × NodeID × SeqNum) :
    AbstractLogManager.fetchreachAt (lp pc codec) crypto (AbstractProtocol2Sum.codec1 codec)
        (AbstractProtocol2Sum.state1 st) (T1 codec dest q cctx l a1) k =
      AbstractCore.fetchreachAt (apcall pc codec) crypto codec (astOf codec st)
        (TA dest cctx l ra) k := by
  have hs := sendsFetch_iff h a1 ra k
  simp only [AbstractLogManager.fetchreachAt, AbstractCore.fetchreachAt]
  rw [h.hon1, hs]
  simp only [TA, hra]
  rcases ev1_cases h.lr crypto dest (lmCtx q.second cctx) cctx l with
    he | ⟨msg, sigs, he1, he, hf, -, -, -⟩
  · rw [he]; rfl
  · rw [he1, he]
    have hf' : (apcall pc codec).fetch msg = none := hf
    simp only [hf', reduceCtorEq, and_false]
    rfl

end step

end CoreView
