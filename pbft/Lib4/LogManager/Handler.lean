import Lib4.LogManager.Pieces

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (LazySignature Buffer)
open Classical

namespace LogManagerRemoveNetwork

variable {NonceC : Type} {crypto : EnumeratedNetwork.Cryptosystem NonceC}

def pre3 (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context) :
    LogManagerImplementation.Node :=
  LogManagerImplementation.store { node with awake := true } (ctx.fetched)

def preM (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) : LogManagerImplementation.Node :=
  LogManagerImplementation.count codec (pre3 node rt.ctx) rt

def preK (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) : LogManagerImplementation.Node :=
  (LogManagerImplementation.answer codec (preM codec node rt) rt (now node rt)).1

def pre4 (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) : LogManagerImplementation.Node :=
  (LogManagerImplementation.answerStaleVote codec (preK codec node rt) rt ∅
      (now node rt)).1

theorem mc_answerStable_node {Env LazySig : Type}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (sys : NodeRuntime.Procedures Env LazySig) (env : Env)
    (dest : NodeID) (full : Bool) (now : Time) :
    (LogManagerImplementation.answerStable codec node sys env dest full now).1 =
      if LogManagerImplementation.mayAnswer node dest now = true then
        { node with answered := node.answered.insert dest
                     (node.ledger.low, now) }
      else node := by
  unfold LogManagerImplementation.answerStable
  split <;> rfl

private theorem mc_answeredFrom_same (node n' : LogManagerImplementation.Node)
    (now : Time)
    (h : n'.answered = node.answered) : AnsweredFrom node n' now := by
  intro d hd
  left
  rw [h] at hd ⊢
  exact ⟨hd, rfl⟩

private theorem mc_answeredFrom_insert (node : LogManagerImplementation.Node)
    (dest : NodeID) (now : Time) (h : node.ledger.low > 0) : AnsweredFrom node
      { node with answered := node.answered.insert dest (node.ledger.low, now) }
        now := by
  intro d hd
  by_cases he : d = dest
  · subst he
    right
    simp [Dafny.Map.get!, h]
  · left
    simp only [Dafny.Map.mem_insert] at hd
    refine ⟨hd.resolve_left he, ?_⟩
    simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ he]

theorem answer_node (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (now : Time) :
    let r := (LogManagerImplementation.answer codec node rt now).1
    r = { keepOf codec node rt.ctx rt.evt with answered := r.answered } ∧
    (r.answered ≠ node.answered → node.ledger.low > 0) ∧
    AnsweredFrom node r now := by
  dsimp only
  rcases rt with ⟨sys, env, ctx, evt⟩
  rcases evt with _ | _ | ⟨m, s⟩
  · exact ⟨rfl, fun h => absurd rfl h, mc_answeredFrom_same node node now rfl⟩
  · exact ⟨rfl, fun h => absurd rfl h, mc_answeredFrom_same node node now rfl⟩
  · simp only [LogManagerImplementation.answer]
    rcases hd : codec.dec m with
        _ | ⟨⟨asker, num⟩ | _ | _ | _ | _⟩ <;>
      simp only [keepOf, hd] <;>
      try exact
                                 ⟨by trivial, fun h => absurd rfl h,
                                 mc_answeredFrom_same node node now rfl⟩
    by_cases hs : asker < node.params.size
    · by_cases hl : num < node.ledger.low
      · have hc : ¬ num ≥ node.ledger.low := Nat.not_le.2 hl
        have h0 : node.ledger.low > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
        simp only [hs, hl, decide_true, Bool.and_self, ↓reduceIte, hc, true_and]
        rw [mc_answerStable_node]
        split
        · exact ⟨rfl, fun _ => h0, mc_answeredFrom_insert node asker now h0⟩
        · exact ⟨rfl, fun h => absurd rfl h, mc_answeredFrom_same
              node node now rfl⟩
      · have hc : num ≥ node.ledger.low := Nat.le_of_not_lt hl
        simp only [hs, hl, decide_true, decide_false, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, hc, true_and]
        by_cases hf : num ∈ node.fetched
        · have hd :
              (answerOf node ctx num).isSome = true := by simp [answerOf, hf]
          simp only [hf, ↓reduceDIte, Option.isSome_some, ↓reduceIte,
            not_true_eq_false, and_false]
          exact ⟨trivial, fun h => absurd rfl h, mc_answeredFrom_same
              node node now rfl⟩
        · have ha : answerOf node ctx num =
              ctx.decisionOf num := by simp [answerOf, hf]
          simp only [hf, ↓reduceDIte, ↓reduceIte, ha,
              not_false_eq_true, and_true]
          split
          · exact ⟨rfl, fun h => absurd rfl h, mc_answeredFrom_same
                node _ now rfl⟩
          · exact ⟨rfl, fun h => absurd rfl h, mc_answeredFrom_same
                node node now rfl⟩
    · have hc : ¬ (asker < node.params.size ∧ num ≥ node.ledger.low) :=
          fun h => hs h.1
      simp only [hs, decide_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, fun h => absurd rfl h, mc_answeredFrom_same node node now rfl⟩

theorem stale_node (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (env : TxBuf) (now : Time) :
    let r := (LogManagerImplementation.answerStaleVote codec node rt env now).1
    r = { node with answered := r.answered } ∧
    r = (LogManagerImplementation.answerStaleVote codec node rt ∅ now).1 ∧
    (r.answered ≠ node.answered → node.ledger.low > 0) ∧
    AnsweredFrom node r now := by
  dsimp only
  have hsame : node = { node with answered := node.answered } ∧ node = node ∧
      (node.answered ≠ node.answered → node.ledger.low > 0) ∧
        AnsweredFrom node node now :=
    ⟨rfl, rfl, fun h => absurd rfl h, mc_answeredFrom_same node node now rfl⟩
  rcases rt with ⟨sys, env', ctx, evt⟩
  rcases evt with _ | _ | ⟨m, s⟩
  · exact hsame
  · exact hsame
  · simp only [LogManagerImplementation.answerStaleVote]
    split_ifs with h1
    · exact hsame
    rcases codec.dec m with _ | ⟨_ | _ | ⟨voter, craw⟩ | _ | _⟩ <;>
      try exact hsame
    dsimp only
    split_ifs with h2
    · exact hsame
    rcases codec.dec craw with _ | ⟨_ | _ | _ | ⟨cnum, st⟩ | _⟩ <;>
      try exact hsame
    dsimp only
    split_ifs with h3
    · have h0 : node.ledger.low > 0 := by
        simp only [Bool.or_eq_true, ne_eq, beq_iff_eq, not_or] at h1
        exact Nat.pos_of_ne_zero h1.2
      rw [mc_answerStable_node, mc_answerStable_node]
      split
      · exact ⟨rfl, rfl, fun _ => h0, mc_answeredFrom_insert node voter now h0⟩
      · exact hsame
    · exact hsame

private theorem mc_with_answered (a b c : LogManagerImplementation.Node)
    (h1 : a = { b with answered := a.answered })
    (h2 : b = { c with answered := b.answered }) :
    a = { c with answered := a.answered } := by
  generalize a.answered = x at h1 ⊢
  rw [h1, h2]

theorem pre4_keep (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) : pre4 codec node rt =
      { keepOf codec (preM codec node rt) rt.ctx rt.evt with
        answered := (pre4 codec node rt).answered } ∧
    preK codec node rt =
      { keepOf codec (preM codec node rt) rt.ctx rt.evt with
        answered := (preK codec node rt).answered } := by
  have hA := (answer_node codec (preM codec node rt) rt (now node rt)).1
  have hS := (stale_node codec (preK codec node rt) rt ∅ (now node rt)).1
  exact ⟨mc_with_answered _ _ _ hS hA, hA⟩

theorem mc_count_shape (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    LogManagerImplementation.count codec node rt =
      { node with ckvotes :=
          (LogManagerImplementation.count codec node rt).ckvotes } := by
  unfold LogManagerImplementation.count
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem pre3_facts (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context) :
    interpretNodeHelper crypto codec (pre3 node ctx) =
      AbstractLogManager.store
        { interpretNodeHelper crypto codec node with awake := true } (ctx.fetched) ∧
    pre3 node ctx = { ({ node with awake := true } :
      LogManagerImplementation.Node) with
        fetched := (pre3 node ctx).fetched } := by
  have h := interp_store (crypto := crypto) codec { node with awake := true } (ctx.fetched)
  exact ⟨h.1, h.2⟩

theorem pre3_shape (node : LogManagerImplementation.Node)
    (ctx : LogManagerAPI.Context) :
    pre3 node ctx = { ({ node with awake := true } :
      LogManagerImplementation.Node) with
        fetched := (pre3 node ctx).fetched } := by
  unfold pre3 LogManagerImplementation.store
  split <;> rfl

private def mcF (n : LogManagerImplementation.Node) :=
  (n.params, n.ledger, n.snaps, n.scert, n.sstate, n.awake, n.sdigs, n.time,
    n.sent)

private theorem mc_preM_af
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) :
    mcF (preM codec node rt) =
      (node.params, node.ledger, node.snaps, node.scert, node.sstate, true,
        node.sdigs, node.time, node.sent) := by
  unfold preM
  rw [mc_count_shape, pre3_shape node rt.ctx]
  rfl

theorem pre4_fields (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    let node4 := pre4 codec node rt
    node4.params = node.params ∧ node4.ledger = node.ledger ∧
    node4.snaps = node.snaps ∧
    node4.scert = node.scert ∧ node4.sstate = node.sstate ∧
    node4.awake = true := by
  intro node4
  have hA := mc_preM_af codec node rt
  have hK := (keep_fields codec (preM codec node rt) rt.ctx rt.evt).1
  have h4 := (pre4_keep codec node rt).1
  have e : mcF node4 = mcF (preM codec node rt) := by
    simp only [node4]
    rw [h4]
    show mcF (keepOf codec (preM codec node rt) rt.ctx rt.evt) = _
    rw [hK]
    rfl
  rw [hA] at e
  simp only [mcF, Prod.mk.injEq] at e
  obtain ⟨a, b, c, d, f, g, -⟩ := e
  exact ⟨a, b, c, d, f, g⟩

theorem pre4_sdigs (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    (pre4 codec node rt).sdigs = node.sdigs := by
  have hA := mc_preM_af codec node rt
  have hK := (keep_fields codec (preM codec node rt) rt.ctx rt.evt).1
  have h4 := (pre4_keep codec node rt).1
  have e : mcF (pre4 codec node rt) = mcF (preM codec node rt) := by
    rw [h4]
    show mcF (keepOf codec (preM codec node rt) rt.ctx rt.evt) = _
    rw [hK]
    rfl
  rw [hA] at e
  simp only [mcF, Prod.mk.injEq] at e
  exact e.2.2.2.2.2.2.1

theorem pre4_time (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    (pre4 codec node rt).time = node.time ∧
      (pre4 codec node rt).sent = node.sent := by
  have hA := mc_preM_af codec node rt
  have hK := (keep_fields codec (preM codec node rt) rt.ctx rt.evt).1
  have h4 := (pre4_keep codec node rt).1
  have e : mcF (pre4 codec node rt) = mcF (preM codec node rt) := by
    rw [h4]
    show mcF (keepOf codec (preM codec node rt) rt.ctx rt.evt) = _
    rw [hK]
    rfl
  rw [hA] at e
  simp only [mcF, Prod.mk.injEq] at e
  exact e.2.2.2.2.2.2.2

noncomputable def otherTxs
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) : Finset Tx :=
  answerTxs codec (preM codec node rt) rt.ctx rt.evt (now node rt)
  ∪ staleTxs codec (preK codec node rt) rt (now node rt)
  ∪ voterFetchTxs codec node rt

private theorem mc_unsigned_union
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (a b : Finset Tx) (ha : UnsignedEncoded codec a)
    (hb : UnsignedEncoded codec b) : UnsignedEncoded codec (a ∪ b) := by
  intro tx htx
  rcases Finset.mem_union.1 htx with h | h
  · exact ha tx h
  · exact hb tx h

theorem otherTxs_shape (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    UnsignedEncoded codec (otherTxs codec node rt) := by
  unfold otherTxs
  exact mc_unsigned_union codec _ _ (mc_unsigned_union codec _ _
    (answerTxs_shape codec _ _ _ _) (staleTxs_shape codec _ _ _))
    (voterFetchTxs_shape codec _ _)

def stepLedger (node : LogManagerImplementation.Node)
    (ctx : LogManagerAPI.Context) : ExecutionLedger.Ledger :=
  (ExecutionLedger.step ctx.wellformed node.params.issuers
    node.params.period node.ledger (ctx.record) (ctx.run)).1

def castOf (node : LogManagerImplementation.Node)
    (ctx : LogManagerAPI.Context) : Option (SeqNum × Runtime.Message) :=
  let l := stepLedger node ctx
  if ExecutionLedger.reaches node.ledger l node.params.period = true ∧
    l.exec > l.low then
    some (l.exec, CheckpointCodec.encodeState
      { cnts := ExecutionLedger.counters l node.params.issuers, snapshot :=
          ctx.snapshot () })
  else
    none

def snapIn (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) : LogManagerImplementation.Node :=
  let node4 := pre4 codec node rt
  { node4 with ledger := stepLedger node rt.ctx }

def snapOut (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) : LogManagerImplementation.Node :=
  let n := snapIn codec node rt
  let c := castOf node rt.ctx
  if c.isSome = true then
    { n with
      snaps := n.snaps.insert c.get!.1 c.get!.2,
      sdigs := n.sdigs.insert c.get!.1 (rt.sys.hash c.get!.2) }
  else n

def postOf (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) : LogManagerImplementation.Node :=
  LogManagerImplementation.stabilize codec rt.sys.verify rt.sys.hash
    (snapOut codec node rt) (rt.ctx.stable)

noncomputable def castTxs
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (hash : Runtime.Hasher)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context) :
    Finset Tx :=
  let c := castOf node ctx
  if c.isSome = true then voteTxs codec node.params.id node.params.size
                           c.get!.1 (hash c.get!.2)
  else ∅

private theorem mc_snapOut
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (E : TxBuf) {ρ : NodeID → Option NodeID}
          (h2 : NetSys ρ rt.sys) :
    LogManagerImplementation.snapshot codec (snapIn codec node rt) rt
      E node.ledger =
      (snapOut codec node rt, E ∪ routed ρ (castTxs codec rt.sys.hash node rt.ctx)) := by
  have hF := pre4_fields codec node rt
  obtain ⟨s1, s2⟩ :=
      snapshot_spec codec (snapIn codec node rt) rt E node.ledger h2
  have hp : (snapIn codec node rt).params = node.params := hF.1
  have hl : (snapIn codec node rt).ledger = stepLedger node rt.ctx := rfl
  refine Prod.ext ?_ ?_
  · rw [s1]
    unfold snapOut castOf
    simp only [hp, hl]
    by_cases hc : ExecutionLedger.reaches node.ledger (stepLedger node rt.ctx)
      node.params.period =
      true ∧ (stepLedger node rt.ctx).exec > (stepLedger node rt.ctx).low
    · simp only [hc, and_self, ↓reduceIte, Option.isSome_some, Option.get!_some]
    · simp only [hc, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
  · rw [s2]
    unfold castTxs castOf
    simp only [hp, hl]
    by_cases hc : ExecutionLedger.reaches node.ledger (stepLedger node rt.ctx)
      node.params.period =
      true ∧ (stepLedger node rt.ctx).exec > (stepLedger node rt.ctx).low
    · simp only [hc, and_self, ↓reduceIte, Option.isSome_some, Option.get!_some]
    · simp only [hc, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]

def msgArm (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    LogManagerImplementation.Node × TxBuf :=
  LogManagerImplementation.messageStep codec node rt
    (LogManagerImplementation.stepped node rt.ctx)

def msgRes (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    LogManagerImplementation.Node × TxBuf :=
  let nodeM := preM codec node rt
  let r0 := LogManagerImplementation.answer codec nodeM rt (now node rt)
  let r1 := LogManagerImplementation.answerStaleVote codec r0.1 rt r0.2
    (now node rt)
  let env0 := LogManagerImplementation.fetchFromVoter codec
    { node with awake := true } rt r1.2
  let r6 := LogManagerImplementation.snapshot codec
    { r1.1 with ledger := stepLedger node rt.ctx } rt env0 node.ledger
  (LogManagerImplementation.stabilize codec rt.sys.verify rt.sys.hash r6.1
      (rt.ctx.stable), r6.2)

def hh (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    LogManagerImplementation.Node × TxBuf :=
  LogManagerImplementation.handleHelper codec node rt

theorem hh_msg (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (h : match rt.evt with | .timeout _ => False | _ => True) :
    hh codec node rt = msgArm codec node rt := by
  rcases rt with ⟨sys, env, ctx, _ | _ | _⟩ <;> first | rfl | exact absurd h id

theorem msgArm_res (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    msgArm codec node rt = msgRes codec node rt := by
  rfl

theorem stages_params (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    (preM codec node rt).params = node.params ∧
    (preK codec node rt).params = node.params ∧
    (pre4 codec node rt).params = node.params ∧
    (postOf codec node rt).params = node.params ∧
    (postOf codec node rt).awake = true := by
  have hA := mc_preM_af codec node rt
  simp only [mcF, Prod.mk.injEq] at hA
  have hK := (keep_fields codec (preM codec node rt) rt.ctx rt.evt).1
  have kK := (pre4_keep codec node rt).2
  have e2 := congrArg LogManagerImplementation.Node.params hK
  have e3 := congrArg LogManagerImplementation.Node.params kK
  have h4 := pre4_fields codec node rt
  have hs := stabilize_fields codec rt.sys.verify rt.sys.hash (snapOut codec node rt)
    (rt.ctx.stable)
  have hsn : (snapOut codec node rt).params = node.params ∧
      (snapOut codec node rt).awake = true := by
    unfold snapOut snapIn
    dsimp only
    split
    · exact ⟨h4.1, h4.2.2.2.2.2⟩
    · exact ⟨h4.1, h4.2.2.2.2.2⟩
  refine ⟨hA.1, e3.trans (e2.trans hA.1), h4.1, ?_, ?_⟩
  · unfold postOf; rw [hs.1, hsn.1]
  · unfold postOf; rw [hs.2.2.1, hsn.2]

theorem postOf_time (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    (postOf codec node rt).time = node.time ∧
      (postOf codec node rt).sent = node.sent := by
  have h4 := pre4_time codec node rt
  have hsn : (snapOut codec node rt).time = node.time ∧
      (snapOut codec node rt).sent = node.sent := by
    unfold snapOut snapIn
    dsimp only
    split
    · exact h4
    · exact h4
  unfold postOf LogManagerImplementation.stabilize
  split
  · split
    · exact hsn
    · exact hsn
  · exact hsn

theorem voterFetchTxs_awake
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (a : Bool) :
    voterFetchTxs codec { node with awake := a } rt =
      voterFetchTxs codec node rt := rfl

theorem handle_other (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (h1 : match rt.evt with | .timeout _ => False | _ => True)
    {ρ : NodeID → Option NodeID} (h2 : NetSys ρ rt.sys) :
    let post := postOf codec node rt
    let res := hh codec node rt
    res.1 = post ∧
    res.2 = rt.env ∪ routed ρ (otherTxs codec node rt ∪
      castTxs codec rt.sys.hash node rt.ctx) := by
  intro post res
  have hH : res = msgRes codec node rt :=
      (hh_msg codec node rt h1).trans (msgArm_res codec node rt)
  have hA := (answer_spec codec (preM codec node rt) rt (now node rt) h2).1
  have hS := answerStaleVote_spec codec (preK codec node rt) rt
    (LogManagerImplementation.answer codec (preM codec node rt) rt
        (now node rt)).2 (now node rt) h2
  have hr1 : (LogManagerImplementation.answerStaleVote codec
      (LogManagerImplementation.answer codec (preM codec node rt) rt
          (now node rt)).1 rt
      (LogManagerImplementation.answer codec (preM codec node rt) rt
          (now node rt)).2
      (now node rt)).1 = pre4 codec node rt := hS.2.2.1
  have he1 : (LogManagerImplementation.answerStaleVote codec
      (LogManagerImplementation.answer codec (preM codec node rt) rt
          (now node rt)).1 rt
      (LogManagerImplementation.answer codec (preM codec node rt) rt
          (now node rt)).2
      (now node rt)).2 =
      rt.env ∪ routed ρ (answerTxs codec (preM codec node rt) rt.ctx rt.evt
        (now node rt)) ∪
        routed ρ (staleTxs codec (preK codec node rt) rt (now node rt)) := by
    rw [← hA]; exact hS.1
  have hE0 : LogManagerImplementation.fetchFromVoter codec
        { node with awake := true } rt
        (rt.env ∪ routed ρ (answerTxs codec (preM codec node rt) rt.ctx
          rt.evt (now node rt)) ∪
          routed ρ (staleTxs codec (preK codec node rt) rt (now node rt))) =
      rt.env ∪ routed ρ (otherTxs codec node rt) := by
    rw [fetchFromVoter_spec codec _ rt _ h2, voterFetchTxs_awake]
    unfold otherTxs
    simp only [routed_union, Finset.union_assoc]
  rw [hH]
  unfold msgRes
  dsimp only
  rw [hr1, he1, hE0]
  erw [mc_snapOut codec node rt _ h2]
  refine ⟨rfl, ?_⟩
  simp only [routed_union, Finset.union_assoc]

def Idle (node : LogManagerImplementation.Node)
    (ctx : LogManagerAPI.Context) : Prop :=
  (!node.awake || LogManagerImplementation.idle node (ctx.holding ())
    (ctx.peerInitial ()) (ctx.behind)) = true

theorem interp_init (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) :
    ({ node with sdigs := Dafny.Map.empty } =
        LogManagerImplementation.init node.params ↔
      interpretNodeHelper crypto codec node = AbstractLogManager.initNode) := by
  constructor
  · intro he
    have hi : interpretNodeHelper crypto codec node = interpretNodeHelper crypto
        codec { node with sdigs := Dafny.Map.empty } := rfl
    rw [hi, he]
    simp [interpretNodeHelper, LogManagerImplementation.init,
      AbstractLogManager.initNode]
    apply Dafny.Map.ext
    intro k
    simp [Dafny.Map.get?_mapValues, Dafny.Map.empty]
  · intro he
    simp only [interpretNodeHelper, AbstractLogManager.initNode,
      AbstractLogManager.Node.mk.injEq] at he
    obtain ⟨hf, hl, hsc, hss, hsn, hck, han, haw, htm, hse⟩ := he
    have hc : node.ckvotes = Dafny.Map.empty := by
      apply Dafny.Map.ext
      intro k
      have := congrArg (fun m => Dafny.Map.get? m k) hck
      simp only [Dafny.Map.get?_mapValues] at this
      cases hk : node.ckvotes.get? k with
      | none => simp [Dafny.Map.empty]
      | some v => rw [hk] at this; simp [Dafny.Map.empty] at this
    rcases node with ⟨p, fe, ld, sc, ss, sn, sd, ck, an, aw, tm, se⟩
    simp only at *
    subst_vars
    rfl

theorem initLike_iff (node : LogManagerImplementation.Node) :
    LogManagerImplementation.initLike node = true ↔
      ({ node with awake := false, sdigs := Dafny.Map.empty, time := 0, sent := 0 } :
          LogManagerImplementation.Node) =
        LogManagerImplementation.init node.params := by
  constructor
  · intro hl
    simp only [LogManagerImplementation.initLike,
      LogManagerImplementation.init,
      Bool.and_eq_true, beq_iff_eq, and_assoc] at hl
    obtain ⟨hfe, hld, hsc, hss, hsn, hck, han⟩ := hl
    rcases node with ⟨p, fe, ld, sc, ss, sn, sd, ck, an, aw, tm, se⟩
    simp only at *
    subst_vars
    rfl
  · intro he
    have h1 : LogManagerImplementation.initLike
        ({ node with awake := false, sdigs := Dafny.Map.empty, time := 0, sent := 0 } :
          LogManagerImplementation.Node) =
        LogManagerImplementation.initLike node := rfl
    rw [← h1, he]
    simp [LogManagerImplementation.initLike, LogManagerImplementation.init]

theorem initial_iff (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) :
    AbstractLogManager.Initial (interpretNodeHelper crypto codec node) ↔
      LogManagerImplementation.initLike node = true := by
  rw [initLike_iff]
  have h := interp_init (crypto := crypto) codec
    { node with awake := false, time := 0, sent := 0 }
  exact h.symm

def timeoutEnv (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (t : Time) : TxBuf :=
  let due := LogManagerImplementation.dueAt node t
  let env3 :=
      if due && (rt.ctx.behind || rt.ctx.holding ()) then
      LogManagerImplementation.sendFetch codec node rt.sys rt.env
        (rt.ctx.base)
    else rt.env
  let env4 :=
      if due && decide (rt.ctx.wm () > node.ledger.low) then
      LogManagerImplementation.sendNudge codec node rt.sys env3 (rt.ctx.wm ())
        (rt.ctx.wmCert ())
    else env3
  if due then LogManagerImplementation.retransmitVotes codec node rt.sys env4
      node.ledger.exec else env4

def tickNode (node : LogManagerImplementation.Node) (t : Time) :
    LogManagerImplementation.Node :=
  { node with
    time := if t > node.time then t else node.time,
    sent := if LogManagerImplementation.dueAt node t = true then
      (if t > node.time then t else node.time) else node.sent }

theorem handle_timeout_raw
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    {t : Time} (h : rt.evt = .timeout t) :
    let res := hh codec node rt
    if Idle node rt.ctx then
      res = (node, rt.env)
    else
      res = (tickNode node t, timeoutEnv codec node rt t) := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at h
  subst h
  dsimp only
  unfold hh LogManagerImplementation.handleHelper
  dsimp only
  by_cases hi : Idle node ctx
  · have hi' : (!node.awake || LogManagerImplementation.idle node
        (ctx.holding ()) (ctx.peerInitial ()) (ctx.behind)) = true := hi
    simp only [hi, hi', ↓reduceIte]
  · have hi' : ¬ (!node.awake || LogManagerImplementation.idle node
        (ctx.holding ()) (ctx.peerInitial ()) (ctx.behind)) = true := hi
    simp only [hi, hi', ↓reduceIte, Bool.false_eq_true]
    rfl

theorem timeoutEnv_spec (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (t : Time) {ρ : NodeID → Option NodeID}
    (h : NetSys ρ rt.sys) :
    timeoutEnv codec node rt t =
      rt.env ∪ routed ρ
        (timeoutTxs codec rt.sys.hash rt.sys.verify node rt.ctx t) := by
  unfold timeoutEnv timeoutTxs
  dsimp only
  by_cases hw : node.ledger.low < rt.ctx.wm ()
  · have hw' : decide (rt.ctx.wm () > node.ledger.low) = true := decide_eq_true hw
    cases hd : LogManagerImplementation.dueAt node t <;>
      cases hb : rt.ctx.behind <;>
      cases hh : rt.ctx.holding () <;>
      simp only [hw, hw', Bool.false_and, Bool.true_and, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
        Bool.false_eq_true, true_and, false_and, or_true, or_false,
        ↓reduceIte, Finset.empty_union, Finset.union_empty, routed_empty,
        retransmitVotes_spec _ _ _ _ _ h, fetch_spec _ _ _ _ _ h,
        sendNudge_spec _ _ _ _ _ _ h, routed_union, Finset.union_assoc]
  · have hw' : decide (rt.ctx.wm () > node.ledger.low) = false := decide_eq_false hw
    cases hd : LogManagerImplementation.dueAt node t <;>
      cases hb : rt.ctx.behind <;>
      cases hh : rt.ctx.holding () <;>
      simp only [hw, hw', Bool.false_and, Bool.true_and, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
        Bool.false_eq_true, true_and, false_and, and_false, or_true, or_false,
        ↓reduceIte, Finset.empty_union, Finset.union_empty, routed_empty,
        retransmitVotes_spec _ _ _ _ _ h, fetch_spec _ _ _ _ _ h, routed_union,
        Finset.union_assoc]

theorem handle_timeout (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    {t : Time} (h1 : rt.evt = .timeout t)
    {ρ : NodeID → Option NodeID} (h2 : NetSys ρ rt.sys) :
    let res := hh codec node rt
    if Idle node rt.ctx then
      res = (node, rt.env)
    else
      res = (tickNode node t, rt.env ∪ routed ρ
        (timeoutTxs codec rt.sys.hash rt.sys.verify node rt.ctx t)) := by
  have hr := handle_timeout_raw codec node rt h1
  intro res
  split
  next hi => simpa only [hi, ↓reduceIte] using hr
  next hi =>
    simp only [hi, ↓reduceIte] at hr
    rw [← timeoutEnv_spec codec node rt t h2]
    exact hr

theorem otherTxs_below (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    DestsBelow node.params.size (otherTxs codec node rt) := by
  obtain ⟨hM, hK, -, -⟩ := stages_params codec node rt
  unfold otherTxs
  refine destsBelow_union (destsBelow_union ?_ ?_)
    (voterFetchTxs_below codec node rt)
  · have := answerTxs_below codec (preM codec node rt) rt.ctx rt.evt
      (now node rt)
    rwa [hM] at this
  · have := staleTxs_below codec (preK codec node rt) rt (now node rt)
    rwa [hK] at this

theorem castTxs_below (codec : Codec.Bytes LogManagerImplementation.Message)
    (hash : Runtime.Hasher)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context) :
    DestsBelow node.params.size (castTxs codec hash node ctx) := by
  unfold castTxs
  exact destsBelow_ite _ (fun _ => voteTxs_below codec _ _ _ _)
    (fun _ => destsBelow_empty _)

theorem msgTxs_below (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    DestsBelow node.params.size (otherTxs codec node rt ∪
      castTxs codec rt.sys.hash node rt.ctx) :=
  destsBelow_union
    (otherTxs_below codec node rt) (castTxs_below codec rt.sys.hash node rt.ctx)

theorem handle_timeout_below
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    {t : Time} (h1 : rt.evt = .timeout t) {n : Nat}
    (h2 : NetSys (below n) rt.sys) (hn : node.params.size = n) :
    let res := hh codec node rt
    if Idle node rt.ctx then
      res = (node, rt.env)
    else
      res = (tickNode node t,
        rt.env ∪ timeoutTxs codec rt.sys.hash rt.sys.verify node rt.ctx t) := by
  subst hn
  have h := handle_timeout codec node rt h1 h2
  simp only [routed_timeoutTxs] at h
  exact h

theorem handle_other_below
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (h1 : match rt.evt with | .timeout _ => False | _ => True) {n : Nat}
    (h2 : NetSys (below n) rt.sys) (hn : node.params.size = n) :
    let post := postOf codec node rt
    let res := hh codec node rt
    res.1 = post ∧
    res.2 = rt.env ∪ otherTxs codec node rt ∪
      castTxs codec rt.sys.hash node rt.ctx := by
  subst hn
  have h := handle_other codec node rt h1 h2
  have hb := msgTxs_below codec node rt
  dsimp only at h hb ⊢
  rw [routed_below _ _ hb] at h
  simp only [Finset.union_assoc] at h ⊢
  exact h

end LogManagerRemoveNetwork
