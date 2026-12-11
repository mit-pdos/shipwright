import Lib4.ReplicatedLogService.CoreView.Defs
import Lib4.ReplicatedLogService.Defs

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open Classical
set_option linter.deprecated false

namespace CoreView

variable {Private Nonce : Type}

@[simp] theorem mk_arrivals (lm : LMNode) (cr : CRNode) : (mk lm cr).arrivals = cr.arrivals := rfl
@[simp] theorem mk_ckvotes (lm : LMNode) (cr : CRNode) : (mk lm cr).ckvotes = lm.ckvotes := rfl

theorem releaseKey_mk (lm : LMNode) (cr : CRNode) (key : CoreAPI.Key) :
    AbstractCore.releaseKey (mk lm cr) key =
      mk lm (AbstractCoreReq.releaseKey cr key) := by
  unfold AbstractCore.releaseKey AbstractCoreReq.releaseKey
  by_cases h : key ∈ cr.held
  · rw [if_pos (show key ∈ (mk lm cr).held from h), if_pos h]; rfl
  · rw [if_neg (show key ∉ (mk lm cr).held from h), if_neg h]

theorem release_mk (keys : List CoreAPI.Key) :
    ∀ (lm : LMNode) (cr : CRNode),
    AbstractCore.release (mk lm cr) keys = mk lm (AbstractCoreReq.release cr keys) := by
  induction h : keys.length generalizing keys with
  | zero =>
    intro lm cr
    rw [AbstractCore.release, AbstractCoreReq.release]
    simp [h]
  | succ n ih =>
    intro lm cr
    rw [AbstractCore.release, AbstractCoreReq.release]
    simp only [h, Nat.add_one_ne_zero, ↓reduceDIte]
    rw [releaseKey_mk]
    exact ih _ (by simp [h]) _ _

theorem unflight_mk (lm : LMNode) (cr : CRNode) (slot : SeqNum)
    (keys : List CoreAPI.Key) :
    AbstractCore.unflight (mk lm cr) slot keys =
      mk lm (AbstractCoreReq.unflight cr slot keys) := rfl

def markCR (cr : CRNode) (slot : SeqNum) : CRNode :=
  { cr with proposed := cr.proposed ∪ {slot},
            slots := if slot + 1 > cr.slots then slot + 1 else cr.slots }

theorem mark_mk (marks : List (SeqNum × Option CoreAPI.Key)) :
    ∀ (lm : LMNode) (cr : CRNode),
    AbstractCore.mark (mk lm cr) marks = mk lm (AbstractCoreReq.mark cr marks) := by
  induction h : marks.length generalizing marks with
  | zero =>
    intro lm cr
    rw [AbstractCore.mark, AbstractCoreReq.mark]
    simp [h]
  | succ n ih =>
    intro lm cr
    rw [AbstractCore.mark, AbstractCoreReq.mark]
    simp only [h, Nat.add_one_ne_zero, ↓reduceDIte]
    have hl : (marks.drop 1).length = n := by simp [h]
    obtain ⟨slot, okey⟩ := marks[0]
    cases okey with
    | none =>
      exact ih (marks.drop 1) hl lm (markCR cr slot)
    | some k =>
      simp only
      by_cases hk : k ∈ cr.held
      · rw [if_pos (show k ∈ cr.held from hk)]
        rw [if_pos (show k ∈ (mk lm cr).held from hk)]
        exact ih (marks.drop 1) hl lm
          { markCR cr slot with inflight := cr.inflight.insert k slot }
      · rw [if_neg (show k ∉ cr.held from hk)]
        rw [if_neg (show k ∉ (mk lm cr).held from hk)]
        exact ih (marks.drop 1) hl lm (markCR cr slot)

theorem track_mk (lm : LMNode) (cr : CRNode) (entered : Option (SeqNum × Nat))
    (voting : Option Nat) :
    AbstractCore.track (mk lm cr) entered voting =
      mk lm (AbstractCoreReq.track cr entered voting) := by
  unfold AbstractCore.track AbstractCoreReq.track
  cases entered with
  | none =>
    cases voting with
    | none => rfl
    | some v =>
      simp only
      by_cases h : v > cr.top
      · rw [if_pos (show v > (mk lm cr).top from h), if_pos h]; rfl
      · rw [if_neg (show ¬ v > (mk lm cr).top from h), if_neg h]
  | some e =>
    cases voting with
    | none => rfl
    | some v =>
      simp only
      by_cases h : v > (if e.2 > cr.top then e.2 else cr.top)
      · rw [if_pos (show v > (if e.2 > (mk lm cr).top then e.2 else (mk lm cr).top)
          from h), if_pos h]; rfl
      · rw [if_neg (show ¬ v > (if e.2 > (mk lm cr).top then e.2 else (mk lm cr).top)
          from h), if_neg h]; rfl

theorem raise_mk (lm : LMNode) (cr : CRNode) (c : Option (SeqNum × Runtime.Message)) :
    AbstractCore.raise (mk lm cr) c = mk lm (AbstractCoreReq.raise cr c) := by
  unfold AbstractCore.raise AbstractCoreReq.raise
  rcases c with _ | ⟨k, cert⟩
  · rfl
  · dsimp only
    by_cases h : k > cr.wm
    · rw [ite_eq_left (show k > (mk lm cr).wm from h), ite_eq_left h]; rfl
    · rw [ite_eq_right (show ¬ k > (mk lm cr).wm from h), ite_eq_right h]

theorem adopt_mk (lm : LMNode) (cr : CRNode) (cert : Option (Nat × ViewProof))
    (now : Time) :
    AbstractCore.adopt (mk lm cr) cert now = mk lm (AbstractCoreReq.adopt cr cert now) := by
  unfold AbstractCore.adopt AbstractCoreReq.adopt
  cases cert with
  | none => rfl
  | some c =>
    simp only
    by_cases h : c.1 > cr.epoch
    · rw [if_pos (show c.1 > (mk lm cr).epoch from h), if_pos h]; rfl
    · rw [if_neg (show ¬ c.1 > (mk lm cr).epoch from h), if_neg h]

theorem AdmitOk_mk (params : AbstractCore.Parameters) (lm : LMNode) (cr : CRNode)
    (size : NodeID) (expected : CoreAPI.ExpectedQ) (wf : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) :
    AbstractCore.AdmitOk params (mk lm cr) size expected wf oc ↔
      AbstractCoreReq.AdmitOk params cr size expected wf oc := by
  cases oc <;> exact Iff.rfl

theorem admit_mk (params : AbstractCore.Parameters) (lm : LMNode) (cr : CRNode)
    (size : NodeID) (expected : CoreAPI.ExpectedQ) (wf : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) (now : Time) :
    AbstractCore.admit_ params (mk lm cr) size expected wf oc now =
      mk lm (AbstractCoreReq.admit_ params cr size expected wf oc now) := by
  unfold AbstractCore.admit_ AbstractCoreReq.admit_
  by_cases h : AbstractCoreReq.AdmitOk params cr size expected wf oc
  · rw [if_pos ((AdmitOk_mk ..).2 h), if_pos h]
    cases oc <;> rfl
  · rw [if_neg (fun h' => h ((AdmitOk_mk ..).1 h')), if_neg h]

theorem suspect_mk (lm : LMNode) (cr : CRNode) (params : AbstractCore.Parameters)
    (size : NodeID) (expected : CoreAPI.ExpectedQ) (time : Time) :
    AbstractCore.suspect (mk lm cr) params size expected time =
      mk lm (AbstractCoreReq.suspect cr params size expected time) := by
  unfold AbstractCore.suspect AbstractCoreReq.suspect
  have ho : AbstractCore.Overdue (mk lm cr) params size expected time ↔
      AbstractCoreReq.Overdue cr params size expected time := Iff.rfl
  by_cases h : AbstractCoreReq.Overdue cr params size expected time ∧
      cr.epoch + 1 > cr.suspected
  · rw [if_pos (show AbstractCore.Overdue (mk lm cr) params size expected time ∧
      (mk lm cr).epoch + 1 > (mk lm cr).suspected from ⟨ho.2 h.1, h.2⟩), if_pos h]
    rfl
  · rw [if_neg (fun h' => h ⟨ho.1 h'.1, h'.2⟩), if_neg h]

theorem staleKeys_eq (keys : List CoreAPI.Key) (l : ExecutionLedger.Ledger) :
    AbstractCore.staleKeys keys l =
      AbstractCoreReq.staleKeys keys (ExecutionLedger.expected l) := by
  induction h : keys.length generalizing keys with
  | zero =>
    rw [AbstractCore.staleKeys, AbstractCoreReq.staleKeys]
    simp [h]
  | succ n ih =>
    rw [AbstractCore.staleKeys, AbstractCoreReq.staleKeys]
    simp only [h, Nat.add_one_ne_zero, ↓reduceDIte]
    rw [ih _ (by simp [h])]

theorem store_mk (lm : LMNode) (cr : CRNode)
    (f : Option (SeqNum × Nat × ValueCertificate)) :
    AbstractCore.store (mk lm cr) f = mk (AbstractLogManager.store lm f) cr := by
  unfold AbstractCore.store AbstractLogManager.store
  cases f with
  | none => rfl
  | some f =>
    simp only
    by_cases h : f.1 ≥ lm.ledger.low ∧ f.1 ∉ lm.fetched
    · rw [if_pos (show f.1 ≥ (mk lm cr).ledger.low ∧ f.1 ∉ (mk lm cr).fetched from h),
        if_pos h]; rfl
    · rw [if_neg (show ¬ (f.1 ≥ (mk lm cr).ledger.low ∧ f.1 ∉ (mk lm cr).fetched)
        from h), if_neg h]

theorem countedVote_mk (pc : AbstractCore.PrivateCall Private)
    (lp : AbstractLogManager.PrivateCall Private) (hck : pc.ckvote = lp.ckvote)
    (priv : Private) (params : AbstractCore.Parameters) (size : NodeID)
    (lm : LMNode) (cr : CRNode) (evt : Event) :
    AbstractCore.countedVote pc priv params size (mk lm cr) evt =
      AbstractLogManager.countedVote lp priv params size lm evt := by
  unfold AbstractCore.countedVote AbstractLogManager.countedVote
  cases evt <;> simp only [hck]; rfl

theorem count_mk (pc : AbstractCore.PrivateCall Private)
    (lp : AbstractLogManager.PrivateCall Private) (hck : pc.ckvote = lp.ckvote)
    (priv : Private) (params : AbstractCore.Parameters) (size : NodeID)
    (lm : LMNode) (cr : CRNode) (evt : Event) :
    AbstractCore.count pc priv params size (mk lm cr) evt =
      mk (AbstractLogManager.count lp priv params size lm evt) cr := by
  unfold AbstractCore.count AbstractLogManager.count
  rw [countedVote_mk pc lp hck]
  cases AbstractLogManager.countedVote lp priv params size lm evt <;> rfl

theorem staleAsker_mk (pc : AbstractCore.PrivateCall Private)
    (lp : AbstractLogManager.PrivateCall Private) (hf : pc.fetch = lp.fetch)
    (hck : pc.ckvote = lp.ckvote) (priv : Private) (size : NodeID) (lm : LMNode)
    (cr : CRNode) (id : NodeID) (evt : Event) :
    AbstractCore.staleAsker pc priv size (mk lm cr) id evt =
      AbstractLogManager.staleAsker lp priv size lm id evt := by
  unfold AbstractCore.staleAsker AbstractLogManager.staleAsker
  cases evt <;> simp only [hf, hck]; rfl

theorem answered_mk (pc : AbstractCore.PrivateCall Private)
    (lp : AbstractLogManager.PrivateCall Private) (hf : pc.fetch = lp.fetch)
    (hck : pc.ckvote = lp.ckvote) (priv : Private) (params : AbstractCore.Parameters)
    (size : NodeID) (lm : LMNode) (cr : CRNode) (id : NodeID) (evt : Event)
    (now : Time) :
    AbstractCore.answered pc priv params size (mk lm cr) id evt now =
      AbstractLogManager.answered lp priv params size lm id evt now := by
  unfold AbstractCore.answered AbstractLogManager.answered
  rw [staleAsker_mk pc lp hf hck]
  rfl

theorem stabilize_mk (pc : AbstractCore.PrivateCall Private)
    (lp : AbstractLogManager.PrivateCall Private) (hck : pc.ckcheck = lp.ckcheck)
    (priv : Private) (lm : LMNode) (cr : CRNode)
    (stable : Option (SeqNum × Runtime.Message × Runtime.Message)) :
    AbstractCore.stabilize pc priv (mk lm cr) stable =
      mk (AbstractLogManager.stabilize lp priv lm stable)
        (AbstractCoreReq.install cr
          (AbstractLogManager.installedOver lp priv lm.ledger stable)) := by
  unfold AbstractCore.stabilize AbstractLogManager.stabilize
    AbstractLogManager.installedOver
  cases stable with
  | none => rfl
  | some sv =>
    simp only [hck]
    by_cases h : sv.1 > lm.ledger.low ∧ lp.ckcheck priv sv.1 sv.2.1 = some sv.2.2
    · rw [if_pos (show sv.1 > (mk lm cr).ledger.low ∧
          lp.ckcheck priv sv.1 sv.2.1 = some sv.2.2 from h), if_pos h, if_pos h]
      simp only [AbstractCoreReq.install]
      rw [staleKeys_eq]
      exact release_mk _
        { lm with
          fetched := lm.fetched.filter (fun n => decide (n ≥ sv.1)),
          ledger := ExecutionLedger.install lm.ledger sv.1
            (CheckpointCodec.decodeState sv.2.2).cnts,
          scert := sv.2.1, sstate := sv.2.2,
          snaps := lm.snaps.filter (fun n => decide (n > sv.1)),
          ckvotes := lm.ckvotes.filter (fun n => decide (n > sv.1)) }
        { cr with
          proposed := cr.proposed.filter (fun n => n ≥ sv.1),
          inflight := cr.inflight.filter (fun k => decide (cr.inflight.get! k ≥ sv.1)) }
    · rw [if_neg (show ¬ (sv.1 > (mk lm cr).ledger.low ∧
          lp.ckcheck priv sv.1 sv.2.1 = some sv.2.2) from h), if_neg h, if_neg h]
      rfl

theorem mk_eq_initNode (lm : LMNode) (cr : CRNode) :
    mk lm cr = AbstractCore.initNode ↔
      AbstractLogManager.Initial lm ∧ AbstractCoreReq.Initial cr := by
  obtain ⟨f, l, sc, ss, sn, ck, an, aw⟩ := lm
  obtain ⟨t, s, h, ar, inf, lo, al, si, pr, ep, ec, su, tp, sl, aw', wm, wc⟩ := cr
  simp only [mk, AbstractCore.initNode, AbstractLogManager.Initial,
    AbstractLogManager.initNode, AbstractCoreReq.Initial, AbstractCoreReq.initNode,
    AbstractCore.Node.mk.injEq, AbstractLogManager.Node.mk.injEq,
    AbstractCoreReq.Node.mk.injEq, and_true, true_and]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      h17, h18, h19, h20, h21, h22, h23⟩
    exact ⟨⟨h10, h16, h17, h18, h19, h20, h21⟩,
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15, h22, h23⟩⟩
  · rintro ⟨⟨h10, h16, h17, h18, h19, h20, h21⟩,
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15, h22, h23⟩⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      h17, h18, h19, h20, h21, h22, h23⟩

theorem Clocked_mk (lm : LMNode) (cr : CRNode) :
    AbstractCore.Clocked (mk lm cr) ↔ cr.held.size > 0 ∨ lm.snaps.size > 0 :=
  Iff.rfl

theorem snapshot_mk (params : AbstractCore.Parameters) (size : NodeID)
    (before : ExecutionLedger.Ledger) (lm : LMNode) (cr : CRNode)
    (tr : AbstractCore.Transition Private Nonce)
    (tr1 : AbstractLogManager.Transition Private Nonce) (d : NodeID)
    (cctx : CoreAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d cctx l) (d1 : NodeID)
    (c1 : LogManagerAPI.Context) (l1 : EnumeratedNetwork.LocalTransition Nonce)
    (hb1 : tr1.base = .local_ d1 c1 l1)
    (hs : c1.snapshot = cctx.snapshot) :
    AbstractCore.snapshot params size before (mk lm cr) tr =
      mk (AbstractLogManager.snapshot params size before lm tr1) cr := by
  unfold AbstractCore.snapshot AbstractLogManager.snapshot
  rw [hb, hb1]
  simp only
  by_cases h : ExecutionLedger.reaches before lm.ledger params.period = true ∧
      lm.ledger.exec > lm.ledger.low
  · rw [if_pos (show ExecutionLedger.reaches before (mk lm cr).ledger params.period = true ∧
      (mk lm cr).ledger.exec > (mk lm cr).ledger.low from h), if_pos h, hs]; rfl
  · rw [if_neg (show ¬ (ExecutionLedger.reaches before (mk lm cr).ledger params.period = true ∧
      (mk lm cr).ledger.exec > (mk lm cr).ledger.low) from h), if_neg h]

theorem snapshot_ledger (params : AbstractCore.Parameters) (size : NodeID)
    (before : ExecutionLedger.Ledger) (lm : LMNode)
    (tr : AbstractLogManager.Transition Private Nonce) :
    (AbstractLogManager.snapshot params size before lm tr).ledger = lm.ledger := by
  unfold AbstractLogManager.snapshot
  split
  · split <;> rfl
  · rfl

theorem keepAnswer_mk (pc : AbstractCore.PrivateCall Private)
    (lp : AbstractLogManager.PrivateCall Private) (hf : pc.fetch = lp.fetch)
    (lm : LMNode) (cr : CRNode) (size : NodeID)
    (tr : AbstractCore.Transition Private Nonce)
    (tr1 : AbstractLogManager.Transition Private Nonce) (d : NodeID)
    (cctx : CoreAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d cctx l) (d1 : NodeID)
    (c1 : LogManagerAPI.Context) (l1 : EnumeratedNetwork.LocalTransition Nonce)
    (hb1 : tr1.base = .local_ d1 c1 l1)
    (hd : c1.decisionOf = cctx.decisionOf) (evt : Event) :
    AbstractCore.keepAnswer pc (mk lm cr) size tr evt =
      mk (AbstractLogManager.keepAnswer lp lm size tr1 evt) cr := by
  unfold AbstractCore.keepAnswer AbstractLogManager.keepAnswer
  rw [hb, hb1]
  simp only [hf, hd]
  cases evt with
  | message msg sigs =>
    simp only
    cases lp.fetch msg with
    | none => rfl
    | some fv =>
      simp only
      by_cases h : fv.1 < size ∧ fv.2 ≥ lm.ledger.low ∧ fv.2 ∉ lm.fetched ∧
          (cctx.decisionOf fv.2).isSome = true
      · rw [if_pos (show fv.1 < size ∧ fv.2 ≥ (mk lm cr).ledger.low ∧
          fv.2 ∉ (mk lm cr).fetched ∧ (cctx.decisionOf fv.2).isSome = true from h),
          if_pos h]; rfl
      · rw [if_neg (show ¬ (fv.1 < size ∧ fv.2 ≥ (mk lm cr).ledger.low ∧
          fv.2 ∉ (mk lm cr).fetched ∧ (cctx.decisionOf fv.2).isSome = true) from h),
          if_neg h]
  | interrupt => rfl
  | timeout _ => rfl

theorem learn_mk (pc : AbstractCore.PrivateCall Private)
    (cp : AbstractCoreReq.PrivateCall) (he : pc.epochcert = cp.epochcert)
    (lm : LMNode) (cr : CRNode)
    (tr : AbstractCore.Transition Private Nonce)
    (tr2 : AbstractCoreReq.Transition Nonce) (d : NodeID)
    (cctx : CoreAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d cctx l) (d2 : NodeID)
    (c2 : CoreReqAPI.Context) (l2 : EnumeratedNetwork.LocalTransition Nonce)
    (hb2 : tr2.base = .local_ d2 c2 l2)
    (hc : c2.checkEpoch = cctx.checkEpoch) (evt : Event) (now : Time) :
    AbstractCore.learn pc (mk lm cr) tr evt now =
      mk lm (AbstractCoreReq.learn cp cr tr2 evt now) := by
  have hok : AbstractCore.LearnOk pc (mk lm cr) tr evt ↔
      AbstractCoreReq.LearnOk cp cr tr2 evt := by
    unfold AbstractCore.LearnOk AbstractCoreReq.LearnOk
    rw [hb, hb2]
    cases evt <;> simp only [he, hc]; exact Iff.rfl
  unfold AbstractCore.learn AbstractCoreReq.learn
  by_cases h : AbstractCoreReq.LearnOk cp cr tr2 evt
  · rw [if_pos (hok.2 h), if_pos h]
    cases evt with
    | message msg sigs => simp only [he]; exact adopt_mk _ _ _ _
    | interrupt => rfl
    | timeout _ => rfl
  · rw [if_neg (fun h' => h (hok.1 h')), if_neg h]

theorem learn_none (pc : AbstractCore.PrivateCall Private) (node : AbstractCore.Node)
    (tr : AbstractCore.Transition Private Nonce) (msg : Runtime.Message)
    (sigs : List Signature) (now : Time) (h : pc.epochcert msg = none) :
    AbstractCore.learn pc node tr (.message msg sigs) now = node := by
  unfold AbstractCore.learn AbstractCore.LearnOk
  rw [if_neg]
  split <;> simp [h]

theorem keepAnswer_none (pc : AbstractCore.PrivateCall Private)
    (node : AbstractCore.Node) (size : NodeID)
    (tr : AbstractCore.Transition Private Nonce) (msg : Runtime.Message)
    (sigs : List Signature) (h : pc.fetch msg = none) :
    AbstractCore.keepAnswer pc node size tr (.message msg sigs) = node := by
  unfold AbstractCore.keepAnswer
  split <;> simp [h]

theorem count_none (pc : AbstractCore.PrivateCall Private) (priv : Private)
    (params : AbstractCore.Parameters) (size : NodeID) (node : AbstractCore.Node)
    (msg : Runtime.Message) (sigs : List Signature)
    (h : pc.ckvote priv msg sigs = none) :
    AbstractCore.count pc priv params size node (.message msg sigs) = node := by
  unfold AbstractCore.count AbstractCore.countedVote
  simp [h]

theorem answered_none (pc : AbstractCore.PrivateCall Private) (priv : Private)
    (params : AbstractCore.Parameters) (size : NodeID) (node : AbstractCore.Node)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) (now : Time)
    (hf : pc.fetch msg = none) (hv : pc.ckvote priv msg sigs = none) :
    AbstractCore.answered pc priv params size node id (.message msg sigs) now =
      node.answered := by
  unfold AbstractCore.answered AbstractCore.staleAsker
  simp [hf, hv]

end CoreView
