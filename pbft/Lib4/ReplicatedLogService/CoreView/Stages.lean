import Lib4.ReplicatedLogService.CoreView.Node
import Lib4.Core.Window.LeafParts

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace CoreView

variable {Private Nonce : Type}

theorem stages_interrupt (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC)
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
    let t1 := tr1Of codec dest (ctxFn codec .interrupt q cctx) .interrupt abs.first
    let t2 := tr2Of codec dest (ctxFn codec .interrupt q cctx) .interrupt abs.second
    let mtr := atrOf crypto codec st { base := .local_ dest cctx .interrupt, abs := abs } (some q)
    let p1 := pc.first (AbstractProtocol2Sum.codec1 codec)
    let p2 := pc.second (AbstractProtocol2Sum.codec2 codec)
    let s1 := AbstractProtocol2Sum.state1 st
    let s2 := AbstractProtocol2Sum.state2 st
    let mn := mk n.first n.second
    CoreStep.mcNow (astOf codec st) mtr mn = LeafStep.crNow s2 t2 n.second ∧
    LeafStep.lmNow s1 t1 n.first = LeafStep.crNow s2 t2 n.second ∧
    CoreStep.mcNode2 (astOf codec st) mtr mn =
      mk (LeafStep.lmNode2 t1 n.first) (LeafStep.crNode2 s2 t2 n.second) ∧
    CoreStep.mcNode3 (apcall pc codec) crypto (astOf codec st) mtr mn =
      mk (LeafStep.lmNode3 p1 crypto s1 t1 n.first)
        (LeafStep.crNode3 p2 crypto s2 t2 n.second) ∧
    CoreStep.mcNode4 (apcall pc codec) crypto (astOf codec st) mtr mn =
      mk (LeafStep.lmNode3 p1 crypto s1 t1 n.first)
        (LeafStep.crNode4 p2 crypto s2 t2 n.second) ∧
    CoreStep.mcNode5 (apcall pc codec) crypto (astOf codec st) mtr mn =
      mk (LeafStep.lmNode5 p1 crypto s1 t1 n.first)
        (AbstractCoreReq.raise (LeafStep.crNode4 p2 crypto s2 t2 n.second)
          (cctx.certified)) ∧
    CoreStep.mcAnswered (apcall pc codec) crypto (astOf codec st) mtr mn =
      LeafStep.lmAnswered p1 crypto s1 t1 n.first := by
  intro t1 t2 mtr p1 p2 s1 s2 mn
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [LeafStep.lmNow, LeafStep.crNow, t1, t2, AbstractProtocol2Sum.lockstep1,
      AbstractProtocol2Sum.lockstep2]
    rw [hts, stepNow_lm st dest n.second hclk]
  all_goals
    simp only [CoreStep.mcNode5, CoreStep.mcNode4, CoreStep.mcNode3, CoreStep.mcNode2,
      CoreStep.mcAnswered, CoreStep.mcNow, LeafStep.lmNode5, LeafStep.lmNode3,
      LeafStep.lmNode2, LeafStep.lmAnswered, LeafStep.lmNow, LeafStep.crNode4,
      LeafStep.crNode3, LeafStep.crNode2, LeafStep.crNow, t1, t2, mtr, mn, p1, p2, s1, s2,
      AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2]
  · rw [adopt_mk, store_mk, release_mk, ctx_decided]
    cases cctx.decided <;> simp only <;> (try rw [unflight_mk]) <;> rfl
  · rw [adopt_mk, store_mk, release_mk, ctx_decided]
    cases cctx.decided <;> simp only [Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, ↓reduceIte, Option.get!_some] <;> (try rw [unflight_mk]) <;> rw [admit_mk] <;> rfl
  · rw [adopt_mk, store_mk, release_mk, ctx_decided]
    cases cctx.decided <;> simp only [Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, ↓reduceIte, Option.get!_some] <;> (try rw [unflight_mk]) <;>
      rw [admit_mk, mark_mk, track_mk] <;> rfl
  · rw [state1_params st hpar, adopt_mk, store_mk, release_mk, ctx_decided]
    cases cctx.decided <;> simp only [Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, ↓reduceIte, Option.get!_some] <;> (try rw [unflight_mk]) <;>
      rw [admit_mk, mark_mk, track_mk, raise_mk, with_ledger_mk] <;> rfl
  · rw [answered_mk (lp := p1) (hf := rfl) (hck := rfl), state1_params st hpar,
      hts, stepNow_lm st dest n.second hclk]
    rfl

theorem stages_message (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC)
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
    let t1 := tr1Of codec dest (ctxFn codec evt q cctx) l abs.first
    let t2 := tr2Of codec dest (ctxFn codec evt q cctx) l abs.second
    let mtr := atrOf crypto codec st { base := .local_ dest cctx l, abs := abs } (some q)
    let p1 := pc.first (AbstractProtocol2Sum.codec1 codec)
    let p2 := pc.second (AbstractProtocol2Sum.codec2 codec)
    let s1 := AbstractProtocol2Sum.state1 st
    let s2 := AbstractProtocol2Sum.state2 st
    let mn := mk n.first n.second
    CoreStep.mcNow (astOf codec st) mtr mn = LeafStep.crNow s2 t2 n.second ∧
    LeafStep.lmNow s1 t1 n.first = LeafStep.crNow s2 t2 n.second ∧
    CoreStep.mcNode2 (astOf codec st) mtr mn =
      mk (LeafStep.lmNode2 t1 n.first) (LeafStep.crNode2 s2 t2 n.second) ∧
    CoreStep.mcNode3 (apcall pc codec) crypto (astOf codec st) mtr mn =
      mk (LeafStep.lmNode3 p1 crypto s1 t1 n.first)
        (LeafStep.crNode3 p2 crypto s2 t2 n.second) ∧
    CoreStep.mcNode4 (apcall pc codec) crypto (astOf codec st) mtr mn =
      mk (LeafStep.lmNode3 p1 crypto s1 t1 n.first)
        (LeafStep.crNode4 p2 crypto s2 t2 n.second) ∧
    CoreStep.mcNode5 (apcall pc codec) crypto (astOf codec st) mtr mn =
      mk (LeafStep.lmNode5 p1 crypto s1 t1 n.first)
        (AbstractCoreReq.raise (LeafStep.crNode4 p2 crypto s2 t2 n.second)
          (cctx.certified)) ∧
    CoreStep.mcAnswered (apcall pc codec) crypto (astOf codec st) mtr mn =
      LeafStep.lmAnswered p1 crypto s1 t1 n.first := by
  intro evt l t1 t2 mtr p1 p2 s1 s2 mn
  have hl1 : (AbstractProtocol2Sum.state1 st).nodes.length =
      (astOf codec st).nodes.length := by
    rw [state1_nodes_length, astOf_nodes_length]
  rcases hd : codec.dec msg with _ | (m | m)
  ·
    have hn1 : ∀ m, codec.dec msg ≠ some (.first m) := by intro m h; rw [hd] at h; cases h
    have hn2 : ∀ m, codec.dec msg ≠ some (.second m) := by intro m h; rw [hd] at h; cases h
    obtain ⟨hf, hv⟩ := lm_none _ hl hn1
    obtain ⟨hr, he⟩ := cr_none _ hc hn2
    have hr' : (apcall pc codec).relay msg = none := hr
    have he' : (apcall pc codec).epochcert msg = none := he
    have hf' : (apcall pc codec).fetch msg = none := hf
    have hv' : ∀ sigs, (apcall pc codec).ckvote (astOf codec st).extra.priv msg sigs = none :=
      hv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [CoreStep.mcNow, LeafStep.crNow, t2, mtr, l, AbstractProtocol2Sum.lockstep2, hd]
      rfl
    · simp only [LeafStep.lmNow, LeafStep.crNow, t1, t2, l, AbstractProtocol2Sum.lockstep1,
        AbstractProtocol2Sum.lockstep2, hd]
      rw [hts, stepNow_lm st dest n.second hclk]
    all_goals
      simp only [CoreStep.mcNode5, CoreStep.mcNode4, CoreStep.mcNode3, CoreStep.mcNode2,
        CoreStep.mcAnswered, CoreStep.mcNow, LeafStep.lmNode5, LeafStep.lmNode3,
        LeafStep.lmNode2, LeafStep.lmAnswered, LeafStep.lmNow, LeafStep.crNode4,
        LeafStep.crNode3, LeafStep.crNode2, LeafStep.crNow, t1, t2, mtr, mn, p1, p2, s1, s2,
        evt, l, AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2, hd,
        EnumeratedNetwork.transitionEvent, AbstractCore.offered, hr']
    · rw [adopt_mk, store_mk, release_mk, ctx_decided]
      cases cctx.decided <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, Option.get!_some] <;> (try rw [unflight_mk]) <;> rfl
    · rw [adopt_mk, store_mk, release_mk, ctx_decided]
      cases cctx.decided <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, Option.get!_some] <;> (try rw [unflight_mk]) <;>
        rw [admit_mk, learn_none (h := he'), keepAnswer_none (h := hf'), count_none (h := hv' _)]
        <;> rfl
    · rw [adopt_mk, store_mk, release_mk, ctx_decided]
      cases cctx.decided <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, Option.get!_some] <;> (try rw [unflight_mk]) <;>
        rw [admit_mk, learn_none (h := he'), keepAnswer_none (h := hf'), count_none (h := hv' _),
          mark_mk, track_mk] <;> rfl
    · rw [state1_params st hpar, adopt_mk, store_mk, release_mk, ctx_decided]
      cases cctx.decided <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, Option.get!_some] <;> (try rw [unflight_mk]) <;>
        rw [admit_mk, learn_none (h := he'), keepAnswer_none (h := hf'), count_none (h := hv' _),
          mark_mk, track_mk, raise_mk, with_ledger_mk] <;> rfl
    · rw [answered_none (hf := hf') (hv := hv' _), state1_params st hpar]
      rfl
  ·
    have hn2 : ∀ m', codec.dec msg ≠ some (.second m') := by
      intro m' h; rw [hd] at h; cases h
    obtain ⟨hr, he⟩ := cr_none _ hc hn2
    have hr' : (apcall pc codec).relay msg = none := hr
    have he' : (apcall pc codec).epochcert msg = none := he
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [CoreStep.mcNow, LeafStep.crNow, t2, mtr, l, AbstractProtocol2Sum.lockstep2, hd]
      rfl
    · simp only [LeafStep.lmNow, LeafStep.crNow, t1, t2, l, AbstractProtocol2Sum.lockstep1,
        AbstractProtocol2Sum.lockstep2, hd]
      rw [hts, stepNow_lm st dest n.second hclk]
    all_goals
      simp only [CoreStep.mcNode5, CoreStep.mcNode4, CoreStep.mcNode3, CoreStep.mcNode2,
        CoreStep.mcAnswered, CoreStep.mcNow, LeafStep.lmNode5, LeafStep.lmNode3,
        LeafStep.lmNode2, LeafStep.lmAnswered, LeafStep.lmNow, LeafStep.crNode4,
        LeafStep.crNode3, LeafStep.crNode2, LeafStep.crNow, t1, t2, mtr, mn, p1, p2, s1, s2,
        evt, l, tr1Of, AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2, hd,
        EnumeratedNetwork.transitionEvent, AbstractCore.offered, hr']
    · rw [adopt_mk, store_mk, release_mk, ctx_decided]
      cases cctx.decided <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, Option.get!_some] <;> (try rw [unflight_mk]) <;> rfl
    · rw [adopt_mk, store_mk, release_mk, ctx_decided]
      cases cctx.decided <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, Option.get!_some] <;> (try rw [unflight_mk]) <;>
        rw [admit_mk, learn_none (h := he'), hl1, keepAnswer_mk (lp := p1) (hf := rfl)
          (tr1 := lmTr dest (ctxFn codec evt q cctx).first l abs.first)
          (hb := rfl) (hb1 := rfl) (hd := rfl), count_mk (lp := p1) (hck := rfl)] <;> (try rw [state1_params st hpar]) <;> rfl
    · rw [adopt_mk, store_mk, release_mk, ctx_decided]
      cases cctx.decided <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, Option.get!_some] <;> (try rw [unflight_mk]) <;>
        rw [admit_mk, learn_none (h := he'), hl1, keepAnswer_mk (lp := p1) (hf := rfl)
          (tr1 := lmTr dest (ctxFn codec evt q cctx).first l abs.first)
          (hb := rfl) (hb1 := rfl) (hd := rfl), count_mk (lp := p1) (hck := rfl), mark_mk, track_mk] <;> (try rw [state1_params st hpar]) <;> rfl
    · rw [state1_params st hpar, adopt_mk, store_mk, release_mk, ctx_decided]
      cases cctx.decided <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, Option.get!_some] <;> (try rw [unflight_mk]) <;>
        rw [admit_mk, learn_none (h := he'), hl1, keepAnswer_mk (lp := p1) (hf := rfl)
          (tr1 := lmTr dest (ctxFn codec evt q cctx).first l abs.first)
          (hb := rfl) (hb1 := rfl) (hd := rfl), count_mk (lp := p1) (hck := rfl), mark_mk, track_mk, raise_mk, with_ledger_mk] <;> rfl
    · rw [answered_mk (lp := p1) (hf := rfl) (hck := rfl), hl1, state1_params st hpar,
        hts, stepNow_lm st dest n.second hclk]
      rfl
  ·
    have hn1 : ∀ m', codec.dec msg ≠ some (.first m') := by
      intro m' h; rw [hd] at h; cases h
    obtain ⟨hf, hv⟩ := lm_none _ hl hn1
    have hf' : (apcall pc codec).fetch msg = none := hf
    have hv' : ∀ sigs, (apcall pc codec).ckvote (astOf codec st).extra.priv msg sigs = none :=
      hv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [CoreStep.mcNow, LeafStep.crNow, t2, mtr, l, AbstractProtocol2Sum.lockstep2, hd]
      rfl
    · simp only [LeafStep.lmNow, LeafStep.crNow, t1, t2, l, AbstractProtocol2Sum.lockstep1,
        AbstractProtocol2Sum.lockstep2, hd]
      rw [hts, stepNow_lm st dest n.second hclk]
    all_goals
      simp only [CoreStep.mcNode5, CoreStep.mcNode4, CoreStep.mcNode3, CoreStep.mcNode2,
        CoreStep.mcAnswered, CoreStep.mcNow, LeafStep.lmNode5, LeafStep.lmNode3,
        LeafStep.lmNode2, LeafStep.lmAnswered, LeafStep.lmNow, LeafStep.crNode4,
        LeafStep.crNode3, LeafStep.crNode2, LeafStep.crNow, t1, t2, mtr, mn, p1, p2, s1, s2,
        evt, l, tr2Of, AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2, hd,
        EnumeratedNetwork.transitionEvent, AbstractCore.offered]
    · rw [adopt_mk, store_mk, release_mk, ctx_decided]
      cases cctx.decided <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, Option.get!_some] <;> (try rw [unflight_mk]) <;> rfl
    · rw [adopt_mk, store_mk, release_mk, ctx_decided]
      cases cctx.decided <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, Option.get!_some] <;> (try rw [unflight_mk]) <;>
        rw [admit_mk, learn_mk (cp := p2) (he := rfl)
          (tr2 := crTr dest (ctxFn codec evt q cctx).second l abs.second)
          (hb := rfl) (hb2 := rfl) (hc := rfl), keepAnswer_none (h := hf'), count_none (h := hv' _)] <;> rfl
    · rw [adopt_mk, store_mk, release_mk, ctx_decided]
      cases cctx.decided <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, Option.get!_some] <;> (try rw [unflight_mk]) <;>
        rw [admit_mk, learn_mk (cp := p2) (he := rfl)
          (tr2 := crTr dest (ctxFn codec evt q cctx).second l abs.second)
          (hb := rfl) (hb2 := rfl) (hc := rfl), keepAnswer_none (h := hf'), count_none (h := hv' _), mark_mk, track_mk] <;> rfl
    · rw [state1_params st hpar, adopt_mk, store_mk, release_mk, ctx_decided]
      cases cctx.decided <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, Option.get!_some] <;> (try rw [unflight_mk]) <;>
        rw [admit_mk, learn_mk (cp := p2) (he := rfl)
          (tr2 := crTr dest (ctxFn codec evt q cctx).second l abs.second)
          (hb := rfl) (hb2 := rfl) (hc := rfl), keepAnswer_none (h := hf'), count_none (h := hv' _), mark_mk, track_mk, raise_mk, with_ledger_mk] <;> rfl
    · rw [answered_none (hf := hf') (hv := hv' _), state1_params st hpar]
      rfl

end CoreView
