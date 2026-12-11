import Lib4.ReplicatedLogService.CoreView.TransPieces

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical
set_option linter.deprecated false

namespace CoreView

variable {Private Nonce : Type}

section step

variable {pc : JoinProgram2Sum.X2 (LMPC Private) CRPC} {crypto : Cryptosystem Nonce}
  {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage} {st : JState Private} {dest : NodeID}
  {cctx : CoreAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
  {q : JoinProgram2Sum.X2 LMQuery CRQuery} {n : JoinProgram2Sum.X2 LMNode CRNode}

theorem answeredDecision_eq (h : SH pc crypto codec st dest cctx l q n)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private)
    (num : SeqNum) :
    AbstractLogManager.answeredDecision (AbstractProtocol2Sum.state1 st)
        (T1 codec dest q cctx l a1) num =
      AbstractCore.answeredDecision (astOf codec st) (TA dest cctx l ra) num := by
  simp only [AbstractLogManager.answeredDecision, AbstractCore.answeredDecision]
  rw [h.get1, h.geta, store_mk]
  rfl

theorem sendsDecision_iff (h : SH pc crypto codec st dest cctx l q n)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private)
    (k : NodeID × SeqNum × Nat × ValueCertificate) :
    AbstractLogManager.SendsDecision (lp pc codec) crypto (AbstractProtocol2Sum.state1 st)
        (T1 codec dest q cctx l a1) k ↔
      AbstractCore.SendsDecision (apcall pc codec) crypto (astOf codec st)
        (TA dest cctx l ra) k := by
  have ha := answeredDecision_eq h a1 ra k.2.1
  simp only [AbstractLogManager.SendsDecision, AbstractCore.SendsDecision]
  rw [ha, h.get1, h.geta, h.len1]
  simp only [TA]
  rcases ev1_cases h.lr crypto dest (lmCtx q.second cctx) cctx l with
    he | ⟨msg, sigs, he1, he, hf, -, -, -⟩
  · rw [he]; exact Iff.rfl
  · rw [he1, he]
    have hf' : (apcall pc codec).fetch msg = none := hf
    simp [hf']

theorem decreachAt_eq (h : SH pc crypto codec st dest cctx l q n)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private)
    (hra : ra.decreach = a1.decreach) (k : NodeID × SeqNum × Nat × ValueCertificate) :
    AbstractLogManager.decreachAt (lp pc codec) crypto (AbstractProtocol2Sum.codec1 codec)
        (AbstractProtocol2Sum.state1 st) (T1 codec dest q cctx l a1) k =
      AbstractCore.decreachAt (apcall pc codec) crypto codec (astOf codec st)
        (TA dest cctx l ra) k := by
  have hs := sendsDecision_iff h a1 ra k
  simp only [AbstractLogManager.decreachAt, AbstractCore.decreachAt]
  rw [h.hon1, hs]
  simp only [TA, hra]
  rcases ev1_cases h.lr crypto dest (lmCtx q.second cctx) cctx l with
    he | ⟨msg, sigs, he1, he, -, hd, -, -⟩
  · rw [he]; rfl
  · rw [he1, he]
    have hd' : (apcall pc codec).decision msg = none := hd
    simp only [hd', reduceCtorEq, and_false]
    rfl

theorem stepNow_core (st : JState Private) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (dest : NodeID)
    (lm : LMNode) (cr : CRNode) :
    AbstractCore.stepNow (astOf codec st) dest (mk lm cr) =
      AbstractCoreReq.stepNow (AbstractProtocol2Sum.state2 st) dest cr := rfl

theorem sendsStableAns_iff (h : SH pc crypto codec st dest cctx l q n)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private)
    (k : NodeID × SeqNum) :
    AbstractLogManager.SendsStableAns (lp pc codec) crypto (AbstractProtocol2Sum.state1 st)
        (T1 codec dest q cctx l a1) k ↔
      AbstractCore.SendsStableAns (apcall pc codec) crypto (astOf codec st)
        (TA dest cctx l ra) k := by
  simp only [AbstractLogManager.SendsStableAns, AbstractCore.SendsStableAns]
  rw [h.get1, h.geta, staleAsker_mk (apcall pc codec) (lp pc codec) rfl rfl, h.len1, h.hpar1,
    stepNow_core]
  rw [h.ts.1, stepNow_lm st dest n.second h.clk]
  rcases ev1_cases h.lr crypto dest (lmCtx q.second cctx) cctx l with
    he | ⟨msg, sigs, he1, he, hf, -, -, hv⟩
  · rw [he]; exact Iff.rfl
  · rw [he1, he]
    have hv' : ∀ sigs, (lp pc codec).ckvote (astOf codec st).extra.priv msg sigs = none := hv
    simp [AbstractLogManager.staleAsker, hv', hf]

theorem sendsNudge_iff (h : SH pc crypto codec st dest cctx l q n)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private)
    (k : NodeID × SeqNum) :
    AbstractLogManager.SendsNudge (lp pc codec) (AbstractProtocol2Sum.state1 st)
        (T1 codec dest q cctx l a1) k ↔
      AbstractCore.SendsNudge (apcall pc codec) (astOf codec st) (TA dest cctx l ra) k := by
  have hT := ticksDue_lm h a1 ra
  have hwm : (lmCtx q.second cctx).wm () = n.second.wm := h.cf.wm
  have hwc : (lmCtx q.second cctx).wmCert () = n.second.wmcert := h.cf.wmcert
  have hpriv : (AbstractProtocol2Sum.state1 st).extra.priv = (astOf codec st).extra.priv := rfl
  rcases l1_cases codec l with hl | ⟨created, src, msg, presigs, rfl, hl, -⟩
  · have hT' := hT
    simp only [T1, hl] at hT' ⊢
    unfold AbstractLogManager.SendsNudge AbstractCore.SendsNudge
    simp only [TA]
    rw [h.get1, h.geta, hwm, hwc, hpriv]
    rw [hT']
    rfl
  · unfold AbstractLogManager.SendsNudge AbstractCore.SendsNudge
    simp only [T1, hl, TA]
    simp [AbstractLogManager.TicksDue, AbstractCore.TicksDue]

theorem sendsStable_iff (h : SH pc crypto codec st dest cctx l q n)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private)
    (k : NodeID × SeqNum) :
    AbstractLogManager.SendsStable (lp pc codec) crypto (AbstractProtocol2Sum.state1 st)
        (T1 codec dest q cctx l a1) k ↔
      AbstractCore.SendsStable (apcall pc codec) crypto (astOf codec st)
        (TA dest cctx l ra) k :=
  or_congr (sendsStableAns_iff h a1 ra k) (sendsNudge_iff h a1 ra k)

theorem stablereachAt_eq (h : SH pc crypto codec st dest cctx l q n)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private)
    (hra : ra.stablereach = a1.stablereach) (k : NodeID × SeqNum) :
    AbstractLogManager.stablereachAt (lp pc codec) crypto (AbstractProtocol2Sum.codec1 codec)
        (AbstractProtocol2Sum.state1 st) (T1 codec dest q cctx l a1) k =
      AbstractCore.stablereachAt (apcall pc codec) crypto codec (astOf codec st)
        (TA dest cctx l ra) k := by
  have hs := sendsStable_iff h a1 ra k
  simp only [AbstractLogManager.stablereachAt, AbstractCore.stablereachAt]
  rw [h.hon1, hs]
  simp only [TA, hra]
  rcases ev1_cases h.lr crypto dest (lmCtx q.second cctx) cctx l with
    he | ⟨msg, sigs, he1, he, -, -, hsm, -⟩
  · rw [he]
    by_cases hk : ∃ m, HonestNode (astOf codec st).nodes k.1 m
    · obtain ⟨m, hm⟩ := hk
      obtain ⟨n', hn', -⟩ := ast_honest_inv codec st k.1 m hm
      have e : AbstractLogManager.StableDelivered (lp pc codec)
          (AbstractProtocol2Sum.state1 st).extra.priv
          (AbstractProtocol2Sum.state1 st).nodes[k.1]!.get! =
          AbstractCore.StableDelivered (apcall pc codec) (astOf codec st).extra.priv
            (astOf codec st).nodes[k.1]!.get! := by
        rw [get!_of_honest (honest_state1 hn'), ast_get! codec st k.1 n' hn']
        rfl
      rw [e]
      rfl
    · simp only [hk, not_false_eq_true, ↓reduceIte]
  · rw [he1, he]
    have hs' : (apcall pc codec).stablemsg msg = none := hsm
    simp only [hs', Option.isSome_none, Bool.false_eq_true, false_and, and_false]
    rfl

theorem ckcast_eq (h : SH pc crypto codec st dest cctx l q n)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private) :
    AbstractLogManager.nextCkcast (lp pc codec) crypto (AbstractProtocol2Sum.codec1 codec)
        (AbstractProtocol2Sum.state1 st) (T1 codec dest q cctx l a1) =
      AbstractCore.nextCkcast (apcall pc codec) crypto codec (astOf codec st)
        (TA dest cctx l ra) := by
  simp only [AbstractLogManager.nextCkcast, AbstractCore.nextCkcast]
  rw [h.get1, h.geta, h.hpar1, castAt_eq _ _ n.first n.second codec dest q.second cctx l a1 ra]
  rfl

abbrev T2 (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (dest : NodeID) (q : JoinProgram2Sum.X2 LMQuery CRQuery)
    (evt : Event) (cctx : CoreAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (a2 : AbstractCoreReq.ExtraTransition) : AbstractCoreReq.Transition Nonce :=
  { base := .local_ dest (crCtx q.first evt cctx) (l2Of codec l), abs := a2 }

theorem lm_clocks_eq (h : SH pc crypto codec st dest cctx l q n)
    (a1 : AbstractLogManager.ExtraTransition Private) (ra : AbstractCore.ExtraTransition Private) :
    AbstractLogManager.nextClocks (AbstractProtocol2Sum.state1 st) (T1 codec dest q cctx l a1) =
      AbstractCore.nextClocks (astOf codec st) (TA dest cctx l ra) := by
  have hc : (AbstractProtocol2Sum.state1 st).extra.clocks = (astOf codec st).extra.clocks := h.clk
  unfold AbstractLogManager.nextClocks AbstractCore.nextClocks
  rcases l1_cases codec l with hl | ⟨created, src, msg, presigs, rfl, hl, -⟩
  · simp only [hl]
    cases l with
    | timeout t => rw [hc]; rfl
    | interrupt => exact hc
    | message => exact hc
  · simp only [hl]; exact hc

theorem cr_clocks_eq (a2 : AbstractCoreReq.ExtraTransition) (ra : AbstractCore.ExtraTransition Private)
    (evt : Event) :
    AbstractCoreReq.nextClocks (AbstractProtocol2Sum.state2 st) (T2 codec dest q evt cctx l a2) =
      AbstractCore.nextClocks (astOf codec st) (TA dest cctx l ra) := by
  unfold AbstractCoreReq.nextClocks AbstractCore.nextClocks
  rcases l2_cases codec l with hl | ⟨created, src, msg, presigs, rfl, hl, -⟩
  · simp only [hl]
    cases l <;> rfl
  · simp only [hl]; rfl

theorem node_merge (h : SH pc crypto codec st dest cctx l q n)
    (abs : JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
      AbstractCoreReq.ExtraTransition) :
    let evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l)
    mk (AbstractLogManager.nextNodeLocal (lp pc codec) crypto (AbstractProtocol2Sum.codec1 codec)
          (AbstractProtocol2Sum.state1 st) (tr1Of codec dest (ctxFn codec evt q cctx) l abs.first)
          n.first)
       (AbstractCoreReq.nextNodeLocal (cp pc codec) crypto (AbstractProtocol2Sum.codec2 codec)
          (AbstractProtocol2Sum.state2 st) (tr2Of codec dest (ctxFn codec evt q cctx) l abs.second)
          n.second) =
      AbstractCore.nextNodeLocal (apcall pc codec) crypto codec (astOf codec st)
        (atrOf crypto codec st { base := .local_ dest cctx l, abs := abs } (some q))
        (mk n.first n.second) := by
  intro evt
  have hcf := h.cf
  cases l with
  | timeout t => exact node_timeout pc crypto codec st dest n h.aw.2 q h.lf.quiet h.lf.initial cctx t abs
  | interrupt => exact node_interrupt pc crypto codec st dest n h.par h.clk h.ts.1 q h.lf hcf cctx abs
  | message created src msg presigs =>
    exact node_message pc crypto codec st dest n h.par h.clk h.ts.1 q created src msg presigs
      h.lf hcf cctx abs

theorem ticksDue_cr (h : SH pc crypto codec st dest cctx l q n)
    (a2 : AbstractCoreReq.ExtraTransition) (ra : AbstractCore.ExtraTransition Private) :
    AbstractCoreReq.TicksDue (AbstractProtocol2Sum.state2 st)
        (T2 codec dest q (EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l)) cctx l a2)
        n.second ↔
      AbstractCore.TicksDue (astOf codec st) (TA dest cctx l ra) (mk n.first n.second) := by
  rcases l2_cases codec l with hl | ⟨created, src, msg, presigs, rfl, hl, -⟩
  · simp only [T2, hl]
    cases l with
    | timeout t =>
      simp only [AbstractCoreReq.TicksDue, AbstractCore.TicksDue]
      rw [ticks_iff n.first n.second q.first h.lf.quiet h.lf.initial _ cctx h.aw.2]
      exact Iff.rfl
    | interrupt => simp [AbstractCoreReq.TicksDue, AbstractCore.TicksDue]
    | message => simp [AbstractCoreReq.TicksDue, AbstractCore.TicksDue]
  · simp only [T2, hl]
    simp [AbstractCoreReq.TicksDue, AbstractCore.TicksDue]

theorem gossips_iff (h : SH pc crypto codec st dest cctx l q n)
    (abs : JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
      AbstractCoreReq.ExtraTransition) (e : Nat) (c : ViewProof) :
    let evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l)
    AbstractCoreReq.Gossips (cp pc codec) crypto (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.state2 st) (T2 codec dest q evt cctx l abs.second) e c ↔
      AbstractCore.Gossips (apcall pc codec) crypto codec (astOf codec st)
        (atrOf crypto codec st { base := .local_ dest cctx l, abs := abs } (some q)) e c := by
  intro evt
  have hm : AbstractCore.nextNodeLocal (apcall pc codec) crypto codec (astOf codec st)
        (atrOf crypto codec st { base := .local_ dest cctx l, abs := abs } (some q))
        (mk n.first n.second) =
      mk (AbstractLogManager.nextNodeLocal (lp pc codec) crypto (AbstractProtocol2Sum.codec1 codec)
          (AbstractProtocol2Sum.state1 st) (tr1Of codec dest (ctxFn codec evt q cctx) l abs.first)
          n.first)
       (AbstractCoreReq.nextNodeLocal (cp pc codec) crypto (AbstractProtocol2Sum.codec2 codec)
          (AbstractProtocol2Sum.state2 st) (T2 codec dest q evt cctx l abs.second) n.second) := by
    rw [← node_merge h abs, tr2_eq]
    rfl
  have ht := ticksDue_cr h abs.second (reftr crypto codec st
    { base := .local_ dest cctx l, abs := abs } (some q))
  simp only [AbstractCoreReq.Gossips, AbstractCore.Gossips]
  rw [h.get2, h.geta, hm]
  simp only [atrOf, TA] at ht ⊢
  rw [← ht]
  rcases l2_cases codec l with hl | ⟨created, src, msg, presigs, rfl, hl, -⟩
  · simp only [T2, hl]; exact Iff.rfl
  · simp only [T2, hl]; exact Iff.rfl

theorem learnAt_eq (h : SH pc crypto codec st dest cctx l q n)
    (abs : JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
      AbstractCoreReq.ExtraTransition) (k : NodeID × Nat × ViewProof) :
    let evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l)
    AbstractCoreReq.learnAt (cp pc codec) crypto (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.state2 st) (T2 codec dest q evt cctx l abs.second) k =
      AbstractCore.learnAt (apcall pc codec) crypto codec (astOf codec st)
        (atrOf crypto codec st { base := .local_ dest cctx l, abs := abs } (some q)) k := by
  intro evt
  have hg := gossips_iff h abs k.2.1 k.2.2
  dsimp only at hg
  simp only [AbstractCoreReq.learnAt, AbstractCore.learnAt]
  rw [honest_ex_iff2, hg]
  simp only [atrOf]
  rcases ev2_cases h.cf crypto dest (crCtx q.first evt cctx) cctx l with
    he | ⟨msg, sigs, he1, he, -, hec⟩
  · rw [he]; rfl
  · rw [he1, he]
    have hec' : (apcall pc codec).epochcert msg = none := hec
    simp only [hec', reduceCtorEq, and_false]
    rfl

end step

end CoreView
