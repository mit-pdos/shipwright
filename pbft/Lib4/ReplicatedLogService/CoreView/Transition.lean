import Lib4.ReplicatedLogService.CoreView.TransPieces2

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical
set_option linter.deprecated false

namespace CoreView

variable {Private Nonce : Type}

theorem ofPred_congr {K V : Type} [Inhabited V] {f g : K → Option V} (h : ∀ k, f k = g k) :
    Dafny.IMap.ofPred (fun k => (f k).isSome = true) (fun k => (f k).get!) =
      Dafny.IMap.ofPred (fun k => (g k).isSome = true) (fun k => (g k).get!) := by
  have : f = g := funext h
  subst this; rfl

theorem suspect_awake (node : CRNode) (params : AbstractCoreReq.Parameters) (size : NodeID)
    (e : CoreAPI.ExpectedQ) (t : Time) :
    (AbstractCoreReq.suspect node params size e t).awake = node.awake := by
  unfold AbstractCoreReq.suspect; split_ifs <;> rfl

theorem lm_awake_nt (lp : AbstractLogManager.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (c1 : Codec.Bytes LogManagerAPI.Message) (st1 : AbstractLogManager.State Private) (dest : NodeID)
    (c : LogManagerAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractLogManager.ExtraTransition Private) (node : LMNode)
    (hl : ∀ t, l' ≠ .timeout t) :
    (AbstractLogManager.nextNodeLocal lp crypto c1 st1 { base := .local_ dest c l', abs := a }
      node).awake = true := by
  cases l' with
  | timeout t => exact absurd rfl (hl t)
  | interrupt => rfl
  | message => rfl

theorem cr_awake_nt (cp : AbstractCoreReq.PrivateCall) (crypto : Cryptosystem Nonce)
    (c2 : Codec.Bytes CoreReqAPI.Message) (st2 : AbstractCoreReq.State) (dest : NodeID)
    (c : CoreReqAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractCoreReq.ExtraTransition) (node : CRNode)
    (hl : ∀ t, l' ≠ .timeout t) :
    (AbstractCoreReq.nextNodeLocal cp crypto c2 st2 { base := .local_ dest c l', abs := a }
      node).awake = true := by
  cases l' with
  | timeout t => exact absurd rfl (hl t)
  | interrupt => rfl
  | message => rfl

theorem l1Of_nt (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hl : ∀ t, l ≠ .timeout t) (t : Time) : l1Of codec l ≠ .timeout t := by
  rcases l1_cases codec l with h | ⟨_, _, _, _, -, h, -⟩ <;> rw [h]
  · exact hl t
  · simp

theorem l2Of_nt (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hl : ∀ t, l ≠ .timeout t) (t : Time) : l2Of codec l ≠ .timeout t := by
  rcases l2_cases codec l with h | ⟨_, _, _, _, -, h, -⟩ <;> rw [h]
  · exact hl t
  · simp

theorem cr_releaseKey_time (node : CRNode) (k : CoreAPI.Key) :
    (AbstractCoreReq.releaseKey node k).time = node.time := by
  unfold AbstractCoreReq.releaseKey; split <;> rfl

theorem cr_release_time (node : CRNode) (keys : List CoreAPI.Key) :
    (AbstractCoreReq.release node keys).time = node.time := by
  induction hn : keys.length using Nat.strong_induction_on generalizing keys node with
  | _ n ih =>
    rw [AbstractCoreReq.release]
    split
    · rfl
    · rw [ih _ (by simp; omega) _ _ rfl, cr_releaseKey_time]

theorem cr_mark_time (node : CRNode) (marks : List (ProtocolDefinitions.SeqNum × Option CoreAPI.Key)) :
    (AbstractCoreReq.mark node marks).time = node.time := by
  induction hn : marks.length using Nat.strong_induction_on generalizing marks node with
  | _ n ih =>
    rw [AbstractCoreReq.mark]
    split
    · rfl
    · split
      rw [ih _ (by simp; omega) _ _ rfl]
      repeat' split
      all_goals rfl

theorem cr_unflight_time (node : CRNode) s k : (AbstractCoreReq.unflight node s k).time = node.time :=
  rfl

theorem cr_adopt_time (node : CRNode) c now : (AbstractCoreReq.adopt node c now).time = node.time := by
  unfold AbstractCoreReq.adopt; split
  · split <;> rfl
  · rfl

theorem cr_admit_time (params : AbstractCoreReq.Parameters) (node : CRNode) size e wf oc now :
    (AbstractCoreReq.admit_ params node size e wf oc now).time = node.time := by
  unfold AbstractCoreReq.admit_; split
  · split <;> rfl
  · rfl

theorem cr_track_time (node : CRNode) e v : (AbstractCoreReq.track node e v).time = node.time := by
  unfold AbstractCoreReq.track
  simp only
  repeat' split
  all_goals rfl

theorem cr_install_time (node : CRNode) i : (AbstractCoreReq.install node i).time = node.time := by
  unfold AbstractCoreReq.install; split
  · rw [cr_release_time]
  · rfl

theorem cr_learn_time (pcall : AbstractCoreReq.PrivateCall) (node : CRNode) (tr : AbstractCoreReq.Transition Nonce) evt now :
    (AbstractCoreReq.learn pcall node tr evt now).time = node.time := by
  unfold AbstractCoreReq.learn; split
  · split
    · exact cr_adopt_time _ _ _
    · rfl
  · rfl

theorem cr_time_nt (pcall : AbstractCoreReq.PrivateCall) (crypto : Cryptosystem Nonce)
    (c2 : Codec.Bytes CoreReqAPI.Message) (st2 : AbstractCoreReq.State) (dest : NodeID)
    (c : CoreReqAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractCoreReq.ExtraTransition) (node : CRNode) (hl : ∀ t, l ≠ .timeout t) :
    (AbstractCoreReq.nextNodeLocal pcall crypto c2 st2 { base := .local_ dest c l, abs := a }
      node).time = node.time := by
  cases l with
  | timeout t => exact absurd rfl (hl t)
  | interrupt =>
    simp only [AbstractCoreReq.nextNodeLocal, cr_install_time, AbstractCoreReq.raise_time,
      cr_track_time, cr_mark_time]
    split <;> simp only [cr_admit_time, cr_release_time, cr_adopt_time, cr_unflight_time]
  | message =>
    simp only [AbstractCoreReq.nextNodeLocal, cr_install_time, AbstractCoreReq.raise_time,
      cr_track_time, cr_mark_time, cr_learn_time]
    split <;> simp only [cr_admit_time, cr_release_time, cr_adopt_time, cr_unflight_time]

section step

variable {pc : JoinProgram2Sum.X2 (LMPC Private) CRPC} {crypto : Cryptosystem Nonce}
  {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage} {st : JState Private} {dest : NodeID}
  {cctx : CoreAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
  {q : JoinProgram2Sum.X2 LMQuery CRQuery} {n : JoinProgram2Sum.X2 LMNode CRNode}

theorem timer_next (h : SH pc crypto codec st dest cctx l q n)
    (abs : JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
      AbstractCoreReq.ExtraTransition) :
    let evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l)
    let a := AbstractLogManager.nextNodeLocal (lp pc codec) crypto
      (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st)
      (tr1Of codec dest (ctxFn codec evt q cctx) l abs.first) n.first
    let b := AbstractCoreReq.nextNodeLocal (cp pc codec) crypto
      (AbstractProtocol2Sum.codec2 codec) (AbstractProtocol2Sum.state2 st)
      (tr2Of codec dest (ctxFn codec evt q cctx) l abs.second) n.second
    a.time = b.time ∧ a.sent = b.sent := by
  intro evt a b
  by_cases ht : ∃ t, l = .timeout t
  · obtain ⟨t, rfl⟩ := ht
    have hT : AbstractLogManager.Ticks n.first (ctxFn codec evt q cctx).first ↔
        AbstractCoreReq.Ticks n.second (ctxFn codec evt q cctx).second := by
      rw [show (ctxFn codec evt q cctx).first = lmCtx q.second cctx from rfl,
        lm_ticks_iff n.first n.second q.second h.cf.holding h.cf.initial cctx h.aw]
      exact (ticks_iff n.first n.second q.first h.lf.quiet h.lf.initial evt cctx h.aw.2).symm
    have hdur : (AbstractProtocol2Sum.state1 st).extra.params.duration =
        (AbstractProtocol2Sum.state2 st).extra.params.duration := by
      show st.extra.first.params.duration = st.extra.second.params.duration
      rw [h.par]
    simp only [a, b, AbstractProtocol2Sum.lockstep1, AbstractProtocol2Sum.lockstep2,
      AbstractLogManager.nextNodeLocal, AbstractCoreReq.nextNodeLocal]
    by_cases hc : ¬ AbstractCoreReq.Ticks n.second (ctxFn codec evt q cctx).second ∨
        t > (AbstractProtocol2Sum.state2 st).time
    · rw [if_pos hc, if_pos (show ¬ AbstractLogManager.Ticks n.first
          (ctxFn codec evt q cctx).first ∨ t > (AbstractProtocol2Sum.state1 st).time from
          hc.imp (fun x y => x (hT.1 y)) id)]
      exact h.ts
    · rw [if_neg hc, if_neg (show ¬ (¬ AbstractLogManager.Ticks n.first
          (ctxFn codec evt q cctx).first ∨ t > (AbstractProtocol2Sum.state1 st).time) from
          fun h' => hc (h'.imp (fun x y => x (hT.2 y)) id))]
      dsimp only
      rw [h.ts.1, h.ts.2, hdur]
      exact ⟨rfl, rfl⟩
  · have hl : ∀ t, l ≠ .timeout t := fun t he => ht ⟨t, he⟩
    have ha : a.time = n.first.time ∧ a.sent = n.first.sent := by
      simp only [a]; rw [tr1_eq]
      exact AbstractLogManager.lm_ts_nt _ _ _ _ _ _ _ _ _ (l1Of_nt codec l hl)
    have hbt : b.time = n.second.time := by
      simp only [b]; rw [tr2_eq]
      exact cr_time_nt _ _ _ _ _ _ _ _ _ (l2Of_nt codec l hl)
    have hbs : b.sent = n.second.sent := by
      have e := congrArg AbstractCore.Node.sent (node_merge h abs)
      exact e.trans (CoreWindow.bad_non_timeout_keeps _ _ _ _ _ _ (by
        cases l with
        | timeout t => exact absurd rfl (hl t)
        | _ => simp [atrOf])).2
    rw [ha.1, ha.2, hbt, hbs]
    exact h.ts

theorem awake_next (h : SH pc crypto codec st dest cctx l q n)
    (abs : JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
      AbstractCoreReq.ExtraTransition) :
    let evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l)
    let a := AbstractLogManager.nextNodeLocal (lp pc codec) crypto
      (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st)
      (tr1Of codec dest (ctxFn codec evt q cctx) l abs.first) n.first
    let b := AbstractCoreReq.nextNodeLocal (cp pc codec) crypto
      (AbstractProtocol2Sum.codec2 codec) (AbstractProtocol2Sum.state2 st)
      (tr2Of codec dest (ctxFn codec evt q cctx) l abs.second) n.second
    a.awake = b.awake ∧
      (b.awake = false → AbstractLogManager.Initial a ∧ AbstractCoreReq.Initial b) := by
  intro evt a b
  by_cases ht : ∃ t, l = .timeout t
  · obtain ⟨t, rfl⟩ := ht
    obtain ⟨x, y, ha⟩ := LeafStep.lm_timeout (lp pc codec) crypto
      (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st) dest
      (ctxFn codec evt q cctx).first t abs.first n.first
    have ha' : a = { n.first with time := x, sent := y } := ha
    rw [ha']
    show n.first.awake = b.awake ∧
      (b.awake = false → AbstractLogManager.Initial n.first ∧ AbstractCoreReq.Initial b)
    simp only [b, AbstractProtocol2Sum.lockstep2, AbstractCoreReq.nextNodeLocal]
    by_cases hT : ¬ AbstractCoreReq.Ticks n.second (ctxFn codec evt q cctx).second ∨
        t > (AbstractProtocol2Sum.state2 st).time
    · rw [if_pos hT]; exact h.aw
    · rw [if_neg hT]
      have htk : AbstractCoreReq.Ticks n.second (ctxFn codec evt q cctx).second := by
        by_contra hc; exact hT (Or.inl hc)
      have hw : n.second.awake = true := htk.1
      simp [suspect_awake, h.aw.1, hw]
  · have hl : ∀ t, l ≠ .timeout t := fun t he => ht ⟨t, he⟩
    have ha : a.awake = true := by
      simp only [a]; rw [tr1_eq]
      exact lm_awake_nt _ _ _ _ _ _ _ _ _ (l1Of_nt codec l hl)
    have hb : b.awake = true := by
      simp only [b]; rw [tr2_eq]
      exact cr_awake_nt _ _ _ _ _ _ _ _ _ (l2Of_nt codec l hl)
    rw [ha, hb]
    exact ⟨rfl, fun hf => by cases hf⟩

end step

theorem next_honest_inv (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private)
    (dest : NodeID) (cctx : CoreAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
      AbstractCoreReq.ExtraTransition)
    (q : JoinProgram2Sum.X2 LMQuery CRQuery) (i : NodeID) (m : JoinProgram2Sum.X2 LMNode CRNode)
    (hm : HonestNode (nextOf pc crypto codec st { base := .local_ dest cctx l, abs := abs }
      (some q)).nodes i m) :
    ∃ n, HonestNode st.nodes i n := by
  simp only [nextOf, ProofBuilder.next, ProofBuilder.restrictTransition] at hm
  simp only [Bool.false_eq_true, false_and, ↓reduceIte] at hm
  unfold HonestNode at hm ⊢
  have hi : i < st.nodes.length := by
    have := (List.getElem?_eq_some_iff.1 hm).1
    rwa [nextNodes_length] at this
  rw [List.getElem?_eq_getElem (by rw [nextNodes_length]; exact hi)] at hm
  rw [List.getElem?_eq_getElem hi]
  simp only [Option.some.injEq, ProofBuilder.nextNodes, Dafny.Seq.getElem_gen] at hm
  revert hm
  split
  · next n hn => intro _; exact ⟨n, by simp only [Option.some.injEq]; exact hn⟩
  · intro h; cases h

theorem nextFields (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC) {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage} {st : JState Private} {dest : NodeID}
    {cctx : CoreAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    {q : JoinProgram2Sum.X2 LMQuery CRQuery} {n : JoinProgram2Sum.X2 LMNode CRNode}
    (h : SH pc crypto codec st dest cctx l q n)
    (abs : JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
      AbstractCoreReq.ExtraTransition) :
    let evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l)
    let st1 := AbstractProtocol2Sum.state1 st
    let t1 := T1 codec dest q cctx l abs.first
    let atr := atrOf crypto codec st { base := .local_ dest cctx l, abs := abs } (some q)
    AbstractLogManager.nextCkreach (lp pc codec) crypto (AbstractProtocol2Sum.codec1 codec) st1 t1 =
      AbstractCore.nextCkreach (apcall pc codec) crypto codec (astOf codec st) atr ∧
    AbstractLogManager.nextFetchreach (lp pc codec) crypto (AbstractProtocol2Sum.codec1 codec) st1 t1 =
      AbstractCore.nextFetchreach (apcall pc codec) crypto codec (astOf codec st) atr ∧
    AbstractLogManager.nextDecreach (lp pc codec) crypto (AbstractProtocol2Sum.codec1 codec) st1 t1 =
      AbstractCore.nextDecreach (apcall pc codec) crypto codec (astOf codec st) atr ∧
    AbstractLogManager.nextStablereach (lp pc codec) crypto (AbstractProtocol2Sum.codec1 codec)
        st1 t1 =
      AbstractCore.nextStablereach (apcall pc codec) crypto codec (astOf codec st) atr ∧
    AbstractCoreReq.nextLearn (cp pc codec) crypto (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.state2 st) (T2 codec dest q evt cctx l abs.second) =
      AbstractCore.nextLearn (apcall pc codec) crypto codec (astOf codec st) atr := by
  intro evt st1 t1 atr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold AbstractLogManager.nextCkreach AbstractCore.nextCkreach
    exact ofPred_congr (ckreachAt_eq h abs.first _ rfl)
  · unfold AbstractLogManager.nextFetchreach AbstractCore.nextFetchreach
    exact ofPred_congr (fetchreachAt_eq h abs.first _ rfl)
  · unfold AbstractLogManager.nextDecreach AbstractCore.nextDecreach
    exact ofPred_congr (decreachAt_eq h abs.first _ rfl)
  · unfold AbstractLogManager.nextStablereach AbstractCore.nextStablereach
    exact ofPred_congr (stablereachAt_eq h abs.first _ rfl)
  · unfold AbstractCoreReq.nextLearn AbstractCore.nextLearn
    exact ofPred_congr (fun k => learnAt_eq h abs k)

theorem transitionOk (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) :
    TransitionOk pc crypto codec := by
  intro st tr qy hh
  obtain ⟨hinv, hqv, -⟩ := hh
  obtain ⟨base, abs⟩ := tr
  show Invar crypto codec (nextOf pc crypto codec st { base := base, abs := abs } qy) ∧
    refst codec (nextOf pc crypto codec st { base := base, abs := abs } qy) =
      AbstractCore.nextBase (apcall pc codec) crypto codec (astOf codec st)
        (atrOf crypto codec st { base := base, abs := abs } qy)
  cases base with
  | global g =>
    cases g with
    | stabilize => exact ⟨hinv, rfl⟩
    | noop => exact ⟨hinv, rfl⟩
    | tick =>
      rw [next_tick]
      split_ifs
      · refine ⟨⟨hinv.1, hinv.2.1, hinv.2.2.1, fun i hi => Nat.le_succ_of_le (hinv.2.2.2.1 i hi),
          hinv.2.2.2.2⟩, rfl⟩
      · exact ⟨hinv, rfl⟩
  | local_ dest cctx l =>
    by_cases hlive : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · obtain ⟨q, rfl⟩ : ∃ q, qy = some q := Option.isSome_iff_exists.1 (hqv.1.1 hlive)
      obtain ⟨e, hre, hq⟩ := hqv.2 q rfl
      obtain ⟨hq1, hq2⟩ := hq
      simp only [AbstractLogManager.spec, AbstractCoreReq.spec,
        ProofBuilder.Vertex.build] at hq1 hq2
      have hn := honest_get! hlive.1 hlive.2
      generalize st.nodes[dest]!.get hlive.2 = n at hn
      have h : SH pc crypto codec st dest cctx l q n :=
        { hn := hn, par := hinv.1 ⟨dest, n, hn⟩, clk := hinv.2.1, aw := hinv.2.2.1 dest n hn,
          ts := hinv.2.2.2.2 dest n hn,
          lf := lmFacts_of (honest_state1 hn) hq1, lr := lmReadings_of (honest_state1 hn) hq1,
          cf := (crFacts_of (honest_state2 hn) hq2).rel hre }
      obtain ⟨ht, -, -, he1, he2, -, hnodes⟩ := next_local pc crypto codec st dest cctx l abs q hlive
      rw [tr1_eq] at he1
      rw [tr2_eq] at he2
      generalize hst' : nextOf pc crypto codec st { base := .local_ dest cctx l, abs := abs }
        (some q) = st' at ht he1 he2 hnodes
      have hl1 := lm_nextBase_local (lp pc codec) crypto (AbstractProtocol2Sum.codec1 codec)
        (AbstractProtocol2Sum.state1 st) (T1 codec dest q cctx l abs.first) dest _ _ rfl n.first
        (honest_state1 hn)
      have hc2 := cr_nextBase_local (cp pc codec) crypto (AbstractProtocol2Sum.codec2 codec)
        (AbstractProtocol2Sum.state2 st)
        (T2 codec dest q (EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l)) cctx l
          abs.second) dest _ _ rfl n.second (honest_state2 hn)
      have e1 : st'.extra.first = AbstractLogManager.nextBase (lp pc codec) crypto
          (AbstractProtocol2Sum.codec1 codec) (AbstractProtocol2Sum.state1 st)
          (T1 codec dest q cctx l abs.first) := he1
      have e2 : st'.extra.second = AbstractCoreReq.nextBase (cp pc codec) crypto
          (AbstractProtocol2Sum.codec2 codec) (AbstractProtocol2Sum.state2 st)
          (T2 codec dest q (EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l)) cctx l
            abs.second) := he2
      have hclk1 : st'.extra.first.clocks = AbstractCore.nextClocks (astOf codec st)
          (atrOf crypto codec st { base := .local_ dest cctx l, abs := abs } (some q)) := by
        rw [e1, hl1.2.1]; exact lm_clocks_eq h abs.first _
      have hclk2 : st'.extra.second.clocks = AbstractCore.nextClocks (astOf codec st)
          (atrOf crypto codec st { base := .local_ dest cctx l, abs := abs } (some q)) := by
        rw [e2, hc2.2]; exact cr_clocks_eq abs.second _ _
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro _
        rw [e1, e2, hl1.1, hc2.1]; exact h.par
      · rw [hclk1, hclk2]
      · intro i m hm
        obtain ⟨ni, hni⟩ := next_honest_inv pc crypto codec st dest cctx l abs q i m (hst' ▸ hm)
        have := honest_unique hm (hnodes i ni hni)
        subst this
        by_cases hid : i = dest
        · subst hid
          have := honest_unique hni hn
          subst this
          rw [if_pos rfl]
          exact awake_next h abs
        · rw [if_neg hid]; exact hinv.2.2.1 i ni hni
      · intro i hi
        rw [ht]
        have hcs := cr_clocks_step (AbstractProtocol2Sum.state2 st) dest
          (crCtx q.first (EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l)) cctx)
          (l2Of codec l) abs.second i
        have hcl : st'.extra.second.clocks = AbstractCoreReq.nextClocks
            (AbstractProtocol2Sum.state2 st)
            (T2 codec dest q (EnumeratedNetwork.transitionEvent crypto (.local_ dest cctx l)) cctx l
              abs.second) := by rw [e2, hc2.2]
        revert hi
        rw [hcl]
        intro hi
        simp only [dif_pos hi] at hcs
        rcases hcs with hcs | ⟨-, t, -, htt, -, hc⟩
        · rw [hcs]
          split
          · next hm => exact hinv.2.2.2.1 i hm
          · exact Nat.zero_le _
        · rw [hc]; exact htt
      · intro i m hm
        obtain ⟨ni, hni⟩ := next_honest_inv pc crypto codec st dest cctx l abs q i m (hst' ▸ hm)
        have := honest_unique hm (hnodes i ni hni)
        subst this
        by_cases hid : i = dest
        · subst hid
          have := honest_unique hni hn
          subst this
          rw [if_pos rfl]
          exact timer_next h abs
        · rw [if_neg hid]; exact hinv.2.2.2.2 i ni hni
      · obtain ⟨f1, f2, f3, f4, f5⟩ := nextFields pc h abs
        have hha : ∃ node, HonestNode (astOf codec st).nodes dest node :=
          ⟨_, ast_honest codec st dest n hn⟩
        have hh1 : ∃ node, HonestNode (AbstractProtocol2Sum.state1 st).nodes dest node :=
          ⟨_, honest_state1 hn⟩
        have hh2 : ∃ node, HonestNode (AbstractProtocol2Sum.state2 st).nodes dest node :=
          ⟨_, honest_state2 hn⟩
        simp only [refst, e1, e2, AbstractLogManager.nextBase, AbstractCoreReq.nextBase,
          AbstractCore.nextBase, T1, T2, atrOf, hha, hh1, hh2, not_true_eq_false, ↓reduceIte]
        simp only [T1, T2, atrOf] at f1 f2 f3 f4 f5
        rw [f1, f2, f3, f4, f5, cr_clocks_eq abs.second
          (reftr crypto codec st { base := .local_ dest cctx l, abs := abs } (some q)) _,
          ckcast_eq h abs.first (reftr crypto codec st { base := .local_ dest cctx l, abs := abs }
            (some q))]
        rfl
    · have hqn : qy = none := by
        cases qy with
        | none => rfl
        | some q => exact absurd (hqv.1.2 rfl) hlive
      subst hqn
      rw [next_dead pc crypto codec st dest cctx l abs hlive]
      have hno : ¬ ∃ node, HonestNode (astOf codec st).nodes dest node := by
        rintro ⟨m, hm⟩
        obtain ⟨n, hn, -⟩ := ast_honest_inv codec st dest m hm
        exact hlive (live_of_honest hn)
      refine ⟨hinv, ?_⟩
      simp only [AbstractCore.nextBase, hno, not_false_eq_true, ↓reduceIte]
      rfl

end CoreView
