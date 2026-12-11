import Lib4.ReplicatedLogService.GoodStep
import Lib4.ReplicatedLogService.WinVhStep

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewProof Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep
open CoreKept

namespace ReplicatedLogServiceRestriction

theorem good_gMax_mono (xs ys : Finset Nat)
    (h : ∀ x, x ∈ xs → ∃ y, y ∈ ys ∧ x ≤ y) : gMax xs ≤ gMax ys := by
  by_cases he : xs = ∅
  · rw [(gMax_spec xs).1 he]; exact Nat.zero_le _
  · obtain ⟨y, hy, hxy⟩ := h _ ((gMax_spec xs).2 he).1
    exact le_trans hxy (good_gMax_ge ys y hy)

theorem good_other_frame {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                              | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let l := gLeader st
    GBase st' src at_ ∧ gLeader st' = l ∧ maxEpoch st' = maxEpoch st ∧
    st'.nodes[l]!.get!.first.second = st.nodes[l]!.get!.first.second ∧
    st'.nodes[l]!.get!.first.second.first.ledger =
      st.nodes[l]!.get!.first.second.first.ledger ∧
    ExecutionLedger.expected st'.nodes[at_]!.get!.first.second.first.ledger src =
      ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src ∧
    (GS5 st' src ↔ GS5 st src) ∧
    gMissing wf st' src at_ = gMissing wf st src at_ ∧
    (GS32 st' src at_ ↔ GS32 st src at_) ∧ (GS1 st' src at_ ↔ GS1 st src at_) ∧
    srcSlot wf st' src at_ = srcSlot wf st src at_ := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  have hA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_
      cnt hctx hcg hloc
  dsimp only at hA
  obtain ⟨hlen, hsome, -, -, -, -, hinv', hme, hgl, -, hb'⟩ := hA
  obtain ⟨-, -, -, -, -, -, hext, -, hexp, -, hper⟩ :=
    p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ hctx
  have hinv := hctx.1.1
  have hqv := hctx.1.2.1
  have hsrc := hctx.1.2.2.2.1
  have hsrcs := hctx.1.2.2.2.2.1
  obtain ⟨hqs, -⟩ :=
      qy_local_gs wf pcall0 cparams crypto codec st tr qy hqv hloc
  have hsv := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st tr qy hloc hqs
  have hb := hcg.1
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hb.2.2.1, hb.2.2.2.1⟩
  have hlc : (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
      st]!.get!.first.second = st.nodes[gLeader st]!.get!.first.second := by
    revert hsv h2
    rcases tr with ⟨base, abs⟩
    cases base with
    | global _ => simp
    | local_ id ctx l =>
      cases qy with
      | none => simp at hqs
      | some q =>
        intro hne hsv
        simp only [StepViewsM] at hsv
        exact hsv.2.2.2.2.2.2 _ ⟨hl.1, fun e => hne e.symm, hl.2⟩
  have hslot :
      srcSlot wf (nextState wf pcall0 cparams crypto codec st tr qy) src at_ =
      srcSlot wf st src at_ :=
    srcSlot_kept wf st _ src at_ ⟨r11_ih_nodes hinv, r11_ih_nodes hinv'⟩
      (p1_src_lt wf pcall0 cparams crypto codec st tr qy src cnt at_ hctx.1)
      ⟨hsrc, hsrcs⟩ ⟨hlen, (hsome at_ hsrc).trans hsrcs⟩ hexp
        (hper at_ ⟨hsrc, hsrcs⟩).2.2.2.1 hext (issuers_step _ _ _ _ _ _ _ _)
  refine ⟨hb', hgl, hme, hlc, by rw [hlc], hexp, ?_, ?_, ?_, ?_, hslot⟩
  · simp only [GS5, hgl, hme, hlc]
  · simp only [gMissing, hgl, hlc, hslot]
  · simp only [GS32, hgl, hlc, hexp]
  · simp only [GS1, hgl, hlc, hexp]

theorem good_learn_kept {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (k : NodeID × Nat × ViewProof)
    (h1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 :
      (match mtr.base with | .local_ dest _ _ => dest ≠
                            k.1 | .global _ => False) ∧
      Dafny.IMap.Mem mst.extra.learn k)
    (h3 : k.1 < mst.nodes.length ∧ mst.nodes[k.1]!.isSome = true) :
    Dafny.IMap.Mem (AbstractCore.nextLearn pcall crypto codec mst mtr)
        k ∧
    ((AbstractCore.nextLearn pcall crypto codec mst mtr) k).get! ≤
        (mst.extra.learn k).get!
    := by
  rcases mtr with ⟨base, abs⟩
  cases base with
  | global _ => simp at h1
  | local_ dest ctx l =>
    obtain ⟨hne, hm⟩ := h2
    simp only at hne
    obtain ⟨v, hv⟩ : ∃ v, mst.extra.learn k = some v :=
        Option.isSome_iff_exists.1 hm
    have hprev : (if h : Dafny.IMap.Mem mst.extra.learn k then
        some (Dafny.IMap.get mst.extra.learn k h) else none) = some v := by
      rw [dite_eq_left_of_eq_true (eq_true hm)]; simp [Dafny.IMap.get, hv]
    have hLA : ∃ w, AbstractCore.learnAt pcall crypto codec mst
        ⟨.local_ dest ctx l, abs⟩ k = some w ∧ w ≤ v := by
      simp only [AbstractCore.learnAt, honestNode_iff_guard, hprev]
      have hd : ¬ (dest = k.1) := hne
      simp only [h3, not_true_eq_false, and_true, ↓reduceIte, hd, false_and]
      split_ifs <;> refine ⟨_, rfl, ?_⟩ <;> simp_all
    obtain ⟨w, hw, hwv⟩ := hLA
    simp only [AbstractCore.nextLearn, Dafny.IMap.Mem,
      Dafny.IMap.ofPred, hw,
      Option.isSome_some, ↓reduceIte, Option.get!_some, hv]
    exact ⟨trivial, hwv⟩

theorem r11_learn_other {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (k : NodeID × Nat × ViewProof)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : match tr.base with | .local_ dest _ _ => dest ≠
                              k.1 | .global _ => False)
    (h3 : Dafny.IMap.Mem st.extra.first.second.second.learn k)
    (h4 : k.1 < st.nodes.length ∧ st.nodes[k.1]!.isSome = true)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    Dafny.IMap.Mem st'.extra.first.second.second.learn k ∧
      (st'.extra.first.second.second.learn k).get! ≤
        (st.extra.first.second.second.learn k).get! := by
  obtain ⟨-, -, -, -, hext, -⟩ :=
    child_step_local (hcore := hcore) wf pcall0 cparams crypto codec st tr qy
      (local_of_honest_gs st tr h1)
  obtain ⟨hml, hmd, -⟩ := mTr_shape wf pcall0 cparams crypto codec st tr qy
  obtain ⟨⟨-, hmlen, -⟩, hmsome, -⟩ := nodes_honest_m st
  dsimp only
  merge_norm
  rw [hext]
  revert hml hmd h1 h2
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => simp
  | local_ dest ctx l =>
    intro h1 h2 hml hmd
    simp only at h1 h2 hml hmd
    rcases hmb : (mTr wf pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy).base with
      g | ⟨mdest, mctx, ml⟩
    · rw [hmb] at hml; simp at hml
    · rw [hmb] at hmd
      simp only at hmd
      subst hmd
      simp only [AbstractCore.nextBase, honestNode_iff_guard, hmb]
      split
      · exact ⟨h3, le_refl _⟩
      · have hk :=
          good_learn_kept (mpc pcall0 codec) crypto
          (coreCodec codec) (mSt st) (mTr wf pcall0 cparams crypto codec st
              ⟨.local_ mdest ctx l, abs⟩ qy) k
          (by rw [hmb]; simp only; rw [hmlen, (hmsome mdest h1.1).2.1]; exact
               h1)
          ⟨by rw [hmb]; exact h2, h3⟩
          (by rw [hmlen, (hmsome k.1 h4.1).2.1]; exact h4)
        exact hk

theorem good_other5 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                              | .global _ => False)
    (h3 : GS5 st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    CGS5 pcall0 codec st' ∧
    gDl5 pcall0 codec st' ≤ gDl5 pcall0 codec st := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  have hC :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx hcg hloc
  dsimp only at hC
  obtain ⟨-, -, htime, -, -, -, -, hme, hgl, -, -, -, -, -, -, -, -, -,
      -, hnewL⟩ := hC
  obtain ⟨⟨hinv, hqv, -⟩, -, -⟩ := hctx
  obtain ⟨hqs, hq⟩ :=
      qy_local_gs wf pcall0 cparams crypto codec st tr qy hqv hloc
  obtain ⟨hce, -⟩ :=
    state_checks_step wf pcall0 cparams crypto codec st tr qy hloc hqs
    (qy_match_gs wf pcall0 cparams crypto codec st tr qy hloc hqs hq) hinv
  obtain ⟨hb, -, -, -, -, -, hstages, -⟩ := hcg
  simp only [CGStages, h3, ↓reduceIte] at hstages
  obtain ⟨hex, hnos⟩ := hstages
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hb.2.2.1, hb.2.2.2.1⟩
  have hkeep : ∀ c, GLearnOk pcall0 codec st c →
      GLearnOk pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy)
        c ∧
      gLv (nextState wf pcall0 cparams crypto codec st tr qy) c ≤ gLv st c := by
    intro c hc
    have hk := r11_learn_other (hcore := hcore) wf pcall0 cparams crypto codec st tr qy
      (gLeader st, maxEpoch st, c)
      hloc (by revert h2; cases tr.base <;> simp) hc.1 hl
    dsimp only at hk
    refine ⟨⟨by rw [hgl, hme]; exact hk.1, by rw [hme]; exact hce _ _ hc.2⟩, ?_⟩
    simp only [gLv, hgl, hme, htime]
    have := hk.2
    unfold Time at *
    split_ifs <;> omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨c, hc⟩ := hex
    exact ⟨c, (hkeep c hc).1⟩
  · intro n hn
    rw [hme] at hn
    have := hnewL n ⟨hn, hnos n⟩
    revert this h2
    cases tr.base <;> simp
  · obtain ⟨⟨cm, hcm, hcmv⟩, -⟩ := r11_gDl5_min pcall0 codec st hex
    obtain ⟨hcm', hle⟩ := hkeep cm hcm
    have hmin' := r11_gDl5_min pcall0 codec _ ⟨cm, hcm'⟩
    have := hmin'.2 cm hcm'
    omega

theorem good_other_n {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                              | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ gn st' src ≤ gn st src := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hF :=
      good_other_frame wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hF
  obtain ⟨hb', hgl, -, -, -, -, -⟩ := hF
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  have hA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_
      cnt hctx hcg hloc
  dsimp only at hA
  obtain ⟨-, -, htime, hdel, -, -, hinv', -⟩ := hA
  have hb := hcg.1
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hb.2.2.1, hb.2.2.2.1⟩
  have hpos := held_pos_bs st (gLeader st) _
    (hctx.1.2.2.2.2.2.2.1 (gLeader st) hl).2
  have hH := hb_step (hcore := hcore) wf pcall0 cparams crypto codec st tr qy (gLeader st)
    hctx.1.2.1 hctx.1.2.2.1 hl hpos
  have hH' : (HbArmed st (gLeader st) →
        HbArmed (nextState wf pcall0 cparams crypto codec st tr qy) (gLeader st) ∧
        hbDl (nextState wf pcall0 cparams crypto codec st tr qy) (gLeader st) ≤
          hbDl st (gLeader st)) ∧
      (¬ HbArmed (nextState wf pcall0 cparams crypto codec st tr qy) (gLeader st) →
        ¬ HbArmed st (gLeader st) ∧
        dueBound (nextState wf pcall0 cparams crypto codec st tr qy) (gLeader st) ≤
          dueBound st (gLeader st)) := by
    rcases hH with h | h
    · exfalso; revert h h2; cases tr.base with
      | global _ => simp
      | local_ dest _ l =>
        cases l with
        | message _ _ _ _ => exact fun hne h => hne h.1
        | interrupt => exact fun _ h => h.elim
        | timeout _ => exact fun _ h => h.elim
    · exact h
  have hT' := (r11_ih_time hinv').2.1
  have hdb := (dueBound_in st (gLeader st) ⟨r11_ih_good hctx.1.1, hctx.2.1⟩ hl).1
  have hnext : hbNext (nextState wf pcall0 cparams crypto codec st tr qy)
      (gLeader st) ≤ hbNext st (gLeader st) := by
    unfold hbNext
    by_cases ha : HbArmed st (gLeader st)
    · obtain ⟨ha', hle⟩ := hH'.1 ha
      simp only [ha, ha', ↓reduceIte]; omega
    · by_cases ha' : HbArmed (nextState wf pcall0 cparams crypto codec st tr qy)
          (gLeader st)
      · obtain ⟨⟨b, hm, hv⟩, -⟩ := hbDl_spec _ (gLeader st) ha'
        have := hT' _ hm
        rw [hv, htime, hdel] at this
        simp only [ha, ha', ↓reduceIte]
        unfold Time at *
        omega
      · obtain ⟨-, hd⟩ := hH'.2 ha'
        simp only [ha, ha', ↓reduceIte, hdel]
        omega
  refine ⟨hb', ?_⟩
  simp only [gn, hgl, htime]
  unfold Time at *
  split_ifs <;> omega

theorem good_other0 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                              | .global _ => False)
    (h3 : ¬ GS5 st src ∧ ¬ GS1 st src at_) (hCs : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ gDl0 st' src at_ ≤ gDl0 st src at_ := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hF :=
      good_other_frame wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hF
  obtain ⟨hb', hgl, hme, hlc, -, hexp, -, -, -, -⟩ := hF
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  have hC :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx hcg hloc
  dsimp only at hC
  obtain ⟨hlen, hsome, -, -, -, -, hinv', -, -, -, -, -, -, -, -, -, hdl, -⟩ :=
      hC
  obtain ⟨⟨hinv, hqv, -⟩, -, -⟩ := hctx
  obtain ⟨-, -, hxl⟩ := x_logs_grow (hcore := hcore) wf pcall0 cparams crypto codec st tr qy hqv
  obtain ⟨hb, -, -, -, -, -, hstages, -⟩ := hcg
  obtain ⟨hsent, hfl, hwf⟩ := r11_stages hstages h3.1 hCs
  have hin :
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
      src) ∈ st.nodes[gLeader st]!.get!.first.second.second.inflight := by
    have := h3.2; simp only [GS1, not_not] at this; exact this
  obtain ⟨-, -, hrec, -⟩ := hfl.2.2 hin
  have hrecgrow : ∀ m, RecordedSomewhere st m →
      RecordedSomewhere (nextState wf pcall0 cparams crypto codec st tr qy)
        m := by
    rintro m ⟨h, hh1, hh2, hm⟩
    exact ⟨h, hlen ▸ hh1, (hsome h hh1).trans hh2, (hxl h ⟨hh1, hh2⟩).2.1 m hm⟩
  have hsrc' :
      at_ < (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[at_]!.isSome =
        true :=
    ⟨hb'.1, hb'.2.1⟩
  refine ⟨hb', ?_⟩
  simp only [gDl0, hgl, hlc, hexp, hme, hin, ↓reduceIte]
  apply good_gMax_mono
  intro x hx
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨hm1, hm2, hm3⟩ := Finset.mem_filter.1 hm
  have hmle := Nat.le_of_lt_succ (Finset.mem_range.1 hm1)
  have hnr : ¬ RecordedSomewhere st m := fun h => hm2 (hrecgrow m h)
  have hp := (hrec m hmle).resolve_left hnr
  have hs : Dafny.IMap.Mem st.extra.first.first.sent (m, maxEpoch st) :=
    (hsent m (hwf.2.2.1 m hp)).2 hp
  have hlow : m ≥ maxLow st := by
    rcases (maxLow_is st).2 with h0 | ⟨h, hh, hhs, hhl⟩
    · rw [h0]; exact Nat.zero_le _
    · by_contra hlt
      exact hnr ⟨h, hh, hhs,
          Or.inr (Nat.lt_of_lt_of_eq (Nat.lt_of_not_le hlt) hhl.symm)⟩
  have hnd : ¬ AllDone (nextState wf pcall0 cparams crypto codec st tr qy) m :=
      fun hall => hm2 (good_done_rec wf _ at_ m (r11_ih_nodes hinv') hsrc' hall)
  obtain ⟨d1, -, d3⟩ := hdl m ⟨hlow, hs, hnd⟩
  exact ⟨_, Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨hm1, hnr, d1⟩, rfl⟩, d3⟩

theorem r11_sent_kept_other {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (h5 : match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                              | .global _ => False)
    (n : SeqNum)
    (hn : Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st)) :
    Dafny.IMap.Mem
      (nextState wf pcall0 cparams crypto codec st tr qy).extra.first.first.sent
      (n, maxEpoch st) ∧
    ((nextState wf pcall0 cparams crypto codec st tr qy).extra.first.first.sent
      (n, maxEpoch st)).get! =
      (st.extra.first.first.sent (n, maxEpoch st)).get! := by
  obtain ⟨hx, hcs, hshape⟩ :=
      good_log_is wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hgood := r11_ih_good h4
  rw [hx]
  revert hcs hshape
  generalize lTr wf pcall0 cparams crypto codec st tr qy = ltr
  intro hcs hshape
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => simp at h1
  | local_ dest ctx l =>
    cases qy with
    | none => simp at h2
    | some q =>
      simp only at hshape h5
      have hnot : ¬ (AbstractLog.Retires (pcall0.first.first (logCodec codec))
          (lSt st).time ltr n ∧
          (match ltr.base with
           | .local_ d _ _ => d = AbstractLog.leaderOf (lSt st) (maxEpoch st)
           | .global _ => False)) := by
        rintro ⟨-, hd⟩
        rw [hshape] at hd
        simp only at hd
        rw [r11_leaderOf_lSt st _ hgood] at hd
        exact h5 hd
      have hm : ((lSt st).extra.sent (n, maxEpoch st)).isSome = true := hn
      have heq : AbstractLog.nextSent (pcall0.first.first (logCodec codec))
          (lSt st) ltr (n, maxEpoch st) =
          some ((lSt st).extra.sent (n, maxEpoch st)).get! := by
        simp only [AbstractLog.nextSent]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl ⟨hm, Or.inl hnot⟩))]
        simp only [hm, ↓reduceIte]
      simp only [AbstractLog.nextExtra, heq,
        Dafny.IMap.Mem, Option.isSome_some, Option.get!_some]
      exact ⟨trivial, rfl⟩

theorem good_other_sent {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                              | .global _ => False)
    (h3 : ¬ GS5 st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧
    CGSent wf st' src ∧ CGFlight pcall0 codec st' src at_ := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hF :=
      good_other_frame wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hF
  obtain ⟨hb', hgl, hme, hlc, -, hexp, -, hgm, -, -⟩ := hF
  obtain ⟨hctx, hcg, hloc, -, hnf⟩ := h1
  have hC :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx hcg hloc
  dsimp only at hC
  obtain ⟨hlen, hsome, -, -, -, -, hinv', -, -, -, -, -, -, -, -, -, -, -,
      -, hnewL⟩ := hC
  have hctx' := hctx
  obtain
      ⟨⟨hinv, hqv, -, hsrc, hsrcs, -, -, -, -, -, -, -, -, -, -⟩, -,
      -⟩ := hctx'
  obtain ⟨-, -, -, -, -, -, hext, -, -, -, -⟩ :=
    p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ hctx
  obtain ⟨hqs, hq⟩ :=
      qy_local_gs wf pcall0 cparams crypto codec st tr qy hqv hloc
  have hqm := qy_match_gs wf pcall0 cparams crypto codec st tr qy hloc hqs hq
  obtain ⟨-, hmrg, -⟩ :=
      state_checks_step wf pcall0 cparams crypto codec st tr qy
      hloc hqs hqm hinv
  obtain ⟨-, -, hxl⟩ := x_logs_grow (hcore := hcore) wf pcall0 cparams crypto codec st tr qy hqv
  have hkeep := r11_sent_kept_other wf pcall0 cparams crypto codec st tr qy hloc
      hqs hqm hinv h2
  have hcg' := hcg
  obtain ⟨hb, -, -, hvote, -, -, hstages, -⟩ := hcg'
  obtain ⟨hsent, hfl⟩ := cgStages_sf hstages h3
  have hwf : ¬ GSC pcall0 codec st src → CGWinFacts wf pcall0 codec st src at_ :=
    fun hCs => (r11_stages hstages h3 hCs).2.2
  have hemp : GSC pcall0 codec st src →
      st.nodes[gLeader st]!.get!.first.second.second.inflight = Dafny.Map.empty :=
    fun hCs => (r11_stages_c hstages hCs).2.2.2.2.2.1
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hb.2.2.1, hb.2.2.2.1⟩
  have hl' : gLeader st <
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
          st]!.isSome = true :=
    ⟨hlen ▸ hl.1, (hsome _ hl.1).trans hl.2⟩
  have hep : st.nodes[gLeader st]!.get!.first.second.second.epoch = maxEpoch st := by
    have := (maxEpoch_is st _ hl).1 _ hl
    have h5s := h3
    simp only [GS5, not_lt] at h5s
    omega
  have hsentiff : ∀ n : SeqNum, Dafny.IMap.Mem
        (nextState wf pcall0 cparams crypto codec st tr
        qy).extra.first.first.sent (n, maxEpoch st) ↔
          Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st) := by
    intro n
    constructor
    · intro hn
      by_contra ho
      have := hnewL n ⟨hn, ho⟩
      revert this h2
      cases tr.base <;> simp
    · intro hn; exact (hkeep n hn).1
  have hom : maxEpoch st > 0 →
      (stateMerge (pcall0.second (epochCodec codec))
        st.extra.second.priv (maxEpoch st)
        st.nodes[gLeader st]!.get!.first.second.second.ecert).isSome = true ∧
      stateMerge (pcall0.second (epochCodec codec))
        (nextState wf pcall0 cparams crypto codec st tr qy).extra.second.priv
          (maxEpoch st)
        st.nodes[gLeader st]!.get!.first.second.second.ecert =
      stateMerge (pcall0.second (epochCodec codec))
        st.extra.second.priv (maxEpoch st)
        st.nodes[gLeader st]!.get!.first.second.second.ecert := by
    intro he
    have := ((hinv.2.2.2.2.2.2.2.1 _ hl).2 (hep ▸ he)).2
    rw [hep] at this
    exact ⟨this, hmrg _ _ this⟩
  have hrecgrow : ∀ m, RecordedSomewhere st m →
      RecordedSomewhere (nextState wf pcall0 cparams crypto codec st tr qy)
        m := by
    rintro m ⟨h, hh1, hh2, hm⟩
    exact ⟨h, hlen ▸ hh1, (hsome h hh1).trans hh2, (hxl h ⟨hh1, hh2⟩).2.1 m hm⟩
  refine ⟨hb', ?_, ⟨?_, ?_, ?_⟩⟩
  · intro n hn
    simp only [hme, hgl, hlc] at hn ⊢
    rw [hsentiff]
    exact hsent n hn
  · intro k hk
    simp only [hme, hgl, hlc] at hk ⊢
    obtain ⟨f1, f2, f3, f4⟩ := hfl.1 k hk
    refine ⟨f1,
        (hkeep _ f2).1, by rw [(hkeep _ f2).2]; exact f3, fun ⟨he, hs⟩ => ?_⟩
    rw [(hom he).2] at hs ⊢
    exact f4 ⟨he, hs⟩
  · simp only [hgl, hlc]
    exact hfl.2.1
  · simp only [hgl, hlc, hexp]
    intro hin
    by_cases hCs : GSC pcall0 codec st src
    · have hin' : _ ∈ st.nodes[gLeader st]!.get!.first.second.second.inflight := hin
      rw [hemp hCs] at hin'; exact absurd hin' (Dafny.Map.not_mem_empty _)
    obtain ⟨g1, g2, g3, g4⟩ := hfl.2.2 hin
    refine ⟨g1, g2, fun m hm => (g3 m hm).imp_left (hrecgrow m), ?_⟩
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    apply hnf
    have hrecL :=
      good_rec_log wf pcall0 cparams crypto codec st tr qy _ hloc hqs hqm hinv
      (hall _ (le_refl _))
    have hheld := (hfl.1 _ hin).1
    have hdec : ∃ x, (st.extra.first.first.log
          (st.nodes[gLeader st]!.get!.first.second.second.inflight.get!
          (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
              src))).get! = some x ∧
        (st.nodes[gLeader st]!.get!.first.second.second.held.get!
          (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
              src)).1 ∈ ClientValueCodec.batchValues x := by
      clear hall hnf hgm hlc hqm hkeep
      revert hloc hq
      rcases tr with ⟨base, abs⟩
      cases base with
      | global _ => simp
      | local_ dest ctx l =>
        cases qy with
        | none => simp at hqs
        | some q =>
          intro hloc hq
          exact good_inflight_decided wf pcall0 cparams crypto codec
            st dest _ q src at_ _
            (hq dest ctx l q rfl rfl) hloc hinv ⟨hb, hvote, h3, hfl⟩ (hwf hCs)
              ⟨hin, hheld⟩ hrecL
    obtain ⟨x, hx, hxm⟩ := hdec
    have hkey := ((hinv.2.2.2.2.2.2.2.2.2.2.2.1 _ hl) _ hheld).1
    have hwfL := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hl) _ hheld
    have hsrcN : src < issuers st := hwfL.1
    obtain ⟨hfl1, hfl2⟩ := good_fold_at wf st
      (nextState wf pcall0 cparams crypto codec st tr qy).extra.first.first.log
        src (gLeader st) _
      (r11_ih_nodes hinv) ⟨hsrcN, hl⟩ g2 hext
    obtain ⟨hm', hv'⟩ := hext _ hrecL
    have hsrc' :
        at_ < (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length ∧
        (nextState wf pcall0 cparams crypto codec st tr qy).nodes[at_]!.isSome =
          true :=
      ⟨hb'.1, hb'.2.1⟩
    refine good_ready wf _ src at_ (gLeader st) _
      ⟨r11_ih_nodes hinv', hinv'.2.1⟩ hsrc' hl'
      (by rw [issuers_step]; exact hfl1)
      (by rw [issuers_step, hexp]; exact le_trans g1 hfl2)
      ⟨hm', by rw [hv', hx]; rfl⟩ ?_ hall
    rw [hv', hx, hexp]
    refine ⟨_, ClientValueCodec.mem_decodeBatch_of_mem _ _ hxm, hkey, ?_, hwfL.2⟩
    have hs1 := congrArg Prod.fst hkey
    simp only [ClientValueCodec.keyOf] at hs1
    rw [hs1, issuers_step]; exact hsrcN

theorem r11_mcNow_fresh {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : ClocksFresh st) (node : AbstractCore.Node) :
    st.time ≤ mcNow (mSt st) (mTr wf pcall0 cparams crypto codec st tr qy)
        node + st.delay + 1
    := by
  obtain ⟨hml, hmd, -⟩ := mTr_shape wf pcall0 cparams crypto codec st tr qy
  revert hml hmd h1
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => simp
  | local_ dest ctx l =>
    intro h1 hml hmd
    simp only at h1 hml hmd
    rcases hmb : (mTr wf pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy).base with
      g | ⟨mdest, mctx, ml⟩
    · rw [hmb] at hml; simp at hml
    · rw [hmb] at hmd
      simp only at hmd
      subst hmd
      have hf := h2 mdest h1
      simp only [mcNow, hmb, AbstractCore.clockAt]
      have hc : (if h : mdest ∈ (mSt st).extra.clocks then (mSt
                                                             st).extra.clocks.get mdest h
          else 0) = st.extra.first.second.second.clocks.get! mdest := by
        show (if h : mdest ∈ st.extra.first.second.second.clocks then st.extra.first.second.second.clocks.get mdest h
          else 0) = _
        rw [dite_eq_left_of_eq_true (eq_true hf.1)]
        exact Dafny.Map.get_eq_get! _ _ _
      have ht : (mSt st).time = st.time := rfl
      rw [hc, ht]
      have := hf.2
      unfold Time at *
      split_ifs <;> omega

theorem good_life_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : GBase (nextState wf pcall0 cparams crypto codec st tr qy) src at_)
    (h3 : gdTotal wf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_ ≤ gdTotal wf
        pcall0 codec st src at_) :
    CGLife wf pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy)
      src at_ := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  have hA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_
      cnt hctx hcg hloc
  dsimp only at hA
  obtain ⟨hlen, hsome, -, hdel, -, -, -, hme, -, hbs, -⟩ := hA
  obtain ⟨⟨hinv, hqv, -, -, -, -, -, -, hcap, hp, -, hagree, -⟩, hfresh, -⟩ :=
      hctx
  obtain ⟨hb, hst, hcf, hvote, hcs, hwin, hstg, hlife, hvotes⟩ := hcg
  have hbd := good_bounds wf pcall0 codec st src at_ hinv hcap
    ⟨⟨hb, hst, hcf, hvote, hcs, hwin, hstg, hvotes⟩, hagree, hp⟩
  obtain ⟨hqs, -⟩ :=
      qy_local_gs wf pcall0 cparams crypto codec st tr qy hqv hloc
  have hsv := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st tr qy hloc hqs
  have hnow :=
      r11_mcNow_fresh wf pcall0 cparams crypto codec st tr qy hloc hfresh
  intro h k ⟨hh1, hh2, hep, hk⟩
  rw [hbs, hdel]
  rw [hme] at hep
  have hh1' : h < st.nodes.length := hlen ▸ hh1
  have hh2' : st.nodes[h]!.isSome = true := (hsome h hh1').symm.trans hh2
  revert hsv hloc hnow
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => simp
  | local_ id ctx l =>
    cases qy with
    | none => simp at hqs
    | some q =>
      intro hloc hsv hnow
      simp only [StepViewsM] at hsv
      obtain ⟨-, -, -, hid, -, -, hother⟩ := hsv
      by_cases e : h = id
      · subst e
        merge_norm at hep hk ⊢
        rw [hid] at hep hk ⊢
        rcases good_since_step _ crypto _ (mSt st)
          (mTr wf pcall0 cparams crypto codec st
              ⟨.local_ h ctx l, abs⟩ (some q))
          (CoreView.mergeNode st.nodes[h]!.get!.first.second) (by
            obtain ⟨hml, -⟩ :=
              mTr_shape wf pcall0 cparams crypto codec st ⟨.local_ h ctx l, abs⟩
              (some q)
            simp only [iff_true] at hml
            exact hml) k hk with hn | ⟨hk0, hv, he⟩
        · rw [hn]
          have := hnow (CoreView.mergeNode st.nodes[h]!.get!.first.second)
          unfold Time at *
          omega
        · rw [hv]
          rw [he] at hep
          have := hlife h k ⟨hh1', hh2', hep, hk0⟩
          unfold Time at *
          (leaf_norm at *; omega)
      · rw [hother h ⟨hh1', e, hh2'⟩] at hep hk ⊢
        have := hlife h k ⟨hh1', hh2', hep, hk⟩
        unfold Time at *
        omega

theorem r11_lMerge_same {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st st' : State P1 P2 P4)
    (h1 : LOk st ∧ LOk st' ∧ gLeader st' = gLeader st ∧
        maxEpoch st' = maxEpoch st)
    (h2 : st'.nodes[gLeader st]!.get!.first.second =
        st.nodes[gLeader st]!.get!.first.second)
    (h3 : EcertInvar pcall0 codec st ∧
        st.nodes[gLeader st]!.get!.first.second.second.epoch = maxEpoch st)
    (h4 : ∀ (e0 : Nat) (p : ViewProof),
      (stateMerge (pcall0.second (epochCodec codec)) st.extra.second.priv e0
          p).isSome = true →
      stateMerge (pcall0.second (epochCodec codec)) st'.extra.second.priv e0 p =
        stateMerge (pcall0.second (epochCodec codec))
          st.extra.second.priv e0 p) : maxEpoch st > 0 →
      (lMerge pcall0 codec st).isSome = true ∧ lMerge pcall0 codec st' =
        lMerge pcall0 codec st := by
  intro he
  obtain ⟨hlok, hlok', hgl, hme⟩ := h1
  obtain ⟨hec, hep⟩ := h3
  have hs := ((hec _ hlok).2 (by rw [hep]; exact he)).2
  rw [hep] at hs
  refine ⟨hs, ?_⟩
  simp only [lMerge, hgl, hme, h2]
  exact h4 _ _ hs

theorem r11_lMerge_other {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                              | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    LOk st' ∧
    (maxEpoch st > 0 ∧ ¬ GS5 st src →
      (lMerge pcall0 codec st).isSome = true ∧ lMerge pcall0 codec st' =
        lMerge pcall0 codec st) := by
  have hF :=
      good_other_frame wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hF
  obtain ⟨hb', hgl, hme, hlc, -⟩ := hF
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  have hinv := hctx.1.1
  obtain ⟨hqs, hq⟩ :=
      qy_local_gs wf pcall0 cparams crypto codec st tr qy hctx.1.2.1 hloc
  have hqm := qy_match_gs wf pcall0 cparams crypto codec st tr qy hloc hqs hq
  obtain ⟨-, hmrg, -⟩ :=
      state_checks_step wf pcall0 cparams crypto codec st tr qy
      hloc hqs hqm hinv
  have hlok := gBase_lOk st src at_ hcg.1
  refine ⟨gBase_lOk _ src at_ hb', fun ⟨he, h5⟩ => ?_⟩
  have hep : st.nodes[gLeader st]!.get!.first.second.second.epoch = maxEpoch st := by
    have := (maxEpoch_is st _ hlok).1 _ hlok
    simp only [GS5, not_lt] at h5
    omega
  exact r11_lMerge_same pcall0 codec st _ ⟨hlok, gBase_lOk _ src at_ hb', hgl, hme⟩
    hlc ⟨hinv.2.2.2.2.2.2.2.1, hep⟩ hmrg he

theorem l_stage_other {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                              | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    (GBase st' src at_ ∧ LOk st' ∧ gLeader st' = gLeader st ∧
        maxEpoch st' = maxEpoch st) ∧
    st'.nodes[gLeader st]!.get!.first.second =
      st.nodes[gLeader st]!.get!.first.second ∧
    (rLo st' = rLo st ∧ rb st' = rb st ∧ win st' = win st) ∧
    (¬ GS5 st src → mhOf pcall0 codec st' = mhOf pcall0 codec st) ∧
    (maxEpoch st > 0 ∧ ¬ GS5 st src → lMerge pcall0 codec st' =
        lMerge pcall0 codec st) ∧
    (¬ GS5 st src → taken pcall0 codec st' = taken pcall0 codec st ∧
      fsOf pcall0 codec st' = fsOf pcall0 codec st) ∧
    caOf st' src at_ = caOf st src at_ ∧
    (GS5 st' src ↔ GS5 st src) ∧ (GS1 st' src at_ ↔ GS1 st src at_) ∧
    (¬ GS5 st src → r1 pcall0 codec st' src at_ = r1 pcall0 codec st src at_) := by
  have hF :=
      good_other_frame wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hF
  obtain ⟨hb', hgl, hme, hlc, -, hexp, h5i, hgm, h32i, h1i, -⟩ := hF
  have hLM :=
      r11_lMerge_other wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hLM
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  have hC :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx hcg hloc
  dsimp only at hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hml, -⟩ := hC
  obtain ⟨-, -, -, -, -, -, -, hpar, -⟩ :=
      p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ hctx
  intro st'
  have hrlo : rLo st' = rLo st := by simp only [rLo, st', hgl, hlc]
  have hrb : rb st' = rb st := by simp only [rb, period, hrlo, st', hpar]
  have hwin : win st' = win st := by simp only [win, hrlo, st', hpar]
  have hmh : ¬ GS5 st src → mhOf pcall0 codec st' = mhOf pcall0 codec st := by
    intro h5
    by_cases he : maxEpoch st > 0
    · have := (hLM.2 ⟨he, h5⟩).2
      simp only [mhOf, st', hme, this]
    · simp only [mhOf, st', hme, he, false_and, ↓reduceIte]
  have hlm : maxEpoch st > 0 ∧ ¬ GS5 st src → lMerge pcall0 codec st' =
      lMerge pcall0 codec st := fun h => (hLM.2 h).2
  have htk : ¬ GS5 st src → taken pcall0 codec st' = taken pcall0 codec st := by
    intro h5
    by_cases he : maxEpoch st > 0
    · simp only [taken, st', hgl, hlc, hme, hlm ⟨he, h5⟩]
    · simp only [taken, st', hgl, hlc, hme, he, false_and, ↓reduceIte]
  have hfs : ¬ GS5 st src → fsOf pcall0 codec st' = fsOf pcall0 codec st := by
    intro h5
    by_cases he : maxEpoch st > 0
    · simp only [fsOf, st', hgl, hlc, hme, hlm ⟨he, h5⟩, htk h5]
    · simp only [fsOf, st', hgl, hlc, hme, he, false_and, ↓reduceIte, htk h5]
  have hca :
      caOf st' src at_ = caOf st src at_ := by simp only [caOf, st', hgl, hlc, hexp]
  refine ⟨⟨hb', gBase_lOk _ src at_ hb', hgl, hme⟩, hlc, ⟨hrlo, hrb, hwin⟩,
    hmh, hlm, fun h5 => ⟨htk h5, hfs h5⟩, hca, h5i, h1i, ?_⟩
  intro h5; simp only [r1, hmh h5, hfs h5, hca, hwin]

theorem gdTotal_le {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ : NodeID) (h1 : GBase st src at_ ∧ GBase st' src at_)
    (h2 : st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
        st'.delay = st.delay)
    (h3 : GS5 st' src ↔ GS5 st src)
    (h4 : GSC pcall0 codec st' src ↔ GSC pcall0 codec st src)
    (h5 : GS1 st' src at_ ↔ GS1 st src at_)
    (h6 : GS5 st src → gDl5 pcall0 codec st' ≤ gDl5 pcall0 codec st)
    (h7 : GSC pcall0 codec st src → dC pcall0 codec st' ≤ dC pcall0 codec st)
    (h10 : ¬ GS5 st src ∧ ¬ GSC pcall0 codec st src ∧ GS1 st src at_ →
      d1 pcall0 codec st' src at_ ≤ d1 pcall0 codec st src at_)
    (h11 : ¬ GS5 st src ∧ ¬ GSC pcall0 codec st src ∧ ¬ GS1 st src at_ →
      gDl0 st' src at_ ≤ gDl0 st src at_) :
    gdTotal wf pcall0 codec st' src at_ ≤ gdTotal wf pcall0 codec st src at_ := by
  obtain ⟨hp, hd⟩ := h2
  have hP := r11_params_same st st' ⟨hp, hd⟩
  have hPc := params_same_c st st' ⟨hp, hd⟩
  by_cases g5 : GS5 st src
  · rw [gdTotal_5 wf pcall0 codec st' src at_ (h3.2 g5),
      gdTotal_5 wf pcall0 codec st src at_ g5, hP.1.2.1, hPc.2.2]
    have := h6 g5; omega
  have g5' : ¬ GS5 st' src := fun h => g5 (h3.1 h)
  by_cases gc : GSC pcall0 codec st src
  · rw [gdTotal_c wf pcall0 codec st' src at_ (h4.2 gc),
      gdTotal_c wf pcall0 codec st src at_ gc, hP.2.1.2.1]
    have := h7 gc; omega
  have gc' : ¬ GSC pcall0 codec st' src := fun h => gc (h4.1 h)
  by_cases g1 : GS1 st src at_
  · rw [gdTotal_1 wf pcall0 codec st' src at_ ⟨g5', gc', h5.2 g1⟩,
      gdTotal_1 wf pcall0 codec st src at_ ⟨g5, gc, g1⟩]
    exact h10 ⟨g5, gc, g1⟩
  · rw [gdTotal_0 wf pcall0 codec st' src at_ ⟨g5', gc', fun h => g1 (h5.1 h)⟩,
      gdTotal_0 wf pcall0 codec st src at_ ⟨g5, gc, g1⟩]
    exact h11 ⟨g5, gc, g1⟩

theorem d1_le {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ : NodeID) (h1 : GBase st src at_ ∧ GBase st' src at_)
    (h2 : st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
        st'.delay = st.delay)
    (h3 : r1 pcall0 codec st' src at_ = r1 pcall0 codec st src at_ ∧
        caOf st' src at_ = caOf st src at_)
    (h4 : (fsOf pcall0 codec st' ≥ win st') ↔ (fsOf pcall0 codec st ≥ win st))
    (h5 : roundD pcall0 codec st' src ≤ roundD pcall0 codec st src)
    (h6 : gn st' src ≤ gn st src) :
    d1 pcall0 codec st' src at_ ≤ d1 pcall0 codec st src at_ := by
  obtain ⟨hp, hd⟩ := h2
  have hP := r11_params_same st st' ⟨hp, hd⟩
  simp only [d1, h3.1, h3.2, h4, hP.1.2.2, hP.1.2.1, hP.2.1.1]
  split
  · omega
  · omega

theorem cgWinFacts_other {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                              | .global _ => False)
    (h3 : ¬ GS5 st src) (hCs : ¬ GSC pcall0 codec st src) :
    GBase (nextState wf pcall0 cparams crypto codec st tr qy) src at_ ∧
    CGWinFacts wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
  have hL := l_stage_other wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hL
  obtain ⟨⟨hb', -, hgl, hme⟩, hlc, ⟨hrlo, -, hwin⟩, hmt, hlm, hfs, -, -, -, -⟩ := hL
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  obtain ⟨-, -, -, -, -, -, -, hpar, -⟩ :=
      p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ hctx
  have hC :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx hcg hloc
  dsimp only at hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnewL⟩ := hC
  obtain ⟨-, -, hwf⟩ := r11_stages hcg.2.2.2.2.2.2.1 h3 hCs
  have hold : ∀ n : SeqNum, Dafny.IMap.Mem
        (nextState wf pcall0 cparams crypto codec st tr
        qy).extra.first.first.sent (n, maxEpoch st) →
          Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st) := by
    intro n hn
    by_contra ho
    have := hnewL n ⟨hn, ho⟩
    revert this h2
    cases tr.base <;> simp
  obtain ⟨w1, w2, w3, w4, w6, w7, w8⟩ := hwf
  refine ⟨hb', ?_⟩
  have hth := hmt h3
  by_cases he : maxEpoch st > 0
  · have hlm' := hlm ⟨he, h3⟩
    simp only [CGWinFacts, hme, hgl, hlc, hlm', hwin, hfs h3, hth, hrlo,
      hpar]
    exact ⟨w1, fun n hn => w2 n (hold n hn), w3, w4, w6, w7, w8⟩
  · have hne :
        ¬ maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) > 0 := by
      rw [hme]; exact he
    simp only [CGWinFacts, hme, hgl, hlc, hwin, hfs h3, hth, he, hrlo,
      hpar, false_and, false_imp_iff, true_and, or_false] at w1 w6 w7 w8 ⊢
    exact ⟨fun n hn => w2 n (hold n hn), w3, w4, w6, w7, w8⟩

theorem gsc_other_iff {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                              | .global _ => False) :
    GSC pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) src ↔
      GSC pcall0 codec st src := by
  have hL := l_stage_other wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hL
  obtain ⟨⟨-, -, -, hme⟩, -, ⟨hrlo, -, -⟩, -, hlm, -, -, h5i, -, -⟩ := hL
  unfold GSC
  rw [hrlo, hme]
  constructor
  · rintro ⟨a, b, c, d⟩
    have a' : ¬ GS5 st src := fun h => a (h5i.2 h)
    rw [hlm ⟨b, a'⟩] at c d
    exact ⟨a', b, c, d⟩
  · rintro ⟨a, b, c, d⟩
    rw [← hlm ⟨b, a⟩] at c d
    exact ⟨fun h => a (h5i.1 h), b, c, d⟩

theorem good_other_c {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                              | .global _ => False)
    (h3 : GSC pcall0 codec st src) :
    GBase (nextState wf pcall0 cparams crypto codec st tr qy) src at_ ∧
    CGFactsC wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
  have hL := l_stage_other wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hL
  obtain ⟨⟨hb', -, hgl, hme⟩, hlc, -, -, hlm, -, -, -, -, -⟩ := hL
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  obtain ⟨-, -, -, -, -, -, -, hpar, -⟩ :=
      p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ hctx
  have hGC :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx hcg hloc
  dsimp only at hGC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnewL⟩ := hGC
  obtain ⟨-, -, hfc⟩ := r11_stages_c hcg.2.2.2.2.2.2.1 h3
  have hold : ∀ n : SeqNum, Dafny.IMap.Mem
        (nextState wf pcall0 cparams crypto codec st tr
        qy).extra.first.first.sent (n, maxEpoch st) →
          Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st) := by
    intro n hn
    by_contra ho
    have := hnewL n ⟨hn, ho⟩
    revert this h2
    cases tr.base <;> simp
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := hfc
  refine ⟨hb', ?_⟩
  have hlm' := hlm ⟨h3.2.1, h3.1⟩
  simp only [CGFactsC, hme, hgl, hlc, hlm', hpar]
  exact ⟨w1, fun n hn => w2 n (hold n hn), w3, w4, w5, w6, w7⟩

theorem cgVotes_of {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4)
    (h1 : InvarHelper wf pcall0 codec st ∧ LOk st) : CGVotes st := by
  obtain ⟨hinv, hlok⟩ := h1
  have hvi : VotesIncomplete st :=
      hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2
  intro hagree c hc
  exact hvi hagree (gLeader st) c ⟨hlok.1, hlok.2, hc⟩

theorem ts_step_other {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (h : NodeID)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                             | .global _ => False))
    (h3 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        (match tr.base with | .local_ dest _ _ => h ≠ dest | .global _ => True))
      :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    (GBase st' src at_ ∧ gLeader st' = gLeader st ∧ rb st' = rb st) ∧
    (st'.nodes.length = st.nodes.length ∧ st'.nodes[h]!.isSome = true) ∧
    ts st' src h ≤ ts st src h := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hF :=
      good_other_frame wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  have hN :=
      (good_other_n wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2).2
  dsimp only at hF hN
  obtain ⟨hb', hgl, -, hLn, hLl, -⟩ := hF
  obtain ⟨hP2, hCG, hloc, -, -⟩ := h1
  have hIH := hP2.1.1
  have hGI : GoodInvar st := hIH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCF : ClocksFresh st := hP2.2.1
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hLOk : LOk st := gBase_lOk st src at_ hCG.1
  have hDB := (dueBound_in st (gLeader st) ⟨hGI, hCF⟩ hLOk).1
  have hTM := ts_maps_other (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h
      ⟨hloc, hQ.1⟩ ⟨hLOk, h2⟩ h3
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ dest ctx lt =>
  simp only at h2 h3 hloc
  have hl :=
    mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩
    qy (gLeader st) ⟨hloc, hQ.1⟩ ⟨hLOk.1, hLOk.2, fun e => h2 (Eq.symm e)⟩
  have hh :=
      mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩
      qy h ⟨hloc, hQ.1⟩ h3
  have hFr :=
      step_frame wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩ qy
  have hM := mc_local wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ qy hloc hQ.1
  simp only [false_and, ↓reduceIte] at hl hh hFr hM hTM ⊢
  generalize nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ qy = st' at *
  have hRB : rb st' = rb st := by simp only [rb, rLo, period, hgl, hLl, hM.1]
  have hRL : rLh st' h = rLh st h := by
    unfold rLh; rw [hh.2.2.1, hgl, hFr.2.1, hM.1]
  refine ⟨⟨hb', hgl, hRB⟩, ⟨hh.1, hh.2.1⟩, ?_⟩
  exact ts_mono_pure st st' src at_ h ⟨hCG.1, hb', hgl⟩
    ⟨h3.1, h3.2.1, hh.1, hh.2.1⟩ hLl
    (by rw [hLn]) ⟨hFr.2.2.2.2, hFr.2.1, hM.1⟩ (by rw [hh.2.2.1]) (le_of_eq hRL)
    (fun _ => le_of_eq hl.2.2.2.2.2) hN ⟨hTM.1, hTM.2.1⟩ hTM.2.2 hDB

private theorem tsr_lh_step {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : NodeID) (hL : gLeader st' = gLeader st) (hD : st'.delay = st.delay)
    (hP : st'.extra.first.second.second.params = st.extra.first.second.second.params)
    (hlow : st'.nodes[h]!.get!.first.second.first.ledger.low ≥
        st.nodes[h]!.get!.first.second.first.ledger.low)
    (hA : gLeader st ∈ st'.nodes[h]!.get!.first.second.first.answered →
      gLeader st ∈ st.nodes[h]!.get!.first.second.first.answered ∧
      st'.nodes[h]!.get!.first.second.first.answered.get! (gLeader st) =
        st.nodes[h]!.get!.first.second.first.answered.get! (gLeader st)) :
    rLh st' h ≤ rLh st h := by
  unfold rLh
  simp only [hL, hD, hP]
  split_ifs with h1 h2
  · obtain ⟨_, he⟩ := hA h1.1
    rw [he]
  · obtain ⟨hm, he⟩ := hA h1.1
    exact absurd ⟨hm, by rw [← he]; gsh_omega⟩ h2
  · exact Nat.zero_le _
  · exact le_rfl

private theorem ts_ans_le {P1 P2 P4 : Type} (st : State P1 P2 P4) (th x : Nat)
    (hLOk : LOk st) (hx : x ≥ th)
    (hm : Dafny.IMap.Mem st.extra.first.second.first.stablereach (gLeader st, x)) :
    AnsAny st th ∧
      ans st th ≤ (st.extra.first.second.first.stablereach (gLeader st, x)).get! := by
  have hA : AnsAny st th := ⟨x, hx, hm⟩
  obtain ⟨v, hv⟩ := ans_exists st th x hLOk ⟨hx, hm⟩
  refine ⟨hA, ?_⟩
  unfold ans
  simp only [hA, ↓reduceIte, show ∃ v, AnsIs st th v from ⟨v, hv⟩, ↓reduceDIte]
  exact (Classical.choose_spec (show ∃ v, AnsIs st th v from ⟨v, hv⟩)).2 x
      ⟨hx, hm⟩
theorem mc_timeout_keeps_c {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2) (dest : Nat)
    (c : CoreAPI.Context)
    (t : Time) (abs : AbstractCore.ExtraTransition P2)
    (node : AbstractCore.Node) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst
      ⟨.local_ dest c (.timeout t), abs⟩ node
    n'.ledger = node.ledger := by
  simp only [AbstractCore.nextNodeLocal]
  split
  · rfl
  · simp only [AbstractCore.suspect]
    split_ifs <;> rfl

theorem ts_step_h {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (th : Nat)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                             | .global _ => False))
    (h3 : th ≥ rb st ∧
      (match tr.base with | .local_ dest _ _ => dest ∈ cands st th
                           | .global _ => False) ∧
      period st > 0)
    (h4 : RoundFactsSH wf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ h _ _ =>
      (GBase st' src at_ ∧ gLeader st' = gLeader st ∧ rb st' = rb st) ∧
      (st'.nodes.length = st.nodes.length ∧ st'.nodes[h]!.isSome = true) ∧
      (ts st' src h ≤ ts st src h ∨
        (AnsAny st' th ∧ max2 (ans st' th + 1) st'.time ≤ ts st src h))
    | .global _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hF :=
      good_other_frame wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  have hN :=
      (good_other_n wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2).2
  dsimp only at hF hN
  obtain ⟨hb', hgl, -, hLn, hLl, -⟩ := hF
  obtain ⟨hth, h3, hper⟩ := h3
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hIH := hP2.1.1
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hLOk : LOk st := gBase_lOk st src at_ hCG.1
  have hLOk' : LOk (nextState wf pcall0 cparams crypto codec st tr qy) :=
      gBase_lOk _ src at_ hb'
  have hGI : GoodInvar st := hIH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCF : ClocksFresh st := hP2.2.1
  have hRF : RoundFactsSH wf pcall0 codec st src at_ := ⟨hIH, hCG.1, hCF⟩
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ h ctx lt =>
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  simp only at h2 h3 hloc hQ
  have hc := Finset.mem_filter.mp h3
  have hhr := Finset.mem_range.mp hc.1
  have hTS := ts_in wf pcall0 codec st src at_ h hRF ⟨hhr, hc.2.1⟩
  have hl :=
    mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
    (some q) (gLeader st) ⟨hloc, rfl⟩ ⟨hLOk.1, hLOk.2, fun e => h2 (Eq.symm e)⟩
  have hS := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) ⟨hloc, rfl⟩
  have hM := mc_local wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) hloc rfl
  have hNB := mc_not_both_at wf pcall0 cparams crypto codec st
    ⟨.local_ h ctx lt, ab⟩ (some q) ⟨hloc, rfl⟩ hQ.2
  have hMS := mTr_shape wf pcall0 cparams crypto codec st
      ⟨.local_ h ctx lt, ab⟩ (some q)
  simp only at hl hS hM hNB hMS hLOk' ⊢
  generalize nextState wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) = st' at *
  generalize mTr wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      (some q) = mtr at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact hS.2.2.2.elim
  | local_ mdest mctx mlt =>
  obtain ⟨⟨hX, hTm, hDm, hSm⟩, hLen, hAll, hmd, -, hCk, hFe, -, hSt, hCl, hLen',
      hhs', hNL, hT', hD'⟩ := hS
  subst hmd
  have hhm : (mSt st).nodes[mdest]!.isSome = true :=
      (hAll mdest hhr).1.trans hloc.2
  have hn : (mSt st).nodes[mdest]!.get! = CoreView.mergeNode st.nodes[mdest]!.get!.first.second :=
      (hAll mdest hhr).2 hloc.2
  have hLms : (mSt st).nodes[gLeader st]!.isSome = true :=
      (hAll _ hLOk.1).1.trans hLOk.2
  have hmloc : mdest < (mSt st).nodes.length ∧
      (mSt st).nodes[mdest]!.isSome = true := ⟨by rw [hLen]; exact hhr, hhm⟩
  have hDB1 := (dueBound_in st (gLeader st) ⟨hGI, hCF⟩ hLOk).1
  have hDBeq := hl.2.2.2.2.2
  have hRB : rb st' = rb st := by simp only [rb, rLo, period, hgl, hLl, hM.1]
  suffices hfin : ts st' src mdest ≤ ts st src mdest ∨
      (AnsAny st' th ∧ max2 (ans st' th + 1) st'.time ≤ ts st src mdest) by
    exact ⟨⟨hb', hgl, hRB⟩, ⟨hLen', hhs'⟩, hfin⟩
  have hRB0 : 0 < rb st ∧
      rb st ≤ st.nodes[mdest]!.get!.first.second.first.ledger.low := by
    refine ⟨?_, le_trans hth hc.2.2⟩
    simp only [rb]; gsh_omega
  have hMono :
        (∀ c : Nat, 0 < c ∧ c ≤ st.nodes[mdest]!.get!.first.second.first.ledger.low →
        ¬ AbstractCore.DeliversVote
          (mpc pcall0 codec) crypto (mSt st)
          ⟨.local_ mdest mctx mlt, mab⟩ (gLeader st, mdest, c)) →
      AsksKept st st' mdest → rLh st' mdest ≤ rLh st mdest →
      st'.nodes[mdest]!.get!.first.second.first.ledger.low ≥
        st.nodes[mdest]!.get!.first.second.first.ledger.low →
      ts st' src mdest ≤ ts st src mdest := by
    intro hv hAK hR hlo
    have hk := ck_kept (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ mdest mctx mlt, mab⟩ (gLeader st, mdest, rb st) hmloc hmloc
        (hv (rb st) hRB0)
    simp only [hX, ← hCk, hTm, hDm] at hk
    exact ts_mono_pure st st' src at_ mdest ⟨hCG.1, hb', hgl⟩
      ⟨hhr, hloc.2, hLen', hhs'⟩ hLl
      (by rw [hLn]) ⟨hT', hD', hM.1⟩ hlo hR (fun _ => le_of_eq hDBeq) hN
      ⟨hk.1, fun hnm => le_of_eq (hk.2.1 ⟨hnm.2, hnm.1⟩)⟩ hAK.2 hDB1
  have hLowNT : (∀ t, mlt ≠ .timeout t) →
      st'.nodes[mdest]!.get!.first.second.first.ledger.low ≥
        st.nodes[mdest]!.get!.first.second.first.ledger.low := by
    intro hnt
    have hL := mc_ledger (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ mdest mctx mlt, mab⟩ (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) trivial
    simp only at hL
    merge_norm
    rw [hNL, hL]
    split_ifs with hif
    · cases mlt with
      | timeout t => exact absurd rfl (hnt t)
      | _ => exact hif.elim
    have := step_stop mctx.wellformed (mSt st).extra.params.issuers
      (mSt st).extra.params.period
      st.nodes[mdest]!.get!.first.second.first.ledger (mctx.record) (mctx.run)
    have := (ledgerAfter_grows (lpc pcall0 codec)
      (mSt st).extra.priv
      (ExecutionLedger.step mctx.wellformed (mSt st).extra.params.issuers
        (mSt st).extra.params.period
        st.nodes[mdest]!.get!.first.second.first.ledger (mctx.record)
          (mctx.run)).1 (mctx.stable)).2.1
    simp only at *
    (leaf_norm at *; gsh_omega)
  cases mlt with
  | timeout t =>
    have hK :=
      mc_timeout_keeps_c (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      mdest mctx t mab (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)
    simp only at hK
    have hans :=
      gsh_timeout_answered (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      mdest mctx t mab (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)
    have hlo : st'.nodes[mdest]!.get!.first.second.first.ledger.low =
        st.nodes[mdest]!.get!.first.second.first.ledger.low := by merge_norm; rw [hNL, hK]
    have hR := tsr_lh_step st st' mdest hgl hD' hM.1 (le_of_eq hlo.symm)
      (fun hm => by merge_norm at hm ⊢; rw [hNL, hans] at hm ⊢; exact ⟨hm, rfl⟩)
    have hAK := asksKept_at (mpc pcall0 codec) crypto
      (coreCodec codec) st st' (mSt st)
      ⟨.local_ mdest mctx (.timeout t), mab⟩ mdest
        ⟨hLOk, by rw [hLen]; exact hLOk.1⟩
      ⟨hhr, hloc.2, by rw [hLen]; exact hhr, hhm⟩ hmloc hX hCk hFe
      ⟨fun c _ hdv => by simp [AbstractCore.DeliversVote, EnumeratedNetwork.transitionEvent] at hdv,
       fun hc => by simp [EnumeratedNetwork.transitionEvent] at hc⟩
    exact Or.inl (hMono
      (fun c _ hdv => by
          simp [AbstractCore.DeliversVote, EnumeratedNetwork.transitionEvent]
           at hdv)
      hAK hR (le_of_eq hlo.symm))
  | interrupt =>
    have hP := mc_post (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ mdest mctx .interrupt, mab⟩ (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)
        (fun h => h)
    simp only at hP
    have hans : st'.nodes[mdest]!.get!.first.second.first.answered =
        st.nodes[mdest]!.get!.first.second.first.answered := by
      merge_norm
      rw [hNL, hP.2.2.2.2.2.2.2.2.2.2]
      simp [mcAnswered, AbstractCore.answered,
        AbstractCore.staleAsker, EnumeratedNetwork.transitionEvent]
    have hlo := hLowNT (fun t h => by cases h)
    have hR := tsr_lh_step st st' mdest hgl hD' hM.1 hlo
      (fun hm => by rw [hans] at hm ⊢; exact ⟨hm, rfl⟩)
    have hAK := asksKept_at (mpc pcall0 codec) crypto
      (coreCodec codec) st st' (mSt st)
      ⟨.local_ mdest mctx .interrupt, mab⟩ mdest
        ⟨hLOk, by rw [hLen]; exact hLOk.1⟩
      ⟨hhr, hloc.2, by rw [hLen]; exact hhr, hhm⟩ hmloc hX hCk hFe
      ⟨fun c _ hdv => by simp [AbstractCore.DeliversVote, EnumeratedNetwork.transitionEvent] at hdv,
       fun hc => by simp [EnumeratedNetwork.transitionEvent] at hc⟩
    exact Or.inl (hMono
      (fun c _ hdv => by
          simp [AbstractCore.DeliversVote, EnumeratedNetwork.transitionEvent]
           at hdv)
      hAK hR hlo)
  | message cr sr msg ps =>
    have hevt : EnumeratedNetwork.transitionEvent crypto
        (.local_ mdest mctx (.message cr sr msg ps)) =
        .message msg (EnumeratedNetwork.signMessages crypto ps sr) := rfl
    have hNB' : ((mpc pcall0 codec).ckvote
        (mSt st).extra.priv msg
        (EnumeratedNetwork.signMessages crypto ps sr)).isSome = true →
        ((mpc pcall0 codec).fetch msg).isNone =
          true := by
      cases lt with
      | message cr' sr' msg' ps' =>
        simp only at hMS
        have he := hMS.2.2.2
        rw [← he, hevt] at hNB
        exact hNB
      | interrupt => exact False.elim (by simpa using hMS.2.2)
      | timeout _ => exact False.elim (by simpa using hMS.2.2)
    have hlo := hLowNT (fun t h => by cases h)
    have hP := mc_post (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩
        (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) (fun h => h)
    simp only at hP
    have hans : st'.nodes[mdest]!.get!.first.second.first.answered =
        AbstractCore.answered (mpc pcall0 codec)
          (mSt st).extra.priv (mSt st).extra.params (mSt st).nodes.length
            (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) mdest
          (.message msg (EnumeratedNetwork.signMessages crypto ps sr))
          (mcNow (mSt st) ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩
            (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)) := by
      merge_norm
      rw [hNL, hP.2.2.2.2.2.2.2.2.2.2]
      rfl
    by_cases hY :
        AbstractCore.staleAsker (mpc pcall0 codec)
        (mSt st).extra.priv
        (mSt st).nodes.length (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) mdest
        (.message msg (EnumeratedNetwork.signMessages crypto ps sr)) = some (gLeader st) ∧
      AbstractCore.MayAnswer (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)
        (mSt st).extra.params (gLeader st)
        (mcNow (mSt st) ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩
            (CoreView.mergeNode st.nodes[mdest]!.get!.first.second))
    ·
      have hSS : AbstractCore.SendsStable
          (mpc pcall0 codec) crypto (mSt st)
          ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩
          (gLeader st, st.nodes[mdest]!.get!.first.second.first.ledger.low) := by
        refine Or.inl ?_
        unfold AbstractCore.SendsStableAns
        simp only [hn]
        exact ⟨hY.1, hY.2, rfl⟩
      have hSK := (st_kept (mpc pcall0 codec) crypto
        (coreCodec codec) (mSt st)
        ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩
        (gLeader st, st.nodes[mdest]!.get!.first.second.first.ledger.low) hmloc
        ⟨by rw [hLen]; exact hLOk.1, hLms⟩ (fun hD => h2 hD.1)).2.2
        ⟨by rw [hSm]; exact hP2.1.2.2.1, hSS⟩
      rw [← hSt, hTm, hDm] at hSK
      have hAl :=
        ts_ans_le st' th st.nodes[mdest]!.get!.first.second.first.ledger.low hLOk'
        hc.2.2 (by rw [hgl]; exact hSK.1)
      rw [hgl] at hAl
      refine Or.inr
        ⟨hAl.1, gsh_max2_le _ _ _ (by have := hSK.2; have := hAl.2; gsh_omega)
        (by rw [hT']; gsh_omega)⟩
    ·
      have hAk : gLeader st ∈ st'.nodes[mdest]!.get!.first.second.first.answered →
          gLeader st ∈ st.nodes[mdest]!.get!.first.second.first.answered ∧
          st'.nodes[mdest]!.get!.first.second.first.answered.get! (gLeader st) =
            st.nodes[mdest]!.get!.first.second.first.answered.get! (gLeader st) := by
        rw [hans]
        unfold AbstractCore.answered
        simp only
        split
        next av hav =>
          split_ifs with hmay
          · exact gsh_answered_insert_keep _ av (gLeader st) _
              (fun e => hY ⟨by rw [hav, e], by rw [← e]; exact hmay⟩)
          · exact fun hm => ⟨hm, rfl⟩
        · exact fun hm => ⟨hm, rfl⟩
      have hR := tsr_lh_step st st' mdest hgl hD' hM.1 hlo hAk
      by_cases hdvdf :
          (∃ c, 0 < c ∧ c ≤ st.nodes[mdest]!.get!.first.second.first.ledger.low ∧
          AbstractCore.DeliversVote
            (mpc pcall0 codec) crypto (mSt st)
            ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩
              (gLeader st, mdest, c)) ∨
        (∃ s, s < st.nodes[mdest]!.get!.first.second.first.ledger.low ∧
          (mpc pcall0 codec).fetch msg =
            some (gLeader st, s))
      ·
        have hlL :
            gLeader st < (mSt st).nodes.length := by rw [hLen]; exact hLOk.1
        have hSA : AbstractCore.staleAsker
            (mpc pcall0 codec) (mSt st).extra.priv
            (mSt st).nodes.length (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) mdest
            (.message msg (EnumeratedNetwork.signMessages crypto ps sr)) =
              some (gLeader st) := by
          rcases hdvdf with ⟨c, hc0, hcl, hdv⟩ | ⟨s, hs, hf⟩
          · simp only [AbstractCore.DeliversVote, hevt] at hdv
            exact staleAsker_l _ _ _ _ mdest _ (gLeader st) c
              ⟨hlL, fun e => h2 (Eq.symm e), hc0, hcl⟩
              (Or.inl ⟨hdv.2.1, hdv.2.2.1, hdv.2.2.2, hNB' hdv.2.1⟩)
          · exact staleAsker_l _ _ _ _ mdest _ (gLeader st) 1
              ⟨hlL, fun e => h2 (Eq.symm e), Nat.one_pos, by (leaf_norm at *; gsh_omega)⟩
                (Or.inr ⟨s, hs, hf⟩)
        have hnm := fun hm => hY ⟨hSA, hm⟩
        have hnow := mcNow_fresh st (mSt st)
          ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩
          (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) hCF hloc ⟨hX, hTm⟩
        have hlt : st.time < rLh st mdest := by
          simp only [AbstractCore.MayAnswer, not_or, not_not, not_lt,
              imp_false] at hnm
          obtain ⟨hm1, hm2, hm3⟩ := hnm
          unfold rLh
          rw [ite_eq_left ⟨hm1, hm2⟩]
          rw [hX] at hm3
          (leaf_norm at *; gsh_omega)
        exact Or.inl (ts_limited wf pcall0 codec st st' src at_ mdest ⟨h4, hCG.1⟩
          ⟨hhr, hloc.2, hLen', hhs'⟩ ⟨hT', hD', hM.1⟩ ⟨hlt, hR⟩)
      · have hAK := asksKept_at (mpc pcall0 codec) crypto
          (coreCodec codec) st st'
          (mSt st) ⟨.local_ mdest mctx (.message cr sr msg ps), mab⟩ mdest
          ⟨hLOk, by rw [hLen]; exact hLOk.1⟩
            ⟨hhr, hloc.2, by rw [hLen]; exact hhr, hhm⟩ hmloc hX hCk hFe
          ⟨fun c hc hdv => hdvdf (Or.inl ⟨c, hc.1, hc.2, hdv⟩),
           fun hcd => hdvdf (Or.inr hcd.2)⟩
        exact Or.inl
            (hMono (fun c hc hdv => hdvdf (Or.inl ⟨c, hc.1, hc.2, hdv⟩)) hAK hR
            hlo)

theorem vh_step_other {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (h : NodeID)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                             | .global _ => False))
    (h3 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        (match tr.base with | .local_ dest _ _ => h ≠
                             dest | .global _ => False)) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    RFrame st st' ∧ st'.nodes.length = st.nodes.length ∧
      st'.nodes[h]!.isSome = true ∧
    vh pcall0 codec st' h ≤ vh pcall0 codec st h :=
  vh_step_other_of wf pcall0 cparams crypto codec st tr qy src at_ cnt h h1 h2 h3
    (good_other_frame wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2).2.1

theorem vh_h_setup {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                             | .global _ => False) ∧ period st > 0) :
    match tr.base with
    | .local_ dest _ _ => VhHFacts wf pcall0 codec st
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_ dest
    | .global _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨h2, hper⟩ := h2
  have hF :=
      good_other_frame wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hF
  obtain ⟨hb', hgl, -, hLn, hLl, -⟩ := hF
  obtain ⟨hP2, hCG, hloc, -, -⟩ := h1
  have hC :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hP2 hCG hloc
  dsimp only at hC
  obtain ⟨hlen, hsome, htime, hdel, -, hCF', hIH', -⟩ := hC
  have hIH := hP2.1.1
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hLOk : LOk st := gBase_lOk st src at_ hCG.1
  have hLOk' : LOk (nextState wf pcall0 cparams crypto codec st tr qy) :=
      gBase_lOk _ src at_ hb'
  have hGI : GoodInvar st := hIH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTI : TimeInvar st := hIH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNO : NodesOk wf st := hIH.2.2.2.1
  have hGI' := hIH'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTI' := hIH'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNO' := hIH'.2.2.2.1
  have hCF : ClocksFresh st := hP2.2.1
  have hstab : st.stable = true := hP2.1.2.2.1
  have hDO :=
      decOk_step wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc hIH
  have hDl := (dueBound_in st (gLeader st) ⟨hGI, hCF⟩ hLOk).1
  have hRBm := rb_mod st ⟨hTI, hLOk, hper⟩
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ h ctx lt =>
  simp only at h2 hloc hQ ⊢
  have hDh := (dueBound_in st h ⟨hGI, hCF⟩ hloc).1
  have hl :=
    mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
    qy (gLeader st) ⟨hloc, hQ.1⟩ ⟨hLOk.1, hLOk.2, fun e => h2 (Eq.symm e)⟩
  have hM := mc_local wf pcall0 cparams crypto codec st
      ⟨.local_ h ctx lt, ab⟩ qy hloc hQ.1
  have hS := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩
      qy ⟨hloc, hQ.1⟩
  simp only at hl hM hS hDO
  generalize nextState wf pcall0 cparams crypto codec st
      ⟨.local_ h ctx lt, ab⟩ qy = st' at *
  generalize mTr wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, ab⟩ qy =
      mtr at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact hS.2.2.2.elim
  | local_ mdest mctx mlt =>
  obtain ⟨-, -, -, hmd, -, -, -, -, -, -, hLen', hhs', hNL, hT', hD'⟩ := hS
  subst hmd
  have hG := mc_exec_grows (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    ⟨.local_ mdest mctx mlt, mab⟩ (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) trivial
  simp only at hG
  rw [← hNL] at hG
  have hPer : period st' = period st := by simp only [period, hM.1]
  have hRF : RFrame st st' := by
    refine ⟨hLOk, hLOk', hgl, ?_, hT', hD', hM.1⟩
    unfold rLo; rw [hgl, hLl]
  have hlh := (l_node_time st mdest hTI hloc).2 hper
  have hlh' :=
      (l_node_time st' mdest hTI' ⟨by rw [hLen']; exact hloc.1, hhs'⟩).2
      (by rw [hPer]; exact hper)
  rw [hPer] at hlh'
  have hX := ((hNO mdest) hloc).1.2.2.2.1
  have hX' := ((hNO' mdest) ⟨by rw [hLen']; exact hloc.1, hhs'⟩).1.2.2.2.1
  exact ⟨hRF, hLen', hloc.1, hloc.2, hhs', h2, hper, hLn, hl.2.2.2.2.2,
    ⟨hIH, hCG.1, hCF⟩, ⟨hIH', hb', hCF'⟩, hGI, hGI', hTI, hTI', hCF',
      hstab, hDl, hDh, hDO,
    hX, hX', hG.1, hG.2, hRBm.1, hRBm.2, hlh, hlh'⟩

local macro "tomega" : tactic =>
  `(tactic| ((try simp only [Time, NodeID, SeqNum, Counter] at *) <;> omega))

private theorem le_max2_right' (a b : Nat) :
    b ≤ max2 a b := by unfold max2; split <;> tomega

private theorem le_max2_left' (a b : Nat) :
    a ≤ max2 a b := by unfold max2; split <;> tomega

private theorem max2_le' {x a b : Nat} (h1 : a ≤ x) (h2 : b ≤ x) :
    max2 a b ≤ x := by
  unfold max2; split <;> tomega

private theorem wg_max_le (xs : Finset Nat) (b : Nat)
    (h : ∀ y, y ∈ xs → y ≤ b) : gMax xs ≤ b := by
  by_cases he : xs = ∅
  · rw [(gMax_spec xs).1 he]; exact Nat.zero_le _
  · exact h _ ((gMax_spec xs).2 he).1

private theorem wg_max_ge (xs : Finset Nat) (y : Nat) (h : y ∈ xs) :
    y ≤ gMax xs := by
  have he : xs ≠ ∅ := by rintro rfl; simp at h
  exact ((gMax_spec xs).2 he).2 y h

private theorem wg_mul_pred (a c : Nat) (h1 : a > 0) :
    gMul (a - 1) c + c = gMul a c := by
  simp only [gMul]
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  simp [Nat.add_mul]

private theorem wg_mul_le (a b c : Nat) (h1 : a ≤ b) : gMul a c ≤ gMul b c := by
  simp only [gMul]; exact Nat.mul_le_mul_right c h1

private theorem vh_eq {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (h : NodeID) : vh pcall0 codec st h =
      if h ∈ AbstractCore.votes (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) (rb st) then 0
      else if st.nodes[h]!.get!.first.second.first.ledger.exec ≥ rb st then vCop st h
      else cat pcall0 codec st h + gMul (rem st h) (cf2 st) + vm st := rfl

private theorem cat_eq {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (h : NodeID) : cat pcall0 codec st h =
      if st.nodes[h]!.get!.first.second.first.ledger.exec < rLo st then catS st h
      else if st.nodes[h]!.get!.first.second.first.ledger.exec ∈ st.nodes[h]!.get!.first.second.first.ledger.log then cop st h
      else catD pcall0 codec st h st.nodes[h]!.get!.first.second.first.ledger.exec +
                                                                                                           cm st := rfl

private theorem rem_eq {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) : rem st h =
      if st.nodes[h]!.get!.first.second.first.ledger.exec ≥ rb st then 0
      else if st.nodes[h]!.get!.first.second.first.ledger.exec ≥ rLo st then
        rb st - 1 - st.nodes[h]!.get!.first.second.first.ledger.exec
      else rb st - rLo st := rfl

private theorem vCop_le_of_reach {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) (t : Nat)
    (h1 : Dafny.IMap.Mem st.extra.first.second.first.ckreach (h, gLeader st, rb st) ∧
      (st.extra.first.second.first.ckreach (h, gLeader st, rb st)).get! ≤
        t) (h2 : st.time ≤ t + 1) : vCop st h ≤ t + 1 := by
  unfold vCop; dsimp only
  rw [ite_eq_left h1.1]
  exact max2_le' (by tomega) h2

theorem vh_step_h {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                             | .global _ => False) ∧ period st > 0)
    (h3 : cands st (rb st) = ∅)
    (h4 : cands (nextState wf pcall0 cparams crypto codec st tr qy) (rb st) =
        ∅) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    RFrame st st' ∧ st'.nodes.length = st.nodes.length ∧
    match tr.base with
    | .local_ h _ _ => st'.nodes[h]!.isSome = true ∧
        vh pcall0 codec st' h ≤ vh pcall0 codec st h
    | .global _ => True := by
  obtain ⟨base, ext⟩ := tr
  cases base with
  | global g => exact absurd h2.1 id
  | local_ h a l =>
  intro st'
  have hs : VhHFacts wf pcall0 codec st st' src at_ h :=
    vh_h_setup wf pcall0 cparams crypto codec st
    ⟨.local_ h a l, ext⟩ qy src at_ cnt h1 h2
  obtain ⟨hfr, hlen, hhl, hhs, hhs', hhne, hper, hlc, hdue, hsh, hsh', hgi,
    hgi', hti, hti', hcf',
    hstab, ht1, ht2, hdec, hlx, hlx', hxx, hll, hm1, hm2, hm3, hm4⟩ := hs
  refine ⟨hfr, hlen, hhs', ?_⟩
  obtain ⟨hl, hl', hg, hlo, ht, hd, hp⟩ := hfr
  have hrb : rb st' = rb st := by unfold rb period; rw [hlo, hp]
  have hcm : cm st' = cm st := by unfold cm; rw [hp, hd]
  have hcf : cf2 st' = cf2 st := by unfold cf2; rw [hcm, hp, hd]
  have hvm : vm st' = vm st := by unfold vm; rw [hd]
  have hvotes :
      AbstractCore.votes (CoreView.mergeNode st'.nodes[gLeader st']!.get!.first.second)
      (rb st') =
      AbstractCore.votes (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)
        (rb st) := by
    rw [hg, hlc, hrb]
  have hlow : st.nodes[h]!.get!.first.second.first.ledger.low < rb st := by
    have : h ∉ cands st (rb st) := by rw [h3]; simp
    simp only [cands, Finset.mem_filter, Finset.mem_range, not_and, not_le]
        at this
    exact this hhl hhs
  have hlow' : st'.nodes[h]!.get!.first.second.first.ledger.low < rb st := by
    have : h ∉ cands st' (rb st) := by rw [h4]; simp
    simp only [cands, Finset.mem_filter, Finset.mem_range, not_and, not_le]
        at this
    exact this (by rw [hlen]; exact hhl) hhs'
  have hctx : VhHCtx wf pcall0 cparams crypto codec st
      ⟨.local_ h a l, ext⟩ qy src cnt at_ :=
    ⟨h1, ⟨⟨hl, hl', hg, hlo, ht, hd, hp⟩, hlen, hhl, hhs, hhs', hhne, hper, hlc,
      hdue, hsh, hsh',
      hgi, hgi', hti, hti', hcf', hstab, ht1, ht2, hdec, hlx, hlx', hxx, hll,
        hm1, hm2, hm3, hm4⟩,
      hlow, hlow'⟩
  rw [vh_eq, vh_eq, hvotes]
  by_cases hin :
      h ∈ AbstractCore.votes (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)
      (rb st)
  · simp only [hin, ↓reduceIte, le_refl]
  simp only [hin, ↓reduceIte]
  have hci := cat_in wf pcall0 codec st src at_ h hsh ⟨hhl, hhs⟩
  have hci' :=
      cat_in wf pcall0 codec st' src at_ h hsh' ⟨by rw [hlen]; exact hhl, hhs'⟩
  rw [hrb, hcf, hvm]
  rw [ht, hcf] at hci'
  by_cases hx : st.nodes[h]!.get!.first.second.first.ledger.exec ≥ rb st
  · have hab : vCop st' h ≤ vCop st h :=
      vh_h_above wf pcall0 cparams crypto codec st ⟨.local_ h a l, ext⟩ qy
        src at_ cnt hctx hx
    rw [ite_eq_left hx, ite_eq_left (by tomega)]; exact hab
  rw [ite_eq_right hx]
  by_cases hx' : st'.nodes[h]!.get!.first.second.first.ledger.exec ≥ rb st
  · have hre :
        Dafny.IMap.Mem st'.extra.first.second.first.ckreach (h, gLeader st, rb st) ∧
        (st'.extra.first.second.first.ckreach (h, gLeader st, rb st)).get! ≤
          st.time + st.delay :=
      vh_h_reach wf pcall0 cparams crypto codec st ⟨.local_ h a l, ext⟩
        qy src at_ cnt hctx ⟨by tomega, hx'⟩
    rw [ite_eq_left hx']
    have :=
      vCop_le_of_reach st' h (st.time + st.delay) (by rw [hg, hrb]; exact hre)
      (by rw [ht]; tomega)
    have : vm st = st.delay + 2 := rfl
    tomega
  rw [ite_eq_right hx']
  have hRemEq :
      rem st' h = (if st'.nodes[h]!.get!.first.second.first.ledger.exec ≥ rLo st then
      rb st - 1 - st'.nodes[h]!.get!.first.second.first.ledger.exec else
        rb st - rLo st) := by
    rw [rem_eq, hrb, hlo, ite_eq_right hx']
  have hRem :
      rem st h = (if st.nodes[h]!.get!.first.second.first.ledger.exec ≥ rLo st then
      rb st - 1 - st.nodes[h]!.get!.first.second.first.ledger.exec else
        rb st - rLo st) := by
    rw [rem_eq, ite_eq_right hx]
  by_cases hrem : rem st' h < rem st h
  · have h0 : rem st h > 0 := by tomega
    have e := wg_mul_pred (rem st h) (cf2 st) h0
    have := wg_mul_le (rem st' h) (rem st h - 1) (cf2 st) (by tomega)
    tomega
  have hrlb : rLo st ≤ rb st := by unfold rb; tomega
  by_cases hxl : st.nodes[h]!.get!.first.second.first.ledger.exec < rLo st
  · have hxl' : st'.nodes[h]!.get!.first.second.first.ledger.exec < rLo st := by
      by_contra hc
      rw [hRemEq, hRem, ite_eq_left (by tomega), ite_eq_right (by tomega)]
          at hrem
      tomega
    have hcs : catS st' h ≤ catS st h :=
      vh_h_catS wf pcall0 cparams crypto codec st ⟨.local_ h a l, ext⟩ qy src at_
        cnt hctx ⟨hxl, hxl'⟩
    have hre : rem st' h = rem st h := by
      rw [hRemEq, hRem, ite_eq_right (by tomega), ite_eq_right (by tomega)]
    rw [cat_eq, cat_eq, ite_eq_left hxl, ite_eq_left
          (show st'.nodes[h]!.get!.first.second.first.ledger.exec < rLo st' by
      rw [hlo]; exact hxl'), hre]
    tomega
  have hxe : st'.nodes[h]!.get!.first.second.first.ledger.exec =
      st.nodes[h]!.get!.first.second.first.ledger.exec := by
    rw [hRemEq, hRem, ite_eq_left (by tomega), ite_eq_left (by tomega)] at hrem
    tomega
  have hre : rem st' h = rem st h := by rw [hRemEq, hRem, hxe]
  have hxl' : ¬ st'.nodes[h]!.get!.first.second.first.ledger.exec <
      rLo st' := by rw [hlo, hxe]; exact hxl
  rw [cat_eq, cat_eq, ite_eq_right hxl, ite_eq_right hxl', hre, hcm]
  by_cases hlog : st.nodes[h]!.get!.first.second.first.ledger.exec ∈
      st.nodes[h]!.get!.first.second.first.ledger.log
  · obtain ⟨hcop, hlog'⟩ : cop st' h ≤ cop st h ∧
        st.nodes[h]!.get!.first.second.first.ledger.exec ∈
          st'.nodes[h]!.get!.first.second.first.ledger.log :=
      vh_h_cop wf pcall0 cparams crypto codec st ⟨.local_ h a l, ext⟩ qy src at_ cnt
        hctx ⟨hlog, hxe⟩
    rw [ite_eq_left hlog, ite_eq_left (by rw [hxe]; exact hlog')]
    tomega
  rw [ite_eq_right hlog]
  by_cases hlog' : st.nodes[h]!.get!.first.second.first.ledger.exec ∈
      st'.nodes[h]!.get!.first.second.first.ledger.log
  · rw [ite_eq_left (by rw [hxe]; exact hlog')]
    have hcopin := cop_in st' h ⟨hgi', hcf', hti'⟩ hl'
    have hcdl :=
        catD_low pcall0 codec st h st.nodes[h]!.get!.first.second.first.ledger.exec
        ⟨hl, hhl, hhs⟩
    rw [ht, hcm] at hcopin
    tomega
  · rw [ite_eq_right (by rw [hxe]; exact hlog'), hxe]
    have hcd :
        catD pcall0 codec st' h st.nodes[h]!.get!.first.second.first.ledger.exec ≤
        catD pcall0 codec st h st.nodes[h]!.get!.first.second.first.ledger.exec :=
      vh_h_catD wf pcall0 cparams crypto codec st ⟨.local_ h a l, ext⟩
        qy src at_ cnt hctx ⟨by tomega, by tomega, hlog, hxe⟩
    tomega

theorem trvb_step_other {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                             | .global _ => False) ∧ period st > 0)
    (h3 : cands st (rb st) = ∅)
    (h4 : cands (nextState wf pcall0 cparams crypto codec st tr qy) (rb st) =
        ∅) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    RFrame st st' ∧ trvb pcall0 codec st' ≤ trvb pcall0 codec st := by
  intro st'
  have hvs :=
      vh_step_h wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3 h4
  have hsf := step_frame wf pcall0 cparams crypto codec st tr qy
  obtain ⟨hfr, hlen, hsd⟩ := hvs
  obtain ⟨_, _, _, hsome, _⟩ := hsf
  refine ⟨hfr, ?_⟩
  unfold trvb
  apply wg_max_le
  intro x hx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
  obtain ⟨h, ⟨hl, hs⟩, rfl⟩ := hx
  have hl0 : h < st.nodes.length := by rw [← hlen]; exact hl
  have hs0 : st.nodes[h]!.isSome = true := by rw [← hsome _ hl0]; exact hs
  have hle : vh pcall0 codec st' h ≤ vh pcall0 codec st h := by
    obtain ⟨base, ext⟩ := tr
    cases base with
    | global g => exact absurd h2.1 id
    | local_ dest ctx lab =>
    by_cases hd : h = dest
    · subst hd; exact hsd.2
    · exact
        (vh_step_other wf pcall0 cparams crypto codec st _ qy src at_ cnt h h1 h2.1
        ⟨hl0, hs0, hd⟩).2.2.2
  refine Nat.le_trans hle (wg_max_ge _ _ ?_)
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  exact ⟨h, ⟨hl0, hs0⟩, rfl⟩

theorem ta_step_other {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                             | .global _ => False))
    (h3 : maxLow st ≤ rLo st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ ta st' src ≤ ta st src := by
  intro st'
  have hL := l_stage_other wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  have hN := good_other_n wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hL hN
  obtain ⟨⟨hb', hLOk', hgl, hme⟩, hlc, ⟨hrlo, hrb, -⟩, -⟩ := hL
  obtain ⟨hP2, hCG, hloc, -, -⟩ := h1
  have hC :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hP2 hCG hloc
  dsimp only at hC
  obtain ⟨-, -, htime, hdel, -, -, hIH', -, -, -, -, -, -, -, -, -, hdl,
      hsk, -, hnew⟩ := hC
  have hb := hCG.1
  have hLOk : LOk st := gBase_lOk st src at_ hb
  have hNO : NodesOk wf st := hP2.1.1.2.2.2.1
  have hNO' := hIH'.2.2.2.1
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hM := mc_local wf pcall0 cparams crypto codec st tr qy hloc hQ.1
  have hpar : (nextState wf pcall0 cparams crypto codec st tr
      qy).extra.first.second.second.params = st.extra.first.second.second.params := by
    revert hM h2; cases tr.base with
    | global _ => intro h; exact h.elim
    | local_ _ _ _ => intro _ hM; exact hM.1
  have hnew' : ∀ n : SeqNum, Dafny.IMap.Mem
        (nextState wf pcall0 cparams crypto codec st tr
        qy).extra.first.first.sent (n, maxEpoch st) →
          Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st) := by
    intro n hn
    by_contra hc
    have := hnew n ⟨hn, hc⟩
    revert this h2; cases tr.base with
    | global _ => intro h; exact h.elim
    | local_ _ _ _ => intro h h'; exact h h'
  have hNOL' := hNO' (gLeader st)
  have hNOL := hNO (gLeader st)
  rw [← hgl] at hNOL'
  have hNOL'' : ∀ n, n ∈ st'.nodes[gLeader st]!.get!.first.first.done →
      n ∈ st'.nodes[gLeader st]!.get!.first.second.first.ledger.log ∨
        n < st'.nodes[gLeader st]!.get!.first.second.first.ledger.low := by
    have := (hNOL' hLOk').2
    rw [hgl] at this
    exact this
  have hxlo : st.nodes[gLeader st]!.get!.first.second.first.ledger.low ≤
      st.nodes[gLeader st]!.get!.first.second.first.ledger.exec :=
        (hNOL hLOk).1.2.2.2.1
  have hled : st'.nodes[gLeader st]!.get!.first.second.first.ledger =
      st.nodes[gLeader st]!.get!.first.second.first.ledger :=
    congrArg (fun c => c.ledger) hlc
  have hlowle :
      maxLow st ≤ st.nodes[gLeader st]!.get!.first.second.first.ledger.exec := by
    have : rLo st = st.nodes[gLeader st]!.get!.first.second.first.ledger.low := rfl
    exact le_trans (h3.trans (le_of_eq this)) hxlo
  change GBase st' src at_ ∧ ta st' src ≤ ta st src
  generalize hst' :
      nextState wf pcall0 cparams crypto codec st tr qy = st'' at *
  subst hst'
  rw [hled] at hNOL''
  have hfree : aFree st' = aFree st := by
    unfold aFree
    rw [hgl, hme, hrb, hled]
    dsimp only
    congr 1
    apply Finset.filter_congr
    intro s _
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨a, b, fun hs => c (hsk _ ⟨hs, le_trans hlowle a⟩).1⟩
    · rintro ⟨a, b, c⟩
      exact ⟨a, b, fun hs => c (hnew' s hs)⟩
  have hadl : aDl st' ≤ aDl st := by
    unfold aDl
    rw [hgl, hme, hrb, hled, htime]
    dsimp only
    apply good_gMax_mono
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨s, ⟨hs, hex, hlog, hsent', hdl'⟩, rfl⟩ := hx
    have hsent := hnew' s hsent'
    have hnd : ¬ AllDone st' s := by
      intro hd
      have := hd (gLeader st) (by rw [← hgl]; exact hLOk')
      rcases hNOL'' s this with h | h
      · exact hlog h
      · exact absurd (le_trans hxlo hex) (Nat.not_le.mpr h)
    obtain ⟨hm, -, hle⟩ := hdl s ⟨le_trans hlowle hex, hsent, hnd⟩
    refine ⟨max2 ((st.extra.first.first.deadlines (s, maxEpoch st)).get! + 1)
        st.time, ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact ⟨s, ⟨hs, hex, hlog, hsent, hm⟩, rfl⟩
    · exact max2_le' (le_trans (Nat.add_le_add_right hle 1) (le_max2_left' _ _))
          (le_max2_right' _ _)
  exact ⟨hb', ta_mono_pure st st' src at_ ⟨hb, hb', hgl⟩ hled ⟨hpar, hdel⟩
      ⟨hadl, hfree, hN.2⟩⟩

end ReplicatedLogServiceRestriction
