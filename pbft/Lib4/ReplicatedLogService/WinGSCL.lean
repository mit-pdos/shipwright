import Lib4.ReplicatedLogService.WinGSC
import Lib4.ReplicatedLogService.WinVhStep
import Lib4.ReplicatedLogService.Nudge
import Lib4.ReplicatedLogService.GoodStepOther
import Lib4.ReplicatedLogService.GoodStepLeader

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewProof Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep
open CoreWindow (dueBoundOf)
open CoreKept

namespace ReplicatedLogServiceRestriction

theorem l_not_init {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h1 : LOk st ∧ st.nodes[gLeader st]!.get!.first.second.second.epoch > 0) :
    (mSt st).nodes[gLeader st]!.get! ≠ AbstractCore.initNode := by
  rw [mSt_get! st _ h1.1.2]
  intro he
  have hep := congrArg AbstractCore.Node.epoch he
  have h2 := h1.2
  have hx : (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second).epoch =
      st.nodes[gLeader st]!.get!.first.second.second.epoch := rfl
  rw [hx] at hep
  simp only [AbstractCore.initNode] at hep
  omega

theorem gsc_behind {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : match tr.base with
      | .local_ dest _ l => dest = gLeader st ∧
          (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h3 : GSC pcall0 codec st src ∧ CGFactsC wf pcall0 codec st src at_) :
    match tr.base, qy with
    | .local_ _ _ _, some q =>
      stepBehind codec (EnumeratedNetwork.transitionEvent crypto tr.base) q = true
    | _, _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hctx := h1
  obtain ⟨hP2, -, hloc, -, -⟩ := hctx
  have hIH := hP2.1.1
  have hQ := query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  obtain ⟨⟨-, -, -, hlt⟩, hF⟩ := h3
  have hc7 : (lMerge pcall0 codec st).get!.low ≤
      st.nodes[gLeader st]!.get!.first.second.second.wm := hF.2.2.2.2.2.2
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx lt =>
  cases qy with
  | none => trivial
  | some q =>
  obtain ⟨hd, hto⟩ := h2
  subst hd
  cases lt with
  | timeout t =>
    simp only at hQ hloc
    have hlw := (query_low_win wf pcall0 crypto codec st (gLeader st) _ q hQ.2 hloc).1
    have hwm :=
      (query_ck_wm wf pcall0 cparams crypto codec st (gLeader st) _ q hQ.2 hloc).2.1
    show stepBehind codec (.timeout t) q = true
    apply stepBehind_lag
    rw [hlw, hwm]
    unfold rLo at hlt
    exact lt_of_lt_of_le hlt hc7
  | _ => exact hto.elim

theorem tsg_step_l {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (h : NodeID) (th : Nat)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False) ∧
        ¬ GS5 st src ∧ period st > 0)
    (h3 : h ∈ cands st th ∧ th > rLo st)
    (h4 : GSC pcall0 codec st src ∧ CGFactsC wf pcall0 codec st src at_)
    (h5 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      GBase st' src at_ ∧ gLeader st' = gLeader st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true ∧
      tsg st' h ≤ tsg st h := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨h2d, hG5, hP⟩ := h2
  obtain ⟨hh, hth⟩ := h3
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hIH := hP2.1.1
  have hstab : st.stable = true := hP2.1.2.2.1
  have hQ := query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hLOk : LOk st := gBase_lOk st src at_ hCG.1
  have hGI : GoodInvar st := hIH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTI : TimeInvar st := hIH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCF : ClocksFresh st := hP2.2.1
  have h5' := h5
  simp only at h5'
  obtain ⟨-, hL'⟩ := h5'
  have hc := Finset.mem_filter.mp hh
  have hhr := Finset.mem_range.mp hc.1
  have hlowh : st.nodes[h]!.get!.first.second.first.ledger.low > rLo st :=
    lt_of_lt_of_le hth hc.2.2
  have hhl : h ≠ gLeader st := by
    intro he; rw [he] at hlowh; unfold rLo at hlowh; exact lt_irrefl _ hlowh
  have hDB := dueBound_in st (gLeader st) ⟨hGI, hCF⟩ hLOk
  have hNV := nodeViews_at st (gLeader st) hLOk
  have hEp : st.nodes[gLeader st]!.get!.first.second.second.epoch > 0 := by
    have := h4.1.2.1; unfold GS5 at hG5; gsh_omega
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact hloc.elim
  | local_ dest ctx lt =>
  simp only at hloc h2d
  subst h2d
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  simp only at hQ
  have hhk := mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) h ⟨hloc, rfl⟩ ⟨hhr, hc.2.1, hhl⟩
  have hS := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) ⟨hloc, rfl⟩
  have hTO := mTr_timeout_is wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) ⟨hloc, rfl⟩
  have hM := mc_local wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) hloc rfl
  have hCB := ctx_base_at wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) ⟨hloc, rfl⟩ hQ.2
  simp only at hhk hS hTO hM hCB
  refine ⟨by rw [hhk.1]; exact hhr, hhk.2.1, ?_⟩
  generalize hmtr : mTr wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) = mtr at *
  generalize nextState wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) = st' at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact hS.2.2.2.elim
  | local_ mdest mctx mlt =>
  obtain ⟨⟨hX, hTm, hDm, hSm⟩, hLen, hAll, hmd, -, hCk, hFe, -, -, hCl, -, -,
      hNL, hT', hD'⟩ := hS
  subst hmd
  simp only at hCB
  have hmL : (mSt st).nodes[gLeader st]! =
      some (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) :=
    hNV.2.2.2.2.1
  have hmLs : (mSt st).nodes[gLeader st]!.isSome = true := by rw [hmL]; rfl
  have hmloc : gLeader st < (mSt st).nodes.length := by rw [hLen]; exact hLOk.1
  have hmh : (mSt st).nodes[h]!.isSome = true := (hAll h hhr).1.trans hc.2.1
  have hmhl : h < (mSt st).nodes.length := by rw [hLen]; exact hhr
  have hAK : AsksKept st st' h :=
    asksKept_at (mpc pcall0 codec) crypto (coreCodec codec) st st' (mSt st)
      ⟨.local_ (gLeader st) mctx mlt, mab⟩ h ⟨hLOk, hmloc⟩ ⟨hhr, hc.2.1, hmhl, hmh⟩
      ⟨hmloc, hmLs⟩ hX hCk hFe
      ⟨fun c _ hdv => hhl
        (by simp only [AbstractCore.DeliversVote] at hdv; exact hdv.1.symm),
       fun hc' => hhl (by simp only at hc'; exact hc'.1.symm)⟩
  have hRL : rLh st' h = rLh st h := by
    unfold rLh; rw [hhk.2.2.1, hL', hD', hM.1]
  have hlo : st'.nodes[h]!.get!.first.second.first.ledger.low =
      st.nodes[h]!.get!.first.second.first.ledger.low := by rw [hhk.2.2.1]
  have hmsg : (∀ t, mlt ≠ .timeout t) → tsg st' h ≤ tsg st h := by
    intro hmnt
    have hmnt' : (match
        (⟨.local_ (gLeader st) mctx mlt, mab⟩ : AbstractCore.Transition P2
        Nonce).base with
        | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
        | .global _ => False) := by
      cases mlt with | timeout t => exact absurd rfl (hmnt t) | _ => exact fun h => h
    have hmloc' : (match
        (⟨.local_ (gLeader st) mctx mlt, mab⟩ : AbstractCore.Transition P2
        Nonce).base with
        | .local_ _ _ _ => True | .global _ => False) := trivial
    have k3 := mcNode3_keeps (mSt st) ⟨.local_ (gLeader st) mctx mlt, mab⟩
        (CoreView.mergeNode st.nodes[(gLeader st)]!.get!.first.second) hmloc'
    have k4 :=
      mcNode4_keeps (mpc pcall0 codec) crypto (mSt st)
      ⟨.local_ (gLeader st) mctx mlt, mab⟩
        (CoreView.mergeNode st.nodes[(gLeader st)]!.get!.first.second) hmloc'
    have k5 := mc_next_keeps (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st) ⟨.local_ (gLeader st) mctx mlt, mab⟩
        (CoreView.mergeNode st.nodes[(gLeader st)]!.get!.first.second) hmnt'
    simp only at k3 k4 k5
    have hsent : st'.nodes[(gLeader st)]!.get!.first.second.second.sent =
        st.nodes[(gLeader st)]!.get!.first.second.second.sent := by
      merge_norm
      rw [hNL, k5.1, k4.2.1, k3.2.1]
    have hclk : st'.extra.first.second.second.clocks =
        st.extra.first.second.second.clocks := by
      rw [hCl]
      cases mlt with
      | timeout t => exact absurd rfl (hmnt t)
      | _ => rfl
    have hDBe : dueBound st' (gLeader st) = dueBound st (gLeader st) := by
      unfold dueBound; rw [hclk, hsent, hM.1, hD']
    exact CoreSH.tsg_mono_pure (lsView st) (lsView st') (gLeader st) (gLeader st') hL' h
      ⟨hT', hD', hM.1⟩ (le_of_eq hlo.symm) (le_of_eq hRL) (le_of_eq hDBe) hAK
  cases mlt with
  | timeout mt =>
    cases lt with
    | timeout t =>
      have hBh := gsc_behind wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx (.timeout t), ab⟩ (some q) src at_ cnt h1
        ⟨rfl, trivial⟩ h4
      have hBt : mctx.behind = true := by rw [hCB.2.2]; exact hBh
      have hLN := l_not_init st ⟨hLOk, hEp⟩
      rw [mSt_get! st _ hLOk.2] at hLN
      by_cases hTD : AbstractCore.TicksDue (mSt st)
          (⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩ :
              AbstractCore.Transition P2 Nonce)
          (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)
      · by_cases hx : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec <
            st.nodes[h]!.get!.first.second.first.ledger.low
        ·
          have hSF := mc_fetch_due (mpc pcall0 codec) crypto (mSt st)
            ⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩
            (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)
            (gLeader st, h, st.nodes[gLeader st]!.get!.first.second.first.ledger.exec)
            ⟨hmloc, hmL⟩ hTD (Or.inl hBt) ⟨rfl, hCB.1.symm⟩
          have hFK := fetch_kept (mpc pcall0 codec) crypto (coreCodec codec) (mSt st)
            ⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩
            (gLeader st, h, st.nodes[gLeader st]!.get!.first.second.first.ledger.exec)
              ⟨hmloc, hmLs⟩ ⟨hmhl, hmh⟩
            (by simp [EnumeratedNetwork.transitionEvent])
          simp only at hFK
          rw [← hFe, hTm, hDm] at hFK
          exact CoreSH.tsg_tick_pure (lsView st) (lsView st') (gLeader st) (gLeader st')
            hL' h _ ⟨hT', hD', hM.1⟩ hlo (le_of_eq hRL) hAK hDB.1
            (Or.inl ⟨hx, hFK.2.2 ⟨by rw [hSm]; exact hstab, hSF⟩⟩)
        ·
          have hTl := l_node_time st (gLeader st) hTI hLOk
          have hTh := l_node_time st h hTI ⟨hhr, hc.2.1⟩
          have hAb := aligned_above (st.nodes[h]!.get!.first.second.first.ledger.low)
            (rLo st) (period st) ⟨hP, hTh.2 hP, hTl.2 hP, hlowh⟩
          have hRB :
              st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≥ rb st := by
            unfold rb; gsh_omega
          have hSn := snaps_at_rb st ⟨hTI, hLOk, hP⟩ hRB
          have hSV := mc_vote_due (mSt st) ⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩
            (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)
              (gLeader st, h, rb st) ⟨hmloc, hmL⟩ hTD
            ⟨rfl, hSn, by dsimp only; unfold rb rLo; (leaf_norm at *; gsh_omega), hRB⟩
          have hCKK := ck_kept (mpc pcall0 codec) crypto (coreCodec codec) (mSt st)
            ⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩ (gLeader st, h, rb st)
              ⟨hmloc, hmLs⟩ ⟨hmhl, hmh⟩
            (fun hdv => hhl
                (by simp only [AbstractCore.DeliversVote] at hdv; exact hdv.1.symm))
          simp only at hCKK
          rw [← hCk, hTm, hDm] at hCKK
          exact CoreSH.tsg_tick_pure (lsView st) (lsView st') (gLeader st) (gLeader st')
            hL' h (rb st) ⟨hT', hD', hM.1⟩ hlo (le_of_eq hRL) hAK hDB.1
            (Or.inr ⟨by unfold rb; gsh_omega,
              by show rb st ≤ st.nodes[h]!.get!.first.second.first.ledger.low
                 unfold rb; gsh_omega,
              hCKK.2.2 ⟨by rw [hSm]; exact hstab, hSV⟩⟩)
      ·
        have hNT := dueBound_no_tick (mpc pcall0 codec) crypto (coreCodec codec) (mSt st)
            ⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩
            (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) trivial
            (Or.inr ⟨hBt, hLN⟩) hTD
        simp only at hNT
        have hDBle : dueBound st' (gLeader st) ≤ dueBound st (gLeader st) := by
          unfold dueBound
          rw [show st'.nodes[gLeader st]!.get!.first.second.second.sent =
            (CoreView.mergeNode st'.nodes[gLeader st]!.get!.first.second).sent from rfl,
            hNL, hCl, hM.1, hD', ← hDm]
          leaf_norm at hNT ⊢
          exact hNT.2
        exact CoreSH.tsg_mono_pure (lsView st) (lsView st') (gLeader st) (gLeader st')
          hL' h ⟨hT', hD', hM.1⟩ (le_of_eq hlo.symm) (le_of_eq hRL) hDBle hAK
    | _ => exact (hTO.2.mp trivial).elim
  | _ => exact hmsg (fun t ht => by cases ht)

private theorem gscl_dueBound_msg {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (x : NodeID)
    (h1 : match tr.base with
      | .local_ dest _ l => dest = x ∧ ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h2 : x < st.nodes.length ∧ st.nodes[x]!.isSome = true) (h3 : qy.isSome = true)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    dueBound (nextState wf pcall0 cparams crypto codec st tr qy) x = dueBound st x := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx lt =>
  obtain ⟨hd, hnt⟩ := h1
  subst hd
  have hS := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx lt, ab⟩ qy ⟨h2, h3⟩
  have hTO := mTr_timeout_is wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx lt, ab⟩ qy ⟨h2, h3⟩
  have hM := mc_local wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ qy h2 h3
  simp only at hS hTO hM
  generalize nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ qy = st' at *
  generalize mTr wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ qy = mtr at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact hS.2.2.2.elim
  | local_ mdest mctx mlt =>
  obtain ⟨-, -, -, hmd, -, -, -, -, -, hCl, -, -, hNL, -, hD'⟩ := hS
  subst hmd
  have hmnt : ∀ t, mlt ≠ .timeout t := by
    rintro t rfl; apply hnt
    cases lt <;> first | trivial | exact (hTO.2.mp trivial).elim
  have hmnt' : (match
      (⟨.local_ mdest mctx mlt, mab⟩ : AbstractCore.Transition P2 Nonce).base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) := by
    cases mlt with | timeout t => exact absurd rfl (hmnt t) | _ => exact fun h => h
  have hmloc' : (match
      (⟨.local_ mdest mctx mlt, mab⟩ : AbstractCore.Transition P2 Nonce).base with
      | .local_ _ _ _ => True | .global _ => False) := trivial
  have k3 := mcNode3_keeps (mSt st) ⟨.local_ mdest mctx mlt, mab⟩
      (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) hmloc'
  have k4 :=
    mcNode4_keeps (mpc pcall0 codec) crypto (mSt st)
    ⟨.local_ mdest mctx mlt, mab⟩
      (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) hmloc'
  have k5 := mc_next_keeps (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st) ⟨.local_ mdest mctx mlt, mab⟩
      (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) hmnt'
  simp only at k3 k4 k5
  have hsent : st'.nodes[mdest]!.get!.first.second.second.sent =
      st.nodes[mdest]!.get!.first.second.second.sent := by
    merge_norm
    rw [hNL, k5.1, k4.2.1, k3.2.1]
  have hclk : st'.extra.first.second.second.clocks =
      st.extra.first.second.second.clocks := by
    rw [hCl]
    cases mlt with
    | timeout t => exact absurd rfl (hmnt t)
    | _ => rfl
  unfold dueBound; rw [hclk, hsent, hM.1, hD']

theorem dN_step_l {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 : match tr.base with | .local_ dest _ _ => dest = gLeader st
                              | .global _ => False)
    (h3 : GSC pcall0 codec st src ∧ CGFactsC wf pcall0 codec st src at_)
    (h4 : cands (nextState wf pcall0 cparams crypto codec st tr qy)
      (thC pcall0 codec st) = ∅) :
    dN (nextState wf pcall0 cparams crypto codec st tr qy) (thC pcall0 codec st) ≤
      dN st (thC pcall0 codec st) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hIH := hP2.1.1
  have hstab : st.stable = true := hP2.1.2.2.1
  have hQ := query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hLOk : LOk st := gBase_lOk st src at_ hCG.1
  have hGI : GoodInvar st := hIH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCF : ClocksFresh st := hP2.2.1
  have hDB := dueBound_in st (gLeader st) ⟨hGI, hCF⟩ hLOk
  have hNV := nodeViews_at st (gLeader st) hLOk
  have hagree : CastsAgreeR st := h1.1.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hcanon : CastsCanon st :=
    h1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  have hC := good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hP2 hCG hloc
  dsimp only at hC
  obtain ⟨hlen, hsome, htime, hdel, -, -, -, -, hgl, -⟩ := hC
  have hG3 := h3
  obtain ⟨⟨hG5, hme, -, hlt⟩, hF⟩ := hG3
  have hc7 : thC pcall0 codec st ≤ wmOf st (gLeader st) := hF.2.2.2.2.2.2
  have hLag : WmLags st (gLeader st) := by
    unfold WmLags; unfold rLo at hlt; exact lt_of_lt_of_le hlt hc7
  have hEp : st.nodes[gLeader st]!.get!.first.second.second.epoch > 0 := by
    unfold GS5 at hG5; gsh_omega
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ dest ctx lt =>
  simp only at hloc h2
  subst h2
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  simp only at hQ
  have hND : ∀ x : Nat, x ≥ thC pcall0 codec st →
      ¬ DeliversStable (mpc pcall0 codec) crypto (mSt st)
        (mTr wf pcall0 cparams crypto codec st ⟨.local_ (gLeader st) ctx lt, ab⟩
          (some q)) (gLeader st, x) := by
    intro x hx hD
    have hd := nudge_delivered wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) x ⟨hloc, rfl⟩ hQ.2 hD ⟨hagree, hcanon⟩
    simp only at hd
    have hmem : gLeader st ∈ cands (nextState wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q)) (thC pcall0 codec st) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hd.1]; exact hLOk.1),
        hd.2.1, le_trans hx hd.2.2⟩
    rw [h4] at hmem
    simp at hmem
  have hNA := nAns_step wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) (thC pcall0 codec st) ⟨hloc, rfl⟩ hND
  simp only at hNA
  have hfr := hNA.1
  have hmsg : (∀ t, lt ≠ .timeout t) →
      dN (nextState wf pcall0 cparams crypto codec st ⟨.local_ (gLeader st) ctx lt, ab⟩
        (some q)) (thC pcall0 codec st) ≤ dN st (thC pcall0 codec st) := by
    intro hnt
    have hnt' : (match
        (⟨.local_ (gLeader st) ctx lt, ab⟩ : Transition P1 P2 P4 Nonce).base with
        | .local_ dest _ l => dest = gLeader st ∧
            ¬ (match l with | .timeout _ => True | _ => False)
        | .global _ => False) := by
      refine ⟨rfl, ?_⟩
      cases lt with | timeout t' => exact absurd rfl (hnt t') | _ => exact fun h => h
    have hDBe := gscl_dueBound_msg wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) (gLeader st) hnt' hLOk rfl
    exact CoreSH.dN_mono_pure (lsView st) (lsView _) (gLeader st) _ hgl
      _ ⟨hlen, hsome⟩ ⟨htime, hdel⟩ (le_of_eq hDBe) hfr
  cases lt with
  | timeout t =>
    clear hmsg hNA hND
    have hNS := nudge_sends wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx (.timeout t), ab⟩ (some q) (gLeader st)
      ⟨⟨rfl, hloc⟩, rfl⟩ hIH hLag
    obtain ⟨d, hdm, hdl, hds⟩ := nudge_dest_honest wf pcall0 cparams crypto codec st
      (gLeader st) _ q hQ.2 hIH hloc hLag
    have hBh := gsc_behind wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx (.timeout t), ab⟩ (some q) src at_ cnt h1
      ⟨rfl, trivial⟩ h3
    have hS := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx (.timeout t), ab⟩ (some q) ⟨hloc, rfl⟩
    have hTO := mTr_timeout_is wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx (.timeout t), ab⟩ (some q) ⟨hloc, rfl⟩
    have hM := mc_local wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx (.timeout t), ab⟩ (some q) hloc rfl
    have hCB := ctx_base_at wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx (.timeout t), ab⟩ (some q) ⟨hloc, rfl⟩ hQ.2
    simp only at hS hTO hM hCB hBh
    generalize hmtr : mTr wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx (.timeout t), ab⟩ (some q) = mtr at *
    generalize nextState wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx (.timeout t), ab⟩ (some q) = st' at *
    obtain ⟨mb, mab⟩ := mtr
    cases mb with
    | global _ => exact hS.2.2.2.elim
    | local_ mdest mctx mlt =>
    obtain ⟨⟨hX, hTm, hDm, hSm⟩, hLen, hAll, hmd, -, -, -, -, hSt, hCl, -, -,
        hNL, hT', hD'⟩ := hS
    subst hmd
    simp only at hCB
    have hmL : (mSt st).nodes[gLeader st]! =
        some (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) :=
      hNV.2.2.2.2.1
    have hmLs : (mSt st).nodes[gLeader st]!.isSome = true := by rw [hmL]; rfl
    have hmloc : gLeader st < (mSt st).nodes.length := by rw [hLen]; exact hLOk.1
    cases mlt with
    | timeout mt =>
      by_cases hTD : AbstractCore.TicksDue (mSt st)
          (⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩ :
              AbstractCore.Transition P2 Nonce)
          (mSt st).nodes[gLeader st]!.get!
      ·
        have hSS := hNS ⟨hstab, hTD⟩ d hdm
        have hK := (st_kept (mpc pcall0 codec) crypto (coreCodec codec) (mSt st)
          ⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩ (d, wmOf st (gLeader st))
          ⟨hmloc, hmLs⟩ ⟨by rw [hLen]; exact hdl, (hAll d hdl).1.trans hds⟩
          (by simp [DeliversStableC, EnumeratedNetwork.transitionEvent])).2.2
          ⟨by rw [hSm]; exact hstab, hSS⟩
        rw [← hSt, hTm, hDm] at hK
        exact CoreSH.dN_armed (lsView st) (lsView st') (gLeader st) (gLeader st') hgl _
          d (wmOf st (gLeader st)) ⟨hlen, hsome⟩ ⟨htime, hdel⟩ hDB.1 hfr
          ⟨hdl, hds, hc7, hK.1, hK.2⟩
      ·
        rw [mSt_get! st _ hLOk.2] at hTD
        have hBt : mctx.behind = true := by rw [hCB.2.2]; exact hBh
        have hLN := l_not_init st ⟨hLOk, hEp⟩
        rw [mSt_get! st _ hLOk.2] at hLN
        have hNT := dueBound_no_tick (mpc pcall0 codec) crypto (coreCodec codec) (mSt st)
            ⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩
            (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) trivial
            (Or.inr ⟨hBt, hLN⟩) hTD
        simp only at hNT
        have hDBle : dueBound st' (gLeader st) ≤ dueBound st (gLeader st) := by
          unfold dueBound
          rw [show st'.nodes[gLeader st]!.get!.first.second.second.sent =
            (CoreView.mergeNode st'.nodes[gLeader st]!.get!.first.second).sent from rfl,
            hNL, hCl, hM.1, hD', ← hDm]
          leaf_norm at hNT ⊢
          exact hNT.2
        exact CoreSH.dN_mono_pure (lsView st) (lsView st') (gLeader st) (gLeader st') hgl
          _ ⟨hlen, hsome⟩ ⟨htime, hdel⟩ hDBle hfr
    | _ => exact (hTO.2.mpr trivial).elim
  | _ => exact hmsg (fun t ht => by cases ht)

theorem dC_step_l {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 : match tr.base with | .local_ dest _ _ => dest = gLeader st
                              | .global _ => False)
    (h3 : GSC pcall0 codec st src ∧ CGFactsC wf pcall0 codec st src at_)
    (h4 : GSC pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) src) :
    dC pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) ≤
      dC pcall0 codec st := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hQ := query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hLOk : LOk st := gBase_lOk st src at_ hCG.1
  have hP : period st > 0 := hP2.1.2.2.2.2.2.2.2.2.2.1
  have hagree : CastsAgreeR st := h1.1.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hcanon : CastsCanon st :=
    h1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  have hC := good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hP2 hCG hloc
  dsimp only at hC
  obtain ⟨hlen, hsome, htime, hdel, -, -, -, -, hgl, -, hB', -⟩ := hC
  obtain ⟨-, -, -, -, -, -, -, hpar, -⟩ :=
    p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ hP2
  have hG3 := h3
  obtain ⟨⟨hG5, hme, -, hlt⟩, -⟩ := hG3
  have hLM := lMerge_l wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 ⟨h2, hG5⟩
  dsimp only at hLM
  obtain ⟨-, hLOk', -, -, -, -, -, hlm, -⟩ := hLM
  have hlm' := (hlm hme).2
  have hth : thC pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) =
      thC pcall0 codec st := by unfold thC; rw [hlm']
  have htg : tsgmax (nextState wf pcall0 cparams crypto codec st tr qy) = tsgmax st := by
    unfold tsgmax cm; rw [hpar, hdel]
  have hlt' := h4.2.2.2
  rw [hlm'] at hlt'
  unfold rLo at hlt'
  rw [hgl] at hlt'
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ dest ctx lt =>
  simp only at hloc h2
  subst h2
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  simp only at hQ
  have hcand : cands (nextState wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q)) (thC pcall0 codec st) =
      cands st (thC pcall0 codec st) := by
    ext h
    simp only [cands, Finset.mem_filter, Finset.mem_range]
    by_cases hhl : h = gLeader st
    · rw [hhl]
      constructor
      · rintro ⟨-, -, hge⟩; exact absurd hge (not_le.mpr hlt')
      · rintro ⟨-, -, hge⟩; unfold rLo at hlt; exact absurd hge (not_le.mpr hlt)
    · by_cases hhr : h < st.nodes.length ∧ st.nodes[h]!.isSome = true
      · have hk := mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st
          ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) h ⟨hloc, rfl⟩ ⟨hhr.1, hhr.2, hhl⟩
        simp only at hk
        rw [hk.2.2.1]
        exact ⟨fun ⟨_, _, c⟩ => ⟨hhr.1, hhr.2, c⟩,
          fun ⟨_, _, c⟩ => ⟨by rw [hk.1]; exact hhr.1, hk.2.1, c⟩⟩
      · constructor
        · rintro ⟨a, b, -⟩
          exact absurd ⟨by rw [hlen] at a; exact a,
            by rw [← hsome h (by rw [hlen] at a; exact a)]; exact b⟩ hhr
        · rintro ⟨a, b, -⟩; exact absurd ⟨a, b⟩ hhr
  have hND : ∀ x : Nat, x ≥ thC pcall0 codec st →
      ¬ DeliversStable (mpc pcall0 codec) crypto (mSt st)
        (mTr wf pcall0 cparams crypto codec st ⟨.local_ (gLeader st) ctx lt, ab⟩
          (some q)) (gLeader st, x) := by
    intro x hx hD
    have hd := nudge_delivered wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) x ⟨hloc, rfl⟩ hQ.2 hD ⟨hagree, hcanon⟩
    simp only at hd
    exact absurd (le_trans hx hd.2.2) (not_le.mpr hlt')
  have hNA := nAns_step wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) (thC pcall0 codec st) ⟨hloc, rfl⟩ hND
  simp only at hNA
  have hfr := hNA.1
  simp only [dC]
  rw [hth, htg, hcand]
  by_cases hce : cands st (thC pcall0 codec st) ≠ ∅
  · rw [ite_eq_left hce, ite_eq_left hce]
    have hall : ∀ h, h ∈ cands st (thC pcall0 codec st) →
        tsg (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q)) h ≤ tsg st h :=
      fun h hh => (tsg_step_l wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) src at_ cnt h (thC pcall0 codec st) h1
        ⟨rfl, hG5, hP⟩ ⟨hh, hlt⟩ h3 ⟨hB', hgl⟩).2.2
    have h5 : AnsAny st (thC pcall0 codec st) →
        AnsAny (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q)) (thC pcall0 codec st) ∧
        ans (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q)) (thC pcall0 codec st) ≤
          ans st (thC pcall0 codec st) :=
      fun hA => ans_mono st _ (thC pcall0 codec st) ⟨hLOk, hLOk', hgl⟩
        (fun x ⟨hx, hm⟩ => hfr (gLeader st) x ⟨hLOk.1, hLOk.2, hx, hm⟩) hA
    have hsub : cands st (thC pcall0 codec st) ⊆ cands (nextState wf pcall0 cparams crypto
        codec st ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q)) (thC pcall0 codec st) := by
      rw [hcand]
    clear hNA hfr hND hcand
    generalize nextState wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) = st' at *
    exact CoreSH.tshg_combine (lsView st) (lsView st') (gLeader st) (gLeader st') _ htime
      ⟨hce, hsub⟩ (fun h hh => Or.inl (hall h hh)) h5
  · rw [ite_eq_right hce, ite_eq_right hce]
    have hce' : cands (nextState wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q)) (thC pcall0 codec st) = ∅ := by
      rw [hcand]; exact not_not.mp hce
    have := dN_step_l wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) src at_ cnt h1 rfl h3 hce'
    omega

theorem dC_step_other {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 : match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                              | .global _ => False)
    (h3 : GSC pcall0 codec st src) :
    dC pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) ≤
      dC pcall0 codec st := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hIH := hP2.1.1
  have hQ := query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hLOk : LOk st := gBase_lOk st src at_ hCG.1
  have hGI : GoodInvar st := hIH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCF : ClocksFresh st := hP2.2.1
  have hDB := dueBound_in st (gLeader st) ⟨hGI, hCF⟩ hLOk
  have hagree : CastsAgreeR st := h1.1.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hcanon : CastsCanon st :=
    h1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  have hC := good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hP2 hCG hloc
  dsimp only at hC
  obtain ⟨hlen, hsome, htime, hdel, -, hfresh', hinv', -, hgl, -, hB', -⟩ := hC
  obtain ⟨-, -, -, -, -, -, -, hpar, -⟩ :=
    p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ hP2
  have hL := l_stage_other wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hL
  obtain ⟨⟨-, hLOk', -, -⟩, -, -, -, hlm, -⟩ := hL
  have hlm' := hlm ⟨h3.2.1, h3.1⟩
  have hth : thC pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) =
      thC pcall0 codec st := by unfold thC; rw [hlm']
  have htg : tsgmax (nextState wf pcall0 cparams crypto codec st tr qy) = tsgmax st := by
    unfold tsgmax cm; rw [hpar, hdel]
  have hRF' : RoundFactsSH wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := ⟨hinv', hB', hfresh'⟩
  have hGI' : GoodInvar (nextState wf pcall0 cparams crypto codec st tr qy) :=
    hinv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTI' : TimeInvar (nextState wf pcall0 cparams crypto codec st tr qy) :=
    hinv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ dest ctx lt =>
  simp only at hloc h2
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  simp only at hQ
  have hSL := step_low_grows (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx lt, ab⟩ (some q) ⟨hloc, rfl⟩
  simp only at hSL
  have hsub : cands st (thC pcall0 codec st) ⊆ cands (nextState wf pcall0 cparams crypto
      codec st ⟨.local_ dest ctx lt, ab⟩ (some q)) (thC pcall0 codec st) := by
    intro h hh
    have hc := Finset.mem_filter.mp hh
    have hhr := Finset.mem_range.mp hc.1
    apply Finset.mem_filter.mpr
    by_cases hd : h = dest
    · subst hd
      refine ⟨Finset.mem_range.mpr (by rw [hSL.1]; exact hhr), hSL.2.1, ?_⟩
      exact le_trans hc.2.2 hSL.2.2
    · have hk := mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st
        ⟨.local_ dest ctx lt, ab⟩ (some q) h ⟨hloc, rfl⟩ ⟨hhr, hc.2.1, hd⟩
      simp only at hk
      refine ⟨Finset.mem_range.mpr (by rw [hk.1]; exact hhr), hk.2.1, ?_⟩
      rw [hk.2.2.1]; exact hc.2.2
  simp only [dC]
  rw [hth, htg]
  by_cases hce : cands st (thC pcall0 codec st) ≠ ∅
  ·
    have hce' : cands (nextState wf pcall0 cparams crypto codec st
        ⟨.local_ dest ctx lt, ab⟩ (some q)) (thC pcall0 codec st) ≠ ∅ := by
      intro he; rw [he] at hsub; exact hce (Finset.subset_empty.mp hsub)
    rw [ite_eq_left hce, ite_eq_left hce']
    have hall : ∀ h, h ∈ cands st (thC pcall0 codec st) →
        (tsg (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx lt, ab⟩ (some q)) h ≤ tsg st h ∨
        (AnsAny (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx lt, ab⟩ (some q)) (thC pcall0 codec st) ∧
          max2 (ans (nextState wf pcall0 cparams crypto codec st
            ⟨.local_ dest ctx lt, ab⟩ (some q)) (thC pcall0 codec st) + 1)
            (nextState wf pcall0 cparams crypto codec st
              ⟨.local_ dest ctx lt, ab⟩ (some q)).time ≤ tsg st h)) := by
      intro h hh
      have hc := Finset.mem_filter.mp hh
      have hhr := Finset.mem_range.mp hc.1
      by_cases hd : h = dest
      · subst hd
        have := tsg_step_h_of wf pcall0 cparams crypto codec st
          ⟨.local_ h ctx lt, ab⟩ (some q) src at_ cnt (thC pcall0 codec st) h1 h2 hh hRF'
          ⟨hB', hgl⟩
        simp only at this
        exact this.2.2.2.2
      · exact Or.inl (tsg_step_other_of wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx lt, ab⟩ (some q) src at_ cnt h h1 h2 ⟨hhr, hc.2.1, hd⟩
          ⟨hB', hgl⟩).2.2.2.2
    have h5 : AnsAny st (thC pcall0 codec st) →
        AnsAny (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx lt, ab⟩ (some q)) (thC pcall0 codec st) ∧
        ans (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx lt, ab⟩ (some q)) (thC pcall0 codec st) ≤
          ans st (thC pcall0 codec st) := by
      intro hA
      apply ans_mono st _ (thC pcall0 codec st) ⟨hLOk, hLOk', hgl⟩ _ hA
      rintro x ⟨-, hm⟩
      have hS := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st
        ⟨.local_ dest ctx lt, ab⟩ (some q) ⟨hloc, rfl⟩
      simp only at hS
      obtain ⟨⟨hX, -, -, -⟩, hLen, hAll, hS⟩ := hS
      revert hS
      generalize mTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩
          (some q) = mtr
      intro hS
      obtain ⟨mb, mab⟩ := mtr
      cases mb with
      | global _ => exact hS.elim
      | local_ mdest mctx mlt =>
      obtain ⟨hmd, -, -, -, -, hSt, -⟩ := hS
      subst hmd
      have hnd : ¬ DeliversStable (mpc pcall0 codec)
          crypto (mSt st) ⟨.local_ mdest mctx mlt, mab⟩ (gLeader st, x) := by
        intro hD
        exact h2 hD.1
      have hK := (st_kept (mpc pcall0 codec) crypto
        (coreCodec codec) (mSt st) ⟨.local_ mdest mctx mlt, mab⟩ (gLeader st, x)
        ⟨by rw [hLen]; exact hloc.1, (hAll mdest hloc.1).1.trans hloc.2⟩
        ⟨by rw [hLen]; exact hLOk.1, (hAll _ hLOk.1).1.trans hLOk.2⟩ hnd).1
      rw [hX] at hK
      rw [hSt]
      exact hK hm
    clear hSL
    generalize nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ (some q) = st' at *
    exact CoreSH.tshg_combine (lsView st) (lsView st') (gLeader st) (gLeader st') _ htime
      ⟨hce, hsub⟩ hall h5
  · rw [ite_eq_right hce]
    have hce0 : cands st (thC pcall0 codec st) = ∅ := not_not.mp hce
    have hDN := (CoreSH.dN_in (lsView st) (gLeader st) (thC pcall0 codec st) hDB).1
    by_cases hce' : cands (nextState wf pcall0 cparams crypto codec st
        ⟨.local_ dest ctx lt, ab⟩ (some q)) (thC pcall0 codec st) ≠ ∅
    ·
      rw [ite_eq_left hce']
      have hT := tshg_in _ (thC pcall0 codec st) ⟨hGI', hfresh', hTI'⟩ hLOk' hce'
      rw [htime, htg] at hT
      have : st.time ≤ dN st (thC pcall0 codec st) := hDN
      have h6 := hT.2
      gsh_omega
    · rw [ite_eq_right hce']
      have hce'' : cands (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx lt, ab⟩ (some q)) (thC pcall0 codec st) = ∅ := not_not.mp hce'
      have hND : ∀ x : Nat, x ≥ thC pcall0 codec st →
          ¬ DeliversStable (mpc pcall0 codec) crypto (mSt st)
            (mTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩
              (some q)) (dest, x) := by
        intro x hx hD
        have hd := nudge_delivered wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx lt, ab⟩ (some q) x ⟨hloc, rfl⟩ hQ.2 hD ⟨hagree, hcanon⟩
        simp only at hd
        have hmem : dest ∈ cands (nextState wf pcall0 cparams crypto codec st
            ⟨.local_ dest ctx lt, ab⟩ (some q)) (thC pcall0 codec st) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hd.1]; exact hloc.1),
            hd.2.1, le_trans hx hd.2.2⟩
        rw [hce''] at hmem
        simp at hmem
      have := dN_step_other wf pcall0 cparams crypto codec st
        ⟨.local_ dest ctx lt, ab⟩ (some q) src at_ cnt (thC pcall0 codec st) h1 h2 hND
        ⟨hB', hgl⟩
      omega

end ReplicatedLogServiceRestriction
