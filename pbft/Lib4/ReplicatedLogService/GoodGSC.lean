import Lib4.ReplicatedLogService.GoodAdopt

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewProof Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

theorem gsc_l_props {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      GSC pcall0 codec st src) :
    qy.isSome = true ∧
    match tr.base, qy with
    | .local_ _ _ _, some q =>
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let props := (cCtx wf crypto codec tr q).first.first.proposals ()
      let om := (lMerge pcall0 codec st).get!
      (∀ c, stepFresh wf codec evt q c = []) ∧
      ∀ i, i < props.length → (props[i]!).1 ∈ om.m ∧ om.low ≤ (props[i]!).1 ∧
        (props[i]!).1 < om.low + st.extra.first.second.second.params.window
    | _, _ => True := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hpre := fun (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) =>
    good_l_props_pre wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
      ⟨h2.1, h2.2.1⟩ h3
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hs : (lMerge pcall0 codec st).isSome = true := h2.2.2.2.1
  have hlt : rLo st < (lMerge pcall0 codec st).get!.low := h2.2.2.2.2
  have hinv := h1.1.1.1
  refine ⟨hQ.1, ?_⟩
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hd : d = gLeader st := h2.1
  subst hd
  have hqyp := hQ.2
  dsimp only at hqyp hpre ⊢
  have hshape := (proposals_shape wf crypto codec
    (⟨.local_ (gLeader st) ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial).2
  have hbl := proposals_below_limit wf crypto codec
    (⟨.local_ (gLeader st) ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  dsimp only at hshape hbl
  by_cases hto : ∃ t, l = .timeout t
  · obtain ⟨t, rfl⟩ := hto
    have hLd : stepLeads codec (EnumeratedNetwork.transitionEvent crypto
        (.local_ (gLeader st) ctx (.timeout t))) q = false := by
      simp [stepLeads, EnumeratedNetwork.transitionEvent]
    have hR : stepRepro codec (EnumeratedNetwork.transitionEvent crypto
        (.local_ (gLeader st) ctx (.timeout t))) q = [] := by
      simp [stepRepro, hLd]
    have hF : ∀ c, stepFresh wf codec (EnumeratedNetwork.transitionEvent crypto
        (.local_ (gLeader st) ctx (.timeout t))) q c = [] := by
      intro c; simp [stepFresh, hLd]
    refine ⟨hF, fun i hi => ?_⟩
    rw [hshape, hR, hF] at hi
    simp at hi
  have hPre := hpre (by
    cases l with
    | timeout t => exact absurd ⟨t, rfl⟩ hto
    | _ => simp)
  have h3 : ∀ t, l ≠ .timeout t := fun t h => hto ⟨t, h⟩
  obtain ⟨hAd, hEp, -, hmcEc, hleads, hstop, -⟩ := hPre
  have hSP :=
      step_checks_pointwise wf pcall0 cparams crypto codec st _ _ q hqyp hL
  have hnt : ∀ t, EnumeratedNetwork.transitionEvent crypto
      (.local_ (gLeader st) ctx l) ≠ .timeout t := by
    intro t
    cases l with
    | timeout t' => exact absurd rfl (h3 t')
    | _ => simp [EnumeratedNetwork.transitionEvent]
  have hLd := glf_stepLeads codec _ q _ hnt hEp hleads hstop
  have hOm := glf_stepOm_is codec _ q hLd hAd
  leaf_norm at hEp hSP hmcEc
  rw [hEp, hmcEc, hSP.2.1] at hOm
  obtain ⟨hlow, -, -, -, hwin, -⟩ :=
    (query_leaf_parts wf pcall0 crypto codec st _ _ q hqyp hL).1.2.1
  have hw : (lmSt st).extra.params.window =
      st.extra.first.second.second.params.window :=
    congrArg (·.window) (core_params_agree codec st _ hL)
  have hOm' : stepOm codec (EnumeratedNetwork.transitionEvent crypto
      (.local_ (gLeader st) ctx l)) q = lMerge pcall0 codec st := hOm
  generalize hevt : EnumeratedNetwork.transitionEvent crypto
    (.local_ (gLeader st) ctx l) = evt at hOm' hLd hshape hbl ⊢
  have hK : stepKraise codec evt q = true := by
    unfold stepKraise
    rw [hOm', hs, hlow]
    simp only [Bool.true_and, decide_eq_true_eq]
    exact hlt
  have hF : ∀ c, stepFresh wf codec evt q c = [] := fun c =>
    stepFresh_kraise wf codec evt q c hK
  have hlim : stepLimit codec evt q = (lMerge pcall0 codec st).get!.low +
      st.extra.first.second.second.params.window := by
    simp only [stepLimit, stepKlead, hK, ↓reduceIte, hOm', hwin, hw]
  have hc : (stepLeads codec evt q && (stepOm codec evt q).isSome) = true := by
    simp only [hLd, hOm', hs, Bool.and_self]
  have hRep : stepRepro codec evt q =
      ReplicatedLogServiceImplementation.reproposals q.first.first
        (stepOm codec evt q).get! (stepStart codec evt q) (stepLimit codec evt q)
        (ReplicatedLogServiceImplementation.woken (mqy q)) (stepEpoch codec evt q)
        (stepPayCert codec evt q) := by
    simp only [stepRepro, hc, ↓reduceIte]
  have hst : (lMerge pcall0 codec st).get!.low ≤ stepStart codec evt q := by
    have hmx : ∀ a b : Nat, b ≤ ReplicatedLogServiceImplementation.max_ a b := by
      intro a b
      show b ≤ (if a > b then a else b)
      split <;> omega
    simp only [stepStart, hOm', hs, ↓reduceIte]
    exact hmx _ _
  refine ⟨hF, fun i hi => ?_⟩
  have hb := hbl i hi
  rw [hlim] at hb
  rw [hshape, hF, List.append_nil, hRep] at hi hb ⊢
  obtain ⟨g1, -⟩ := good_repro_slots q.first.first (stepOm codec evt q).get!
    (stepStart codec evt q) (stepLimit codec evt q)
    (ReplicatedLogServiceImplementation.woken (mqy q)) (stepEpoch codec evt q)
    (stepPayCert codec evt q)
  have hm := repro_in_merged q.first.first (stepOm codec evt q).get!
    (stepStart codec evt q) (stepLimit codec evt q)
    (ReplicatedLogServiceImplementation.woken (mqy q)) (stepEpoch codec evt q)
    (stepPayCert codec evt q) _ ⟨i, hi, rfl⟩
  have hmm : (stepOm codec evt q).get!.m = (lMerge pcall0 codec st).get!.m := by
    rw [hOm']
  rw [hmm] at hm
  exact ⟨hm, le_trans hst (g1 i ⟨Nat.zero_le _, hi⟩), hb⟩

theorem gsc_l_sends {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      GSC pcall0 codec st src) :
    ∀ n : SeqNum, Dafny.IMap.Mem (nextState wf pcall0 cparams crypto codec st tr
          qy).extra.first.first.sent (n, maxEpoch st) →
      n ∈ (lMerge pcall0 codec st).get!.m ∧
      n < (lMerge pcall0 codec st).get!.low +
        st.extra.first.second.second.params.window := by
  have hGP := gsc_l_props wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  have hc2 := (r11_stages_c h1.2.1.2.2.2.2.2.2.1 h2.2).2.2.2.1
  have h1c := h1
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1c
  have hGC :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx hcg hloc
  dsimp only at hGC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnew, -⟩ := hGC
  have hctx' := hctx
  obtain ⟨⟨hinv, hqv, -⟩, -, -⟩ := hctx'
  obtain ⟨hqs, hq⟩ :=
      qy_local_gs wf pcall0 cparams crypto codec st tr qy hqv hloc
  have hLI := good_log_is wf pcall0 cparams crypto codec st tr qy hloc hqs
    (qy_match_gs wf pcall0 cparams crypto codec st tr qy hloc hqs hq) hinv
  intro n hn
  by_cases hold : Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st)
  · exact hc2 n hold
  have hp := hnew n ⟨hn, hold⟩
  obtain ⟨hd, -⟩ := h2
  revert hd hp hLI hloc hq hqs hGP
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => intro _ h; exact h.elim
  | local_ d ctx l =>
    cases qy with
    | none => intro _ _ hqs; simp at hqs
    | some q =>
      intro hGP hloc hqs hq hLI hp hd
      simp only at hd hLI
      subst hd
      dsimp only at hGP
      obtain ⟨-, -, hG⟩ := hGP
      obtain ⟨-, -, hltr⟩ := hLI
      unfold AbstractLog.HonestProposeAt AbstractLog.ProposeAt at hp
      rw [hltr] at hp
      obtain ⟨⟨hpr, -⟩, -⟩ := hp
      obtain ⟨i, hi, hie⟩ := proposed_slot_gsl _ _ _ _ _ _ hpr
      obtain ⟨a, -, c⟩ := hG i hi
      rw [← hie]
      exact ⟨a, c⟩

theorem gsc_l_proposed {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      GSC pcall0 codec st src) :
    ∀ n, n ∈ (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
        st]!.get!.first.second.second.proposed →
      n ≥ (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
        st]!.get!.first.second.first.ledger.low ∧
      n ∈ (lMerge pcall0 codec st).get!.m := by
  have h2' := And.intro h2.1 h2.2.1
  have hc3 := (r11_stages_c h1.2.1.2.2.2.2.2.2.1 h2.2).2.2.2.2.1
  have hS := good_l_sent wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2'
  dsimp only at hS
  obtain ⟨-, -, -, -, -, -, hlow, -⟩ := hS
  have hlt : rLo st < (lMerge pcall0 codec st).get!.low := h2.2.2.2.2
  unfold rLo at hlt
  have hX : ∃ X : Finset SeqNum,
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
        st]!.get!.first.second.second.proposed =
        keptAbove (st.nodes[gLeader st]!.get!.first.second.second.proposed ∪ X)
          st.nodes[gLeader st]!.get!.first.second.first.ledger.low
          (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
            st]!.get!.first.second.first.ledger.low ∧
      ∀ n, n ∈ X → n ∈ (lMerge pcall0 codec st).get!.m ∧
        (lMerge pcall0 codec st).get!.low ≤ n := by
    by_cases hT : match tr.base with
        | .local_ _ _ l => (match l with | .timeout _ => True | _ => False)
        | .global _ => False
    · obtain ⟨X, hX0, -, -, hXp, -⟩ :=
        good_l_sent_xt wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2' hT
      subst hX0
      exact ⟨∅, hXp, by simp⟩
    have h3 : match tr.base with
        | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
        | .global _ => False := by
      have hloc := h1.2.2.1
      revert hT hloc
      rcases tr.base with g | ⟨_, _, l⟩
      · simp
      · intro a _; exact a
    obtain ⟨X, hXe, -, -, hXp, -⟩ :=
      good_l_sent_xm wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2' h3
    refine ⟨X, hXp, fun n hn => ?_⟩
    obtain ⟨hqs, hGP⟩ :=
      gsc_l_props wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
    revert hXe hGP
    rcases tr with ⟨base, abs⟩
    cases base with
    | global _ => exact h2.1.elim
    | local_ d ctx l =>
      cases qy with
      | none => simp at hqs
      | some q =>
        intro hXe hGP
        dsimp only at hXe hGP
        obtain ⟨-, hG⟩ := hGP
        rw [hXe] at hn
        have hn1 := (cCtx_markSlots wf crypto codec
          (⟨.local_ d ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial n).1 hn
        obtain ⟨⟨i, hi, hie⟩, -⟩ := (good_markSlots_is _ _ _ n).1 hn1
        obtain ⟨a, b, -⟩ := hG i hi
        rw [← hie]
        exact ⟨a, b⟩
  obtain ⟨X, hXp, hXm⟩ := hX
  intro n hn
  rw [hXp] at hn
  unfold keptAbove at hn
  split at hn
  · simp only [Finset.mem_filter, Finset.mem_union] at hn
    obtain ⟨hm, hge⟩ := hn
    rcases hm with hm | hm
    · exact ⟨hge, (hc3 n hm).2⟩
    · exact ⟨hge, (hXm n hm).1⟩
  next hng =>
    simp only [Finset.mem_union] at hn
    rcases hn with hm | hm
    · have : n ≥ st.nodes[gLeader st]!.get!.first.second.first.ledger.low :=
        (hc3 n hm).1
      exact ⟨by first | omega | (unfold SeqNum at *; omega), (hc3 n hm).2⟩
    · have := (hXm n hm).2
      exact ⟨by first | omega | (unfold SeqNum at *; omega), (hXm n hm).1⟩

theorem gsc_l_log {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      GSC pcall0 codec st src) :
    ∀ n, n ∈ (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
        st]!.get!.first.second.first.ledger.log →
      n ≥ (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
        st]!.get!.first.second.first.ledger.low ∧
      (n ≥ (lMerge pcall0 codec st).get!.low →
        n ∈ (lMerge pcall0 codec st).get!.m) := by
  have h2' := And.intro h2.1 h2.2.1
  have hcs := (r11_stages_c h1.2.1.2.2.2.2.2.2.1 h2.2).1
  have hP := gsc_l_proposed wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  have hS := good_l_sent wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2'
  dsimp only at hS
  obtain ⟨-, -, -, -, hlen, hsome, hlow, hprop⟩ := hS
  have hM := lMerge_l wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2'
  dsimp only at hM
  obtain ⟨hqs, -, -, -, -, -, -, hm1, hm2⟩ := hM
  have hA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  dsimp only at hA
  obtain ⟨-, -, -, -, -, -, hinv', -⟩ := hA
  have hb := h1.2.1.1
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hb.2.2.1, hb.2.2.2.1⟩
  intro n hn
  have hnodeok := hinv'.2.2.2.1 (gLeader st) ⟨hlen ▸ hl.1, hsome⟩
  have hnlo := hnodeok.1.2.2.1 n hn
  refine ⟨hnlo, fun hge => ?_⟩
  cases qy with
  | none => simp at hqs
  | some q =>
    rcases l_log_w9_at wf pcall0 cparams crypto codec st tr (some q)
      src at_ cnt h1 n h2' ⟨hcs, fun _ _ => hge⟩
      ⟨hlen, hsome, hn, hnlo, hlow, hprop⟩ (fun he => hm2 he)
        (fun he => (hm1 he).1) with hp | ⟨-, -, hm⟩
    · exact (hP n hp).2
    · exact hm

theorem gsc_l_wm {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      GSC pcall0 codec st src) :
    (lMerge pcall0 codec st).get!.low ≤
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
        st]!.get!.first.second.second.wm := by
  have hc7 := (r11_stages_c h1.2.1.2.2.2.2.2.2.1 h2.2).2.2.2.2.2.2.2.2
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hWL := wm_local (hcore := hcore) wf pcall0 cparams crypto codec st tr qy
    h1.2.2.1 hQ.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hd : d = gLeader st := h2.1
  subst hd
  dsimp only at hWL
  rw [(hWL (gLeader st) hL).1]
  split <;> simp only [not_true_eq_false, and_false, ↓reduceIte, not_false_eq_true,
    and_self] <;>
    first | exact hc7 | exact le_trans hc7 (AbstractCore.raise_wm_ge
      (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) _)

theorem gsc_inflight_empty {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes[gLeader st]!.get!.first.second.second.inflight = Dafny.Map.empty := by
  have h2' := And.intro h2.1 h2.2.1
  have hinf0 := gsc_inflight h1.2.1.2.2.2.2.2.2.1 h2.2
  have hGP := gsc_l_props wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  have hpool := fun (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) =>
    good_l_pool wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2' h3
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  obtain ⟨hqs, hGP⟩ := hGP
  show (nextState wf pcall0 cparams crypto codec st tr
    qy).nodes[gLeader st]!.get!.first.second.second.inflight = Dafny.Map.empty
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hqs
  have hd : d = gLeader st := h2.1
  subst hd
  dsimp only at hGP hpool
  obtain ⟨hF, -⟩ := hGP
  by_cases hto : ∃ t, l = .timeout t
  · obtain ⟨t, rfl⟩ := hto
    have hTK := timeout_keeps wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx (.timeout t), abs⟩ (gLeader st) ctx t q rfl hL
    exact hTK.2.1.trans hinf0
  have hP := hpool (by
    cases l with
    | timeout t => exact absurd ⟨t, rfl⟩ hto
    | _ => simp)
  obtain ⟨-, -, -, -, -, -, -, -, -, hfl, -⟩ := hP
  have hmk := cCtx_marks wf crypto codec
    (⟨.local_ (gLeader st) ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  dsimp only at hmk
  have hno : ∀ k, k ∉ (nextState wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx l, abs⟩ (some q)).nodes[gLeader
        st]!.get!.first.second.second.inflight := by
    intro k hk
    rcases hfl k hk with ⟨hk0, -⟩ | ⟨i, -, hi, hik⟩
    · have hk1 : k ∈ (Dafny.Map.empty : Dafny.Map CoreAPI.Key SeqNum) := by
        rw [← hinf0]; exact hk0
      exact Dafny.Map.not_mem_empty k hk1
    · have hsm : (((cCtx wf crypto codec
          (⟨.local_ (gLeader st) ctx l, abs⟩ : Transition P1 P2 P4 Nonce)
            q).first.second.proposed)[i]!).2.isSome = true := by
        simp [hik]
      rw [hmk] at hi hsm
      obtain ⟨r, hr, -⟩ := allMarks_key _ _ _ _ i hi hsm
      simp [stepReqat, hF] at hr
  apply Dafny.Map.ext
  intro k
  rw [(Dafny.Map.get?_eq_none_iff _ k).2 (hno k)]
  exact (Dafny.Map.get?_empty k).symm

theorem good_at_lc {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧
    CGStages wf pcall0 codec st' src at_ ∧
    gdTotal wf pcall0 codec st' src at_ ≤ gdTotal wf pcall0 codec st src at_ := by
  have h2' := And.intro h2.1 h2.2.1
  have hgc := good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  obtain ⟨-, -, htime, -, hst', hcf', hinv', -, -, -, -, hvote', hstab',
      hwin', -⟩ := hgc
  have hfc := (r11_stages_c h1.2.1.2.2.2.2.2.2.1 h2.2).2.2
  obtain ⟨hc1, -, -, -, -, hc6, -⟩ := hfc
  obtain ⟨hgb, hg5, -, hcs, -, -, -, -⟩ :=
      good_l_sent wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2'
  have hM := lMerge_l wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2'
  dsimp only at hM
  obtain ⟨-, -, hgl, hme, -, -, -, hm1, -⟩ := hM
  have he : maxEpoch st > 0 := h2.2.2.1
  have hs : (lMerge pcall0 codec st).isSome = true := h2.2.2.2.1
  have hlm : lMerge pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) =
      lMerge pcall0 codec st := (hm1 he).2
  obtain ⟨-, -, -, -, hdelay, -, -, hpar, -⟩ :=
      p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1
  obtain ⟨-, ⟨-, hbp, -⟩, -, ⟨-, -, -, -, hper⟩⟩ := params_same st _ ⟨hpar, hdelay⟩
  have hsends := gsc_l_sends wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  have hprop := gsc_l_proposed wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  have hinf := gsc_inflight_empty wf pcall0 cparams crypto codec st tr qy src at_ cnt
      h1 h2
  have hlog := gsc_l_log wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  have hwm := gsc_l_wm wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hinf
  have hcfl : CGFlight pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
    unfold CGFlight
    dsimp only
    rw [hgl]
    have hinf' : JoinProgram2Sum.X2.inflight (nextState wf pcall0 cparams crypto codec
        st tr qy).nodes[gLeader st]!.get!.first.second = Dafny.Map.empty := hinf
    rw [hinf']
    refine ⟨fun k hk => absurd hk (Dafny.Map.not_mem_empty k),
      fun k hk => absurd hk (Dafny.Map.not_mem_empty k),
      fun hk => absurd hk (Dafny.Map.not_mem_empty _)⟩
  by_cases hC' : GSC pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) src
  ·
    have hfc' : CGFactsC wf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
      unfold CGFactsC
      dsimp only
      rw [hgl, hme, hlm, hpar]
      exact ⟨hc1, hsends, hprop, hinf, fun n hn hge => (hlog n hn).2 hge, hc6, hwm⟩
    have hstg : CGStages wf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
      simp only [CGStages, hg5, hC', ↓reduceIte]; exact ⟨hcs, hcfl, hfc'⟩
    refine ⟨hgb, hstg, ?_⟩
    have hdc := dC_step_l wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2.1
      ⟨h2.2, (r11_stages_c h1.2.1.2.2.2.2.2.2.1 h2.2).2.2⟩ hC'
    rw [gdTotal_c wf pcall0 codec _ src at_ hC', gdTotal_c wf pcall0 codec st src at_ h2.2,
      hbp]
    unfold Time at *; omega
  ·
    obtain ⟨omv, homv⟩ := Option.isSome_iff_exists.mp hs
    have hlo : omv.low ≤ rLo (nextState wf pcall0 cparams crypto codec st tr qy) := by
      have := low_of_not_gsc hg5 hC' ⟨by rw [hme]; exact he, by rw [hlm]; exact hs⟩
      rw [hlm, homv] at this
      exact this
    have hrl : rLo (nextState wf pcall0 cparams crypto codec st tr qy) =
        (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
          st]!.get!.first.second.first.ledger.low := by
      unfold rLo; rw [hgl]
    rw [hrl] at hlo
    simp only [homv, Option.get!_some] at hc1 hc6 hsends hprop hlog
    have hwf : CGWinFacts wf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
      apply cgWinFacts_adopt_pure wf pcall0 codec _ src at_ omv
        ⟨hgb, hg5, by rw [hme]; exact he⟩ (by rw [hlm, homv])
      dsimp only
      rw [hgl]
      have hwin' : win (nextState wf pcall0 cparams crypto codec st tr qy) =
          (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
            st]!.get!.first.second.first.ledger.low +
            st.extra.first.second.second.params.window := by
        unfold win; rw [hrl, hpar]
      have hmh : mhOf pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) =
          omv.hi := by
        simp only [mhOf, hlm, homv, hme]; simp [he]
      refine ⟨hlo, hc1, ?_, hprop, hinf,
        fun n hn => (hlog n hn).2 (le_trans hlo (hlog n hn).1), ?_⟩
      · rw [hme, hwin']
        intro n hn
        have := (hsends n hn).2
        first | omega | (unfold SeqNum at *; omega)
      · rw [hmh, hrl, hpar]
        first | omega | (unfold SeqNum at *; omega)
    have hstg : CGStages wf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
      simp only [CGStages, hg5, hC', ↓reduceIte]; exact ⟨hcs, hcfl, hwf⟩
    refine ⟨hgb, hstg, ?_⟩
    have hvs := cgVotes_of wf pcall0 codec _ ⟨hinv', gBase_lOk _ src at_ hgb⟩
    have hgp : GoodPre wf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_ :=
      ⟨hgb, hst', hcf', hvote', hstab', hwin', hstg, hvs⟩
    obtain ⟨-, -, -, -, -, -, -, -, hcap, hp0, -⟩ := h1.1.1
    have hbl := good_bounds_late wf pcall0 codec _ src at_ hinv'
      (by rw [hpar, issuers_step]; exact hcap) ⟨hgp, by rw [hper]; exact hp0⟩ hg5 hC'
    have hdc := (dC_in wf pcall0 codec st src at_
      ⟨h1.1.1.1, h1.2.1.1, h1.2.1.2.2.1⟩).1
    rw [gdTotal_c wf pcall0 codec st src at_ h2.2]
    rw [htime, hbp] at hbl
    unfold Time at *; omega

end ReplicatedLogServiceRestriction
