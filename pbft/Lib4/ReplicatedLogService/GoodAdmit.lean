import Lib4.ReplicatedLogService.GoodLeaderKey0

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewValue ViewProof Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

theorem stepCtx_check {M P1 P2 P4 Nonce : Type} (tr : Transition P1 P2 P4 Nonce)
    (h : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    (stepCtx (M := M) tr).checkRequest = stepCheck tr := by
  rcases tr with ⟨base, abs⟩
  rcases base with g | ⟨d, ctx, l⟩
  · exact h.elim
  · rfl

theorem good_ctx_allot {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    st.extra.first.second.second.params.allotment * issuers st <
      st.extra.first.second.second.params.capacity :=
  h1.1.1.2.2.2.2.2.2.2.2.1

private theorem good_query_at_leader {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce)
    (qy : Option Query) (q : Query) (y : NodeID)
    (h1 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h2 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h3 : match tr.base with | .local_ dest _ _ => dest =
                              y | .global _ => False)
    (h4 : qy = some q) :
    ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
      crypto codec pcall0) st y (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
  have h := (query_at_local wf pcall0 cparams crypto codec st tr qy h1 h2).2
  subst h4
  cases tr with
  | mk base ext =>
    cases base with
    | global g => exact h3.elim
    | local_ dest a l =>
      simp only at h h3
      subst h3
      exact h

theorem delivers_held_underCap {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (q : Query) (key0 : CoreAPI.Key)
    (ctx : ReplicatedLogServiceAPI.Context)
    (hL : gLeader st < st.nodes.length ∧ st.nodes[gLeader st]!.isSome = true)
    (hd : match tr.base with
      | .local_ dest _ _ => dest = gLeader st
      | .global _ => False)
    (h1 : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
        wf).Qyp crypto codec pcall0) st (gLeader st)
        (EnumeratedNetwork.transitionEvent crypto tr.base) q)
    (h2 : DeliversKey0At wf pcall0 cparams crypto codec st tr (some q) key0
      (gLeader st))
    (h3 : key0 ∈ st.nodes[gLeader st]!.get!.first.second.second.held)
    (hci : CoreInvar codec st := by core_invar) :
    stepUnderCap codec (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx = true := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact hd.elim
  | local_ dest a l =>
  simp only at hd
  subst hd
  cases l with
  | timeout t => simp [DeliversKey0At] at h2
  | interrupt => simp [DeliversKey0At] at h2
  | message c sr msg ps =>
  obtain ⟨-, b, hb⟩ := h2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hself, -⟩ :=
    (query_leaf_parts wf pcall0 crypto codec st (gLeader st) _ q h1 hL).2.1
  have hs : ReplicatedLogServiceImplementation.selfFetch codec (mqy q)
      (EnumeratedNetwork.transitionEvent crypto
        (.local_ (gLeader st) a (.message c sr msg ps))) = true := by
    simp [ReplicatedLogServiceImplementation.selfFetch,
      ReplicatedLogServiceImplementation.clientMessage,
      EnumeratedNetwork.transitionEvent, hb, hself]
  simp [stepUnderCap, ReplicatedLogServiceImplementation.underCap, hs]

theorem l_delivers_underCap {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (q : Query) (src at_ : NodeID) (cnt : Counter)
    (key0 : CoreAPI.Key) (ctx : ReplicatedLogServiceAPI.Context)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr (some q) src cnt at_)
    (h2 : match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False)
    (h3 : DeliversKey0At wf pcall0 cparams crypto codec st tr (some q) key0
      (gLeader st))
    (h4 : key0 ∈ st.nodes[gLeader st]!.get!.first.second.second.held)
    (hci : CoreInvar codec st := by core_invar) :
    stepUnderCap codec (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx = true := by
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hq :=
    (query_at_local wf pcall0 cparams crypto codec st tr (some q) h1.1.1.2.1
      h1.2.2.1).2
  have hq' : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
      wf).Qyp crypto codec pcall0) st (gLeader st)
      (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
    cases tr with
    | mk base ext =>
      cases base with
      | global g => exact h2.elim
      | local_ dest a l =>
        simp only at hq h2
        subst h2
        exact hq
  exact delivers_held_underCap wf pcall0 cparams crypto codec st
    tr q key0 ctx hL h2 hq' h3 h4

theorem good_gMul_le (a b c : Nat) (h1 : a ≤ b) : gMul a c ≤ gMul b c := by
  simp only [gMul]; exact Nat.mul_le_mul_right c h1

theorem good_gMul_pred (a c : Nat) (h1 : a > 0) :
    gMul (a - 1) c + c = gMul a c := by
  simp only [gMul]
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  simp [Nat.add_mul]

theorem good_invH {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (h1 : InvarHelper wf pcall0 codec st) :
    InvH wf pcall0 codec st := h1

private theorem good_stages_not5 {M P1 P2 P4 : Type}
    (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h1 : CurrentGoodAt wf pcall0 codec st src at_) (h2 : ¬ GS5 st src)
    (hC : ¬ GSC pcall0 codec st src) :
    CGSent wf st src ∧ CGFlight pcall0 codec st src at_ ∧
      CGWinFacts wf pcall0 codec st src at_ := by
  have h := h1.2.2.2.2.2.2.1
  simp only [CGStages, h2, hC, ↓reduceIte] at h
  exact h

private theorem l_stage_l_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False) ∧ ¬ GS5 st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ ¬ GS5 st' src ∧ LOk st' ∧ gLeader st' = gLeader st ∧
    maxEpoch st' = maxEpoch st ∧
    st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
      st'.time = st.time ∧ st'.delay = st.delay ∧
    rLo st' ≥ rLo st ∧ (rLo st' = rLo st → rb st' = rb st ∧ win st' = win st) ∧
    mhOf pcall0 codec st' = mhOf pcall0 codec st ∧ maxLow st' ≥ maxLow st := by
  dsimp only
  generalize hst' : nextState wf pcall0 cparams crypto codec st tr qy = st'
  obtain ⟨-, -, htime, hdelay, -, -, -, hmax, hlead, -, hbase, -,
      -, -, hml, -⟩ :=
    good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  obtain ⟨-, h5', hsub, -, -, -, hlow, hprop⟩ :=
    good_l_sent wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  obtain ⟨-, hLOk, -, -, -, -, -, hmerge, -⟩ :=
    lMerge_l wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  obtain ⟨-, -, -, -, -, -, -, hparams, -⟩ :=
    p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1
  rw [hst'] at htime hdelay hmax hlead hbase hml h5' hsub hlow hprop
                hLOk hmerge hparams
  have hRLo : rLo st' ≥ rLo st := by simp only [rLo, hlead]; exact hlow
  have hMH : mhOf pcall0 codec st' = mhOf pcall0 codec st := by
    simp only [mhOf, hmax]
    by_cases he : maxEpoch st > 0
    · rw [(hmerge he).2]
    · simp only [he, false_and, ↓reduceIte]
  have hmiss : ∀ (s : State P1 P2 P4) m, m ∈ gMissing wf s src at_ → m ≥ rLo s := by
    intro s m hm
    simp only [gMissing, Finset.mem_filter, HasSlot, not_or] at hm
    simp only [rLo]; unfold SeqNum at *; omega
  have hsubm : ∀ m, m ∈ gMissing wf st' src at_ → m ∈ gMissing wf st src at_ :=
      fun m hm => hsub hm
  refine ⟨hbase, h5', hLOk, hlead, hmax, hparams, htime, hdelay, hRLo, ?_, hMH,
    hml⟩
  intro heq
  have hP : period st' = period st := by simp only [period, hparams]
  exact ⟨by simp only [rb, heq, hP], by simp only [win, heq, hparams]⟩

private theorem good_sat_pred (r : Nat) : sat ((r : Int) - 1) = r - 1 := by
  simp only [sat]; split <;> omega

private theorem good_delivers_mc_msg {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (key0 : CoreAPI.Key) (y : NodeID)
    (h : DeliversKey0At wf pcall0 cparams crypto codec st tr qy key0 y) :
    match tr.base with
    | .local_ _ _ l =>
        (match l with | .message _ _ msg _ => IsMCMsg codec msg | _ => False)
    | .global _ => False := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global _ => exact h.elim
  | local_ d ctx l =>
  cases l with
  | timeout t => exact h.elim
  | interrupt => exact h.elim
  | message a b msg sigs => exact isSelfFetch_mc codec msg _ h.2

private theorem mc_msg_slot_none {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) (sigs : List Signature) (hmc : IsMCMsg codec msg) :
    ReplicatedLogServiceImplementation.slotOf codec (.message msg sigs) = none := by
  apply slotOf_none_aux codec msg
  intro hl
  unfold IsLogMsg at hl
  unfold IsMCMsg at hmc
  revert hl hmc
  generalize codec.dec msg = u
  intro hl hmc
  rcases u with _ | u
  · exact hl
  · rcases u with (u | u) | u <;> simp_all

private theorem good_admit_rec_grows {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (m : SeqNum)
    (h3 : RecordedSomewhere st m)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    RecordedSomewhere (nextState wf pcall0 cparams crypto codec st tr qy)
      m := by
  have hx := x_logs_grow (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h2
  obtain ⟨h, hlt, hs, hm⟩ := h3
  exact ⟨h, hx.1 ▸ hlt, (hx.2.1 h hlt).trans hs, (hx.2.2 h ⟨hlt, hs⟩).2.1 m hm⟩

private theorem gDl0_set_mono_aux {P1 P2 P4 : Type}
    (st st' : State P1 P2 P4) (ns e : Nat) (dl dl' : SeqNum × Nat → Option Time)
    (h1 : ∀ m : SeqNum,
      m ≤ ns ∧ ¬ RecordedSomewhere st' m ∧ Dafny.IMap.Mem dl' (m, e) →
      ¬ RecordedSomewhere st m ∧ Dafny.IMap.Mem dl (m, e) ∧
        (dl' (m, e)).get! ≤ (dl (m, e)).get!) :
    gMax (((Finset.range (ns + 1)).filter (fun m =>
        ¬ RecordedSomewhere st' m ∧
            Dafny.IMap.Mem dl' (m, e))).image (fun m => (dl' (m, e)).get!)) ≤
      gMax (((Finset.range (ns + 1)).filter (fun m =>
        ¬ RecordedSomewhere st m ∧
            Dafny.IMap.Mem dl (m, e))).image (fun m => (dl (m, e)).get!)) := by
  apply good_gMax_mono
  intro x hx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
  obtain ⟨m, ⟨hm, hrs, hmem⟩, rfl⟩ := hx
  obtain ⟨hrs0, hmem0, hle⟩ := h1 m ⟨Nat.lt_succ_iff.mp hm, hrs, hmem⟩
  exact
    ⟨_, Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm,
    hrs0, hmem0⟩, rfl⟩, hle⟩

private theorem good_ld0_key_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src ∧ gMissing wf st src at_ = ∅)
    (h3 : ¬ GS32 st src at_ ∧ ¬ GS1 st src at_)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let l := gLeader st
    let mn := st.nodes[l]!.get!.first.second
    let key0 : CoreAPI.Key :=
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
        src)
    st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
    st'.nodes[at_]!.isSome = true ∧
    (let ml := st'.nodes[l]!.get!.first.second
     key0 ∈ mn.inflight ∧ key0 ∈ ml.inflight ∧
       ml.inflight.get! key0 = mn.inflight.get! key0 ∧
     key0 ∈ ml.held ∧
     ExecutionLedger.expected st'.nodes[at_]!.get!.first.second.first.ledger src =
       key0.2 ∧
     ExecutionLedger.expected ml.ledger src ≥ key0.2) := by
  intro st' l mn key0
  have hInv : InvarHelper wf pcall0 codec st := h1.1.1.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hfl : key0 ∈ mn.inflight := by
    have := h3.2; simp only [GS1, not_not] at this; exact this
  have hheld : key0 ∈ mn.held := by
    have := h3.1; simp only [GS32, not_or, not_not] at this; exact this.2
  have hCF := (good_stages_not5 (hC := hC) wf pcall0 codec st src at_ h1.2.1 h2.2.1).2.1
  have hxl := (hCF.2.2 hfl).1
  have hcg := (counts_grow wf pcall0 cparams crypto codec st tr qy (gLeader st)
    hInv h1.1.1.2.1 hL).2.2 src
    (p1_src_lt wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1.1)
  have hq :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hv := stepViewsL_at wf pcall0 cparams crypto codec st tr qy h1.2.2.1 hq.1
  have hns :=
      good_l_key_not_stale wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
  have hpool := good_l_pool wf pcall0 cparams crypto codec st tr qy src at_ cnt
      h1 ⟨h2.1, h2.2.1⟩
  have hnew :=
    fun s k i => good_l_new_flight_a (hC := hC) wf pcall0 cparams crypto codec st tr
    qy src at_ cnt s k i h1 ⟨h2.1, h2.2.1⟩
  have h2a := h2.1
  obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp hq.1
  subst hqy
  simp only [StepViewsL] at hv
  cases l_eq : tr.base with
  | global g => rw [l_eq] at h2a; exact h2a.elim
  | local_ dest a lt =>
    rw [l_eq] at hv hpool h2a hnew hns
    have hd : dest = gLeader st := h2a
    subst hd
    obtain ⟨hlen, hsome, hsrc', hexp, -⟩ := hns
    have hgoal : key0 ∈ st'.nodes[gLeader st]!.get!.first.second.second.inflight ∧
        st'.nodes[gLeader st]!.get!.first.second.second.inflight.get! key0 =
          mn.inflight.get! key0 ∧
        key0 ∈ st'.nodes[gLeader st]!.get!.first.second.second.held := by
      cases lt with
      | timeout t =>
        have htp := timeout_keeps wf pcall0 cparams crypto codec st _ (gLeader st) _ t q
          (by exact l_eq) hL
        simp only [st']
        leaf_norm; rw [htp.2.1, htp.2.2.1]; exact ⟨hfl, rfl, hheld⟩
      | interrupt =>
        have hp := hpool (by simp)
        simp only at hp
        refine ⟨(hp.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hfl, hheld, fun i hi hmk => ?_⟩).1,
          (hp.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hfl, hheld, fun i hi hmk => ?_⟩).2,
          hp.2.2.2.2.2.2.2.2.2.2.1 hheld⟩ <;>
        · have hn :=
            hnew (((cCtx wf crypto codec tr q).first.second.proposed)[i]!).1
            key0 i (by simp) (by simp only; exact ⟨hi.2, Prod.ext rfl hmk⟩)
          exact absurd hfl hn.2.2.2.1
      | message c s' m ps =>
        have hp := hpool (by simp)
        simp only at hp
        refine ⟨(hp.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hfl, hheld, fun i hi hmk => ?_⟩).1,
          (hp.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hfl, hheld, fun i hi hmk => ?_⟩).2,
          hp.2.2.2.2.2.2.2.2.2.2.1 hheld⟩ <;>
        · have hn :=
            hnew (((cCtx wf crypto codec tr q).first.second.proposed)[i]!).1
            key0 i (by simp) (by simp only; exact ⟨hi.2, Prod.ext rfl hmk⟩)
          exact absurd hfl hn.2.2.2.1
    refine ⟨hlen, hsome, hsrc', hfl, hgoal.1, hgoal.2.1, hgoal.2.2, hexp, ?_⟩
    show ExecutionLedger.expected
      (nextState wf pcall0 cparams crypto codec st tr (some q)).nodes[gLeader
          st]!.get!.first.second.first.ledger src
      ≥ ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src
    have := hcg; unfold ExecutionLedger.Counter Counter at *; omega

private theorem good_ld0_dl_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False) ∧ ¬ GS5 st src)
    (h3 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      let mn := st.nodes[l]!.get!.first.second
      let key0 : CoreAPI.Key :=
        (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
          src)
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      st'.nodes[at_]!.isSome = true ∧
      key0 ∈ mn.inflight ∧ key0 ∈ st'.nodes[l]!.get!.first.second.second.inflight ∧
      st'.nodes[l]!.get!.first.second.second.inflight.get! key0 =
        mn.inflight.get! key0 ∧
      ExecutionLedger.expected st'.nodes[at_]!.get!.first.second.first.ledger src =
        key0.2)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ gDl0 st' src at_ ≤ gDl0 st src at_ := by
  intro st'
  have hInv : InvarHelper wf pcall0 codec st := h1.1.1.1
  obtain ⟨-, -, -, -, -, -, hinv', hmax, hlead, -, hbase'⟩ :=
    good_common_a wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  have hB := good_common_b wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
    h1.2.1 h1.2.2.1 hmax
  have hNs' : NodesOk wf (nextState wf pcall0 cparams crypto codec st tr qy) :=
      hinv'.2.2.2.1
  have hst := good_stages_not5 (hC := hC) wf pcall0 codec st src at_ h1.2.1 h2.2
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  dsimp only at h3
  obtain ⟨hlen, hlsome, -, hfl, hfl', hget, hexp'⟩ := h3
  refine ⟨hbase', ?_⟩
  have hrec :=
      good_admit_rec_grows (hcore := by core_step_ok) wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1
  have hkey : (src, ExecutionLedger.expected
      (nextState wf pcall0 cparams crypto codec st tr
          qy).nodes[at_]!.get!.first.second.first.ledger src) =
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
          src) := by rw [hexp']
  simp only [st', gDl0, hlead, hmax, hkey, hfl, hfl', ↓reduceIte, hget]
  apply gDl0_set_mono_aux
  rintro m ⟨hm, hnr, hdl'⟩
  have hnr0 : ¬ RecordedSomewhere st m := fun hr => hnr (hrec m hr)
  have hprop := ((hst.2.1.2.2 hfl).2.2.1 m hm).resolve_left hnr0
  have hlow : m ≥ st.nodes[gLeader st]!.get!.first.second.first.ledger.low := by
    by_contra hlt
    exact hnr0 ⟨gLeader st, hL.1, hL.2, Or.inr (Nat.lt_of_not_le hlt)⟩
  have hsent := (hst.1 m hlow).mpr hprop
  have hml : m ≥ maxLow st := by
    rcases (maxLow_is st).2 with h0 | ⟨h, hh, hs, heq⟩
    · rw [h0]; exact Nat.zero_le _
    · by_contra hlt
      exact hnr0 ⟨h, hh, hs, Or.inr (by rw [heq]; exact Nat.lt_of_not_le hlt)⟩
  have hnd :
      ¬ AllDone (nextState wf pcall0 cparams crypto codec st tr qy) m := by
    intro hd
    exact hnr (good_done_rec wf _ (gLeader st) m hNs' ⟨hlen ▸ hL.1, hlsome⟩ hd)
  obtain ⟨hdl, -, hle⟩ := hB.2.2.2.2.2.1 m ⟨hml, hsent, hnd⟩
  exact ⟨hnr0, hdl, hle⟩

theorem good_ld0 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src ∧ gMissing wf st src at_ = ∅)
    (h3 : ¬ GS32 st src at_ ∧ ¬ GS1 st src at_)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ gdTotal wf pcall0 codec st' src at_ ≤
      gdTotal wf pcall0 codec st src at_ := by
  intro st'
  have hK :=
      good_ld0_key_aux (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hS := l_stage_l_aux wf pcall0 cparams crypto codec st tr qy src at_ cnt
      h1 ⟨h2.1, h2.2.1⟩
  dsimp only at hK hS
  obtain ⟨hlen, hlsome, hssome, hfl, hfl', hget, hheld', hexp', hge⟩ := hK
  have hD := good_ld0_dl_aux (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt
    h1 ⟨h2.1, h2.2.1⟩ ⟨hlen, hlsome, hssome, hfl, hfl', hget, hexp'⟩
  obtain ⟨hbase', h5', -, hlead, -⟩ := hS
  have h32' :
      ¬ GS32 (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
    simp only [GS32, hlead, hexp', not_or, not_lt, not_not]
    exact ⟨hge, hheld'⟩
  have h1' : ¬ GS1 (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
    simp only [GS1, hlead, hexp', not_not]; exact hfl'
  refine ⟨hbase', ?_⟩
  have hC' := not_gsc_l wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
    ⟨h2.1, h2.2.1⟩ hC
  have hDt : gdTotal wf pcall0 codec st src at_ = gDl0 st src at_ := by
    simp only [gdTotal, h2.2.1, hC, h3.2, ↓reduceIte]
  have hDt' : gdTotal wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ =
      gDl0 (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
    simp only [gdTotal, h5', hC', h1', ↓reduceIte]
  simp only [st']
  rw [hDt, hDt']
  exact hD.2

private theorem fs_step_core (t t' X : Finset Nat) (inM : Nat → Prop)
    (mh exec exec' low' : Nat)
    (hC : ∀ m, m ∈ t → m ≥ low' → m ∈ t') (hD : ∀ m, m ∈ t' → m ∈ t ∨ m ∈ X)
    (hexec : exec ≤ exec') (hlow' : low' ≤ exec')
    (hlog' : ∀ m, low' ≤ m ∧ m < exec' → m ∈ t')
    (hX : ∀ n, n ∈ X → inM n ∨ ∀ m, exec ≤ m ∧ m < n → m ∈ t)
    (htM : ∀ n, n ∈ t → n > freeFrom t exec (t.card + 1) → inM n)
    (hM : ∀ n, inM n → n < mh) (h10 : low' ≤ freeFrom t exec (t.card + 1)) :
    freeFrom t' exec' (t'.card + 1) ≥ freeFrom t exec (t.card + 1) ∧
    (freeFrom t' exec' (t'.card + 1) > freeFrom t exec (t.card + 1) →
      freeFrom t exec (t.card + 1) ∈ X) ∧ freeFrom t' exec' (t'.card + 1) ≤
      max2 (freeFrom t exec (t.card + 1) + 1) mh := by
  have hR := freeFrom_range t exec (t.card + 1)
  have hfree : freeFrom t exec (t.card + 1) ∉ t :=
    freeFrom_free t exec (t.card + 1)
    (Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _)))
  have hR' := freeFrom_range t' exec' (t'.card + 1)
  have hAb : ∀ x, (∀ m, exec' ≤ m ∧ m ≤ x → m ∈ t') →
      freeFrom t' exec' (t'.card + 1) > x := fun x h => free_above t' exec' x h
  have hLe : ∀ x, exec' ≤ x ∧ x ∉ t' → freeFrom t' exec' (t'.card + 1) ≤ x :=
    fun x h => freeFrom_le t' exec' _ x h
  generalize freeFrom t exec (t.card + 1) = fs at hR hfree htM h10 ⊢
  generalize freeFrom t' exec' (t'.card + 1) = fs' at hR' hAb hLe ⊢
  have hoff : ∀ x, x ≥ low' → x ∉ t' → exec' ≤ x := by
    intro x hx hn
    by_contra hlt
    exact hn (hlog' x ⟨hx, by omega⟩)
  have hfs' : fs ∉ X → fs ∉ t' := fun hX' hin => by
    rcases hD fs hin with h | h
    · exact hfree h
    · exact hX' h
  refine ⟨?_, ?_, ?_⟩
  ·
    by_cases hlt : exec' < fs
    · have := hAb (fs - 1)
          (fun m hm => hC m (hR.2 m ⟨by omega, by omega⟩) (by omega))
      omega
    · omega
  ·
    intro hgt
    by_contra hX'
    have := hLe fs ⟨hoff fs h10 (hfs' hX'), hfs' hX'⟩
    omega
  ·
    have hx1 : max2 (fs + 1) mh ≥ fs + 1 := by simp only [max2]; split <;> omega
    have hx2 : max2 (fs + 1) mh ≥ mh := by simp only [max2]; split <;> omega
    have hnt : max2 (fs + 1) mh ∉ t := fun hin => by
      have := hM _ (htM _ hin (by omega)); omega
    have hnX : max2 (fs + 1) mh ∉ X := fun hin => by
      rcases hX _ hin with h | h
      · have := hM _ h; omega
      · exact hfree (h fs ⟨hR.1, by omega⟩)
    have hnt' : max2 (fs + 1) mh ∉ t' := fun hin => by
      rcases hD _ hin with h | h
      · exact hnt h
      · exact hnX h
    exact hLe _ ⟨hoff _ (by omega) hnt', hnt'⟩

theorem fs_step_pure {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ : NodeID) (X : Finset SeqNum)
    (h1 : GBase st src at_ ∧ GBase st' src at_ ∧ ¬ GS5 st src)
    (h2 : gLeader st' = gLeader st ∧ maxEpoch st' = maxEpoch st)
    (h3 : CGWinFacts wf pcall0 codec st src at_) (h4 : maxEpoch st > 0 →
      (lMerge pcall0 codec st).isSome = true ∧ lMerge pcall0 codec st' =
        lMerge pcall0 codec st)
    (h5 : let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
      let xl' := st'.nodes[gLeader st]!.get!.first.second.first.ledger
      xl.low ≤ xl'.low ∧ xl.exec ≤ xl'.exec ∧ xl.low ≤ xl.exec ∧
        xl'.low ≤ xl'.exec ∧
      (∀ m : Nat, xl'.low ≤ m ∧ m < xl'.exec → m ∈ xl'.log) ∧
      (∀ m, m ∈ xl.log ∧ m ≥ xl'.low → m ∈ xl'.log))
    (h6 : let ml := st.nodes[gLeader st]!.get!.first.second
      let ml' := st'.nodes[gLeader st]!.get!.first.second
      ml'.proposed = keptAbove (ml.proposed ∪ X) ml.ledger.low ml'.ledger.low)
    (h7 : ∀ n, n ∈ X → st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤ n)
    (h8 : let om := lMerge pcall0 codec st
      let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
      ∀ n, n ∈ X → (maxEpoch st > 0 ∧ om.isSome = true ∧ n ∈ om.get!.m) ∨
        (∀ m, xl.exec ≤ m ∧ m < n → m ∈ ReplicatedLogServiceRestriction.taken
            pcall0 codec st))
    (h9 : let om := lMerge pcall0 codec st
      let ml' := st'.nodes[gLeader st]!.get!.first.second
      ∀ n, n ∈ ml'.ledger.log → n ∈ ml'.proposed ∨
        (maxEpoch st > 0 ∧ om.isSome = true ∧ n ∈ om.get!.m))
    (h10 : st'.nodes[gLeader st]!.get!.first.second.first.ledger.low ≤
        fsOf pcall0 codec st) :
    fsOf pcall0 codec st' ≥ fsOf pcall0 codec st ∧
    (fsOf pcall0 codec st' > fsOf pcall0 codec st → fsOf pcall0 codec st ∈ X) ∧
    fsOf pcall0 codec st' ≤ max2 (fsOf pcall0 codec st + 1)
      (mhOf pcall0 codec st) := by
  obtain ⟨hlead, hmax⟩ := h2
  have hW := h3
  simp only [CGWinFacts] at hW
  obtain ⟨hW1, -, -, -, hW6, hW7, -⟩ := hW
  obtain ⟨h5a, h5b, h5c, h5d, h5e, h5f⟩ := h5
  have hTm : ∀ m, m ∈ ReplicatedLogServiceRestriction.taken pcall0 codec st ↔
      m ∈ st.nodes[gLeader st]!.get!.first.second.second.proposed ∨
      m ∈ st.nodes[gLeader st]!.get!.first.second.first.ledger.log ∨
      ((maxEpoch st > 0 ∧ (lMerge pcall0 codec st).isSome = true) ∧
        m ∈ (lMerge pcall0 codec st).get!.m) := by
    intro m
    simp only [ReplicatedLogServiceRestriction.taken, Finset.mem_union,
        Dafny.Map.mem_keys]
    split_ifs with hc
    · simp only [Dafny.Map.mem_keys, hc, true_and, or_assoc]
    · simp only [Finset.notMem_empty, or_false, hc, false_and]
  have hTm' : ∀ m, m ∈ ReplicatedLogServiceRestriction.taken pcall0 codec st' ↔
      m ∈ st'.nodes[gLeader st]!.get!.first.second.second.proposed ∨
      m ∈ st'.nodes[gLeader st]!.get!.first.second.first.ledger.log ∨
      ((maxEpoch st > 0 ∧ (lMerge pcall0 codec st).isSome = true) ∧
        m ∈ (lMerge pcall0 codec st).get!.m) := by
    intro m
    simp only [ReplicatedLogServiceRestriction.taken, Finset.mem_union,
        Dafny.Map.mem_keys, hlead, hmax]
    by_cases he : maxEpoch st > 0
    · rw [(h4 he).2]
      split_ifs with hc
      · simp only [Dafny.Map.mem_keys, hc, true_and, or_assoc]
      · simp only [Finset.notMem_empty, or_false, hc, false_and]
    · simp only [↓reduceIte, Finset.notMem_empty, or_false, he, false_and]
  have hFS : fsOf pcall0 codec st =
      freeFrom (ReplicatedLogServiceRestriction.taken pcall0 codec st)
      st.nodes[gLeader st]!.get!.first.second.first.ledger.exec
        ((ReplicatedLogServiceRestriction.taken pcall0 codec st).card + 1) := by
    simp only [fsOf]
    rw [ite_eq_right]
    intro ⟨he, hs, hlt⟩
    have := (hW1 ⟨he, hs⟩).1
    unfold SeqNum at *
    (leaf_norm at *; omega)
  have hFS' : fsOf pcall0 codec st' =
      freeFrom (ReplicatedLogServiceRestriction.taken pcall0 codec st')
      st'.nodes[gLeader st]!.get!.first.second.first.ledger.exec
        ((ReplicatedLogServiceRestriction.taken pcall0 codec st').card +
          1) := by
    simp only [fsOf, hlead, hmax]
    rw [ite_eq_right]
    intro ⟨he, hs, hlt⟩
    rw [(h4 he).2] at hs hlt
    have := (hW1 ⟨he, hs⟩).1
    unfold SeqNum at *
    (leaf_norm at *; omega)
  have hMH : ∀ n, ((maxEpoch st > 0 ∧ (lMerge pcall0 codec st).isSome = true) ∧
      n ∈ (lMerge pcall0 codec st).get!.m) → n < mhOf pcall0 codec st := by
    intro n ⟨hmg, hn⟩
    simp only [mhOf, hmg, and_self, ↓reduceIte]
    exact (hW1 hmg).2 n hn
  simp only [hFS] at hW6 h10
  rw [hFS, hFS']
  refine fs_step_core _ _ X
      (fun n => maxEpoch st > 0 ∧ (lMerge pcall0 codec st).isSome = true ∧
      n ∈ (lMerge pcall0 codec st).get!.m) _ _ _ _ ?_ ?_ h5b h5d ?_ h8 ?_
    (fun n h => hMH n ⟨⟨h.1, h.2.1⟩, h.2.2⟩) h10
  ·
    intro m hm hlo
    rw [hTm']
    rcases (hTm m).mp hm with hp | hl | hg
    · left; leaf_norm at h6; rw [h6]; simp only [keptAbove]; split_ifs
      · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hp, hlo⟩
      · exact Finset.mem_union_left _ hp
    · exact Or.inr (Or.inl (h5f m ⟨hl, hlo⟩))
    · exact Or.inr (Or.inr hg)
  ·
    intro m hm
    rcases (hTm' m).mp hm with hp | hl | hg
    · leaf_norm at h6
      rw [h6] at hp; simp only [keptAbove] at hp
      have hp' : m ∈ st.nodes[gLeader st]!.get!.first.second.second.proposed ∪ X := by
        split_ifs at hp
        · exact (Finset.mem_filter.mp hp).1
        · exact hp
      rcases Finset.mem_union.mp hp' with h | h
      · exact Or.inl ((hTm m).mpr (Or.inl h))
      · exact Or.inr h
    · rcases h9 m hl with hp | hg
      · rw [h6] at hp; simp only [keptAbove] at hp
        have hp' :
            m ∈ st.nodes[gLeader st]!.get!.first.second.second.proposed ∪ X := by
          split_ifs at hp
          · exact (Finset.mem_filter.mp hp).1
          · exact hp
        rcases Finset.mem_union.mp hp' with h | h
        · exact Or.inl ((hTm m).mpr (Or.inl h))
        · exact Or.inr h
      · exact Or.inl ((hTm m).mpr (Or.inr (Or.inr ⟨⟨hg.1, hg.2.1⟩, hg.2.2⟩)))
    · exact Or.inl ((hTm m).mpr (Or.inr (Or.inr hg)))
  · intro m hm
    exact (hTm' m).mpr (Or.inr (Or.inl (h5e m hm)))
  ·
    intro n hn hgt
    rcases (hTm n).mp hn with hp | hl | hg
    · rcases hW6 n hp with h | h
      · unfold SeqNum at *; omega
      · exact ⟨h.1.1, h.1.2, h.2⟩
    · rcases hW7 n hl with hp | h
      · rcases hW6 n hp with h | h
        · unfold SeqNum at *; omega
        · exact ⟨h.1.1, h.1.2, h.2⟩
      · exact ⟨h.1.1, h.1.2, h.2⟩
    · exact ⟨hg.1.1, hg.1.2, hg.2⟩

theorem lfs_low {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False) ∧ ¬ GS5 st src)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧ st'.nodes[gLeader st]!.isSome = true ∧
    st'.nodes[gLeader st]!.get!.first.second.first.ledger.low ≤
      fsOf pcall0 codec st := by
  intro st'
  have hInv : InvarHelper wf pcall0 codec st := h1.1.1.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hlowexec := ((hInv.2.2.2.1 (gLeader st) hL).1).2.2.2.1
  have hst := good_stages_not5 (hC := hC) wf pcall0 codec st src at_ h1.2.1 h2.2
  have hW := hst.2.2
  have hW1 := hW.1
  obtain ⟨hq, -, -, -, -, -, -, hmerge, hedge⟩ :=
    lMerge_l wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  obtain ⟨hlen, hsome, -⟩ :=
    good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  refine ⟨hlen, (hsome _ hL.1).trans hL.2, ?_⟩
  have hFS : fsOf pcall0 codec st = freeFrom (taken pcall0 codec st)
      st.nodes[gLeader st]!.get!.first.second.first.ledger.exec
        ((taken pcall0 codec st).card + 1) := by
    simp only [fsOf]
    rw [ite_eq_right]
    intro ⟨he, hs, hlt⟩
    have := (hW1 ⟨he, hs⟩).1
    unfold SeqNum at *
    (leaf_norm at *; omega)
  have hR := freeFrom_range (taken pcall0 codec st)
    st.nodes[gLeader st]!.get!.first.second.first.ledger.exec
    ((taken pcall0 codec st).card + 1)
  have hfree := freeFrom_free (taken pcall0 codec st)
    st.nodes[gLeader st]!.get!.first.second.first.ledger.exec
    ((taken pcall0 codec st).card + 1)
    (Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _)))
  rw [← hFS] at hR hfree
  by_contra hgt
  have hgt' := Nat.lt_of_not_le hgt
  have hrec :
      RecordedSomewhere (nextState wf pcall0 cparams crypto codec st tr qy)
      (fsOf pcall0 codec st) :=
    ⟨gLeader st, hlen ▸ hL.1, (hsome _ hL.1).trans hL.2, Or.inr hgt'⟩
  obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp hq
  subst hqy
  have hqp := good_query_at_leader wf pcall0 cparams crypto codec st tr
    (some q) q (gLeader st) h1.1.1.2.1 h1.2.2.1 h2.1 rfl
  have hlog :=
    good_rec_log wf pcall0 cparams crypto codec st tr (some q) _ h1.2.2.1 hq
    (by
      have h2a := h2.1
      cases tr with
      | mk base ext =>
        cases base with
        | global g => exact h2a.elim
        | local_ d c l =>
          have hd : d = gLeader st := h2a
          subst hd
          exact hqp) hInv hrec
  have hfsl : fsOf pcall0 codec st ≥
      st.nodes[gLeader st]!.get!.first.second.first.ledger.low := by
    unfold SeqNum at *; omega
  have hD := good_decided wf pcall0 cparams crypto codec st (gLeader st) _
    q _ hqp hL hInv ⟨h1.2.1.2.2.2.1, h1.2.1.1.2.2⟩ hlog hfsl
  apply hfree
  simp only [taken, Finset.mem_union, Dafny.Map.mem_keys]
  rcases hD with ⟨hs, -⟩ | ⟨he, hall⟩
  · exact Or.inl (Or.inl ((hst.1 _ hfsl).mp hs))
  · have hm := hmerge he
    have hed := hedge he
    simp only at hed
    obtain ⟨hck, hem⟩ := hed
    have hin := hall st.nodes[gLeader st]!.get!.first.second.second.ecert ⟨hck, by rw
                                                                             [hem]; exact hm.1,
      by rw [hem]; have := (hW1 ⟨he, hm.1⟩).1; unfold SeqNum at *; (leaf_norm at *; omega)⟩
    rw [hem] at hin
    right
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨he, hm.1⟩ h)]
    exact (Dafny.Map.mem_keys _ _).mpr hin

theorem lfs1_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False) ∧ ¬ GS5 st src)
    (hC : ¬ GSC pcall0 codec st src) :
    qy.isSome = true ∧
    (match qy with
     | some q =>
       let st' := nextState wf pcall0 cparams crypto codec st tr qy
       let fs := fsOf pcall0 codec st
       GBase st' src at_ ∧ LOk st' ∧
       fsOf pcall0 codec st' ≥ fs ∧
       fsOf pcall0 codec st' ≤ max2 (fs + 1) (mhOf pcall0 codec st) ∧
       (fsOf pcall0 codec st' > fs →
         (match tr.base with | .local_ _ _ l =>
                              ¬ (match l with | .timeout _ => True | _ => False)
                              | .global _ => True) ∧
         fs ∈ markSlots ((cCtx wf crypto codec tr q).first.second.proposed))
     | none => True) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hInv : InvarHelper wf pcall0 codec st := h1.1.1.1
  have hbase : GBase st src at_ := h1.2.1.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hbase.2.2.1, hbase.2.2.2.1⟩
  have hst := good_stages_not5 (hC := hC) wf pcall0 codec st src at_ h1.2.1 h2.2
  have hq :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  refine ⟨hq.1, ?_⟩
  obtain ⟨hlen, hsome, -, -, -, -, hinv', hmax, hlead, -, hbase', -⟩ :=
    good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  obtain ⟨-, -, -, -, -, -, hlow, -⟩ :=
      good_l_sent wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  obtain ⟨-, -, -, -, -, -, -, hmerge, -⟩ :=
      lMerge_l wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  have hX := x_logs_grow (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1
  have hXL := hX.2.2 (gLeader st) hL
  have hL' : gLeader st <
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
          st]!.isSome = true :=
    ⟨hlen ▸ hL.1, (hsome _ hL.1).trans hL.2⟩
  have hok := (hInv.2.2.2.1 (gLeader st) hL).1
  have hok' := (hinv'.2.2.2.1 (gLeader st) hL').1
  have hW9 := (l_log_w9 wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
      ⟨hst.2.2, hst.1⟩).2.2
  have hlowfs :=
      (lfs_low (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2).2.2
  have hLOk' := gBase_lOk _ src at_ hbase'
  have hcoreX : ∀ X : Finset SeqNum,
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
        st]!.get!.first.second.second.proposed =
        keptAbove (st.nodes[gLeader st]!.get!.first.second.second.proposed ∪ X)
          st.nodes[gLeader st]!.get!.first.second.first.ledger.low
          (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
              st]!.get!.first.second.first.ledger.low →
      (∀ n, n ∈ X → st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤ n) →
      (∀ n, n ∈ X → (maxEpoch st > 0 ∧ (lMerge pcall0 codec st).isSome = true ∧
          n ∈ (lMerge pcall0 codec st).get!.m) ∨
        (∀ m, st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤ m ∧ m < n →
          m ∈ taken pcall0 codec st)) →
      fsOf pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) ≥
        fsOf pcall0 codec st ∧
      (fsOf pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) >
        fsOf pcall0 codec st → fsOf pcall0 codec st ∈ X) ∧
      fsOf pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) ≤
        max2 (fsOf pcall0 codec st + 1) (mhOf pcall0 codec st) := by
    intro X h6 h7 h8
    exact fs_step_pure wf pcall0 codec st _ src at_ X ⟨hbase, hbase', h2.2⟩
      ⟨hlead, hmax⟩ hst.2.2 hmerge
      ⟨hlow, hXL.2.2.1, hok.2.2.2.1, hok'.2.2.2.1, hok'.2.2.2.2.1,
        fun m hm => (hXL.1 m hm).1⟩ h6 h7 h8 hW9 hlowfs
  have hv := stepViewsL_at wf pcall0 cparams crypto codec st tr qy h1.2.2.1 hq.1
  have hna := fun h3 =>
      (good_l_no_adopt wf pcall0 cparams crypto codec st tr qy src at_
      cnt h1 h2 h3).1
  have hxm := fun h3 =>
      (lx_marks wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
      h2 h3 hst.2.2).2
  have h2a := h2.1
  obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp hq.1
  subst hqy
  have hqp := good_query_at_leader wf pcall0 cparams crypto codec st tr
    (some q) q (gLeader st) h1.1.1.2.1 h1.2.2.1 h2.1 rfl
  simp only [StepViewsL] at hv
  dsimp only
  cases tr with
  | mk base ext =>
  cases base with
  | global g => exact h2a.elim
  | local_ dest a lt =>
    have hd : dest = gLeader st := h2a
    subst hd
    simp only at hv hna hxm hqp
    have hsh' := mc_lead_shape wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) a lt, ext⟩ (some q) h1.2.2.1 hq.1 hqp hInv
    simp only at hsh'
    cases lt with
    | timeout t =>
      have htp := timeout_keeps wf pcall0 cparams crypto codec st ⟨.local_ (gLeader st) a (.timeout t), ext⟩ (gLeader st) _ t q
        (by rfl) hL
      have h6 : (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ (gLeader st) a (.timeout t), ext⟩ (some q)).nodes[gLeader
          st]!.get!.first.second.second.proposed =
          keptAbove (st.nodes[gLeader st]!.get!.first.second.second.proposed ∪ ∅)
            st.nodes[gLeader st]!.get!.first.second.first.ledger.low
            (nextState wf pcall0 cparams crypto codec st
                ⟨.local_ (gLeader st) a (.timeout t), ext⟩
                (some q)).nodes[gLeader
                st]!.get!.first.second.first.ledger.low := by
        rw [htp.2.2.2.2.1, htp.1]
        simp only [keptAbove, Finset.union_empty, gt_iff_lt,
            lt_self_iff_false, ↓reduceIte]
      have hc := hcoreX ∅ h6 (fun n hn => absurd hn (Finset.notMem_empty n))
        (fun n hn => absurd hn (Finset.notMem_empty n))
      exact ⟨hbase', hLOk', hc.1, hc.2.2, fun hgt => absurd (hc.2.1 hgt)
          (Finset.notMem_empty _)⟩
    | interrupt =>
      have hx := hxm (by simp)
      have hn := hna (by simp)
      have h6 := (hsh'.2.2.2.1 ⟨by simp [EnumeratedNetwork.transitionEvent], hn⟩).2.2
      have hc := hcoreX _ h6 (fun n hn => (hx.1 n hn).1) hx.2
      exact ⟨hbase', hLOk', hc.1, hc.2.2, fun hgt => ⟨by simp, hc.2.1 hgt⟩⟩
    | message c s' m ps =>
      have hx := hxm (by simp)
      have hn := hna (by simp)
      have h6 := (hsh'.2.2.2.1 ⟨by simp [EnumeratedNetwork.transitionEvent], hn⟩).2.2
      have hc := hcoreX _ h6 (fun n hn => (hx.1 n hn).1) hx.2
      exact ⟨hbase', hLOk', hc.1, hc.2.2, fun hgt => ⟨by simp, hc.2.1 hgt⟩⟩

theorem fresh_is_fs {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest = gLeader st | .global _ =>
                           False) ∧ ¬ GS5 st src ∧
      (match tr.base with | .local_ _ _ l =>
                           ¬ (match l with | .timeout _ => True | _ => False)
                           | .global _ => True))
    (hci : CoreInvar codec st := by core_invar)
    (hC : ¬ GSC pcall0 codec st src) :
    qy.isSome = true ∧
    (match qy with
     | some q => stepFslot codec (EnumeratedNetwork.transitionEvent crypto tr.base) q =
         fsOf pcall0 codec st
     | none => True) := by
  have hnt : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False := by
    have := h2.1; have h22 := h2.2.2; revert this h22
    cases tr.base with
    | global g => exact fun h _ => h
    | local_ d c l => exact fun _ h => h
  have hA := fresh_at_most_fs (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
      ⟨h2.1, h2.2.1, hnt⟩
  have hO := good_l_stepOm (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
      ⟨h2.1, h2.2.1⟩ hnt
  have hq :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  refine ⟨hA.1, ?_⟩
  obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp hq.1
  subst hqy
  have hA2 := hA.2
  obtain ⟨-, hom, hle, homl, -⟩ := hO.2
  simp only at hA2 hom hle homl ⊢
  have hqp := good_query_at_leader wf pcall0 cparams crypto codec st tr
    (some q) q (gLeader st) h1.1.1.2.1 h1.2.2.1 h2.1 rfl
  have hW :=
    good_fresh_slot_w wf pcall0 cparams crypto codec st (gLeader st) _ q hqp hL
    (fun h => le_trans (homl h) hle)
  dsimp only at hW
  obtain ⟨-, hge, hnp, hnl, hnm, -⟩ := hW
  apply le_antisymm hA2
  have hlm : lMerge pcall0 codec st =
      stepOm codec (EnumeratedNetwork.transitionEvent crypto tr.base)
        q := by rw [hom]; rfl
  have hFS : fsOf pcall0 codec st = freeFrom (taken pcall0 codec st)
      st.nodes[gLeader st]!.get!.first.second.first.ledger.exec
        ((taken pcall0 codec st).card + 1) := by
    simp only [fsOf]
    rw [ite_eq_right]
    intro ⟨_, hs, hlt⟩
    rw [hlm] at hs hlt
    have := homl hs
    unfold SeqNum at *
    omega
  rw [hFS]
  apply freeFrom_le
  refine ⟨hge, ?_⟩
  simp only [taken, Finset.mem_union, Dafny.Map.mem_keys, not_or]
  refine ⟨⟨hnp, hnl⟩, ?_⟩
  split_ifs with hc
  · rw [Dafny.Map.mem_keys, hlm]
    rw [hlm] at hc
    exact fun h => hnm ⟨hc.2, h⟩
  · exact Finset.notMem_empty _

theorem l_step_exp_src {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False) ∧
        ¬ GS5 st src ∧ ¬ GS32 st src at_)
    (h3 : (match
        tr.base with | .local_ _ _ l =>
                      ¬ (match l with | .timeout _ => True | _ => False)
                      | .global _ => True)) :
    qy.isSome = true ∧
    (match qy with
     | some q => stepExpected wf codec (EnumeratedNetwork.transitionEvent crypto tr.base)
         q (stepCheck tr) src =
         ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src
     | none => True) ∧
    ExecutionLedger.expected st.nodes[gLeader st]!.get!.first.second.first.ledger
        src = ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
        src := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hInv : InvarHelper wf pcall0 codec st := h1.1.1.1
  have hNs : NodesOk wf st := hInv.2.2.2.1
  have hsrc : src < issuers st :=
    p1_src_lt wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1.1
  have hat : at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true :=
    ⟨h1.1.1.2.2.2.1, h1.1.1.2.2.2.2.1⟩
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hq :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hge0 :
      ExecutionLedger.expected st.nodes[gLeader st]!.get!.first.second.first.ledger
      src ≥
      ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src := by
    have := h2.2.2; simp only [GS32, not_or, not_lt] at this; exact this.1
  have hE :
      ExecutionLedger.expected st.nodes[gLeader st]!.get!.first.second.first.ledger
      src =
      ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src := by
    by_contra hne
    exact h1.1.2.2 (not_ahead wf st src at_ (gLeader st) hNs hsrc hat hL (by
      unfold ExecutionLedger.Counter Counter at *; omega))
  refine ⟨hq.1, ?_, hE⟩
  have hx := stepViewsX_at (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1.2.2.1 hq.1
  obtain ⟨hlen, hsome, -, -, -, hinv', -, -, hexp, -, -⟩ :=
    p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1
  have hNs' : NodesOk wf (nextState wf pcall0 cparams crypto codec st tr qy) :=
    hinv'.2.2.2.1
  have hfr' := h1.2.2.2.2
  have hle' : ExecutionLedger.expected
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
          st]!.get!.first.second.first.ledger src
      ≤ ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
        src := by
    by_contra hc
    exact hfr' (not_ahead wf _ src at_ (gLeader st) hNs'
      ((issuers_step wf pcall0 cparams crypto codec st tr qy).symm ▸ hsrc)
      ⟨hlen ▸ hat.1, (hsome _ hat.1).trans hat.2⟩
      ⟨hlen ▸ hL.1, (hsome _ hL.1).trans hL.2⟩
        (by rw [hexp]; exact Nat.lt_of_not_le hc))
  have hge :=
      stepLedger_ge wf pcall0 cparams crypto codec st tr qy h1.2.2.1 hq.1
  obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp hq.1
  subst hqy
  obtain ⟨h2a, -, -⟩ := h2
  cases tr with
  | mk base ext =>
    cases base with
    | global g => exact h2a.elim
    | local_ dest ctx l =>
      simp only at h2a
      subst h2a
      simp only [stepCheck_local]
      have hqv := hq.2
      simp only at hqv
      have hLQ :=
          (query_parts wf pcall0 cparams crypto codec st (gLeader st) _ q hqv
          hL).2.2.2.2.2.2.2.1
      have hge' := hge hqv hInv h3
      simp only at hge'
      have hst := xc_step_facts wf (issuers st) (period st) (gLeader st)
        st.nodes[gLeader st]!.get!.first.second.first.ledger
        (decision codec
            (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q ctx.checkRequest)
        (match EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l) with
         | .message _ _ => true | _ => false) q hLQ
      have hst1 := hst.1 src
      have hst2 := hst.2.1 src
      have hge2 := hge' src hsrc
      simp only [StepViewsX] at hx
      obtain ⟨-, -, hxl, -⟩ := hx
      simp only [stepExpected]
      cases l with
      | timeout t => exact (h3 trivial).elim
      | interrupt =>
        simp only [stepLedger0] at hge2
        simp only [EnumeratedNetwork.transitionEvent, Bool.not_false, ↓reduceIte]
            at hxl hst1 hst2 hge2 ⊢
        rw [hst2]
        rw [hxl] at hle'
        have e1 := hst1
        have e2 := hE
        have e3 := hge2
        have e4 := hle'
        exact le_antisymm (le_trans e3 e4) (e2 ▸ e1)
      | message c s' msg ps =>
        simp only [stepLedger0] at hge2
        simp only [EnumeratedNetwork.transitionEvent, Bool.not_false, ↓reduceIte]
            at hxl hst1 hst2 hge2 ⊢
        rw [hst2]
        rw [hxl] at hle'
        have e1 := hst1
        have e2 := hE
        have e3 := hge2
        have e4 := hle'
        exact le_antisymm (le_trans e3 e4) (e2 ▸ e1)

private theorem good_admit_fresh_slot {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (evt : Event)
    (q : Query) (ctx : ReplicatedLogServiceAPI.Context) (i : Nat) (h : i < (stepFresh wf codec evt q ctx).length) :
    ((stepFresh wf codec evt q ctx)[i]!).1 = stepFslot codec evt q := by
  revert h
  unfold stepFresh ReplicatedLogServiceImplementation.freshProposal
  dsimp only
  split
  · split
    · intro h; simp only [List.length_singleton, Nat.lt_one_iff]
          at h; subst h; rfl
    · split
      · intro h; simp only [List.length_singleton, Nat.lt_one_iff]
            at h; subst h; rfl
      · intro h; simp at h
  · intro h; simp at h

theorem l_fresh1 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False) ∧ ¬ GS5 st src ∧
        ¬ GS32 st src at_ ∧ GS1 st src at_)
    (h3 : (match
        tr.base with | .local_ _ _ l =>
                      ¬ (match l with | .timeout _ => True | _ => False)
                      | .global _ => True))
    (hC : ¬ GSC pcall0 codec st src) :
    qy.isSome = true ∧
    (match qy with
     | some q =>
       let key0 : CoreAPI.Key := (src, ExecutionLedger.expected
           st.nodes[at_]!.get!.first.second.first.ledger src)
       let mn := st.nodes[gLeader st]!.get!.first.second
       let evt := EnumeratedNetwork.transitionEvent crypto tr.base
       let marks := (cCtx wf crypto codec tr q).first.second.proposed
       let held := stepHeld wf codec evt q (stepCtx (M := M) tr)
       let fslot := stepFslot codec evt q
       held.isSome = true ∧
       (held.get!.2.2 = key0 ∨ held.get!.2.2 ∈ aheadSet mn.arrivals key0) ∧
       held.get!.2.2 ∉ mn.inflight ∧
       (∀ i : Nat, 0 ≤ i ∧ i < marks.length ∧ (marks[i]!).2.isSome = true →
         (marks[i]!).1 = fslot ∧ ((marks[i]!).2 = some held.get!.2.2 ∨
           ∃ k ∈ stepExtra wf codec evt q (stepCtx (M := M) tr), (marks[i]!).2 = some k)) ∧
       ((stepFresh wf codec evt q (stepCtx (M := M) tr)).length > 0 ∧ fslot ∈ markSlots marks →
         ∃ i : Nat, 0 ≤ i ∧ i < marks.length ∧
           marks[i]! = (fslot, some held.get!.2.2)) ∧
       ((stepFresh wf codec evt q (stepCtx (M := M) tr)).length > 0 → fslot = fsOf pcall0 codec st) ∧
       ((stepFresh wf codec evt q (stepCtx (M := M) tr)).length = 0 →
         ∀ i : Nat, 0 ≤ i ∧ i < marks.length → (marks[i]!).2.isNone = true)
     | none => True) := by
  have hInv : InvarHelper wf pcall0 codec st := h1.1.1.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hnt : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False := by
    have := h2.1; revert this h3
    cases tr.base with
    | global g => exact fun _ h => h
    | local_ d c l => exact fun h _ => h
  have hloc :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    revert hnt; cases tr.base with
    | global g => exact id
    | local_ d c l => exact fun _ => trivial
  have hheld :
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
      src) ∈ st.nodes[gLeader st]!.get!.first.second.second.held := by
    have := h2.2.2.1; simp only [GS32, not_or, not_not] at this; exact this.2
  have hnfl :
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
      src) ∉ st.nodes[gLeader st]!.get!.first.second.second.inflight := h2.2.2.2
  have hArr := (hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 (gLeader st) hL).2.2.2
  have harr := hArr.2.1 _ hheld
  have hES := l_step_exp_src wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
    ⟨h2.1, h2.2.1, h2.2.2.1⟩ h3
  have hpp :=
      good_l_props_pre wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
      ⟨h2.1, h2.2.1⟩ hnt
  have hFS := fresh_is_fs (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
      ⟨h2.1, h2.2.1, h3⟩
  refine ⟨hES.1, ?_⟩
  obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp hES.1
  subst hqy
  have hE := hES.2.1
  have hFS2 := hFS.2
  simp only at hE hpp hFS2 ⊢
  have hhr := hpp.2.2.2.2.2.2.1
  have hfp := good_first_prop_ahead st.nodes[gLeader st]!.get!.first.second.second
    (stepExpected wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCheck tr)) _ harr
    ⟨hheld, hnfl, by simp only; exact hE.symm⟩
  have hfr := firstProposable_fresh st.nodes[gLeader st]!.get!.first.second.second
    (stepExpected wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCheck tr)) 0 hfp.1
  have hH : stepHeld wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr) =
      (AbstractCoreReq.proposables st.nodes[gLeader st]!.get!.first.second.second
        (stepExpected wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCheck tr))
          0).head? := by
    simp only [mqy_heldBatch] at hhr
    simp only [stepHeld, stepCtx_check tr hloc, hhr, hfp.1, ↓reduceIte]
  rw [cCtx_marks wf crypto codec tr q hloc]
  have hRq : stepReqat wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr) =
      if
        (stepFresh wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr)).length >
        0 then
        some (stepFslot codec (EnumeratedNetwork.transitionEvent crypto tr.base) q,
          (AbstractCoreReq.proposables st.nodes[gLeader st]!.get!.first.second.second
            (stepExpected wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCheck tr))
              0).head?.get!.2.2)
      else none := by
    simp only [stepReqat, hH, hfp.1, Bool.and_true, decide_eq_true_eq]
  have hEx0 : (stepFresh wf codec (EnumeratedNetwork.transitionEvent crypto tr.base)
      q (stepCtx (M := M) tr)).length = 0 →
        stepExtra wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr) = [] := by
    intro h0; simp [stepExtra, h0]
  generalize stepExtra wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr) =
      X at hEx0 ⊢
  generalize stepReqat wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr) =
      R at hRq ⊢
  rw [hH]
  have hsome : ∀ (o : Option CoreAPI.Key), o.isSome = true →
      o = some o.get! := by
    intro o ho; cases o with
    | none => simp at ho
    | some v => rfl
  have happ : ∀ (a b : List (SeqNum × Option CoreAPI.Key)) i,
      i < a.length → (a ++ b)[i]! = a[i]! := by
    intro a b i hi
    rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i hi,
      List.getElem_append_left hi]
  refine ⟨hfp.1, hfp.2, hfr.1, ?_, ?_, fun _ => hFS2, ?_⟩
  · rintro i ⟨-, hi, hs⟩
    obtain ⟨r, hr, hs1, hk⟩ := allMarks_key _ _ _ _ i hi hs
    rw [hr] at hRq
    split at hRq
    · simp only [Option.some.injEq] at hRq
      subst hRq
      refine ⟨hs1, ?_⟩
      rcases hk with hk | hk
      · exact Or.inl (by rw [hsome _ hs, hk])
      · exact Or.inr ⟨_, hk, hsome _ hs⟩
    · simp at hRq
  · rintro ⟨hfr0, hms⟩
    simp only [hfr0, ↓reduceIte] at hRq
    subst hRq
    rw [(proposals_shape wf crypto codec tr q hloc).2] at hms ⊢
    have hlast : ((stepRepro codec (EnumeratedNetwork.transitionEvent crypto tr.base) q ++
        stepFresh wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr))[
          (stepRepro codec (EnumeratedNetwork.transitionEvent crypto tr.base) q ++
            stepFresh wf codec (EnumeratedNetwork.transitionEvent crypto tr.base)
              q (stepCtx (M := M) tr)).length - 1]!).1 =
        stepFslot codec (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
      have hfs :=
        good_admit_fresh_slot wf codec (EnumeratedNetwork.transitionEvent crypto tr.base)
        q (stepCtx (M := M) tr)
        ((stepFresh wf codec (EnumeratedNetwork.transitionEvent crypto tr.base)
            q (stepCtx (M := M) tr)).length - 1) (by omega)
      revert hfs hfr0
      generalize stepRepro codec (EnumeratedNetwork.transitionEvent crypto tr.base) q = rp
      generalize stepFresh wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr) =
          fp
      intro hfr0 hfs
      rw [List.length_append]
      have hk : rp.length ≤ rp.length + fp.length - 1 := by omega
      rw [getElem!_def, List.getElem?_append_right hk,
        show rp.length + fp.length - 1 - rp.length =
          fp.length - 1 by omega, ← getElem!_def]
      exact hfs
    have hms' := (markSlots_extra _ _ _ _ (fun r hr => by
      simp only [Option.some.injEq] at hr
      subst hr
      exact ⟨_, by simp only [List.length_append]; omega, hlast⟩) _).1 hms
    have hms'' := (good_markSlots_is _ _ _ _).mp hms'
    obtain ⟨-, hna⟩ := hms''
    obtain ⟨i, -, hi, hmk⟩ :=
        marks_has (stepRepro codec (EnumeratedNetwork.transitionEvent crypto tr.base) q ++
        stepFresh wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr))
      (ReplicatedLogServiceImplementation.slotOf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base))
      (some (stepFslot codec (EnumeratedNetwork.transitionEvent crypto tr.base) q,
      (AbstractCoreReq.proposables st.nodes[gLeader st]!.get!.first.second.second
        (stepExpected wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCheck tr))
          0).head?.get!.2.2))
      ((stepRepro codec (EnumeratedNetwork.transitionEvent crypto tr.base) q ++
        stepFresh wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr)).length -
          1)
      ⟨by simp only [List.length_append]; omega, by rw [hlast]; exact hna⟩
    refine ⟨i, Nat.zero_le _, by
      rw [List.length_append]; exact Nat.lt_add_right _ hi, ?_⟩
    rw [happ _ _ i hi, hmk, hlast]
    simp
  · rintro h0 i ⟨-, hi⟩
    by_contra hs
    have hs' : ((ReplicatedLogServiceImplementation.marks
        ((cCtx wf crypto codec tr q).first.first.proposals ())
        (ReplicatedLogServiceImplementation.slotOf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base)) R ++
        ReplicatedLogServiceImplementation.extraMarks
        (ReplicatedLogServiceImplementation.slotOf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base)) R X)[i]!).2.isSome =
          true := by
      cases h : ((ReplicatedLogServiceImplementation.marks
          ((cCtx wf crypto codec tr q).first.first.proposals ())
          (ReplicatedLogServiceImplementation.slotOf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base)) R ++
          ReplicatedLogServiceImplementation.extraMarks
          (ReplicatedLogServiceImplementation.slotOf codec
            (EnumeratedNetwork.transitionEvent crypto tr.base)) R X)[i]!).2 with
      | none => rw [h] at hs; simp at hs
      | some v => rfl
    obtain ⟨r, hr, -, -⟩ := allMarks_key _ _ _ _ i hi hs'
    rw [hr] at hRq
    simp only [h0, gt_iff_lt, lt_self_iff_false, ↓reduceIte] at hRq
    simp at hRq

theorem good_lca {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src ∧ ¬ GS32 st src at_ ∧ GS1 st src at_)
    (hC : ¬ GSC pcall0 codec st src) :
    qy.isSome = true ∧
    match qy with
    | some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      let key0 : CoreAPI.Key :=
        (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
            src)
      let mn := st.nodes[l]!.get!.first.second
      let evt := (EnumeratedNetwork.transitionEvent crypto tr.base)
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      let ml := st'.nodes[l]!.get!.first.second
      (key0 ∈ ml.inflight ∨ countAhead ml.arrivals key0 ml.inflight ≤
          countAhead mn.arrivals key0 mn.inflight) ∧
      ((match tr.base with
        | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
        | .global _ => False) ∧ (stepFresh wf codec evt q (stepCtx (M := M) tr)).length > 0 ∧
          stepFslot codec evt q ∈ markSlots
            ((cCtx wf crypto codec tr q).first.second.proposed) →
        key0 ∈ ml.inflight ∨ countAhead ml.arrivals key0 ml.inflight <
            countAhead mn.arrivals key0 mn.inflight)
    | none => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hCA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hv := stepViewsL_at wf pcall0 cparams crypto codec st tr qy h1.2.2.1 hQ.1
  refine ⟨hQ.1, ?_⟩
  obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp hQ.1
  subst hqy
  dsimp only at hCA ⊢
  obtain ⟨hlen, hsome, -, -, -, -, hinv', -⟩ := hCA
  have hsL := (hsome _ hL.1).trans hL.2
  refine ⟨hlen, hsL, ?_⟩
  by_cases hnt : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False
  · by_cases hk0 :
        (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
        src) ∈
        (nextState wf pcall0 cparams crypto codec st tr (some q)).nodes[gLeader
            st]!.get!.first.second.second.inflight
    · exact ⟨Or.inl hk0, fun _ => Or.inl hk0⟩
    have hnt' : match tr.base with
        | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
        | .global _ => True := by
      revert hnt; cases tr.base with
      | global g => exact fun _ => trivial
      | local_ d c l => exact id
    have hPool := good_lca_pool (hC := hC) wf pcall0 cparams crypto codec st tr (some q)
        src at_ cnt h1 h2 hnt
    have hLP :=
      good_l_pool wf pcall0 cparams crypto codec st tr (some q) src at_ cnt h1
      ⟨h2.1, h2.2.1⟩ hnt
    have hLF := l_fresh1 (hC := hC) wf pcall0 cparams crypto codec st tr (some q)
        src at_ cnt h1 h2 hnt'
    have hlow :=
      (lfs_low (hC := hC) wf pcall0 cparams crypto codec st tr (some q) src at_ cnt h1
      ⟨h2.1, h2.2.1⟩).2.2
    dsimp only at hPool hLP hLF
    obtain ⟨-, -, hcap, hk0n2, hmk⟩ := hPool
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hP17, -⟩ := hLP
    obtain ⟨-, hheld, hahead, hnfl, -, hmark, hfsEq, -⟩ := hLF
    refine ⟨Or.inr (good_ca_pure _ _ _ _ none hcap (by simp)).1,
      fun ⟨_, hfr, hms⟩ => Or.inr ?_⟩
    obtain ⟨i, -, hi, hmi⟩ := hmark ⟨hfr, hms⟩
    have hfs := hfsEq hfr
    have hge : ((cCtx wf crypto codec tr q).first.second.proposed)[i]!.1 ≥
        (nextState wf pcall0 cparams crypto codec st tr (some q)).nodes[gLeader
            st]!.get!.first.second.first.ledger.low := by
      rw [hmi]; dsimp only; rw [hfs]; exact hlow
    refine (good_ca_pure _ _ _ _ (some
      (stepHeld wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr)).get!.2.2)
      hcap ?_).2 rfl
    intro _
    simp only [Option.get!_some]
    have hmk' := fun hn2 => hmk i ⟨Nat.zero_le _, hi, by rw [hmi]; rfl,
      by rw [hmi]; exact hn2, hge⟩
    simp only [hmi, Option.get!_some] at hmk'
    refine ⟨?_, hnfl, hmk'⟩
    rcases hahead with he | he
    ·
      exfalso
      have hL' : gLeader st < (nextState wf pcall0 cparams crypto codec st tr
          (some q)).nodes.length ∧
          (nextState wf pcall0 cparams crypto codec st tr
            (some q)).nodes[gLeader st]!.isSome = true := ⟨hlen ▸ hL.1, hsL⟩
      have hA' := good_arr_at _ (gLeader st) (glf_inv hinv').2.2.2.2.2 hL'
      rw [he] at hmk'
      rcases hmk' hk0n2 with h | h
      · exact hk0 h
      · exact h (hA'.1.2.1 _ (hP17 hk0n2).1)
    · exact he
  ·
    refine ⟨Or.inr (le_of_eq ?_), fun h => absurd h.1 hnt⟩
    have h2a := h2.1
    simp only [StepViewsL] at hv
    cases hb : tr.base with
    | global g => rw [hb] at h2a; exact h2a.elim
    | local_ dest a lt =>
      rw [hb] at hv h2a hnt
      have hd : dest = gLeader st := h2a
      subst hd
      cases lt with
      | timeout t =>
        have htp := timeout_keeps wf pcall0 cparams crypto codec st _ (gLeader st) _ t q
          (by exact hb) hL
        leaf_norm; rw [htp.2.1, htp.2.2.2.1]
      | interrupt => exact absurd (by simp) hnt
      | message c s' m ps => exact absurd (by simp) hnt

private theorem d1Arith_step_tr (blk blk' : Prop)
    (rd rd' gn gn' ca ca' r r' P U K t TR : Nat)
    (up : Prop) (h1 : r' ≤ r) (h2 : up ∧ blk → r' + 1 ≤ r) (h4 : blk' → r' ≥ 1)
    (h5 : ca' ≤ ca)
    (h6 : ¬ blk ∧ ¬ blk' → gn' ≤ gn ∨ (ca' + 1 ≤ ca ∧ gn' ≤ t + P))
    (h7 : ¬ blk ∧ blk' → ca' + 1 ≤ ca) (h8 : ¬ up ∧ blk → blk' ∧ rd' ≤ rd)
    (h9 : t ≤ rd ∧ t ≤ gn) (h10 : rd' + 1 ≤ t + TR ∧ gn' ≤ t + P)
    (h11 : TR ≤ U) :
    d1Arith blk' rd' gn' ca' r' P U K ≤ d1Arith blk rd gn ca r P U K := by
  have m1 := good_gMul_le ca' ca P h5
  have m2 := good_gMul_le r' r U h1
  have m3 := good_gMul_le (r' - 1) (r - 1) U (by omega)
  have m5 := good_gMul_pred (ca' + 1) P (by omega)
  have m7 := good_gMul_le (ca' + 1) (ca + 1) P (by omega)
  have m11 := good_gMul_pred (ca + 1) P (by omega)
  simp only [Nat.add_sub_cancel] at m5 m11
  obtain ⟨h9a, h9b⟩ := h9
  obtain ⟨h10a, h10b⟩ := h10
  simp only [d1Arith, good_sat_pred]
  by_cases hb : blk
  · simp only [hb, ↓reduceIte]
    by_cases hu : up
    · have hr := h2 ⟨hu, hb⟩
      by_cases hb' : blk'
      · simp only [hb', ↓reduceIte]
        have hr' := h4 hb'
        have m8 := good_gMul_le (r' - 1) (r - 2) U (by omega)
        have m9 := good_gMul_pred (r - 1) U (by omega)
        rw [show r - 1 - 1 = r - 2 by omega] at m9
        omega
      · simp only [hb', ↓reduceIte]
        have m10 := good_gMul_le r' (r - 1) U (by omega)
        omega
    · obtain ⟨hb', hrd⟩ := h8 ⟨hu, hb⟩
      simp only [hb', ↓reduceIte]
      omega
  · simp only [hb, ↓reduceIte]
    by_cases hb' : blk'
    · simp only [hb', ↓reduceIte]
      have hca := h7 ⟨hb, hb'⟩
      have m4 := good_gMul_le (ca' + 1) ca P hca
      have m6 := good_gMul_pred r' U (h4 hb')
      omega
    · simp only [hb', ↓reduceIte]
      rcases h6 ⟨hb, hb'⟩ with hg | ⟨hca, hg⟩
      · omega
      · have m4 := good_gMul_le (ca' + 1) ca P hca
        omega

theorem d1_step_pure {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ : NodeID) (h1 : GBase st src at_ ∧ GBase st' src at_)
    (h2 : st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
        st'.delay = st.delay ∧ st'.time = st.time)
    (h3 : r1 pcall0 codec st' src at_ ≤ r1 pcall0 codec st src at_)
    (h4 : rLo st' > rLo st ∧ fsOf pcall0 codec st ≥ win st →
      r1 pcall0 codec st' src at_ + 1 ≤ r1 pcall0 codec st src at_)
    (h5 : fsOf pcall0 codec st ≥ win st → r1 pcall0 codec st src at_ ≥ 1)
    (h6 : fsOf pcall0 codec st' ≥ win st' → r1 pcall0 codec st' src at_ ≥ 1)
    (h7 : caOf st' src at_ ≤ caOf st src at_)
    (h8 : fsOf pcall0 codec st < win st ∧ fsOf pcall0 codec st' < win st' →
      gn st' src ≤ gn st src ∨
        (caOf st' src at_ + 1 ≤ caOf st src at_ ∧ gn st' src ≤ st.time + gp st))
    (h9 : fsOf pcall0 codec st < win st ∧ fsOf pcall0 codec st' ≥ win st' →
      caOf st' src at_ + 1 ≤ caOf st src at_)
    (h10 : rLo st' = rLo st ∧ fsOf pcall0 codec st ≥ win st →
      fsOf pcall0 codec st' ≥ win st' ∧
        roundD pcall0 codec st' src ≤ roundD pcall0 codec st src)
    (h11 : rLo st' ≥ rLo st)
    (h12 : st.time ≤ roundD pcall0 codec st src ∧ st.time ≤ gn st src)
    (h13 : roundD pcall0 codec st' src ≤ st.time + tr st - 1 ∧ gn st' src ≤
        st.time + gp st) :
    d1 pcall0 codec st' src at_ ≤ d1 pcall0 codec st src at_ := by
  obtain ⟨⟨-, hK, hP⟩, ⟨hU, -, -⟩, ⟨-, -, hTR, -⟩, -⟩ :=
      params_same st st' ⟨h2.1, h2.2.1⟩
  have hD : ∀ s : State P1 P2 P4, d1 pcall0 codec s src at_ =
      d1Arith (fsOf pcall0 codec s ≥ win s)
        (roundD pcall0 codec s src) (gn s src)
        (caOf s src at_) (r1 pcall0 codec s src at_) (gp s) (uu s) (gk s) := by
    intro s; unfold d1 d1Arith; split_ifs <;> rfl
  have hTU : tr st ≤ uu st := by simp only [uu]; omega
  have hT1 : 1 ≤ tr st := by simp only [tr]; omega
  rw [hD, hD, hK, hP, hU]
  exact d1Arith_step_tr _ _ _ _ _ _ _ _ _ _ _ _ _ st.time (tr st)
    (rLo st' > rLo st) h3 h4 h6 h7
    (fun h => h8 ⟨Nat.lt_of_not_le h.1, Nat.lt_of_not_le h.2⟩)
    (fun h => h9 ⟨Nat.lt_of_not_le h.1, h.2⟩)
    (fun h => h10 ⟨by omega, h.2⟩) h12 ⟨by have := h13.1; omega, h13.2⟩ hTU

theorem mark_not_merged_is_fresh {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (n : SeqNum) (h2 :
      (match tr.base with | .local_ dest _ _ => dest = gLeader st | .global _ =>
                           False) ∧ ¬ GS5 st src ∧
      (match tr.base with | .local_ _ _ l =>
                           ¬ (match l with | .timeout _ => True | _ => False)
                           | .global _ => True))
    (h3 : match qy with
      | some q =>
          n ∈ markSlots ((cCtx wf crypto codec tr q).first.second.proposed)
      | none => False)
    (h4 : ¬ (maxEpoch st > 0 ∧ (lMerge pcall0 codec st).isSome = true ∧
      n ∈ (lMerge pcall0 codec st).get!.m))
    (hC : ¬ GSC pcall0 codec st src) :
    match qy with
    | some q =>
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      (stepFresh wf codec evt q (stepCtx (M := M) tr)).length > 0 ∧ n = stepFslot codec evt q
    | none => True := by
  have hInv : InvarHelper wf pcall0 codec st := h1.1.1.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hnt : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False := by
    have := h2.1; have h22 := h2.2.2; revert this h22
    cases tr.base with
    | global g => exact fun h _ => h
    | local_ d c l => exact fun _ h => h
  have hloc :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    revert hnt; cases tr.base with
    | global g => exact id
    | local_ d c l => exact fun _ => trivial
  have hO := good_l_stepOm (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
      ⟨h2.1, h2.2.1⟩ hnt
  have hq :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp hq.1
  subst hqy
  simp only at h3 hO ⊢
  obtain ⟨-, hom, -⟩ := hO.2
  rw [cCtx_markSlots wf crypto codec tr q hloc] at h3
  have hs := ((good_markSlots_is _ _ _ n).mp h3).1
  rw [(proposals_shape wf crypto codec tr q hloc).2, slotsOf_cat] at hs
  rcases hs with hr | hf
  · exfalso
    simp only [stepRepro] at hr
    split at hr
    next hc =>
      have hin := repro_in_merged _ _ _ _ _ _ _ n hr
      rw [hom] at hin
      by_cases he : maxEpoch st > 0
      · have hs' : (lMerge pcall0 codec st).isSome = true := by
          have := hc; simp only [Bool.and_eq_true]
              at this; rw [hom] at this; exact this.2
        exact h4 ⟨he, hs', hin⟩
      · have he0 : maxEpoch st = 0 := by omega
        have hep : st.nodes[gLeader st]!.get!.first.second.second.epoch = 0 := by
          have := (maxEpoch_is st (gLeader st) hL).1 (gLeader st) hL; omega
        have hec := (hInv.2.2.2.2.2.2.2.1 (gLeader st) hL).1 hep
        simp only [stateMerge, he0, hec, AbstractEpochs.mergeOf, ↓reduceIte,
                   Option.get!_some] at hin
        exact Dafny.Map.not_mem_empty n hin
    · simp only [AbstractLog.slotsOf, Set.mem_ofPred_eq, List.length_nil,
        Nat.not_lt_zero, false_and, exists_false] at hr
  · obtain ⟨i, hi, hn⟩ := hf
    exact ⟨by omega, by rw [← hn, good_admit_fresh_slot wf codec _ q _ i hi]⟩

theorem fs_not_merged_pure {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (h1 : LOk st) :
    let om := lMerge pcall0 codec st
    ¬ (maxEpoch st > 0 ∧ om.isSome = true ∧ fsOf pcall0 codec st ∈
        om.get!.m) := by
  intro om ⟨he, hs, hm⟩
  simp only [fsOf] at hm
  generalize hb : (if maxEpoch st > 0 ∧ (lMerge pcall0 codec st).isSome = true ∧
      (lMerge pcall0 codec st).get!.low >
        st.nodes[gLeader st]!.get!.first.second.first.ledger.exec then
      (lMerge pcall0 codec st).get!.low else
        st.nodes[gLeader st]!.get!.first.second.first.ledger.exec) = b at hm
  have hfree :=
    freeFrom_free (ReplicatedLogServiceRestriction.taken pcall0 codec st) b
    ((ReplicatedLogServiceRestriction.taken pcall0 codec st).card + 1)
    (Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _)))
  generalize freeFrom (ReplicatedLogServiceRestriction.taken pcall0 codec st) b
      ((ReplicatedLogServiceRestriction.taken pcall0 codec st).card + 1) =
      x at hm hfree
  apply hfree
  simp only [ReplicatedLogServiceRestriction.taken, Finset.mem_union]
  right
  rw [ite_eq_left_iff.mpr (fun h => absurd ⟨he, hs⟩ h)]
  exact (Dafny.Map.mem_keys _ _).mpr hm

theorem key0_fresh1 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False) ∧ ¬ GS5 st src)
    (h3 : DeliversKey0At wf pcall0 cparams crypto codec st tr qy
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
          src) (gLeader st))
    (h4 : fsOf pcall0 codec st < win st)
    (h5 : ¬ GS32 st src at_ ∧ GS1 st src at_)
    (hci : CoreInvar codec st := by core_invar)
    (hC : ¬ GSC pcall0 codec st src) :
    (qy.isSome = true ∧
      (match tr.base with
       | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
       | .global _ => False)) ∧
    (match qy with
     | some q =>
       let evt := EnumeratedNetwork.transitionEvent crypto tr.base
       (stepFresh wf codec evt q (stepCtx (M := M) tr)).length > 0 ∧
       stepFslot codec evt q ∈ markSlots
           ((cCtx wf crypto codec tr q).first.second.proposed)
     | none => True) := by
  have hMC :=
      good_delivers_mc_msg wf pcall0 cparams crypto codec st tr qy _ _ h3
  have hnt : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False := by
    revert hMC; cases tr.base with
    | global g => exact id
    | local_ d c l => cases l <;> simp
  have hloc :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    revert hnt; cases tr.base with
    | global g => exact id
    | local_ d c l => exact fun _ => trivial
  have hq :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  refine ⟨⟨hq.1, hnt⟩, ?_⟩
  have hpp :=
      good_l_props_pre wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 hnt
  have hO :=
      good_l_stepOm (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 hnt
  have hFS := fresh_is_fs (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
      ⟨h2.1, h2.2, by
    revert hnt; cases tr.base with
    | global g => exact fun _ => trivial
    | local_ d c l => exact id⟩
  have hF1 := l_fresh1 (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
    ⟨h2.1, h2.2, h5.1, h5.2⟩ (by
    revert hnt; cases tr.base with
    | global g => exact fun _ => trivial
    | local_ d c l => exact id)
  obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp hq.1
  subst hqy
  simp only at hpp hO hFS hF1 ⊢
  obtain ⟨hlead, -, -, -, hlim⟩ := hO.2
  have hna := hpp.1
  have hheld := hF1.2.1
  have hslot : ReplicatedLogServiceImplementation.slotOf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) = none := by
    revert hMC; cases tr.base with
    | global g => exact fun h => h.elim
    | local_ d c l =>
      cases l with
      | message cr sr msg ps =>
        intro h
        simp only [EnumeratedNetwork.transitionEvent, mc_msg_slot_none codec msg _ h]
      | _ => exact fun h => h.elim
  have hlt : stepFslot codec (EnumeratedNetwork.transitionEvent crypto tr.base) q <
      stepLimit codec (EnumeratedNetwork.transitionEvent crypto tr.base) q := by rw [hFS.2, hlim]; exact h4
  have hfp : stepFresh wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr) =
      ReplicatedLogServiceImplementation.freshProposal
        (stepHeld wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr))
        (stepRest wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCheck tr))
        (stepFslot codec (EnumeratedNetwork.transitionEvent crypto tr.base) q)
        (stepFill codec (EnumeratedNetwork.transitionEvent crypto tr.base) q)
        (stepEpoch codec (EnumeratedNetwork.transitionEvent crypto tr.base) q)
        (stepPayCert codec (EnumeratedNetwork.transitionEvent crypto tr.base) q) := by
    have hcap := l_delivers_underCap wf pcall0 cparams crypto codec st tr q src at_
      cnt _ (stepCtx (M := M) tr) h1 h2.1 h3 (by
        have := h5.1; simp only [GS32, not_or, not_not] at this
        exact this.2)
    have hkr := glf_good_l_kraise (hC := hC) wf pcall0 cparams crypto codec st tr q src at_ cnt
      h1 h2 hnt
    simp only [stepFresh, hlead, hna, hkr, hslot, Option.isSome_none, Bool.false_and,
      Bool.not_false, hcap,
      Bool.and_true, Bool.true_and, decide_eq_true_eq, hlt, ↓reduceIte]
    rw [stepCtx_check tr hloc]
  have hlen1 :
      (stepFresh wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr)).length =
      1 := by
    rw [hfp]
    unfold ReplicatedLogServiceImplementation.freshProposal
    cases h : stepHeld wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr) with
    | none => rw [h] at hheld; simp at hheld
    | some v => rfl
  refine ⟨by omega, ?_⟩
  rw [cCtx_markSlots wf crypto codec tr q hloc, good_markSlots_is]
  refine ⟨?_, by rw [hslot]; simp⟩
  rw [(proposals_shape wf crypto codec tr q hloc).2]
  refine
      ⟨(stepRepro codec (EnumeratedNetwork.transitionEvent crypto tr.base) q).length, ?_,
      ?_⟩
  · simp only [List.length_append]; omega
  · have hfs :=
        good_admit_fresh_slot wf codec (EnumeratedNetwork.transitionEvent crypto tr.base)
        q (stepCtx (M := M) tr) 0 (by omega)
    revert hfs
    generalize stepRepro codec (EnumeratedNetwork.transitionEvent crypto tr.base) q = rp
    generalize stepFresh wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr) =
        fp
    intro hfs
    rw [getElem!_def, List.getElem?_append_right (le_refl _), Nat.sub_self,
        ← getElem!_def]
    exact hfs

theorem r1_step_pure {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ : NodeID) (h1 : GBase st src at_ ∧ GBase st' src at_)
    (h2 : mhOf pcall0 codec st' = mhOf pcall0 codec st)
    (h3 : win st' ≥ win st ∧ (rLo st' > rLo st → win st' ≥ win st + 1))
    (h4 : max2 (mhOf pcall0 codec st) (fsOf pcall0 codec st') + caOf st' src at_ ≤
      max2 (mhOf pcall0 codec st) (fsOf pcall0 codec st) + caOf st src at_) :
    r1 pcall0 codec st' src at_ ≤ r1 pcall0 codec st src at_ ∧
    (rLo st' > rLo st ∧ fsOf pcall0 codec st ≥ win st →
      r1 pcall0 codec st' src at_ + 1 ≤ r1 pcall0 codec st src at_) ∧
    (fsOf pcall0 codec st ≥ win st → r1 pcall0 codec st src at_ ≥ 1) ∧
    (fsOf pcall0 codec st' ≥ win st' → r1 pcall0 codec st' src at_ ≥ 1) := by
  have hm1 : max2 (mhOf pcall0 codec st) (fsOf pcall0 codec st) ≥ fsOf
      pcall0 codec st := by simp only [max2]; split <;> omega
  have hm2 : max2 (mhOf pcall0 codec st') (fsOf pcall0 codec st') ≥ fsOf pcall0
      codec st' := by simp only [max2]; split <;> omega
  simp only [r1, sat]
  rw [h2] at hm2 ⊢
  obtain ⟨h3a, h3b⟩ := h3
  generalize max2 (mhOf pcall0 codec st) (fsOf pcall0 codec st) = a at *
  generalize max2 (mhOf pcall0 codec st) (fsOf pcall0 codec st') = a' at *
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · split_ifs <;> omega
  · have := h3b h.1
    split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem d1_lower_pure {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h1 : GBase st src at_)
    (h2 : st.time ≤ roundD pcall0 codec st src ∧ st.time ≤ gn st src) :
    d1 pcall0 codec st src at_ ≥ st.time + gk st := by
  obtain ⟨h2a, h2b⟩ := h2
  unfold Time at *
  simp only [d1]
  split_ifs <;> omega

theorem good_ld1 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src ∧ gMissing wf st src at_ = ∅ ∧
        ¬ GS32 st src at_ ∧
      GS1 st src at_)
    (h3 : GoodPre wf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ gdTotal wf pcall0 codec st' src at_ ≤
      gdTotal wf pcall0 codec st src at_ := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  intro st'
  have hInv : InvarHelper wf pcall0 codec st := h1.1.1.1
  have hNs : NodesOk wf st := hInv.2.2.2.1
  have hGI : GoodInvar st := hInv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbase : GBase st src at_ := h1.2.1.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hbase.2.2.1, hbase.2.2.2.1⟩
  have hok := (hNs (gLeader st) hL).1
  have hCF : ClocksFresh st := h1.2.1.2.2.1
  have hWin : CGWin st := h1.2.1.2.2.2.2.2.1
  have hVotes : CGVotes st := h1.2.1.2.2.2.2.2.2.2.2
  have hCA : CastsAgreeR st := h1.1.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hPer : period st > 0 := h1.1.1.2.2.2.2.2.2.2.2.2.1
  have hPerW : period st < st.extra.first.second.second.params.window :=
      h1.1.1.2.2.2.2.2.2.2.2.2.2.1
  have hst := good_stages_not5 (hC := hC) wf pcall0 codec st src at_ h1.2.1 h2.2.1
  have hS := l_stage_l_aux wf pcall0 cparams crypto codec st tr qy src at_ cnt
      h1 ⟨h2.1, h2.2.1⟩
  dsimp only at hS
  obtain ⟨hbase', h5', hLOk', hlead, hmax, hparams, htime, hdelay, hRLo, hRBW,
    hMH, -⟩ := hS
  obtain ⟨hlen, hsome, -, -, -, hCF', hinv', -⟩ :=
    good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  obtain ⟨⟨-, hK, hP⟩, ⟨hU, -, -⟩, ⟨-, -, hTR, -⟩, ⟨-, -, -, -, hPer'⟩⟩ :=
    params_same st _ ⟨hparams, hdelay⟩
  have hL' : gLeader st <
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
          st]!.isSome = true :=
    ⟨hlen ▸ hL.1, (hsome _ hL.1).trans hL.2⟩
  have hNs' : NodesOk wf (nextState wf pcall0 cparams crypto codec st tr qy) :=
      hinv'.2.2.2.1
  have hGI' : GoodInvar (nextState wf pcall0 cparams crypto codec st tr qy) :=
    hinv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h3s := h3.2.2.2.2.2.2.1
  have hC' := not_gsc_l wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
    ⟨h2.1, h2.2.1⟩ hC
  simp only [CGStages, h5', hC', ↓reduceIte] at h3s
  have hPer'' :
      period (nextState wf pcall0 cparams crypto codec st tr qy) > 0 := by
    rw [hPer']; exact hPer
  have hheld0 :
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
      src) ∈ st.nodes[gLeader st]!.get!.first.second.second.held := by
    have :=
        h2.2.2.2.1; simp only [GS32, not_or, not_not] at this; exact this.2
  have hge0 :
      ExecutionLedger.expected st.nodes[gLeader st]!.get!.first.second.first.ledger
      src ≥
      ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src := by
    have := h2.2.2.2.1; simp only [GS32, not_or, not_lt] at this; exact this.1
  have hcg := (counts_grow wf pcall0 cparams crypto codec st tr qy (gLeader st)
    hInv h1.1.1.2.1 hL).2.2 src
    (p1_src_lt wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1.1)
  have hns :=
      good_l_key_not_stale wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
  have hq :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hv := stepViewsL_at wf pcall0 cparams crypto codec st tr qy h1.2.2.1 hq.1
  have hpool := good_l_pool wf pcall0 cparams crypto codec st tr qy src at_ cnt
      h1 ⟨h2.1, h2.2.1⟩
  have hkey : ExecutionLedger.expected
        (nextState wf pcall0 cparams crypto codec st tr
            qy).nodes[at_]!.get!.first.second.first.ledger src =
        ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src ∧
      ExecutionLedger.expected
        (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
            st]!.get!.first.second.first.ledger src =
        ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src ∧
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
        src) ∈ (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
            st]!.get!.first.second.second.held := by
    have h2a := h2.1
    obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp hq.1
    subst hqy
    simp only [StepViewsL] at hv
    cases l_eq : tr.base with
    | global g => rw [l_eq] at h2a; exact h2a.elim
    | local_ dest a lt =>
      rw [l_eq] at hv hpool h2a hns
      have hd : dest = gLeader st := h2a
      subst hd
      obtain ⟨-, -, -, hexp, hle⟩ := hns
      refine ⟨hexp, by unfold ExecutionLedger.Counter Counter at *; omega, ?_⟩
      cases lt with
      | timeout t =>
        have htp := timeout_keeps wf pcall0 cparams crypto codec st _ (gLeader st) _ t q
          (by exact l_eq) hL
        rw [htp.2.2.1]; exact hheld0
      | interrupt =>
        have hp := hpool (by simp)
        exact hp.2.2.2.2.2.2.2.2.2.2.1 hheld0
      | message c s' m ps =>
        have hp := hpool (by simp)
        exact hp.2.2.2.2.2.2.2.2.2.2.1 hheld0
  obtain ⟨hexp', hexpL', hheld'⟩ := hkey
  have h32' :
      ¬ GS32 (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
    simp only [GS32, hlead, hexp', hexpL', lt_self_iff_false, false_or,
        not_not]; exact hheld'
  have hDt : gdTotal wf pcall0 codec st src at_ = d1 pcall0 codec st src at_ := by
    simp only [gdTotal, h2.2.1, hC, h2.2.2.2.2, ↓reduceIte]
  have hRF : RoundFacts wf pcall0 codec st src at_ := ⟨⟨hInv, hbase, hCF⟩, hWin⟩
  have hRG := round_in_g wf pcall0 codec st src at_ ⟨hRF, hVotes, hCA, hPer⟩
  have hN := good_bounds_n st src at_ ⟨hGI, hbase⟩ ⟨hCF, r11_ih_time hInv⟩
  refine ⟨hbase', ?_⟩
  simp only [st']
  rw [hDt]
  by_cases h1' : GS1 (nextState wf pcall0 cparams crypto codec st tr qy) src at_
  · have hDt' : gdTotal wf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_ =
        d1 pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy)
          src at_ := by
      simp only [gdTotal, h5', hC', h1', ↓reduceIte]
    rw [hDt']
    have hRF' : RoundFacts wf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_ :=
      ⟨⟨hinv', hbase', hCF'⟩, h3.2.2.2.2.2.1⟩
    have hRU := round_upper wf pcall0 codec _ src at_ ⟨hRF', hPer''⟩
    have hN' := good_bounds_n _ src at_ ⟨hGI', hbase'⟩ ⟨hCF', r11_ih_time hinv'⟩
    rw [htime, hTR] at hRU
    rw [htime, hP] at hN'
    have hLF := lfs1_step (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt
        h1 ⟨h2.1, h2.2.1⟩
    have hLC := good_lca (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
      ⟨h2.1, h2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩
    have hnfl' :
        (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
        src) ∉ (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
            st]!.get!.first.second.second.inflight := by
      have := h1'; simp only [GS1, hlead, hexp'] at this; exact this
    have hCAeq : caOf (nextState wf pcall0 cparams crypto codec st tr qy) src at_ =
        countAhead
          (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
          st]!.get!.first.second.second.arrivals
          (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
              src)
          (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
              st]!.get!.first.second.second.inflight := by
      simp only [caOf, hlead, hexp']
    have hlow' :
        rLo (nextState wf pcall0 cparams crypto codec st tr qy) = rLo st →
        (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
          st]!.get!.first.second.first.ledger.low = rLo st := by
      intro h; rw [← h]; simp only [rLo, hlead]
    obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp hq.1
    subst hqy
    have hLF2 := hLF.2
    have hLC2 := hLC.2
    simp only at hLF2 hLC2
    obtain ⟨-, -, hfs1, hfs2, hfs3⟩ := hLF2
    obtain ⟨-, -, hca1, hca2⟩ := hLC2
    have hca1' := hca1.resolve_left hnfl'
    have hca : caOf (nextState wf pcall0 cparams crypto codec st tr (some q))
        src at_ ≤ caOf st src at_ := by rw [hCAeq]; exact hca1'
    have hcadrop : (match tr.base with
          | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
          | .global _ => False) ∧
        (stepFresh wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr)).length >
            0 ∧
        stepFslot codec (EnumeratedNetwork.transitionEvent crypto tr.base) q ∈
          markSlots ((cCtx wf crypto codec tr q).first.second.proposed) →
        caOf (nextState wf pcall0 cparams crypto codec st tr (some q)) src at_ + 1 ≤
            caOf st src at_ := by
      intro hc
      have := (hca2 hc).resolve_left hnfl'
      rw [hCAeq]; simp only [caOf]; (leaf_norm at *; omega)
    have hntimeout : (match tr.base with
          | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
          | .global _ => True) →
        (match tr.base with
          | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
          | .global _ => False) := by
      have := h2.1; revert this; cases tr.base with
      | global g => exact fun h => h.elim
      | local_ d c l => exact fun _ h => h
    have hrise : fsOf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr (some q)) >
        fsOf pcall0 codec st →
        caOf (nextState wf pcall0 cparams crypto codec st tr (some q)) src at_ + 1 ≤
          caOf st src at_ := by
      intro hgt
      obtain ⟨hnt, hms⟩ := hfs3 hgt
      have hnm := fs_not_merged_pure pcall0 codec st (gBase_lOk st src at_ hbase)
      have hmf := mark_not_merged_is_fresh (hC := hC) wf pcall0 cparams crypto codec st tr
        (some q) src at_ cnt h1 (fsOf pcall0 codec st) ⟨h2.1, h2.2.1, hnt⟩ hms hnm
      simp only at hmf
      exact hcadrop ⟨hntimeout hnt, hmf.1, hmf.2 ▸ hms⟩
    have hmax2 : max2 (mhOf pcall0 codec st)
          (fsOf pcall0 codec
              (nextState wf pcall0 cparams crypto codec st tr (some q))) +
        caOf (nextState wf pcall0 cparams crypto codec st tr (some q)) src at_ ≤
        max2 (mhOf pcall0 codec st) (fsOf pcall0 codec st) + caOf st src at_ := by
      by_cases hgt : fsOf pcall0 codec
          (nextState wf pcall0 cparams crypto codec st tr (some q)) >
          fsOf pcall0 codec st
      · have := hrise hgt
        simp only [max2] at hfs2 ⊢
        split_ifs at hfs2 ⊢ <;> omega
      · have : fsOf pcall0 codec
            (nextState wf pcall0 cparams crypto codec st tr (some q)) =
            fsOf pcall0 codec st := by omega
        rw [this]; omega
    have hWin' :
        win (nextState wf pcall0 cparams crypto codec st tr (some q)) ≥ win st ∧
        (rLo (nextState wf pcall0 cparams crypto codec st tr (some q)) > rLo
          st → win (nextState wf pcall0 cparams crypto codec st tr (some q)) ≥
            win st + 1) := by
      simp only [win, hparams]; constructor <;> omega
    have hR1 :=
        r1_step_pure pcall0 codec st _ src at_ ⟨hbase, hbase'⟩ hMH hWin' hmax2
    exact d1_step_pure pcall0 codec st _ src at_ ⟨hbase, hbase'⟩
      ⟨hparams, hdelay, htime⟩ hR1.1 hR1.2.1 hR1.2.2.1 hR1.2.2.2 hca
      (fun ⟨hf, hf'⟩ => by
        by_cases hg :
            gn (nextState wf pcall0 cparams crypto codec st tr (some q)) src ≤
            gn st src
        · exact Or.inl hg
        · right
          by_cases hdel :
              DeliversKey0At wf pcall0 cparams crypto codec st tr (some q)
              (src, ExecutionLedger.expected
                  st.nodes[at_]!.get!.first.second.first.ledger src) (gLeader st)
          · have hk := key0_fresh1 (hC := hC) wf pcall0 cparams crypto codec st tr
              (some q) src at_ cnt h1
              ⟨h2.1, h2.2.1⟩ hdel hf ⟨h2.2.2.2.1, h2.2.2.2.2⟩
            have hk2 := hk.2
            simp only at hk2
            exact ⟨hcadrop ⟨hk.1.2, hk2.1, hk2.2⟩, hN'.2⟩
          · exact absurd (good_l_reach wf pcall0 cparams crypto codec st tr
              (some q) src at_ cnt h1 hdel).2 hg)
      (fun ⟨hf, hf'⟩ => hrise (by omega))
      (fun ⟨heq, hf⟩ => by
        refine ⟨by have := (hRBW heq).2; omega, ?_⟩
        exact roundD_step_l wf pcall0 cparams crypto codec st tr (some q)
          src at_ cnt h1 h2.1
          ⟨hmax, hbase', hL'.1, hL'.2, hlow' heq, fun hc => by
            have hrva := rvaOk_stage wf pcall0 codec st src at_ ⟨hbase, h2.2.1⟩
              ⟨hst.1, hst.2.2⟩
              ⟨hPer, hPerW⟩ hok.2.2.2.1 hf
            exact ta_step_l (hC := hC) wf pcall0 cparams crypto codec st tr (some q) src at_
              cnt h1 ⟨h2.1, h2.2.1⟩ ⟨hst.2.2, hrva⟩ hc.1
                ⟨hmax, hbase', hL'.1, hL'.2, hlow' heq, hc.2⟩⟩)
      hRLo ⟨hRG.1, hN.1⟩ ⟨hRU, hN'.2⟩
  · have hDt' : gdTotal wf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_ =
        gDl0 (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
      simp only [gdTotal, h5', hC', h1', ↓reduceIte]
    rw [hDt']
    have h0 := (good_bounds0 wf pcall0 codec _ src at_ hNs'
      ⟨hbase', h3.2.2.2.2.2.1, h3s.1, h3s.2.1⟩ h3s.2.2 h1').2
    have hlo := d1_lower_pure pcall0 codec st src at_ hbase ⟨hRG.1, hN.1⟩
    rw [htime, hdelay] at h0
    simp only [gk] at hlo
    unfold Time at *
    omega

theorem l_inflight_low {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False) ∧ ¬ GS5 st src)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧ st'.nodes[gLeader st]!.isSome = true ∧
    (let ml' := st'.nodes[gLeader st]!.get!.first.second
     ∀ k, k ∈ ml'.inflight → ml'.inflight.get! k ≥ ml'.ledger.low) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  intro st'
  have hInv : InvarHelper wf pcall0 codec st := h1.1.1.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hlowexec := ((hInv.2.2.2.1 (gLeader st) hL).1).2.2.2.1
  have hW := (good_stages_not5 (hC := hC) wf pcall0 codec st src at_ h1.2.1 h2.2).2.2
  have hWfl := hW.2.2.2.1
  have hq :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hv := stepViewsL_at wf pcall0 cparams crypto codec st tr qy h1.2.2.1 hq.1
  have hpool :=
      good_l_pool wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  have hX := fun h3 => lx_marks wf pcall0 cparams crypto codec st tr qy src at_
      cnt h1 h2 h3 hW
  have h2a := h2.1
  obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp hq.1
  subst hqy
  simp only [StepViewsL] at hv
  cases l_eq : tr.base with
  | global g => rw [l_eq] at h2a; exact h2a.elim
  | local_ dest a lt =>
    rw [l_eq] at hv hpool h2a hX
    have hd : dest = gLeader st := h2a
    subst hd
    cases lt with
    | timeout t =>
      obtain ⟨hlen, hsome, -⟩ := hv
      refine ⟨hlen, (hsome _ hL.1).trans hL.2, ?_⟩
      have htp := timeout_keeps wf pcall0 cparams crypto codec st _ (gLeader st) _ t q
        (by exact l_eq) hL
      simp only [st']
      leaf_norm; rw [htp.2.1, htp.1]; exact hWfl
    | interrupt =>
      have hp := hpool (by simp)
      have hx := (hX (by simp)).2
      simp only at hp hx
      obtain ⟨hlen, hsome, -, -, hlow, hlowgt, -, -, -, hfl, -⟩ := hp
      refine ⟨hlen, hsome, fun k hk => ?_⟩
      by_cases hgt : st'.nodes[gLeader st]!.get!.first.second.first.ledger.low >
          st.nodes[gLeader st]!.get!.first.second.first.ledger.low
      · exact hlowgt hgt k hk
      · rcases hfl k hk with ⟨hk0, heq⟩ | ⟨i, -, hi, hmk⟩
        · rw [heq]; have := hWfl k hk0; simp only [st']
                     at *; unfold SeqNum at *; (leaf_norm at *; omega)
        · have hms := markSlots_has _ i hi
          rw [hmk] at hms
          have := (hx.1 _ hms).1
          simp only [st'] at *; unfold SeqNum at *; (leaf_norm at *; omega)
    | message c s' m ps =>
      have hp := hpool (by simp)
      have hx := (hX (by simp)).2
      simp only at hp hx
      obtain ⟨hlen, hsome, -, -, hlow, hlowgt, -, -, -, hfl, -⟩ := hp
      refine ⟨hlen, hsome, fun k hk => ?_⟩
      by_cases hgt : st'.nodes[gLeader st]!.get!.first.second.first.ledger.low >
          st.nodes[gLeader st]!.get!.first.second.first.ledger.low
      · exact hlowgt hgt k hk
      · rcases hfl k hk with ⟨hk0, heq⟩ | ⟨i, -, hi, hmk⟩
        · rw [heq]; have := hWfl k hk0; simp only [st']
                     at *; unfold SeqNum at *; (leaf_norm at *; omega)
        · have hms := markSlots_has _ i hi
          rw [hmk] at hms
          have := (hx.1 _ hms).1
          simp only [st'] at *; unfold SeqNum at *; (leaf_norm at *; omega)

theorem good_learn_adopts {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (q : Query) (e : Nat) (c : ViewProof)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : match evt with
      | .message msg _ => IsMCMsg codec msg
      | _ => False)
    (h5 : match evt with
      | .message msg _ => (mpc pcall0 codec).epochcert
          msg = some (e, c)
      | _ => False)
    (h6 : e > st.nodes[id]!.get!.first.second.second.epoch)
    (h7 : stateCE (pcall0.second (epochCodec codec)) st.extra.second.priv
      (pcall0.first.first (logCodec codec))
      st.extra.first.first.priv (mpc pcall0 codec)
        st.extra.first.second.first.priv st.extra.first.second.second.params.window e c () = true)
    (hci : CoreInvar codec st := by core_invar) :
    stepAdopting codec evt q = some (e, c) := by
  have hparts := query_parts wf pcall0 cparams crypto codec st id evt q h1 h2
  obtain ⟨-, -, -, -, -, -, hQVH, -, hEP⟩ := hparts
  have hpin :=
      mcEpochCert_pinned wf pcall0 cparams crypto codec st id evt q h1 h2
  have hce :=
      (step_checks_pointwise wf pcall0 cparams crypto codec st id evt q h1 h2).1
      e c
  have hHon := nodes_honest st
  cases evt with
  | interrupt => exact h4.elim
  | timeout t => exact h4.elim
  | message msg sigs =>
  simp only at h4 h5
  rw [hpin] at h5
  have hdec : codec.dec msg =
      some (.view (.client (.second (.epochCert e c)))) := by
    have hcc := coreCodec_is codec msg
    simp only [h4, ↓reduceIte] at hcc
    simp only [AbstractCore.epochCertOf, hcc] at h5
    revert h5
    rcases codec.dec msg with _ | ((u | (u | u)) | u) <;>
      first | (simp; done) | (cases u <;> simp)
  have hcond : id < (eSt st).nodes.length ∧ (eSt st).nodes[id]!.isSome = true :=
    ⟨hHon.1.2.2 ▸ h2.1, ((hHon.2.1 id h2.1).2.2).trans h2.2⟩
  simp only [AbstractEpochs.QueryValid, ifHonest_eq_ite_get!, hcond, and_self,
      ↓reduceIte] at hEP
  have hnow := hEP.2.2.2.2.2.2.2.2.2
      (ReplicatedLogServiceImplementation.checkSummary q.first.first
      (mqy q))
  have hnone : q.second.nowCertificate
      (ReplicatedLogServiceImplementation.checkSummary q.first.first
      (mqy q)) = none := by
    cases hn : q.second.nowCertificate
        (ReplicatedLogServiceImplementation.checkSummary q.first.first
        (mqy q)) with
    | none => rfl
    | some x =>
      rw [hn] at hnow
      have hep := ((epochCodec_is codec msg).mp (hnow.2.1 rfl).1)
      simp only [IsEPMsg, hdec] at hep
  have hmc : q.first.second.second.epoch () = st.nodes[id]!.get!.first.second.second.epoch :=
      hQVH.1
  simp only [stepAdopting, ReplicatedLogServiceImplementation.adopting, hnone,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    ReplicatedLogServiceImplementation.learnedCert,
      ReplicatedLogServiceImplementation.clientMessage,
    hdec]
  have hck : q.second.checkEpoch
      (ReplicatedLogServiceImplementation.checkSummary q.first.first
      (mqy q)) e c () = true := by
    have := hce; simp only [edgeCheckEpoch] at this; rw [this]; exact h7
  simp only [hck, ↓reduceIte, Option.isSome_some, Option.get!_some]
  simp only [Bool.true_and, decide_eq_true_eq]
  leaf_norm at hmc ⊢
  simp only [hmc]
  exact ite_eq_left_of_eq_true _ _ (eq_true h6)

private theorem good_adopting_timeout {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (t : Time) (q : Query) (h1 :
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
      crypto codec pcall0) st id (.timeout t) q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    stepAdopting codec (.timeout t) q = none := by
  have hparts := query_parts wf pcall0 cparams crypto codec st id _ q h1 h2
  obtain ⟨-, -, -, -, -, -, -, -, hEP⟩ := hparts
  have hHon := nodes_honest st
  have hcond : id < (eSt st).nodes.length ∧ (eSt st).nodes[id]!.isSome = true :=
    ⟨hHon.1.2.2 ▸ h2.1, ((hHon.2.1 id h2.1).2.2).trans h2.2⟩
  simp only [AbstractEpochs.QueryValid, ifHonest_eq_ite_get!, hcond, and_self,
      ↓reduceIte] at hEP
  have hnow := hEP.2.2.2.2.2.2.2.2.2
      (ReplicatedLogServiceImplementation.checkSummary q.first.first
      (mqy q))
  have hnone : q.second.nowCertificate
      (ReplicatedLogServiceImplementation.checkSummary q.first.first
      (mqy q)) = none := by
    cases hn : q.second.nowCertificate
        (ReplicatedLogServiceImplementation.checkSummary q.first.first
        (mqy q)) with
    | none => rfl
    | some x =>
      rw [hn] at hnow
      exact (hnow.2.1 rfl).elim
  simp only [stepAdopting, ReplicatedLogServiceImplementation.adopting, hnone,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    ReplicatedLogServiceImplementation.learnedCert,
      ReplicatedLogServiceImplementation.clientMessage]
  simp

private theorem good_l5_stepEpoch {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (q : Query) (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr (some q) src cnt at_)
    (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      GS5 st src)
    (h3 :
      (nextState wf pcall0 cparams crypto codec st tr (some q)).nodes[gLeader
      st]!.get!.first.second.second.epoch < maxEpoch st) :
    stepEpoch codec (EnumeratedNetwork.transitionEvent crypto tr.base) q <
      maxEpoch st := by
  have hInv : InvarHelper wf pcall0 codec st := h1.1.1.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hq := query_at_local wf pcall0 cparams crypto codec st tr (some q)
      h1.1.1.2.1 h1.2.2.1
  have hqp := good_query_at_leader wf pcall0 cparams crypto codec st tr
    (some q) q (gLeader st) h1.1.1.2.1 h1.2.2.1 h2.1 rfl
  have hlead :=
    mc_lead_shape wf pcall0 cparams crypto codec st tr (some q) h1.2.2.1 hq.1
    (by
      obtain ⟨hs, h⟩ := hq
      cases tr with
      | mk base ext =>
        cases base with
        | global g => exact h1.2.2.1.elim
        | local_ dest a l => exact h) hInv
  have hparts :=
      query_parts wf pcall0 cparams crypto codec st (gLeader st) _ q hqp hL
  have hmc : q.first.second.second.epoch () =
      st.nodes[gLeader st]!.get!.first.second.second.epoch := hparts.2.2.2.2.2.2.1.1
  have h5 : st.nodes[gLeader st]!.get!.first.second.second.epoch < maxEpoch st := h2.2
  have hd := h2.1
  clear hparts
  cases tr with
  | mk base ext =>
  cases base with
  | global g => exact hd.elim
  | local_ dest a l =>
    simp only at hd
    subst hd
    simp only at hlead
    obtain ⟨-, -, -, hna, hsa⟩ := hlead
    simp only [stepEpoch]
    cases l with
    | timeout t =>
      have hT : stepAdopting codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) a
          (.timeout t))) q = none :=
        good_adopting_timeout wf pcall0 cparams crypto codec st _ t q hqp hL
      simp only [hT, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hmc];
          exact h5
    | interrupt =>
      cases had : stepAdopting codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ _ a .interrupt)) q with
      | none =>
         simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hmc];
          exact h5
      | some x =>
        have := (hsa ⟨by simp [EnumeratedNetwork.transitionEvent], by rw [had]; rfl⟩).1
        rw [had] at this
        simp only [Option.get!_some] at this
        simp only [Option.isSome_some, ↓reduceIte, Option.get!_some]
        rw [← this]; exact h3
    | message c s m ps =>
      cases had :
          stepAdopting codec (EnumeratedNetwork.transitionEvent crypto (.local_ _ a
          (.message c s m ps))) q with
      | none =>
         simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hmc];
          exact h5
      | some x =>
        have := (hsa ⟨by simp [EnumeratedNetwork.transitionEvent], by rw [had]; rfl⟩).1
        rw [had] at this
        simp only [Option.get!_some] at this
        simp only [Option.isSome_some, ↓reduceIte, Option.get!_some]
        rw [← this]; exact h3

private theorem good_l5_learn_kept {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (q : Query) (src at_ : NodeID)
    (cnt : Counter) (cm : ViewProof)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr (some q) src cnt at_)
    (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      GS5 st src)
    (h3 :
      (nextState wf pcall0 cparams crypto codec st tr (some q)).nodes[gLeader
      st]!.get!.first.second.second.epoch < maxEpoch st)
    (h4 : GLearnOk pcall0 codec st cm) :
    let k := (gLeader st, maxEpoch st, cm)
    let st' := nextState wf pcall0 cparams crypto codec st tr (some q)
    Dafny.IMap.Mem st'.extra.first.second.second.learn k ∧
      (st'.extra.first.second.second.learn k).get! =
        (st.extra.first.second.second.learn k).get! := by
  intro k st'
  have hcore : CoreStepOk wf pcall0 crypto codec st tr (some q) := by core_step_ok
  have hInv : InvarHelper wf pcall0 codec st := h1.1.1.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hHon := nodes_honest_m st
  have hLM : gLeader st < (mSt st).nodes.length ∧
      (mSt st).nodes[gLeader st]!.isSome = true :=
    ⟨hHon.1.2.1 ▸ hL.1, ((hHon.2.1 _ hL.1).2.1).trans hL.2⟩
  have hq := query_at_local wf pcall0 cparams crypto codec st tr (some q)
      h1.1.1.2.1 h1.2.2.1
  have hqp := good_query_at_leader wf pcall0 cparams crypto codec st tr
    (some q) q (gLeader st) h1.1.1.2.1 h1.2.2.1 h2.1 rfl
  have hlead :=
    mc_lead_shape wf pcall0 cparams crypto codec st tr (some q) h1.2.2.1 hq.1
    (by
      obtain ⟨hs, h⟩ := hq
      cases tr with
      | mk base ext =>
        cases base with
        | global g => exact h1.2.2.1.elim
        | local_ dest a l => exact h) hInv
  have hv :=
      stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st tr (some q) h1.2.2.1 hq.1
  have hsh := mTr_shape wf pcall0 cparams crypto codec st tr (some q)
  have hcl := (child_step_local (hcore := hcore) wf pcall0 cparams crypto codec st tr (some q)
    (by have := h1.2.2.1; revert this; cases tr.base <;> simp)).2.2.2.2.1
  have h5 : st.nodes[gLeader st]!.get!.first.second.second.epoch < maxEpoch st := h2.2
  have hd := h2.1
  simp only [StepViewsM] at hv
  cases tr with
  | mk base ext =>
  cases base with
  | global g => exact hd.elim
  | local_ dest a l =>
  simp only at hd
  subst hd
  simp only at hv hlead hsh
  obtain ⟨-, -, hmm, hnode, -⟩ := hv
  obtain ⟨-, -, -, -, hsa⟩ := hlead
  have hLs := (hHon.2.2 _ hL).2.1
  cases hmb : (mTr wf pcall0 cparams crypto codec st
      { base := EnumeratedNetwork.Transition.local_ (gLeader st) a l, abs := ext }
        (some q)).base with
  | global g => simp [hmb] at hsh
  | local_ mdest mctx ml =>
  simp only [hmb] at hsh hmm
  obtain ⟨-, hmd, hmsg⟩ := hsh
  subst hmd
  have hLA :
      AbstractCore.learnAt (mpc pcall0 codec)
      crypto (coreCodec codec) (mSt st) (mTr wf pcall0 cparams crypto codec st
        { base := EnumeratedNetwork.Transition.local_ (gLeader st) a l, abs := ext }
          (some q)) k =
      some (st.extra.first.second.second.learn k).get! := by
    have hng :
        ¬ AbstractCore.Gossips (mpc pcall0 codec)
        crypto
        (coreCodec codec) (mSt st) (mTr wf pcall0 cparams crypto codec st
          { base := EnumeratedNetwork.Transition.local_ (gLeader st) a l, abs := ext }
            (some q))
        (maxEpoch st) cm := by
      intro hg
      simp only [AbstractCore.Gossips, hmb] at hg
      rw [hLs, ← hnode] at hg
      have := hg.1
      (leaf_norm at *; omega)
    have hmem : Dafny.IMap.Mem (mSt st).extra.learn k := h4.1
    have hLM1 : gLeader st < (mSt st).nodes.length := hLM.1
    have hLM2 : (mSt st).nodes[gLeader st]!.isSome = true := hLM.2
    unfold AbstractCore.learnAt
    simp only [k] at hmem ⊢
    simp only [hmb, honestNode_iff_guard, hLM1, hLM2, and_self,
      not_true_eq_false, ↓reduceIte, hng, and_false,
      dite_eq_left_of_eq_true (eq_true hmem)]
    have hfin : some (Dafny.IMap.get (mSt st).extra.learn
        (gLeader st, maxEpoch st, cm) hmem) = some
          (st.extra.first.second.second.learn (gLeader st, maxEpoch st, cm)).get! := by
      simp only [Dafny.IMap.get]; rw [Option.get_eq_get!' _ hmem]; rfl
    cases ml with
    | interrupt =>
       simp only [EnumeratedNetwork.transitionEvent, and_false, ↓reduceIte]; exact hfin
    | timeout t =>
       simp only [EnumeratedNetwork.transitionEvent, and_false, ↓reduceIte]; exact hfin
    | message c s msg ps =>
      have hne : (mpc pcall0 codec).epochcert msg ≠
          some (maxEpoch st, cm) := by
        intro hm
        cases l with
        | interrupt => exact hmsg
        | timeout t => exact hmsg
        | message c' s' msg' ps' =>
          obtain ⟨hmc, hev⟩ := hmsg
          simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq]
              at hev
          rw [hev.1] at hm
          have had :=
            good_learn_adopts wf pcall0 cparams crypto codec st (gLeader st)
            (EnumeratedNetwork.transitionEvent crypto
                (.local_ (gLeader st) a (.message c' s' msg' ps'))) q
            (maxEpoch st) cm hqp hL hmc hm h5 h4.2
          have := (hsa ⟨by simp [EnumeratedNetwork.transitionEvent], by rw [had]; rfl⟩).1
          rw [had] at this
          simp only [Option.get!_some] at this
          (leaf_norm at *; omega)
      simp only [EnumeratedNetwork.transitionEvent, hne, and_false, ↓reduceIte]; exact
          hfin
  have hLM1 : gLeader st < (mSt st).nodes.length := hLM.1
  have hLM2 : (mSt st).nodes[gLeader st]!.isSome = true := hLM.2
  simp only [st']
  merge_norm
  rw [hcl]
  simp only [AbstractCore.nextBase, honestNode_iff_guard, hmb, hLM1,
    hLM2, and_self, not_true_eq_false,
    ↓reduceIte, AbstractCore.nextLearn, Dafny.IMap.ofPred,
      Dafny.IMap.Mem, hLA,
    Option.isSome_some, Option.get!_some]
  leaf_norm
  exact ⟨trivial, trivial⟩

theorem good_l5_stay {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      GS5 st src)
    (h3 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧
           st'.nodes[gLeader st]!.isSome = true ∧
      st'.nodes[gLeader st]!.get!.first.second.second.epoch < maxEpoch st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ GS5 st' src ∧
    CGS5 pcall0 codec st' ∧
    gDl5 pcall0 codec st' ≤ gDl5 pcall0 codec st := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  intro st'
  have hq :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp hq.1
  subst hqy
  have hInv : InvarHelper wf pcall0 codec st := h1.1.1.1
  obtain ⟨-, -, htime, -, -, -, -, hmax, hlead, -, hbase'⟩ :=
    good_common_a wf pcall0 cparams crypto codec st tr (some q) src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  have hB := good_common_b wf pcall0 cparams crypto codec st tr (some q) src at_
    cnt h1.1 h1.2.1 h1.2.2.1 hmax
  have hep' : st'.nodes[gLeader st]!.get!.first.second.second.epoch < maxEpoch st :=
      h3.2.2
  have hS5 : CGS5 pcall0 codec st := by
    have h := h1.2.1.2.2.2.2.2.2.1
    simp only [CGStages, show GS5 st src from h2.2, ↓reduceIte] at h
    exact h
  obtain ⟨⟨c0, hc0⟩, hns⟩ := hS5
  obtain ⟨v, hv⟩ := good_learn_min_exists pcall0 codec st c0 hc0
  obtain ⟨cm, hcm, hcmv⟩ := hv.1
  have hD5 := good_dl5_is pcall0 codec st v hv
  have hLK := good_l5_learn_kept wf pcall0 cparams crypto codec st tr q src at_ cnt
      cm h1 h2 hep' hcm
  have hSC := state_checks_step wf pcall0 cparams crypto codec st tr
    (some q) h1.2.2.1 hq.1
    (by
      obtain ⟨hs, h⟩ := hq
      cases tr with
      | mk base ext =>
        cases base with
        | global g => exact h1.2.2.1.elim
        | local_ dest a l => exact h) hInv
  have hcm' : GLearnOk pcall0 codec st' cm := by
    simp only [GLearnOk, st', hlead, hmax]
    exact ⟨hLK.1, hSC.1 _ _ hcm.2⟩
  have hGLv : gLv st' cm = gLv st cm := by
    simp only [gLv, st', hlead, hmax, hLK.2, htime]
  obtain ⟨v', hv'⟩ := good_learn_min_exists pcall0 codec st' cm hcm'
  have hD5' := good_dl5_is pcall0 codec st' v' hv'
  have hle : v' ≤ gLv st' cm := hv'.2 cm hcm'
  refine ⟨hbase', ?_, ⟨⟨cm, hcm'⟩, ?_⟩, ?_⟩
  · simp only [GS5, st', hlead, hmax]; exact hep'
  · intro n hn
    simp only [st', hmax] at hn
    have hhp := hB.2.2.2.2.2.2.2.1 n ⟨hn, hns n⟩
    have hlt := good_l5_stepEpoch wf pcall0 cparams crypto codec st tr q
        src at_ cnt h1 h2 hep'
    obtain ⟨hpa, -, -⟩ := hhp
    clear hSC
    cases tr with
    | mk base ext =>
    cases base with
    | global g => exact h1.2.2.1.elim
    | local_ dest a l =>
    have hlog := (good_log_is wf pcall0 cparams crypto codec st
      ⟨.local_ dest a l, ext⟩ (some q)
      h1.2.2.1 hq.1 (by have := hq.2; simp only at this ⊢; exact this)
        hInv).2.2
    have hsh := (cCtx_shape3 wf crypto codec ⟨.local_ dest a l, ext⟩ q
        trivial).2.2.2.2.2.2.2.2
    simp only at hlog hsh hlt
    simp only [AbstractLog.ProposeAt, hlog] at hpa
    rw [hsh] at hpa
    omega
  · rw [hD5', hD5, ← hcmv, ← hGLv]; exact hle

private theorem log_extra_fields_aux {P Msg Nonce : Type}
    (pcall : AbstractLog.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (lst : AbstractLog.State P) (ltr : AbstractLog.Transition P Nonce)
    (h1 : (match ltr.base with | .local_ _ _ _ => True | .global _ => False) ∧
      AbstractLog.ContextStep pcall lst ltr) :
    (AbstractLog.nextExtra pcall crypto codec lst ltr).unstable =
      AbstractLog.nextUnstable pcall lst ltr ∧
    (AbstractLog.nextExtra pcall crypto codec lst ltr).sent =
      AbstractLog.nextSent pcall lst ltr ∧
    (AbstractLog.nextExtra pcall crypto codec lst ltr).deadlines =
      AbstractLog.nextDeadlines pcall crypto codec lst ltr := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [AbstractLog.nextExtra]

private theorem log_unstable_kept_aux {P Nonce : Type}
    (lpcall : AbstractLog.PrivateCall P)
    (lst : AbstractLog.State P) (ltr : AbstractLog.Transition P Nonce)
    (n : SeqNum) (e : Nat)
    (h1 : match ltr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : (n, e) ∉ lst.extra.unstable ∧ AbstractLog.KeepsStable lpcall lst
        ltr n e) :
    (n, e) ∉ AbstractLog.nextUnstable lpcall lst ltr := by
  intro hm
  simp only [AbstractLog.nextUnstable, Set.mem_ofPred_eq] at hm
  rcases hm.1 with h | h
  · exact h2.1 h
  · exact h h2.2

private theorem log_dl_old_aux {P M Nonce : Type}
    (lpcall : AbstractLog.PrivateCall P)
    (crypto : Cryptosystem Nonce) (lcodec : Codec.Bytes M)
    (lst : AbstractLog.State P) (ltr : AbstractLog.Transition P Nonce)
    (k : SeqNum × Nat)
    (h1 : match ltr.base with | .local_ _ ctx _ => k.1 ≥ ctx.low
                               | .global _ => False)
    (h2 : k ∉ AbstractLog.nextUnstable lpcall lst ltr)
    (h3 : ¬ AbstractLog.AllCommittedAfter lpcall crypto lcodec lst ltr k.1)
    (h4 : Dafny.IMap.Mem lst.extra.sent k ∧
        Dafny.IMap.Mem lst.extra.deadlines k) :
    let dl := AbstractLog.nextDeadlines lpcall crypto lcodec lst ltr
    Dafny.IMap.Mem dl k ∧ (dl k).get! ≤ (lst.extra.deadlines k).get! ∧
    (lst.time ≤ (lst.extra.deadlines k).get! + 1 → lst.time ≤
        (dl k).get! + 1) := by
  intro dl
  have hret : ¬ AbstractLog.Retires lpcall lst.time ltr k.1 := by
    revert h1; simp only [AbstractLog.Retires]
    cases ltr.base with
    | global g => exact fun h => h.elim
    | local_ d c l => intro h hr; exact absurd hr.1 (Nat.not_lt.mpr h)
  obtain ⟨hs, hd⟩ := h4
  simp only [Dafny.IMap.Mem] at hs hd
  have hat : AbstractLog.nextDeadlineAt lpcall crypto lcodec lst ltr k =
      some (if ((if (ltr.abs.deadlines k).isSome = true then some
                                                              (ltr.abs.deadlines
                                                              k).get!
          else none) : Option Time).isSome = true ∧
        lst.time ≤ ((if (ltr.abs.deadlines k).isSome = true then some
                                                                  (ltr.abs.deadlines k).get!
          else none) : Option Time).get! ∧
        ((if (ltr.abs.deadlines k).isSome = true then some (ltr.abs.deadlines
                                                       k).get!
          else none) : Option Time).get! ≤ (lst.extra.deadlines k).get!
        then ((if (ltr.abs.deadlines k).isSome = true then some
                                                            (ltr.abs.deadlines
                                                            k).get!
          else none) : Option Time).get!
        else (lst.extra.deadlines k).get!) := by
    simp only [AbstractLog.nextDeadlineAt, hret, ↓reduceIte,
      false_or, h3, h2, hs, hd, and_self]
  generalize ((if (ltr.abs.deadlines k).isSome = true then some
                                                            (ltr.abs.deadlines
                                                            k).get!
          else none) : Option Time) = w at hat
  have hdl : dl k = AbstractLog.nextDeadlineAt lpcall crypto lcodec lst
      ltr k := by
    simp only [dl, AbstractLog.nextDeadlines, hat,
      Option.isSome_some, ↓reduceIte, Option.get!_some]
  simp only [Dafny.IMap.Mem]
  rw [hdl, hat]
  simp only [Option.isSome_some, Option.get!_some, true_and]
  unfold Time at *
  split_ifs with hc
  · exact ⟨hc.2.2, fun _ => by omega⟩
  · exact ⟨le_refl _, id⟩

private theorem log_dl_new_aux {P M Nonce : Type}
    (lpcall : AbstractLog.PrivateCall P)
    (crypto : Cryptosystem Nonce) (lcodec : Codec.Bytes M)
    (lst : AbstractLog.State P) (ltr : AbstractLog.Transition P Nonce)
    (k : SeqNum × Nat)
    (h1 : match ltr.base with | .local_ _ ctx _ => k.1 ≥ ctx.low
                               | .global _ => False)
    (h2 : k ∉ AbstractLog.nextUnstable lpcall lst ltr)
    (h3 : ¬ AbstractLog.AllCommittedAfter lpcall crypto lcodec lst ltr k.1)
    (h4 : Dafny.IMap.Mem (AbstractLog.nextSent lpcall lst ltr) k ∧
      ¬ Dafny.IMap.Mem lst.extra.sent k ∧ lst.stable = true) :
    let dl := AbstractLog.nextDeadlines lpcall crypto lcodec lst ltr
    Dafny.IMap.Mem dl k ∧ lst.time ≤ (dl k).get! + 1 ∧
      (dl k).get! ≤ lst.time + 5 * lst.delay + 6 := by
  intro dl
  have hret : ¬ AbstractLog.Retires lpcall lst.time ltr k.1 := by
    revert h1; simp only [AbstractLog.Retires]
    cases ltr.base with
    | global g => exact fun h => h.elim
    | local_ d c l => intro h hr; exact absurd hr.1 (Nat.not_lt.mpr h)
  obtain ⟨hns, hs, hst⟩ := h4
  simp only [Dafny.IMap.Mem] at hns hs
  have hhp : AbstractLog.HonestProposeAt lpcall lst ltr k.1 k.2 := by
    simp only [AbstractLog.nextSent] at hns
    split_ifs at hns with hc
    · rcases hc with hc | hc
      · exact absurd hc.1 hs
      · exact hc.1
    · simp at hns
  have hat : AbstractLog.nextDeadlineAt lpcall crypto lcodec lst ltr k =
      some (if ((if (ltr.abs.deadlines k).isSome = true then some
                                                              (ltr.abs.deadlines
                                                              k).get!
          else none) : Option Time).isSome = true ∧
        AbstractLog.ValidAcquire ((if (ltr.abs.deadlines k).isSome = true then
          some (ltr.abs.deadlines k).get! else none) :
              Option Time).get! lst.time lst.delay
        then ((if (ltr.abs.deadlines k).isSome = true then some
                                                            (ltr.abs.deadlines
                                                            k).get!
          else none) : Option Time).get!
        else lst.time) := by
    simp only [AbstractLog.nextDeadlineAt, hret, ↓reduceIte,
      false_or, h3, h2, hs, and_false, hhp, hst, not_false_eq_true, and_self,
      Bool.false_eq_true]
  generalize ((if (ltr.abs.deadlines k).isSome = true then some
                                                            (ltr.abs.deadlines
                                                            k).get!
          else none) : Option Time) = w at hat
  have hdl : dl k = AbstractLog.nextDeadlineAt lpcall crypto lcodec lst
      ltr k := by
    simp only [dl, AbstractLog.nextDeadlines, hat,
      Option.isSome_some, ↓reduceIte, Option.get!_some]
  simp only [Dafny.IMap.Mem]
  rw [hdl, hat]
  simp only [Option.isSome_some, Option.get!_some, true_and]
  unfold Time at *
  split_ifs with hc
  · obtain ⟨-, ha, hb⟩ := hc; simp only [AbstractLog.ValidAcquire]
        at *; unfold Time at *; exact ⟨ha, by omega⟩
  · exact ⟨by omega, by omega⟩

private theorem good_log_ctx_low_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (e : Nat)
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
    (h5 : (match qy with
      | some q =>
        let evt := EnumeratedNetwork.transitionEvent crypto tr.base
        ¬ ReplicatedLogServiceImplementation.stop q.second (stepTop codec evt q)
          (voting codec evt q) e = true
      | none => False)) :
    let ltr := lTr wf pcall0 cparams crypto codec st tr qy
    match ltr.base with
    | .local_ _ ctx _ => ¬ ctx.stop e = true ∧ ctx.low ≤ maxLow st
    | .global _ => False := by
  intro ltr
  have hG :=
      (good_log_is wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4).2.2
  obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp h2
  subst hqy
  have hML := (maxLow_is st).1
  have hHon := nodes_honest st
  cases tr with
  | mk base ext =>
  cases base with
  | global g => exact h1.elim
  | local_ dest a l =>
    have hsh :=
        (cCtx_shape2 wf crypto codec ⟨.local_ dest a l, ext⟩ q trivial).1
    have hlow := cCtx_low wf crypto codec ⟨.local_ dest a l, ext⟩ q trivial
    have hck := (query_low_win wf pcall0 crypto codec st dest _ q h3 h1).1
    simp only at hG h5 hsh
    simp only [ltr, hG]
    refine ⟨by rw [hsh]; exact h5, ?_⟩
    rw [hlow, hck]
    exact hML dest h1

private theorem good_log_step_ctx_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (e : Nat)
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
    (hco : CtxOk st (stepCtx (M := M) tr))
    (h5 : st.stable = true)
    (h6 : (match qy with
      | some q =>
        let evt := EnumeratedNetwork.transitionEvent crypto tr.base
        ¬ ReplicatedLogServiceImplementation.stop q.second (stepTop codec evt q)
          (voting codec evt q) e = true
      | none => False))
    (h7 : ∀ n : SeqNum, n ≥ maxLow st →
        (n, e) ∉ st.extra.first.first.unstable) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let lpcall := pcall0.first.first (logCodec codec)
    let ltr := lTr wf pcall0 cparams crypto codec st tr qy
    let lst := lSt st
    (match ltr.base, tr.base with
     | .local_ d _ _, .local_ d' _ _ => d = d'
     | _, _ => False) ∧
    lst.extra = st.extra.first.first ∧ lst.stable = st.stable ∧
        lst.time = st.time ∧
    lst.delay = st.delay ∧
    (match ltr.base with
     | .local_ _ ctx _ => ¬ ctx.stop e = true ∧ ctx.low ≤ maxLow st
     | .global _ => False) ∧
    st'.extra.first.first.unstable = AbstractLog.nextUnstable lpcall lst ltr ∧
    st'.extra.first.first.sent = AbstractLog.nextSent lpcall lst ltr ∧
    st'.extra.first.first.deadlines =
      AbstractLog.nextDeadlines lpcall crypto (logCodec codec) lst ltr := by
  dsimp only
  have hG := good_log_is wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  obtain ⟨hext, hcs, hltr⟩ := hG
  have hcs := hcs hco
  have hlow := good_log_ctx_low_aux wf pcall0 cparams crypto codec st tr qy
      e h1 h2 h3 h4 h6
  dsimp only at hlow hext hcs
  have hloc : match (lTr wf pcall0 cparams crypto codec st tr qy).base with
      | .local_ _ _ _ => True | .global _ => False := by
    revert hlow; cases (lTr wf pcall0 cparams crypto codec st tr qy).base with
    | global g => exact id
    | local_ d c l => exact fun _ => trivial
  have hF := log_extra_fields_aux _ crypto (logCodec codec) _ _ ⟨hloc, hcs⟩
  refine ⟨?_, rfl, rfl, rfl, rfl, hlow, ?_, ?_, ?_⟩
  · obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp h2
    subst hqy
    cases tr with
    | mk base ext =>
    cases base with
    | global g => exact h1.elim
    | local_ dest a l =>
      simp only at hltr
      simp only [hltr]
  · rw [hext]; exact hF.1
  · rw [hext]; exact hF.2.1
  · rw [hext]; exact hF.2.2

private theorem good_log_step_at_u_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (e : Nat)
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
    (hco : CtxOk st (stepCtx (M := M) tr))
    (h5 : st.stable = true)
    (h6 : (match qy with
      | some q =>
        let evt := EnumeratedNetwork.transitionEvent crypto tr.base
        ¬ ReplicatedLogServiceImplementation.stop q.second (stepTop codec evt q)
          (voting codec evt q) e = true
      | none => False))
    (h7 : ∀ n : SeqNum, n ≥ maxLow st →
        (n, e) ∉ st.extra.first.first.unstable) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let _L := st.extra.first.first
    let L' := st'.extra.first.first
    (∀ n : SeqNum, n ≥ maxLow st → (n, e) ∉ L'.unstable) := by
  intro st' L L'
  obtain ⟨hd, hx, hs, -, -, hctx, hU, -, -⟩ :=
    good_log_step_ctx_aux wf pcall0 cparams crypto codec st tr qy e h1
      h2 h3 h4 hco h5 h6 h7
  intro n hn
  rw [hU]
  apply log_unstable_kept_aux
  · revert hctx; cases (lTr wf pcall0 cparams crypto codec st tr qy).base with
    | global g => exact id
    | local_ d c l => exact fun _ => trivial
  · refine ⟨by rw [hx]; exact h7 n hn, ?_, ?_, Or.inl (by rw [hs]; exact h5)⟩
    · revert hctx; cases (lTr wf pcall0 cparams crypto codec st tr qy).base with
      | global g => exact id
      | local_ d c l => exact fun h => h.1
    · revert hctx; cases (lTr wf pcall0 cparams crypto codec st tr qy).base with
      | global g => exact id
      | local_ d c l =>
         exact fun h => by unfold SeqNum at *; omega

private theorem good_log_step_at_o_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (e : Nat)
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
    (hco : CtxOk st (stepCtx (M := M) tr))
    (h5 : st.stable = true)
    (h6 : (match qy with
      | some q =>
        let evt := EnumeratedNetwork.transitionEvent crypto tr.base
        ¬ ReplicatedLogServiceImplementation.stop q.second (stepTop codec evt q)
          (voting codec evt q) e = true
      | none => False))
    (h7 : ∀ n : SeqNum, n ≥ maxLow st →
        (n, e) ∉ st.extra.first.first.unstable) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let L := st.extra.first.first
    let L' := st'.extra.first.first
    (∀ n : SeqNum,
      n ≥ maxLow st ∧ Dafny.IMap.Mem L.sent (n, e) ∧
        Dafny.IMap.Mem L.deadlines (n, e) ∧ ¬ AllDone st' n →
      Dafny.IMap.Mem L'.deadlines (n, e) ∧
        (L'.deadlines (n, e)).get! ≤ (L.deadlines (n, e)).get! ∧
      (st.time ≤ (L.deadlines (n, e)).get! + 1 → st.time ≤
          (L'.deadlines (n, e)).get! + 1)) := by
  intro st' L L'
  obtain ⟨hdest, hx, hst, htime, hdelay, hctx, hU, hS, hD⟩ :=
    good_log_step_ctx_aux wf pcall0 cparams crypto codec st tr qy e h1
      h2 h3 h4 hco h5 h6 h7
  have hUa :=
      good_log_step_at_u_aux wf pcall0 cparams crypto codec st tr qy e h1
      h2 h3 h4 hco h5 h6 h7
  rintro n ⟨hn, hs, hd, hnd⟩
  have hnac := fun h =>
    hnd ((good_all_committed wf pcall0 cparams crypto codec st tr qy n h1 h2 h3
    h4).mp h)
  have hnu :
      (n, e) ∉ AbstractLog.nextUnstable (pcall0.first.first (logCodec codec))
      (lSt st) (lTr wf pcall0 cparams crypto codec st tr qy) := by
    rw [← hU]; exact hUa n hn
  have hk := log_dl_old_aux (pcall0.first.first (logCodec codec)) crypto
    (logCodec codec) (lSt st)
    (lTr wf pcall0 cparams crypto codec st tr qy) (n, e) (by
      revert hctx; cases (lTr wf pcall0 cparams crypto codec st tr qy).base with
      | global g => exact id
      | local_ d c l => exact fun h => by unfold SeqNum at *; omega)
    hnu hnac ⟨by rw [hx]; exact hs, by rw [hx]; exact hd⟩
  rw [hD]
  try simp only [htime] at hk
  try simp only [hx] at hk
  exact hk

private theorem good_log_step_at_n_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (e : Nat)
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
    (hco : CtxOk st (stepCtx (M := M) tr))
    (h5 : st.stable = true)
    (h6 : (match qy with
      | some q =>
        let evt := EnumeratedNetwork.transitionEvent crypto tr.base
        ¬ ReplicatedLogServiceImplementation.stop q.second (stepTop codec evt q)
          (voting codec evt q) e = true
      | none => False))
    (h7 : ∀ n : SeqNum, n ≥ maxLow st →
        (n, e) ∉ st.extra.first.first.unstable) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let L := st.extra.first.first
    let L' := st'.extra.first.first
    (∀ n : SeqNum,
      n ≥ maxLow st ∧ Dafny.IMap.Mem L'.sent (n, e) ∧
        ¬ Dafny.IMap.Mem L.sent (n, e) ∧ ¬ AllDone st' n →
      Dafny.IMap.Mem L'.deadlines (n, e) ∧
        st.time ≤ (L'.deadlines (n, e)).get! + 1 ∧
      (L'.deadlines (n, e)).get! ≤ st.time + 5 * st.delay + 6) := by
  intro st' L L'
  obtain ⟨hdest, hx, hst, htime, hdelay, hctx, hU, hS, hD⟩ :=
    good_log_step_ctx_aux wf pcall0 cparams crypto codec st tr qy e h1
      h2 h3 h4 hco h5 h6 h7
  have hUa :=
      good_log_step_at_u_aux wf pcall0 cparams crypto codec st tr qy e h1
      h2 h3 h4 hco h5 h6 h7
  rintro n ⟨hn, hs', hs, hnd⟩
  have hnac := fun h =>
    hnd ((good_all_committed wf pcall0 cparams crypto codec st tr qy n h1 h2 h3
    h4).mp h)
  have hnu :
      (n, e) ∉ AbstractLog.nextUnstable (pcall0.first.first (logCodec codec))
      (lSt st) (lTr wf pcall0 cparams crypto codec st tr qy) := by
    rw [← hU]; exact hUa n hn
  have hk := log_dl_new_aux (pcall0.first.first (logCodec codec)) crypto
    (logCodec codec) (lSt st)
    (lTr wf pcall0 cparams crypto codec st tr qy) (n, e) (by
      revert hctx; cases (lTr wf pcall0 cparams crypto codec st tr qy).base with
      | global g => exact id
      | local_ d c l => exact fun h => by unfold SeqNum at *; omega)
    hnu hnac
        ⟨by rw [← hS]; exact hs', by rw [hx]; exact hs, by rw [hst]; exact h5⟩
  rw [hD]
  try simp only [htime] at hk
  try simp only [hdelay] at hk
  exact hk

theorem good_log_step_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (e : Nat)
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
    (hco : CtxOk st (stepCtx (M := M) tr))
    (h5 : st.stable = true)
    (h6 : (match qy with
      | some q =>
        let evt := EnumeratedNetwork.transitionEvent crypto tr.base
        ¬ ReplicatedLogServiceImplementation.stop q.second (stepTop codec evt q)
          (voting codec evt q) e = true
      | none => False))
    (h7 : ∀ n : SeqNum, n ≥ maxLow st →
        (n, e) ∉ st.extra.first.first.unstable) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let L := st.extra.first.first
    let L' := st'.extra.first.first
    (∀ n : SeqNum, n ≥ maxLow st → (n, e) ∉ L'.unstable) ∧
    (∀ n : SeqNum,
      n ≥ maxLow st ∧ Dafny.IMap.Mem L.sent (n, e) ∧
        Dafny.IMap.Mem L.deadlines (n, e) ∧ ¬ AllDone st' n →
      Dafny.IMap.Mem L'.deadlines (n, e) ∧
        (L'.deadlines (n, e)).get! ≤ (L.deadlines (n, e)).get! ∧
      (st.time ≤ (L.deadlines (n, e)).get! + 1 → st.time ≤
          (L'.deadlines (n, e)).get! + 1)) ∧
    (∀ n : SeqNum,
      n ≥ maxLow st ∧ Dafny.IMap.Mem L'.sent (n, e) ∧
        ¬ Dafny.IMap.Mem L.sent (n, e) ∧ ¬ AllDone st' n →
      Dafny.IMap.Mem L'.deadlines (n, e) ∧
        st.time ≤ (L'.deadlines (n, e)).get! + 1 ∧
      (L'.deadlines (n, e)).get! ≤ st.time + 5 * st.delay + 6) :=
  ⟨good_log_step_at_u_aux wf pcall0 cparams crypto codec st tr qy e h1 h2
    h3 h4 hco h5 h6 h7,
    good_log_step_at_o_aux wf pcall0 cparams crypto codec st tr qy e h1 h2
      h3 h4 hco h5 h6 h7,
    good_log_step_at_n_aux wf pcall0 cparams crypto codec st tr qy e h1 h2
      h3 h4 hco h5 h6 h7⟩

end ReplicatedLogServiceRestriction
