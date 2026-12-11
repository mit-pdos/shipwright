import Lib4.ReplicatedLogService.GoodLeaderFlight
import Lib4.ReplicatedLogService.GoodStepOther
import Lib4.ReplicatedLogService.WinGSCL

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep
open CoreKept

namespace ReplicatedLogServiceRestriction

theorem glk_good_exec_log {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (h : NodeID) (h1 : NodesOk wf st)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    (∀ m : Nat, st.nodes[h]!.get!.first.second.first.ledger.low ≤ m ∧
      m < st.nodes[h]!.get!.first.second.first.ledger.exec →
      m ∈ st.nodes[h]!.get!.first.second.first.ledger.log) ∧
    st.nodes[h]!.get!.first.second.first.ledger.low ≤
      st.nodes[h]!.get!.first.second.first.ledger.exec := by
  have hx := (h1 h h2).1
  obtain ⟨-, -, -, hle, hlog, -⟩ := hx
  exact ⟨fun m hm => hlog m hm, hle⟩

theorem good_l_key0_old {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
      src) ∈ st.nodes[gLeader st]!.get!.first.second.second.inflight)
    (h4 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      let key0 :=
        (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
          src)
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      st'.nodes[at_]!.isSome = true ∧
      key0 ∈ st'.nodes[l]!.get!.first.second.second.inflight ∧
      st'.nodes[l]!.get!.first.second.second.inflight.get! key0 =
        st.nodes[l]!.get!.first.second.second.inflight.get! key0 ∧
      (∀ n, n ∈ st.nodes[l]!.get!.first.second.second.proposed ∧
        n ≥ st'.nodes[l]!.get!.first.second.first.ledger.low →
        n ∈ st'.nodes[l]!.get!.first.second.second.proposed))
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    Key0Clause st' src at_ (gLeader st) := by
  intro st'
  have hP2 := p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1
  have hNAR := good_not_all_rec wf pcall0 cparams crypto codec st tr qy
      src at_ cnt h1 h2.2 h3
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hsrc : src < issuers st :=
    p1_src_lt wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1.1
  have hCG := h1.2.1.2.2.2.2.2.2.1
  simp only [CGStages, h2.2, hC, ↓reduceIte] at hCG
  obtain ⟨-, ⟨-, -, hF3⟩, -⟩ := hCG
  obtain ⟨hxs, hxe, hcov, -⟩ := hF3 h3
  dsimp only at hP2 hNAR h4
  obtain ⟨hlen, hsome, -, -, -, hinv', -, -, hexp, -, hgrow⟩ := hP2
  obtain ⟨-, hLs, -, hkin, hkeq, hprop⟩ := h4
  have hL' : gLeader st < st'.nodes.length ∧
      st'.nodes[gLeader st]!.isSome = true := ⟨hlen ▸ hL.1, hLs⟩
  have hEL := glk_good_exec_log wf st' (gLeader st) (glf_inv hinv').1 hL'
  obtain ⟨-, hHS, hlow, -, -, -, -, hcnt⟩ := hgrow _ hL
  unfold Key0Clause
  dsimp only
  rw [hexp]
  intro _
  rw [hkeq]
  have hcov' : ∀ m : SeqNum, m ≤
      st.nodes[gLeader st]!.get!.first.second.second.inflight.get!
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
          src) →
      RecordedSomewhere st' m ∨
        m ∈ st'.nodes[gLeader st]!.get!.first.second.second.proposed := by
    intro m hm
    rcases hcov m hm with ⟨h, hh1, hh2, hh3⟩ | hp
    · exact Or.inl ⟨h, hlen ▸ hh1, (hsome h hh1).trans hh2,
          ((hgrow h ⟨hh1, hh2⟩).2.1 m hh3)⟩
    · by_cases hlo : m ≥ st'.nodes[gLeader st]!.get!.first.second.first.ledger.low
      · exact Or.inr (hprop m ⟨hp, hlo⟩)
      · exact Or.inl ⟨gLeader st, hL'.1, hL'.2, Or.inr (Nat.lt_of_not_le hlo)⟩
  refine ⟨le_trans hxs (hcnt src hsrc), ?_, hcov', hNAR⟩
  apply Nat.le_of_not_lt
  intro hlt
  obtain ⟨m, hm, hnr⟩ := hNAR
  apply hnr
  refine ⟨gLeader st, hL'.1, hL'.2, ?_⟩
  by_cases hlo : m < st'.nodes[gLeader st]!.get!.first.second.first.ledger.low
  · exact Or.inr hlo
  · exact Or.inl (hEL.1 m ⟨Nat.le_of_not_lt hlo, lt_of_le_of_lt hm hlt⟩)

theorem good_exec_log {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (h : NodeID) (h1 : NodesOk wf st)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    (∀ m : Nat, st.nodes[h]!.get!.first.second.first.ledger.low ≤ m ∧
      m < st.nodes[h]!.get!.first.second.first.ledger.exec →
      m ∈ st.nodes[h]!.get!.first.second.first.ledger.log) ∧
    st.nodes[h]!.get!.first.second.first.ledger.low ≤
      st.nodes[h]!.get!.first.second.first.ledger.exec :=
  glk_good_exec_log wf st h h1 h2

theorem glk_kept (xs : Finset SeqNum) (lo lo' n : SeqNum)
    (h : n ∈ xs) (h2 : n ≥ lo') : n ∈ keptAbove xs lo lo' := by
  unfold keptAbove
  split_ifs
  · exact Finset.mem_filter.2 ⟨h, h2⟩
  · exact h

theorem glk_fresh_not_dropped {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (evt : Event) (q : Query)
    (ctx : ReplicatedLogServiceAPI.Context)
    (h : (stepFresh wf codec evt q ctx).length > 0) (n : SeqNum)
    (hs : ReplicatedLogServiceImplementation.slotOf codec evt = some n) :
    (LogImplementation.proposalAt (stepRepro codec evt q) n).isSome =
      false := by
  unfold stepFresh at h
  dsimp only at h
  simp only [hs, Option.isSome_some, Option.get!_some, Bool.true_and] at h
  by_contra hc
  simp only [Bool.not_eq_false] at hc
  simp [hc] at h

theorem good_l_key0_new {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (i : Nat)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h4 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      let key0 :=
        (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
          src)
      match qy with
      | some q =>
        let marks := (cCtx wf crypto codec tr q).first.second.proposed
        st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
        st'.nodes[at_]!.isSome = true ∧
        key0 ∈ st'.nodes[l]!.get!.first.second.second.inflight ∧
        i < marks.length ∧
        marks[i]! =
            (st'.nodes[l]!.get!.first.second.second.inflight.get! key0, some key0) ∧
        ExecutionLedger.expected st'.nodes[at_]!.get!.first.second.first.ledger src =
          ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src
      | none => False)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    Key0Clause st' src at_ (gLeader st) := by
  intro st'
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hP2 := p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1
  have hPre :=
      good_l_props_pre wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hOm :=
      glf_good_l_stepOm (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hPool :=
      good_l_pool wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hsrc : src < issuers st :=
    p1_src_lt wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1.1
  have hinv := h1.1.1.1
  have hCG := h1.2.1.2.2.2.2.2.2.1
  simp only [CGStages, h2.2, hC, ↓reduceIte] at hCG
  obtain ⟨hSent, -, hWF⟩ := hCG
  have hVote := h1.2.1.2.2.2.1
  have hStat := h1.2.1.1.2.2
  have hEL := glk_good_exec_log wf st (gLeader st) (glf_inv hinv).1 hL
  have hmE : st.nodes[gLeader st]!.get!.first.second.second.epoch = maxEpoch st :=
    le_antisymm ((maxEpoch_is st _ hL).1 _ hL) (Nat.le_of_not_lt h2.2)
  dsimp only at hP2
  obtain ⟨hlen, hsome, -, -, -, hinv', -, -, hexp, -, hgrow⟩ := hP2
  obtain ⟨-, hHSg, -, -, -, -, -, -⟩ := hgrow _ hL
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hd : d = gLeader st := h2.1
  subst hd
  have hqyp := hQ.2
  dsimp only at hqyp h4 hPre hOm hPool h3
  obtain ⟨hlen', hLs, hss, hkin, hi, hmi, hexp'⟩ := h4
  set key0 : CoreAPI.Key :=
    (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src)
    with hkey0
  set ns := st'.nodes[gLeader st]!.get!.first.second.second.inflight.get! key0 with hns
  have hA := good_l_new_flight_a (hC := hC) wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩
    (some q) src at_ cnt ns key0 i h1 h2 h3 ⟨hi, hmi⟩
  have hCx := good_l_new_flight_c (hC := hC) wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩
    (some q) src at_ cnt ns key0 i h1 h2 h3 ⟨hi, hmi⟩
  dsimp only at hA hC
  obtain ⟨-, -, hfsl, -, -, -, -, hcnt, -, -, -, -, hge, hnp, hnlog, hnm,
      hcov, hlim⟩ := hA
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hCx
  obtain ⟨-, hLd, hOmEq, hlx, hOmLow, hLim⟩ := hOm
  obtain ⟨hAd, -⟩ := hPre
  obtain ⟨-, -, -, -, hlowge, hlowgt, -⟩ := hPool
  have hL' : gLeader st < st'.nodes.length ∧
      st'.nodes[gLeader st]!.isSome = true := ⟨hlen ▸ hL.1, hLs⟩
  have hEL' := glk_good_exec_log wf st' (gLeader st) (glf_inv hinv').1 hL'
  have hMS := mc_lead_shape wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) hL rfl hqyp hinv
  dsimp only at hMS
  obtain ⟨-, -, -, hNA, -⟩ := hMS
  have hnt := glf_evt_nt crypto (gLeader st) ctx l h3
  have hnt' :
      ¬ (match EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l) with
      | .timeout _ => True | _ => False) := by
    generalize EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l) =
        ev at hnt ⊢
    cases ev with
    | timeout t => exact absurd rfl (hnt t)
    | _ => simp
  obtain ⟨-, -, hprop⟩ := hNA ⟨hnt', hAd⟩
  have hms := markSlots_has _ i hi
  rw [hmi] at hms
  have hnslow : ns ≥ st'.nodes[gLeader st]!.get!.first.second.first.ledger.low := by
    by_cases hgt : st'.nodes[gLeader st]!.get!.first.second.first.ledger.low >
        st.nodes[gLeader st]!.get!.first.second.first.ledger.low
    · exact hlowgt hgt key0 hkin
    · exact le_trans (Nat.le_of_not_lt hgt) (le_trans hlx hge)
  have hkept :
      ∀ m, (m ∈ st.nodes[gLeader st]!.get!.first.second.second.proposed ∨ m ∈ markSlots
      ((cCtx wf crypto codec ⟨.local_ (gLeader st) ctx l, abs⟩
          q).first.second.proposed)) →
      m ≥ st'.nodes[gLeader st]!.get!.first.second.first.ledger.low →
        m ∈ st'.nodes[gLeader st]!.get!.first.second.second.proposed := by
    intro m hm hlo
    leaf_norm at hprop
    rw [hprop]
    exact glk_kept _ _ _ _ (Finset.mem_union.2 hm) hlo
  have hnsp := hkept ns (Or.inr hms) hnslow
  have hnslog : ¬ Dafny.IMap.Mem st.extra.first.first.log ns := by
    intro hm
    have hlo : ns ≥ st.nodes[gLeader st]!.get!.first.second.first.ledger.low :=
        le_trans hlx hge
    have hGD := good_decided wf pcall0 cparams crypto codec st (gLeader st) _ q
      ns hqyp hL hinv ⟨hVote, hStat⟩ hm hlo
    dsimp only at hGD
    rcases hGD with ⟨hm', -⟩ | ⟨-, hall⟩
    · exact hnp ((hSent ns hlo).1 hm')
    · exact hc3 (hall _ ⟨hc1, hc2, hc4⟩)
  have hnrec : ¬ RecordedSomewhere st' ns := fun h =>
    hnslog (good_rec_log wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) ns hL rfl hqyp hinv h)
  have hHSx : ∀ m, HasSlot st.nodes[gLeader st]!.get!.first.second.first.ledger m →
      RecordedSomewhere st' m := fun m h => ⟨gLeader st, hL'.1, hL'.2, hHSg m h⟩
  unfold Key0Clause
  dsimp only
  rw [hexp']
  intro _
  refine ⟨hcnt hsrc, ?_, ?_, ⟨ns, le_rfl, hnrec⟩⟩
  · apply Nat.le_of_not_lt
    intro hlt
    exact hnrec ⟨gLeader st, hL'.1, hL'.2, Or.inl (hEL'.1 ns ⟨hnslow, hlt⟩)⟩
  · intro m hm
    rcases Nat.lt_or_ge m ns with hlt | hge'
    swap
    · exact Or.inr (le_antisymm hm hge' ▸ hnsp)
    by_cases hx : m < st.nodes[gLeader st]!.get!.first.second.first.ledger.exec
    · apply Or.inl; apply hHSx
      by_cases hlo : m < st.nodes[gLeader st]!.get!.first.second.first.ledger.low
      · exact Or.inr hlo
      · exact Or.inl (hEL.1 m ⟨Nat.le_of_not_lt hlo, hx⟩)
    by_cases hlo' : m < st'.nodes[gLeader st]!.get!.first.second.first.ledger.low
    · exact Or.inl ⟨gLeader st, hL'.1, hL'.2, Or.inr hlo'⟩
    have hlo'' := Nat.le_of_not_lt hlo'
    by_cases hp : m ∈ st.nodes[gLeader st]!.get!.first.second.second.proposed
    · exact Or.inr (hkept m (Or.inl hp) hlo'')
    by_cases hlg : m ∈ st.nodes[gLeader st]!.get!.first.second.first.ledger.log
    · exact Or.inl (hHSx m (Or.inl hlg))
    have hoo :=
        ((hcov m ⟨Nat.le_of_not_lt hx, hlt⟩).resolve_left hp).resolve_left hlg
    obtain ⟨hoS, hoM⟩ := hoo
    rw [hOmEq] at hoS hoM
    have he : maxEpoch st > 0 := by
      rcases Nat.eq_zero_or_pos (maxEpoch st) with he | he
      · have hec := ((glf_inv hinv).2.1 _ hL).1 (hmE.trans he)
        leaf_norm at *; rw [hec, he] at hoM
        simp [stateMerge, AbstractEpochs.mergeOf, Dafny.Map.empty] at hoM
      · exact he
    have hRC := lead_repro_covers (hC := hC) wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx l, abs⟩
      (some q) src at_ cnt m h1 ⟨h2.1, h2.2, h3⟩ ⟨hWF, he⟩ ⟨hoS, hoM⟩
      ⟨Nat.le_of_not_lt hx, by rw [← hLim]; exact lt_trans hlt hlim⟩ ⟨hp, hlg⟩
    dsimp only at hRC
    have hRC' := hRC.2
    have hM :=
        cCtx_marks wf crypto codec ⟨.local_ (gLeader st) ctx l, abs⟩ q trivial
    have hPS := proposals_shape wf crypto codec
        ⟨.local_ (gLeader st) ctx l, abs⟩ q trivial
    dsimp only [stepCtx_local] at hM hPS
    rw [hM] at hi hmi hkept
    obtain ⟨r0, hr0, -, -⟩ := allMarks_key _ _ _ _ i hi (by rw [hmi]; rfl)
    obtain ⟨hfp, -⟩ := glf_reqat wf codec _ q ctx r0.1 r0.2 hr0
    have hsl : ReplicatedLogServiceImplementation.slotOf codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) ≠
          some m := by
      intro hs
      have := glk_fresh_not_dropped wf codec _ q ctx hfp m hs
      rw [proposalAt_slots _ _ hRC'] at this
      exact Bool.noConfusion this
    have hsp : m ∈ AbstractLog.slotsOf
        ((cCtx wf crypto codec ⟨.local_ (gLeader st) ctx l, abs⟩
        q).first.first.proposals ()) := by
      rw [hPS.2, slotsOf_cat]; exact Or.inl hRC'
    have hmk :=
        (good_markSlots_is _ (ReplicatedLogServiceImplementation.slotOf codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)))
      (stepReqat wf codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q ctx) m).2
        ⟨hsp, hsl⟩
    exact Or.inr (hkept m (Or.inr (by
      rw [good_markSlots_cat]; exact Finset.mem_union_left _ hmk)) hlo'')

theorem glk_good_l_sends_tv {M P1 P2 P4 Nonce : Type}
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
    (h5 : match tr.base with
      | .local_ _ _ l => (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    match tr.base with
    | .local_ dest _ _ =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let low := st.nodes[dest]!.get!.first.second.first.ledger.low
      ∀ n : SeqNum, n ≥ low ∧ Dafny.IMap.Mem st.extra.first.first.sent (n, e) →
        Dafny.IMap.Mem st'.extra.first.first.sent (n, e) ∧
        (st'.extra.first.first.sent (n, e)).get! =
          (st.extra.first.first.sent (n, e)).get!
    | .global _ => True := by
  have hlog := good_log_is wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  cases l with
  | timeout t =>
    simp only at h1 h3 hlog ⊢
    obtain ⟨hext, hcs, hltr⟩ := hlog
    have hlowC :=
        cCtx_low wf crypto codec ⟨.local_ dest ctx (.timeout t), abs⟩ q trivial
    have hlow := (query_low_win wf pcall0 crypto codec st _ _ q h3 h1).1
    intro n ⟨hn, hm⟩
    have hnr : ¬ AbstractLog.Retires (pcall0.first.first (logCodec codec))
        (lSt st).time
        (lTr wf pcall0 cparams crypto codec st
            ⟨.local_ dest ctx (.timeout t), abs⟩ (some q)) n := by
      rw [hltr]
      unfold AbstractLog.Retires
      rintro ⟨hlt, -⟩
      rw [hlowC, hlow] at hlt
      exact absurd hn (Nat.not_le_of_lt hlt)
    rw [hext]
    have hm' : ((lSt st).extra.sent (n, e)).isSome = true := hm
    simp only [AbstractLog.nextExtra]
    unfold AbstractLog.nextSent
    simp only [hm', hnr, true_and, not_false_eq_true, true_or, ↓reduceIte,
      Dafny.IMap.Mem,
      Option.isSome_some, Option.get!_some, false_and, not_false_eq_true]
    rfl
  | message _ _ _ _ => exact h5.elim
  | interrupt => exact h5.elim

theorem good_l_flight_timeout {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ ¬ GS5 st' src ∧
    CGFlight pcall0 codec st' src at_ := by
  intro st'
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hP2 := p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1
  have hCA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  have hNAR :=
      good_not_all_rec wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2.2
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hinv := h1.1.1.1
  have hCG := h1.2.1.2.2.2.2.2.2.1
  simp only [CGStages, h2.2, hC, ↓reduceIte] at hCG
  obtain ⟨-, ⟨hF1, hF2, hF3⟩, hWF⟩ := hCG
  have hmE : st.nodes[gLeader st]!.get!.first.second.second.epoch = maxEpoch st :=
    le_antisymm ((maxEpoch_is st _ hL).1 _ hL) (Nat.le_of_not_lt h2.2)
  dsimp only at hP2 hCA
  obtain ⟨hlen, hsome, -, -, -, -, -, -, hexp, -, hgrow⟩ := hP2
  obtain ⟨-, -, -, -, -, -, -, hME, hGL, -, hGB⟩ := hCA
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hd : d = gLeader st := h2.1
  subst hd
  have hqyp := hQ.2
  cases l with
  | message _ _ _ _ => exact h3.elim
  | interrupt => exact h3.elim
  | timeout t =>
  dsimp only at hqyp
  have hTK := timeout_keeps wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx (.timeout t), abs⟩ (gLeader st) ctx t q rfl hL
  dsimp only at hTK
  have hTP := And.intro hTK.2.1 (And.intro hTK.2.2.1 (And.intro hTK.2.2.2.2.1
    (And.intro hTK.2.2.2.2.2.1 (And.intro hTK.2.2.2.2.2.2 hTK.1))))
  obtain ⟨hTi, hTh, hTp, hTe, hTc, hTl⟩ := hTP
  have hL' : gLeader st < st'.nodes.length ∧
      st'.nodes[gLeader st]!.isSome = true :=
    ⟨hlen ▸ hL.1, (hsome _ hL.1).trans hL.2⟩
  have hTV := glk_good_l_sends_tv wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx (.timeout t), abs⟩ (some q) (maxEpoch st) hL rfl
      hqyp hinv trivial
  dsimp only at hTV
  have hSC := state_checks_step wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx (.timeout t), abs⟩ (some q) hL rfl hqyp hinv
  dsimp only at hSC
  refine ⟨hGB, ?_, ?_⟩
  · unfold GS5; rw [hGL, hME, hTe]; exact h2.2
  unfold CGFlight
  dsimp only
  leaf_norm at *; rw [hGL, hME, hexp, hTi, hTh, hTl, hTc, hTp]
  refine ⟨fun k hk => ?_, hF2, fun hk => ?_⟩
  · obtain ⟨hk1, hk2, hk3, hk4⟩ := hF1 k hk
    obtain ⟨hm', hv'⟩ := hTV _ ⟨hWF.2.2.2.1 k hk, hk2⟩
    refine ⟨hk1, hm', by
      obtain ⟨x, hx, hxm⟩ := hk3; exact ⟨x, hv'.trans hx, hxm⟩,
      fun ⟨he, hs⟩ => ?_⟩
    have hsm := (((glf_inv hinv).2.1 _ hL).2 (hmE ▸ he)).2
    rw [hmE] at hsm
    rw [hSC.2.1 _ _ hsm] at hs ⊢
    exact hk4 ⟨he, hs⟩
  · obtain ⟨hxs, hxe, hcov, -⟩ := hF3 hk
    refine ⟨hxs, hxe, fun m hm => ?_, hNAR hk⟩
    rcases hcov m hm with ⟨h, hh1, hh2, hh3⟩ | hp
    · exact Or.inl ⟨h, hlen ▸ hh1, (hsome h hh1).trans hh2,
          ((hgrow h ⟨hh1, hh2⟩).2.1 m hh3)⟩
    · exact Or.inr hp

theorem good_l_flight {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ ¬ GS5 st' src ∧
    CGFlight pcall0 codec st' src at_ := by
  intro st'
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hCA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  have hNS :=
      good_l_key_not_stale wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
  have hLS := good_l_sent wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hCA hLS
  obtain ⟨-, -, -, -, -, -, -, hME, hGL, -, -⟩ := hCA
  obtain ⟨hGB, hG5, -, -, -, -, -, hkeep⟩ := hLS
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hd : d = gLeader st := h2.1
  subst hd
  dsimp only at hNS
  obtain ⟨hlen, hLs, hss, hexp, -⟩ := hNS
  by_cases hto : ∃ t, l = .timeout t
  · obtain ⟨t, rfl⟩ := hto
    exact good_l_flight_timeout (hC := hC) wf pcall0 cparams crypto codec st _ (some q) src at_
        cnt h1 h2 trivial
  have h3 :
      match
      (⟨.local_ (gLeader st) ctx l, abs⟩ : Transition P1 P2 P4 Nonce).base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False := by
    cases l with
    | timeout t => exact absurd ⟨t, rfl⟩ hto
    | _ => simp
  have hE := good_l_flight_entries (hC := hC) wf pcall0 cparams crypto codec st _ (some q)
      src at_ cnt h1 h2 h3
  have hF :=
      good_l_front (hC := hC) wf pcall0 cparams crypto codec st _ (some q) src at_ cnt h1 h2 h3
  have hPool :=
      good_l_pool wf pcall0 cparams crypto codec st _ (some q) src at_ cnt h1 h2 h3
  dsimp only at hE hF hPool
  obtain ⟨-, -, -, -, -, -, -, -, -, hP10, -⟩ := hPool
  have hK : Key0Clause st' src at_ (gLeader st) := by
    have hK' :
        (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
        src) ∈ st'.nodes[gLeader st]!.get!.first.second.second.inflight →
          Key0Clause st' src at_ (gLeader st) := by
      intro hk
      rcases hP10 _ hk with ⟨hko, hkeq⟩ | ⟨i, -, hi, hmi⟩
      · exact good_l_key0_old (hC := hC) wf pcall0 cparams crypto codec st _ (some q)
          src at_ cnt h1 h2 hko ⟨hlen, hLs, hss, hk, hkeq, fun n hn => hkeep n hn⟩
      · exact good_l_key0_new (hC := hC) wf pcall0 cparams crypto codec st _ (some q)
          src at_ cnt i h1 h2 h3 ⟨hlen, hLs, hss, hk, hi, hmi, hexp⟩
    by_cases hk :
        (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
        src) ∈ st'.nodes[gLeader st]!.get!.first.second.second.inflight
    · exact hK' hk
    · unfold Key0Clause
      dsimp only
      rw [hexp]
      intro h; exact absurd h hk
  refine ⟨hGB, hG5, ?_⟩
  unfold CGFlight
  dsimp only
  rw [hGL, hME]
  exact ⟨hE.2.2, hF.2.2, hK⟩

theorem good_ahead_index (arr : List CoreAPI.Key)
    (key : CoreAPI.Key) (p : Nat)
    (h1 : p < arr.length) (h2 : ∀ l : Nat, l ≤ p → arr[l]! ≠ key) :
    arr[p]! ∈ aheadSet arr key := by
  induction arr generalizing p with
  | nil => simp at h1
  | cons x rest ih =>
    have hx :
        x ≠ key := by simpa only [List.getElem!_cons_zero] using h2 0
                       (Nat.zero_le _)
    simp only [aheadSet, hx, ↓reduceIte, Finset.mem_union, Finset.mem_singleton]
    cases p with
    | zero => left; simp only [List.getElem!_cons_zero]
    | succ p =>
      right
      have := ih p (by simp only [List.length_cons] at h1; omega)
        (fun l hl => by simpa only [List.getElem!_cons_succ] using h2
                         (l+1) (by omega))
      simpa only [List.getElem!_cons_succ] using this

theorem good_first_prop_at (node : AbstractCoreReq.Node)
    (e : CoreAPI.ExpectedQ) (key : CoreAPI.Key) (i j : Nat)
    (h1 : i ≤ j ∧ j < node.arrivals.length ∧ node.arrivals[j]! = key)
    (h2 : ∀ l : Nat, l < j → node.arrivals[l]! ≠ key)
    (h3 : key ∈ node.held ∧ key ∉ node.inflight ∧ key.2 = e key.1) :
    ((AbstractCoreReq.proposables node e i).head?).isSome = true ∧
    (((AbstractCoreReq.proposables node e i).head?).get!.2.2 = key ∨
      ((AbstractCoreReq.proposables node e i).head?).get!.2.2 ∈ aheadSet
        node.arrivals key) := by
  induction h : j - i generalizing i with
  | zero =>
    have hij : i = j := by omega
    subst hij
    rw [gl_first_prop_cons node e i (by omega), h1.2.2,
        ite_eq_left_of_eq_true _ _ (eq_true h3)]; simp
  | succ d ih =>
    rw [gl_first_prop_cons node e i (by omega)]
    split
    · simp only [Option.isSome_some, Option.get!_some, true_and]
      right
      exact good_ahead_index _ _ _ (by omega) (fun l hl => h2 l (by omega))
    · exact ih (i + 1) ⟨by omega, h1.2⟩ (by omega)

theorem gl_least_index (arr : List CoreAPI.Key)
    (key : CoreAPI.Key) (j : Nat) (h1 : j < arr.length ∧ arr[j]! = key) :
    ∃ j0 : Nat, j0 < arr.length ∧ arr[j0]! = key ∧ ∀ l : Nat, l < j0 →
      arr[l]! ≠ key := by
  have hex : ∃ j, j < arr.length ∧ arr[j]! = key := ⟨j, h1⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun l hl hk => ?_⟩
  exact Nat.find_min hex hl ⟨by have := (Nat.find_spec hex).1; omega, hk⟩

theorem good_first_prop_ahead (node : AbstractCoreReq.Node)
    (e : CoreAPI.ExpectedQ)
    (key : CoreAPI.Key) (h1 : key ∈ node.arrivals)
    (h2 : key ∈ node.held ∧ key ∉ node.inflight ∧ key.2 = e key.1) :
    ((AbstractCoreReq.proposables node e 0).head?).isSome = true ∧
    (((AbstractCoreReq.proposables node e 0).head?).get!.2.2 = key ∨
      ((AbstractCoreReq.proposables node e 0).head?).get!.2.2 ∈ aheadSet
        node.arrivals key) := by
  obtain ⟨j, hj, hjk⟩ := List.getElem_of_mem h1
  obtain ⟨j0, hj0, hk0, hl⟩ := gl_least_index node.arrivals key j
      ⟨hj, by rw [getElem!_pos node.arrivals j hj, hjk]⟩
  exact good_first_prop_at node e key 0 j0 ⟨Nat.zero_le _, hj0, hk0⟩ hl h2

theorem glk_fresh_at_most_fs {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src ∧
      (match tr.base with
       | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
       | .global _ => False))
    (hC : ¬ GSC pcall0 codec st src) :
    qy.isSome = true ∧
    match qy with
    | some q => stepFslot codec (EnumeratedNetwork.transitionEvent crypto tr.base) q ≤
        fsOf pcall0 codec st
    | none => True := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hOm :=
      glf_good_l_stepOm (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
      ⟨h2.1, h2.2.1⟩ h2.2.2
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hinv := h1.1.1.1
  have hmE : st.nodes[gLeader st]!.get!.first.second.second.epoch = maxEpoch st :=
    le_antisymm ((maxEpoch_is st _ hL).1 _ hL) (Nat.le_of_not_lt h2.2.1)
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  refine ⟨rfl, ?_⟩
  have hd : d = gLeader st := h2.1
  subst hd
  have hqyp := hQ.2
  dsimp only at hqyp hOm ⊢
  obtain ⟨-, -, hOmEq, hlx, hOmLow, -⟩ := hOm
  have hOmL :
      stepOm codec (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l))
      q = lMerge pcall0 codec st := hOmEq
  have hFS :=
    good_fresh_slot_w wf pcall0 cparams crypto codec st (gLeader st) _ q hqyp hL
    (fun h => le_trans (hOmLow h) hlx)
  dsimp only at hFS
  obtain ⟨-, -, -, -, -, hf5⟩ := hFS
  rw [hOmL] at hOmLow hf5
  unfold fsOf
  dsimp only
  have hbase : (if maxEpoch st > 0 ∧ (lMerge pcall0 codec st).isSome = true ∧
      (lMerge pcall0 codec st).get!.low >
        st.nodes[gLeader st]!.get!.first.second.first.ledger.exec
      then (lMerge pcall0 codec st).get!.low else
            st.nodes[gLeader st]!.get!.first.second.first.ledger.exec) =
      st.nodes[gLeader st]!.get!.first.second.first.ledger.exec := by
    apply ite_eq_right_iff.2
    rintro ⟨-, hs, hgt⟩
    exact absurd (le_trans (hOmLow hs) hlx) (Nat.not_le_of_lt hgt)
  rw [hbase]
  have hfuel :
      (taken pcall0 codec st).card + 1 > ((taken pcall0 codec st).filter
      (fun x =>
          x ≥ st.nodes[gLeader st]!.get!.first.second.first.ledger.exec)).card :=
    Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))
  have hNI1 := (freeFrom_range (taken pcall0 codec st)
    st.nodes[gLeader st]!.get!.first.second.first.ledger.exec
    ((taken pcall0 codec st).card + 1)).1
  have hNI2 := freeFrom_free (taken pcall0 codec st)
    st.nodes[gLeader st]!.get!.first.second.first.ledger.exec
    ((taken pcall0 codec st).card + 1) hfuel
  apply Nat.le_of_not_lt
  intro hlt
  generalize freeFrom (taken pcall0 codec st)
    st.nodes[gLeader st]!.get!.first.second.first.ledger.exec
    ((taken pcall0 codec st).card + 1) = fs at hNI1 hNI2 hlt
  apply hNI2
  unfold taken
  dsimp only
  simp only [Finset.mem_union, Dafny.Map.mem_keys]
  rcases hf5 _ ⟨hNI1, hlt⟩ with hp | hlg | ⟨hs, hm⟩
  · exact Or.inl (Or.inl hp)
  · exact Or.inl (Or.inr hlg)
  · right
    rcases Nat.eq_zero_or_pos (maxEpoch st) with he | he
    · have hec := ((glf_inv hinv).2.1 _ hL).1 (hmE.trans he)
      unfold lMerge at hm
      rw [hec, he] at hm
      simp [stateMerge, AbstractEpochs.mergeOf, Dafny.Map.empty] at hm
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨he, hs⟩), Dafny.Map.mem_keys];
          exact hm

theorem glk_marks_has (props : List LogAPI.Proposal) (addressed : Option SeqNum)
    (reqat : Option (SeqNum × CoreAPI.Key)) (j : Nat)
    (h1 : j < props.length ∧ addressed ≠ some (props[j]!).1) :
    ∃ i : Nat, 0 ≤ i ∧
      i < (ReplicatedLogServiceImplementation.marks props addressed
          reqat).length ∧
      (ReplicatedLogServiceImplementation.marks props addressed reqat)[i]! =
        ((props[j]!).1,
          if reqat.isSome = true ∧ reqat.get!.1 =
            (props[j]!).1 then some reqat.get!.2 else none) := by
  induction props generalizing j with
  | nil => simp at h1
  | cons p props ih =>
    rw [gl_marks_cons]
    cases j with
    | zero =>
      simp only [List.getElem!_cons_zero] at h1 ⊢
      have ha : ¬ some p.1 = addressed := fun h => h1.2 h.symm
      refine ⟨0, le_refl _, by simp [ha], ?_⟩
      simp only [ha, ↓reduceIte, List.singleton_append, List.getElem!_cons_zero,
        Bool.and_eq_true, beq_iff_eq]
    | succ j =>
      simp only [List.getElem!_cons_succ, List.length_cons] at h1 ⊢
      obtain ⟨i, -, hi, he⟩ := ih j ⟨by omega, h1.2⟩
      by_cases ha : some p.1 = addressed
      · simp only [ha, ↓reduceIte, List.nil_append]
        exact ⟨i, Nat.zero_le _, hi, he⟩
      · simp only [ha, ↓reduceIte, List.singleton_append]
        refine ⟨i + 1, Nat.zero_le _, by simp; omega, ?_⟩
        rw [List.getElem!_cons_succ]; exact he

theorem marks_has (props : List LogAPI.Proposal) (addressed : Option SeqNum)
    (reqat : Option (SeqNum × CoreAPI.Key)) (j : Nat)
    (h1 : j < props.length ∧ addressed ≠ some (props[j]!).1) :
    ∃ i : Nat, 0 ≤ i ∧
      i < (ReplicatedLogServiceImplementation.marks props addressed
          reqat).length ∧
      (ReplicatedLogServiceImplementation.marks props addressed reqat)[i]! =
        ((props[j]!).1,
          if reqat.isSome = true ∧
            reqat.get!.1 = (props[j]!).1 then some reqat.get!.2 else none) :=
  glk_marks_has props addressed reqat j h1

theorem fresh_at_most_fs {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src ∧
      (match tr.base with
       | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
       | .global _ => False))
    (hC : ¬ GSC pcall0 codec st src) :
    qy.isSome = true ∧
    match qy with
    | some q => stepFslot codec (EnumeratedNetwork.transitionEvent crypto tr.base) q ≤
        fsOf pcall0 codec st
    | none => True :=
  glk_fresh_at_most_fs (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2

theorem good_ca_pure (mn node2 ml : AbstractCoreReq.Node)
    (key0 : CoreAPI.Key)
    (k1 : Option CoreAPI.Key) (h1 : CAPoolOk mn node2 ml key0)
    (h2 : k1.isSome = true → k1.get! ∈ aheadSet mn.arrivals key0 ∧
      k1.get! ∉ mn.inflight ∧
      (k1.get! ∈ node2.held → k1.get! ∈ ml.inflight ∨ k1.get! ∉ ml.arrivals)) :
    countAhead ml.arrivals key0 ml.inflight ≤
      countAhead mn.arrivals key0 mn.inflight ∧ (k1.isSome = true →
      countAhead ml.arrivals key0 ml.inflight < countAhead mn.arrivals key0
        mn.inflight) := by
  obtain ⟨hnd1, hnd2, hs1, hs2, hinf, hheld, harr⟩ := h1
  rw [good_count_is _ _ _ hnd2, good_count_is _ _ _ hnd1]
  have hsub : aheadSet ml.arrivals key0 \ ml.inflight.keys ⊆
      aheadSet mn.arrivals key0 \ mn.inflight.keys := by
    intro x hx
    rw [Finset.mem_sdiff, Dafny.Map.mem_keys] at hx ⊢
    exact ⟨hs2 (hs1 hx.1), fun h => hx.2 (hinf x ⟨hx.1, h⟩)⟩
  refine ⟨Finset.card_le_card hsub, fun hk => ?_⟩
  obtain ⟨hA, hni, hh⟩ := h2 hk
  apply Finset.card_lt_card
  refine ⟨hsub, fun h => ?_⟩
  have hin : k1.get! ∈ aheadSet mn.arrivals key0 \ mn.inflight.keys := by
    rw [Finset.mem_sdiff, Dafny.Map.mem_keys]; exact ⟨hA, hni⟩
  have h' := h hin
  rw [Finset.mem_sdiff, Dafny.Map.mem_keys] at h'
  have hmlarr := (good_ahead_in _ _ _ h'.1).1
  have hn2arr := (good_ahead_in _ _ _ (hs1 h'.1)).1
  have hmnheld := harr _ (good_ahead_in _ _ _ hA).1
  by_cases hn2 : k1.get! ∈ node2.held
  · rcases hh hn2 with h3 | h3
    · exact h'.2 h3
    · exact h3 hmlarr
  · exact hheld _ ⟨hmnheld, hn2⟩ hn2arr

theorem good_arr_at {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID)
    (h1 : GoodInvar st)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    ArrOk (CoreView.mergeNode st.nodes[h]!.get!.first.second) ∧
      NoDupK st.nodes[h]!.get!.first.second.second.arrivals := by
  have := (h1.2.1 h h2).2.2.2
  exact ⟨this, this.2.2.1⟩

theorem stab_flight_stale {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (x : CoreAPI.Key)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False) ∧ ¬ GS5 st src)
    (h3 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let mn := st.nodes[gLeader st]!.get!.first.second
      st'.nodes.length = st.nodes.length ∧
        st'.nodes[gLeader st]!.isSome = true ∧
      x ∈ mn.inflight ∧ mn.inflight.get! x <
        st'.nodes[gLeader st]!.get!.first.second.first.ledger.low)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    x ∉ st'.nodes[gLeader st]!.get!.first.second.second.arrivals := by
  intro st'
  dsimp only at h3
  obtain ⟨hlen3, hsome3, hfl, hlt⟩ := h3
  obtain ⟨hlen, -, -, -, -, -, hinv', -⟩ :=
    good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  have hL' : gLeader st <
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
          st]!.isSome = true :=
    ⟨hlen3 ▸ h1.2.1.1.2.2.1, hsome3⟩
  have hle := (good_exec_log wf _ (gLeader st) hinv'.2.2.2.1 hL').2
  have hfe :=
    flight_exec_stale (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 x h2
    ⟨hlen3, hsome3, hfl, by unfold SeqNum at *; omega⟩
  intro harr
  have hA :=
      (good_arr_at _ (gLeader st) hinv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hL').1
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp harr
  have hh := hA.1 i hi
  have hgi : ∀ (l : List CoreAPI.Key) (i : Nat) (h : i < l.length),
      l[i]! = l[i] := by
    intro l i h; simp [getElem!_def, List.getElem?_eq_getElem h]
  leaf_norm at *; rw [hgi _ i hi, hix] at hh
  have hlv :=
      (liveInvar_at pcall0 codec _ (gLeader st) hinv'.2.2.2.2.2.2.2.2.2.2.1
      hL').2.1 x hh
  exact absurd hlv (Nat.not_le.mpr hfe.2)

theorem good_lca_pool {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src ∧ ¬ GS32 st src at_ ∧ GS1 st src at_)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (hC : ¬ GSC pcall0 codec st src) :
    match qy with
    | some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      let key0 : CoreAPI.Key :=
        (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
            src)
      let mn := st.nodes[l]!.get!.first.second
      let node2 := LeafStep.crNode2 (crSt st) (crTr wf crypto codec tr q) mn.second
      let marks := (cCtx wf crypto codec tr q).first.second.proposed
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      CAPoolOk mn.second node2 st'.nodes[l]!.get!.first.second.second key0 ∧
      key0 ∈ node2.held ∧
      (∀ i, 0 ≤ i ∧ i < marks.length ∧ (marks[i]!).2.isSome = true ∧
          (marks[i]!).2.get! ∈ node2.held ∧
            (marks[i]!).1 ≥ st'.nodes[l]!.get!.first.second.first.ledger.low →
        (marks[i]!).2.get! ∈ st'.nodes[l]!.get!.first.second.second.inflight ∨
          (marks[i]!).2.get! ∉ st'.nodes[l]!.get!.first.second.second.arrivals)
    | none => True := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hCA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  have h2' :
      (match tr.base with | .local_ dest _ _ =>
                             dest = gLeader st | .global _ => False) ∧
      ¬ GS5 st src := ⟨h2.1, h2.2.1⟩
  have hPool :=
      good_l_pool wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2' h3
  have hStab :=
      good_l_pool_stab (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2' h3
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hinv := h1.1.1.1
  have hA := good_arr_at st (gLeader st) (glf_inv hinv).2.2.2.2.2 hL
  have hheld :
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
      src) ∈ st.nodes[gLeader st]!.get!.first.second.second.held := by
    have := h2.2.2.1; simp only [GS32, not_or, not_not] at this; exact this.2
  have harr := hA.1.2.1 _ hheld
  have hgi : ∀ (l : List CoreAPI.Key) (i : Nat) (h : i < l.length),
      l[i]! = l[i] := by
    intro l i h; simp [getElem!_def, List.getElem?_eq_getElem h]
  have hah : ∀ x, x ∈ st.nodes[gLeader st]!.get!.first.second.second.arrivals →
      x ∈ st.nodes[gLeader st]!.get!.first.second.second.held := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
    have hh := hA.1.1 i hi
    leaf_norm at *; rw [hgi _ i hi, hix] at hh
    exact hh
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  dsimp only at hPool hStab hCA ⊢
  obtain ⟨hlen, hsome, -, -, -, -, hP7, hP8, -, -, -, -, -, hP14, -, -, -, -,
      -, -, -, hP22⟩ := hPool
  obtain ⟨-, -, hS1, hS2⟩ := hStab
  obtain ⟨-, -, -, -, -, -, hinv', -⟩ := hCA
  have hL' : gLeader st <
      (nextState wf pcall0 cparams crypto codec st tr (some q)).nodes.length ∧
      (nextState wf pcall0 cparams crypto codec st tr
        (some q)).nodes[gLeader st]!.isSome = true := ⟨hlen ▸ hL.1, hsome⟩
  have hA' := good_arr_at _ (gLeader st) (glf_inv hinv').2.2.2.2.2 hL'
  refine ⟨hlen, hsome, ⟨hA.2, hA'.2, hP7 harr, hP8, ?_, hP14, hah⟩,
      hP22 hheld, hS2⟩
  rintro x ⟨hxa, hxi⟩
  by_cases hlo : st.nodes[gLeader st]!.get!.first.second.second.inflight.get! x <
      (nextState wf pcall0 cparams crypto codec st tr (some q)).nodes[gLeader
          st]!.get!.first.second.first.ledger.low
  · have hst := stab_flight_stale (hC := hC) wf pcall0 cparams crypto codec st tr (some q)
      src at_ cnt h1 x h2' ⟨hlen, hsome, hxi, hlo⟩
    exact absurd (good_ahead_in _ _ _ hxa).1 hst
  · exact hS1 harr x ⟨hxa, hxi, Nat.le_of_not_lt hlo⟩

theorem good_l_reach {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : ¬ DeliversKey0At wf pcall0 cparams crypto codec st tr qy
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
          src) (gLeader st)) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ gn st' src ≤ gn st src := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  dsimp only
  have hCA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  dsimp only at hCA
  obtain ⟨-, -, htime, hdel, -, -, hinv', -, hgl, -, hGB⟩ := hCA
  refine ⟨hGB, ?_⟩
  have hctx := h1.1
  have hpos := held_pos_bs st (gLeader st) _
    (hctx.1.2.2.2.2.2.2.1 (gLeader st) hL).2
  have hH := hb_step (hcore := hcore) wf pcall0 cparams crypto codec st tr qy (gLeader st)
    hctx.1.2.1 hctx.1.2.2.1 hL hpos
  have hH' : (HbArmed st (gLeader st) →
        HbArmed (nextState wf pcall0 cparams crypto codec st tr qy) (gLeader st) ∧
        hbDl (nextState wf pcall0 cparams crypto codec st tr qy) (gLeader st) ≤
          hbDl st (gLeader st)) ∧
      (¬ HbArmed (nextState wf pcall0 cparams crypto codec st tr qy) (gLeader st) →
        ¬ HbArmed st (gLeader st) ∧
        dueBound (nextState wf pcall0 cparams crypto codec st tr qy) (gLeader st) ≤
          dueBound st (gLeader st)) := by
    rcases hH with h | h
    · exact absurd h h2
    · exact h
  have hT' := (r11_ih_time hinv').2.1
  have hdb := (dueBound_in st (gLeader st) ⟨r11_ih_good hctx.1.1, hctx.2.1⟩ hL).1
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
  simp only [gn, hgl, htime]
  unfold Time at *
  split_ifs <;> omega

theorem ts_step_l_msg {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (h : NodeID)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      (match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) ∧ period st > 0)
    (h3 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧ h ≠ gLeader st)
    (h4 : st.nodes[h]!.get!.first.second.first.ledger.low ≥ rb st)
    (h5 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      GBase st' src at_ ∧ gLeader st' = gLeader st ∧
           st'.nodes[gLeader st]!.get!.first.second.first.ledger.low =
           st.nodes[gLeader st]!.get!.first.second.first.ledger.low ∧
      RoundFactsSH wf pcall0 codec st' src at_)
    (h6 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let kv := (gLeader st, h, rb st)
      st'.nodes.length = st.nodes.length ∧ st'.nodes[h]!.isSome = true ∧
      st'.nodes[h]!.get!.first.second = st.nodes[h]!.get!.first.second ∧
      st'.time = st.time ∧ st'.delay = st.delay ∧
        st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
      (Dafny.IMap.Mem st.extra.first.second.first.ckreach kv →
          Dafny.IMap.Mem st'.extra.first.second.first.ckreach kv ∧
          (st'.extra.first.second.first.ckreach kv).get! ≤
          (st.extra.first.second.first.ckreach kv).get!) ∧
      (¬ Dafny.IMap.Mem st.extra.first.second.first.ckreach kv ∧
          Dafny.IMap.Mem st'.extra.first.second.first.ckreach kv →
          (st'.extra.first.second.first.ckreach kv).get! ≤ st.time + st.delay) ∧
      (fAsks st h ≠ ∅ → fAsks st' h ≠ ∅ ∧ gMin (fAsks st' h) ≤ gMin
          (fAsks st h))) :
    ts (nextState wf pcall0 cparams crypto codec st tr qy) src h ≤
        ts st src h := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨hdl, hnt, hP⟩ := h2
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hIH := hP2.1.1
  have hstab : st.stable = true := hP2.1.2.2.1
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hLOk : LOk st := gBase_lOk st src at_ hCG.1
  have hGI : GoodInvar st := (glf_inv hIH).2.2.2.2.2
  have hCF : ClocksFresh st := hP2.2.1
  have hTI : TimeInvar st := hIH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h5' := h5
  simp only at h5'
  obtain ⟨hB', hL', hlow', hRF'⟩ := h5'
  have h6' := h6
  simp only at h6'
  obtain ⟨hlen6, hhs6, hhc6, hT6, hD6, hpar6, hck1, hck2, hFA⟩ := h6'
  have hGI' := (glf_inv hRF'.1).2.2.2.2.2
  have hDB := dueBound_in st (gLeader st) ⟨hGI, hCF⟩ hLOk
  have hBN := good_bounds_n st src at_ ⟨hGI, hCG.1⟩ ⟨hCF, r11_ih_time hIH⟩
  have hCF' := (p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_
    hP2).2.2.2.1
  have hBN' := good_bounds_n _ src at_ ⟨hGI', hB'⟩ ⟨hCF', r11_ih_time hRF'.1⟩
  have hGP :
      gp (nextState wf pcall0 cparams crypto codec st tr qy) = gp st := by
    unfold gp; rw [hpar6, hD6]
  have hEL := (glk_good_exec_log wf st (gLeader st) (glf_inv hIH).1 hLOk).2
  have hLT := l_node_time st (gLeader st) hTI hLOk
  have hFr := step_frame wf pcall0 cparams crypto codec st tr qy
  obtain ⟨-, -, hlenF, hsomeF, -⟩ := hFr
  have hKeep : LAsks st →
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
        st]!.get!.first.second.first.ledger.exec =
        st.nodes[gLeader st]!.get!.first.second.first.ledger.exec →
      LAsks (nextState wf pcall0 cparams crypto codec st tr qy) :=
    fun ha he => lAsks_kept wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
      ⟨hdl, hnt, hLOk⟩ ha
      ⟨hL', hlenF, (hsomeF _ hLOk.1).trans hLOk.2, he, hlow'⟩
  have hNoAsk : ¬ LAsks st ∧
      ¬ LAsks (nextState wf pcall0 cparams crypto codec st tr qy) →
      gn (nextState wf pcall0 cparams crypto codec st tr qy) src ≤
        gn st src := by
    rintro ⟨hn, hn'⟩
    by_cases hdk : DeliversKey0At wf pcall0 cparams crypto codec st tr qy
        (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
            src) (gLeader st)
    · exfalso
      have hz : st.nodes[gLeader st]!.get!.first.second.second.held.size = 0 := by
        unfold LAsks at hn; simp only [not_or] at hn; leaf_norm at hn ⊢; omega
      have hH := good_l_holds wf pcall0 cparams crypto codec st tr qy src at_
          cnt h1 hdl hdk hz
      simp only at hH
      apply hn'
      unfold LAsks; rw [hL']; left
      rw [Dafny.Map.size_eq_card_keys]
      exact Finset.card_pos.2 ⟨_, by rw [Dafny.Map.mem_keys]; exact hH.2.2⟩
    · exact (good_l_reach wf pcall0 cparams crypto codec st tr qy
          src at_ cnt h1 hdk).2
  have hNV := nodeViews_at st (gLeader st) hLOk
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact hloc.elim
  | local_ dest ctx lt =>
  simp only at hloc hdl hnt
  subst hdl
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hS := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) ⟨hloc, rfl⟩
  have hTO := mTr_timeout_is wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) ⟨hloc, rfl⟩
  simp only at hS hTO
  generalize nextState wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) = st' at *
  generalize mTr wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) = mtr at *
  obtain ⟨mb, mab⟩ := mtr
  cases mb with
  | global _ => exact hS.2.2.2.elim
  | local_ mdest mctx mlt =>
  obtain ⟨⟨hX, hTm, hDm, hSm⟩, hLen, hAll, hmd, -, hCk, -, -, -, hCl, -, -,
      hNL, -, -⟩ := hS
  subst hmd
  have hmnt : ∀ t, mlt ≠ .timeout t := by
    rintro t rfl; apply hnt
    cases lt <;> first | trivial | exact (hTO.2.mp trivial).elim
  have hmnt' : (match
      (⟨.local_ (gLeader st) mctx mlt, mab⟩ : AbstractCore.Transition P2
      Nonce).base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) := by
    cases mlt with | timeout t =>
                      exact absurd rfl (hmnt t) | _ => exact fun h => h
  have hmloc : (match
      (⟨.local_ (gLeader st) mctx mlt, mab⟩ : AbstractCore.Transition P2
      Nonce).base with
      | .local_ _ _ _ => True | .global _ => False) := trivial
  have k3 := mcNode3_keeps (mSt st) ⟨.local_ (gLeader st) mctx mlt, mab⟩
      (CoreView.mergeNode st.nodes[(gLeader st)]!.get!.first.second) hmloc
  have k4 :=
    mcNode4_keeps (mpc pcall0 codec) crypto (mSt st)
    ⟨.local_ (gLeader st) mctx mlt, mab⟩
      (CoreView.mergeNode st.nodes[(gLeader st)]!.get!.first.second) hmloc
  have k5 := mc_next_keeps (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st) ⟨.local_ (gLeader st) mctx mlt, mab⟩
      (CoreView.mergeNode st.nodes[(gLeader st)]!.get!.first.second) hmnt'
  simp only at k3 k4 k5
  have hsent : st'.nodes[(gLeader st)]!.get!.first.second.second.sent =
      st.nodes[(gLeader st)]!.get!.first.second.second.sent := by
    merge_norm
    rw [hNL, k5.1, k4.2.1, k3.2.1]
  have hclk : st'.extra.first.second.second.clocks = st.extra.first.second.second.clocks := by
    rw [hCl]
    cases mlt with
    | timeout t => exact absurd rfl (hmnt t)
    | _ => rfl
  have hDBe : dueBound st' (gLeader st) = dueBound st (gLeader st) := by
    unfold dueBound; rw [hclk, hsent, hpar6, hD6]
  have hNS := mcl_step_no_stab (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st) ⟨.local_ (gLeader st) mctx mlt, mab⟩
      (CoreView.mergeNode st.nodes[(gLeader st)]!.get!.first.second) hmnt'
    (by rw [← hNL]; exact hlow')
  simp only at hNS
  have hexle : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤
      st'.nodes[gLeader st]!.get!.first.second.first.ledger.exec := by
    merge_norm
    rw [hNL, hNS.1]; exact hNS.2.2.1
  have hmL : (mSt st).nodes[gLeader st]! =
      some (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) := hNV.2.2.2.2.1
  have hmh : (mSt st).nodes[h]!.isSome = true := (hAll h h3.1).1.trans h3.2.1
  have hper : (mSt st).extra.params.period = period st := by rw [hX]; rfl
  have h11 : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec < rb st ∧
      rb st ≤ st'.nodes[gLeader st]!.get!.first.second.first.ledger.exec →
      Dafny.IMap.Mem st'.extra.first.second.first.ckreach (gLeader st, h, rb st) ∧
      (st'.extra.first.second.first.ckreach (gLeader st, h, rb st)).get! ≤
        st.time + st.delay := by
    rintro ⟨hb1, hb2⟩
    have hSV := mc_castAt_b (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st) ⟨.local_ (gLeader st) mctx mlt, mab⟩
        (CoreView.mergeNode st.nodes[(gLeader st)]!.get!.first.second) (gLeader st, h, rb st)
      ⟨hmnt', by rw [hLen]; exact hLOk.1, hmL⟩
        ⟨by rw [hper]; exact hP, by rw [hper]; exact hLT.2 hP⟩
      ⟨hEL, by rw [hper]; unfold rb rLo at hb1; exact hb1⟩
      ⟨rfl, by rw [hper]; rfl⟩ (by rw [← hNL]; exact hlow')
        (by rw [← hNL]; exact hb2)
    have hCK := (ck_kept (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ (gLeader st) mctx mlt, mab⟩ (gLeader st, h, rb st)
      ⟨by rw [hLen]; exact hLOk.1, by rw [hmL]; rfl⟩
        ⟨by rw [hLen]; exact h3.1, hmh⟩
      (fun hdv => h3.2.2
          (by simp only [AbstractCore.DeliversVote]
               at hdv; exact hdv.1.symm))).2.2
      ⟨by rw [hSm]; exact hstab, hSV⟩
    rw [← hCk, hTm, hDm] at hCK
    exact hCK
  have h12 : st'.nodes[gLeader st]!.get!.first.second.first.ledger.exec < rb st →
      nextAskA st' src ≤ nextAskA st src := by
    intro hb
    refine nextAskA_pure st st' src at_ ⟨hCG.1, hB', hL'⟩ ⟨hT6, hD6, hpar6⟩ hlow'
      ⟨hexle, hb⟩ hDBe
      hDB.1 hDB.2 ⟨hBN.1, by rw [← hGP, ← hT6]; exact hBN'.2⟩ ?_ hNoAsk
    rintro ⟨ha, hna⟩
    rcases Nat.lt_or_eq_of_le hexle with hlt | heq
    · exact hlt
    · exact absurd (hKeep ha heq.symm) hna
  exact askX_msg_pure st st' src at_ h ⟨hCG.1, hB', hL'⟩
    ⟨h3.1, h3.2.1, hlen6, hhs6⟩ hhc6
    ⟨hT6, hD6, hpar6⟩ hlow' hexle hDBe hDB.1 ⟨hck1, hck2⟩ hFA h11 h12

theorem ts_step_l {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (h : NodeID) (th : Nat)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False) ∧ period st > 0)
    (h3 : th ≥ rb st ∧ h ∈ cands st th)
    (h4 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      GBase st' src at_ ∧ gLeader st' = gLeader st ∧
      st'.nodes[gLeader st]!.get!.first.second.first.ledger.low =
        st.nodes[gLeader st]!.get!.first.second.first.ledger.low ∧
      RoundFactsSH wf pcall0 codec st' src at_) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true ∧
      ts st' src h ≤ ts st src h := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨hdl, hP⟩ := h2
  obtain ⟨hth, hh⟩ := h3
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hIH := hP2.1.1
  have hstab : st.stable = true := hP2.1.2.2.1
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hLOk : LOk st := gBase_lOk st src at_ hCG.1
  have hGI : GoodInvar st := (glf_inv hIH).2.2.2.2.2
  have hCF : ClocksFresh st := hP2.2.1
  have hTI : TimeInvar st := hIH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h4' := h4
  simp only at h4'
  obtain ⟨hB', hL', hlow', -⟩ := h4'
  have hLOk' := gBase_lOk _ src at_ hB'
  have hc := Finset.mem_filter.mp hh
  have hhr := Finset.mem_range.mp hc.1
  have hlowh : st.nodes[h]!.get!.first.second.first.ledger.low ≥ rb st :=
      le_trans hth hc.2.2
  have hhl : h ≠ gLeader st := by
    intro he; rw [he] at hlowh; unfold rb rLo at hlowh; gsh_omega
  have hDB := dueBound_in st (gLeader st) ⟨hGI, hCF⟩ hLOk
  have hNV := nodeViews_at st (gLeader st) hLOk
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact hloc.elim
  | local_ dest ctx lt =>
  simp only at hloc hdl
  subst hdl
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
  have hMsg := ts_step_l_msg wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) src at_ cnt h h1
  have hGR := fun hnd => good_l_reach wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lt, ab⟩ (some q) src at_ cnt h1 hnd
  simp only at hhk hS hTO hM hCB hGR
  refine ⟨by rw [hhk.1]; exact hhr, hhk.2.1, ?_⟩
  generalize hmtr :
    mTr wf pcall0 cparams crypto codec st ⟨.local_ (gLeader st) ctx lt, ab⟩
    (some q) = mtr at *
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
      some (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) := hNV.2.2.2.2.1
  have hmLs : (mSt st).nodes[gLeader st]!.isSome = true := by rw [hmL]; rfl
  have hmloc : gLeader st < (mSt st).nodes.length := by rw [hLen]; exact hLOk.1
  have hmh : (mSt st).nodes[h]!.isSome = true := (hAll h hhr).1.trans hc.2.1
  have hmhl : h < (mSt st).nodes.length := by rw [hLen]; exact hhr
  have hCKK := ck_kept (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    ⟨.local_ (gLeader st) mctx mlt, mab⟩ (gLeader st, h, rb st)
      ⟨hmloc, hmLs⟩ ⟨hmhl, hmh⟩
    (fun hdv => hhl
        (by simp only [AbstractCore.DeliversVote]
             at hdv; exact hdv.1.symm))
  simp only at hCKK
  rw [← hCk, hTm, hDm, hX] at hCKK
  have hfetch : ∀ s : Nat, s < st.nodes[h]!.get!.first.second.first.ledger.low ∧
      Dafny.IMap.Mem st.extra.first.second.first.fetchreach (gLeader st, h, s) →
      Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (gLeader st, h, s) ∧
      (st'.extra.first.second.first.fetchreach (gLeader st, h, s)).get! ≤
        (st.extra.first.second.first.fetchreach (gLeader st, h, s)).get! := by
    rintro s ⟨-, hm⟩
    have hFK := fetch_kept (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ (gLeader st) mctx mlt, mab⟩ (gLeader st, h, s)
        ⟨hmloc, hmLs⟩ ⟨hmhl, hmh⟩
      (by
        cases mlt with
        | message _ _ _ _ => exact fun hf => hhl hf.1.symm
        | _ => simp [EnumeratedNetwork.transitionEvent])
    simp only at hFK
    rw [← hFe, hX] at hFK
    exact hFK.1 hm
  have hck1 := hCKK.1
  have hck2 :
      ¬ Dafny.IMap.Mem st.extra.first.second.first.ckreach (gLeader st, h, rb st) ∧
      Dafny.IMap.Mem st'.extra.first.second.first.ckreach (gLeader st, h, rb st) →
      (st'.extra.first.second.first.ckreach (gLeader st, h, rb st)).get! ≤
        st.time + st.delay :=
    fun ⟨hn, hm⟩ => le_of_eq (hCKK.2.1 ⟨hm, hn⟩)
  have hRL : rLh st' h = rLh st h := by
    unfold rLh; rw [hhk.2.2.1, hL', hD', hM.1]
  have hlo : st'.nodes[h]!.get!.first.second.first.ledger.low ≥
      st.nodes[h]!.get!.first.second.first.ledger.low := by rw [hhk.2.2.1]
  cases mlt with
  | timeout mt =>
    cases lt with
    | timeout t =>
      have hGN := (hGR (fun hd => by simp [DeliversKey0At] at hd)).2
      have hTK :=
        mc_timeout_keeps (mpc pcall0 codec) crypto
        (coreCodec codec) (mSt st)
        ⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩
          (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) trivial
      have hLV :=
        mc_live_timeout (mpc pcall0 codec) crypto
        (coreCodec codec) (mSt st)
        ⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩
          (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) trivial
      simp only at hTK hLV
      have hled : st'.nodes[gLeader st]!.get!.first.second.first.ledger =
          st.nodes[gLeader st]!.get!.first.second.first.ledger := by
        merge_norm
        rw [hNL]; exact hTK.2.2.2.1
      have hheld : st'.nodes[gLeader st]!.get!.first.second.second.held =
          st.nodes[gLeader st]!.get!.first.second.second.held := by
        merge_norm
        rw [hNL]; exact hLV.1
      by_cases hTD : AbstractCore.TicksDue (mSt st)
          (⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩ :
              AbstractCore.Transition P2 Nonce)
          (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)
      ·
        refine ts_tick_pure st st' src at_ h ⟨hCG.1, hB', hL'⟩
          ⟨hhr, hc.2.1, hhk.1, hhk.2.1⟩ hled hheld
          ⟨hT', hD', hM.1⟩ hlo (le_of_eq hRL) hGN ⟨hck1, hck2⟩
            hfetch hDB.1 ?_ ?_
        · intro _ _ hx
          have hSn := snaps_at_rb st ⟨hTI, hLOk, hP⟩ hx
          have hSV :=
            mc_vote_due (mSt st) ⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩
            (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) (gLeader st, h, rb st)
              ⟨hmloc, hmL⟩ hTD
            ⟨rfl, hSn, by dsimp only; unfold rb rLo; (leaf_norm at *; gsh_omega), hx⟩
          exact hCKK.2.2 ⟨by rw [hSm]; exact hstab, hSV⟩
        · intro _ _
          rintro ⟨hx, hA⟩
          refine ⟨by gsh_omega, ?_⟩
          have hSF := mc_fetch_due (mpc pcall0 codec)
            crypto (mSt st) ⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩
              (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)
            (gLeader st, h, st.nodes[gLeader st]!.get!.first.second.first.ledger.exec)
              ⟨hmloc, hmL⟩ hTD
            (by
              unfold LAsks at hA
              rcases hA with hA | hA
              · exact Or.inr hA
              · exact Or.inl (hCB.2.1 hA))
            ⟨rfl, hCB.1.symm⟩
          have hFK :=
            fetch_kept (mpc pcall0 codec) crypto
            (coreCodec codec) (mSt st)
            ⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩
            (gLeader st, h, st.nodes[gLeader st]!.get!.first.second.first.ledger.exec)
              ⟨hmloc, hmLs⟩ ⟨hmhl, hmh⟩
            (by simp [EnumeratedNetwork.transitionEvent])
          simp only at hFK
          rw [← hFe, hTm, hDm] at hFK
          exact hFK.2.2 ⟨by rw [hSm]; exact hstab, hSF⟩
      ·
        refine ts_mono_pure st st' src at_ h ⟨hCG.1, hB', hL'⟩
          ⟨hhr, hc.2.1, hhk.1, hhk.2.1⟩ hled hheld
          ⟨hT', hD', hM.1⟩ hlo (le_of_eq hRL) ?_ hGN ⟨hck1, hck2⟩ hfetch hDB.1
        intro hA
        have hcl : AbstractCore.Clocked
            (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) ∨
            (mctx.behind = true ∧ CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second ≠
                AbstractCore.initNode) := by
          rcases hA with hx | hA
          · have hSn := snaps_at_rb st ⟨hTI, hLOk, hP⟩ hx
            refine Or.inl (Or.inr ?_)
            rw [Dafny.Map.size_eq_card_keys]
            exact Finset.card_pos.2 ⟨_, by rw [Dafny.Map.mem_keys]; exact hSn⟩
          · unfold LAsks at hA
            rcases hA with hA | hA
            · exact Or.inl (Or.inl hA)
            · refine Or.inr ⟨hCB.2.1 hA, fun he => ?_⟩
              merge_norm at hA
              rw [he] at hA
              simp [AbstractCore.initNode, ExecutionLedger.init] at hA
        have hNT :=
          dueBound_no_tick (mpc pcall0 codec) crypto
          (coreCodec codec) (mSt st)
          ⟨.local_ (gLeader st) mctx (.timeout mt), mab⟩
            (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) trivial hcl hTD
        simp only at hNT
        unfold dueBound
        rw [show st'.nodes[gLeader st]!.get!.first.second.second.sent =
          (CoreView.mergeNode st'.nodes[gLeader st]!.get!.first.second).sent from rfl, hNL,
          hCl, hM.1, hD', ← hDm]
        leaf_norm at hNT ⊢
        exact hNT.2
    | _ => exact (hTO.2.mp trivial).elim
  | _ =>
    have hFA := fAsks_mono st st' h ⟨hLOk, hLOk', hL'⟩
        ⟨hhr, hc.2.1, hhk.1, hhk.2.1⟩ hT' hlo hfetch
    cases lt with
    | timeout t => exact (hTO.2.mpr trivial).elim
    | _ =>
      exact hMsg ⟨rfl, fun hf => hf, hP⟩ ⟨hhr, hc.2.1, hhl⟩ hlowh h4
        ⟨hhk.1, hhk.2.1, hhk.2.2.1, hT', hD', hM.1, hck1, hck2, hFA⟩

theorem tsh_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (th : Nat)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : period st > 0 ∧ th ≥ rb st ∧ cands st th ≠ ∅)
    (h3 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      GBase st' src at_ ∧ gLeader st' = gLeader st ∧
           st'.nodes[gLeader st]!.get!.first.second.first.ledger.low =
           st.nodes[gLeader st]!.get!.first.second.first.ledger.low ∧
      RoundFactsSH wf pcall0 codec st' src at_) :
    tsh (nextState wf pcall0 cparams crypto codec st tr qy) src th ≤
      tsh st src th := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨hP, hth, hCn⟩ := h2
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hLOk : LOk st := gBase_lOk st src at_ hCG.1
  have h3' := h3
  simp only at h3'
  obtain ⟨hB', hL', hlow', hRF'⟩ := h3'
  have hLOk' := gBase_lOk _ src at_ hB'
  have hRB : rb st > rLo st := by unfold rb; gsh_omega
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact hloc.elim
  | local_ dest ctx lt =>
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  simp only at hloc hQ
  have hFr := step_frame wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ (some q)
  have hSL :=
      step_low_grows (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩
      (some q) ⟨hloc, rfl⟩
  simp only [false_and, ↓reduceIte] at hFr hSL
  have hall : ∀ h, h ∈ cands st th →
      h ∈ cands
        (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx lt, ab⟩ (some q)) th ∧
      (ts (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩
        (some q)) src h ≤ ts st src h ∨
        (AnsAny (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx lt, ab⟩ (some q)) th ∧ max2 (ans
            (nextState wf pcall0 cparams crypto codec st
            ⟨.local_ dest ctx lt, ab⟩ (some q)) th + 1)
            (nextState wf pcall0 cparams crypto codec st
                ⟨.local_ dest ctx lt, ab⟩ (some q)).time ≤
            ts st src h)) := by
    intro h hh
    have hc := Finset.mem_filter.mp hh
    have hhr := Finset.mem_range.mp hc.1
    have hmem : h ∈ cands
        (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩
        (some q)) th := by
      apply Finset.mem_filter.mpr
      by_cases hd : h = dest
      · subst hd
        refine ⟨Finset.mem_range.mpr (by rw [hSL.1]; exact hhr), hSL.2.1, ?_⟩
        have := hc.2.2; have := hSL.2.2; gsh_omega
      · have hk := mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx lt, ab⟩ (some q) h ⟨hloc, rfl⟩ ⟨hhr, hc.2.1, hd⟩
        simp only at hk
        refine ⟨Finset.mem_range.mpr (by rw [hk.1]; exact hhr), hk.2.1, ?_⟩
        rw [hk.2.2.1]; exact hc.2.2
    refine ⟨hmem, ?_⟩
    by_cases hdl : dest = gLeader st
    · exact Or.inl
        (ts_step_l wf pcall0 cparams crypto codec st _ (some q) src at_ cnt h th h1
        ⟨hdl, hP⟩ ⟨hth, hh⟩ h3).2.2
    · by_cases hd : h = dest
      · subst hd
        have :=
            ts_step_h wf pcall0 cparams crypto codec st _ (some q) src at_ cnt th h1
            hdl ⟨hth, hh, hP⟩ hRF'
        simp only at this
        exact this.2.2
      · exact Or.inl (ts_step_other wf pcall0 cparams crypto codec st _ (some q)
          src at_ cnt h h1 hdl ⟨hhr, hc.2.1, hd⟩).2.2
  have hS :=
      mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩
      (some q) ⟨hloc, rfl⟩
  have hLSD : ∀ x, x > st.nodes[dest]!.get!.first.second.first.ledger.low ∧
      DeliversStable (mpc pcall0 codec) crypto (mSt st)
        (mTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩
            (some q)) (dest, x) →
      (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩
          (some q)).nodes[dest]!.get!.first.second.first.ledger.low ≥ x :=
    fun x hx =>
      (l_stable_delivery (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ (some q) x ⟨hloc, rfl⟩ hQ.2 hx
        ⟨h1.1.1.2.2.2.2.2.2.2.2.2.2.2.1,
          h1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1⟩).2.2
  simp only at hS
  generalize nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx lt, ab⟩ (some q) = st' at *
  have h5 : AnsAny st th → AnsAny st' th ∧ ans st' th ≤ ans st th := by
    intro hA
    apply ans_mono st st' th ⟨hLOk, hLOk', hL'⟩ _ hA
    rintro x ⟨hx, hm⟩
    generalize mTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx lt, ab⟩
        (some q) = mtr at *
    obtain ⟨mb, mab⟩ := mtr
    cases mb with
    | global _ => exact hS.2.2.2.elim
    | local_ mdest mctx mlt =>
    obtain ⟨⟨hX, -, -, -⟩, hLen, hAll, hmd, -, -, -, -, hSt, -⟩ := hS
    subst hmd
    have hnd : ¬ DeliversStable (mpc pcall0 codec)
        crypto (mSt st) ⟨.local_ mdest mctx mlt, mab⟩ (gLeader st, x) := by
      intro hD
      have hdl : mdest = gLeader st := hD.1
      subst hdl
      have := hLSD x ⟨by unfold rLo at hRB; gsh_omega, hD⟩
      unfold rLo at hRB; gsh_omega
    have hK := (st_kept (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st) ⟨.local_ mdest mctx mlt, mab⟩ (gLeader st, x)
      ⟨by rw [hLen]; exact hloc.1, (hAll mdest hloc.1).1.trans hloc.2⟩
      ⟨by rw [hLen]; exact hLOk.1, (hAll _ hLOk.1).1.trans hLOk.2⟩ hnd).1
    rw [hX] at hK
    rw [hSt]
    exact hK hm
  exact tsh_combine st st' src at_ th ⟨hCG.1, hB', hL'⟩ hFr.2.2.2.2
    ⟨hCn, fun h hh => (hall h hh).1⟩ (fun h hh => (hall h hh).2) h5

theorem roundD_step_l {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False))
    (h3 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      maxEpoch st' = maxEpoch st ∧ GBase st' src at_ ∧
      gLeader st < st'.nodes.length ∧ st'.nodes[gLeader st]!.isSome = true ∧
      st'.nodes[gLeader st]!.get!.first.second.first.ledger.low = rLo st ∧
      (cands st (rb st) = ∅ ∧
          st'.nodes[gLeader st]!.get!.first.second.first.ledger.exec < rb st →
          ta st' src ≤ ta st src)) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    roundD pcall0 codec st' src ≤ roundD pcall0 codec st src := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  dsimp only at h3 ⊢
  obtain ⟨hme', hb', hLl, hLs, hlow', hTA⟩ := h3
  have h1' := h1
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1'
  have hQ :=
      (query_at_local wf pcall0 cparams crypto codec st tr qy hctx.1.2.1 hloc).1
  have hC :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx hcg hloc
  dsimp only at hC
  obtain ⟨hlen, hsome, htime, hdel, -, hfresh', hinv', -, hgl, -⟩ := hC
  obtain ⟨-, -, -, -, -, -, -, hpar, -, -, hmono⟩ :=
    p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ hctx
  have hp : period st > 0 := hctx.1.2.2.2.2.2.2.2.2.2.1
  have hagree : CastsAgreeR st := hctx.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hLOk : LOk st := gBase_lOk st src at_ hcg.1
  have hrf' : RoundFactsSH wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ :=
    ⟨hinv', hb', hfresh'⟩
  have hrf : RoundFactsSH wf pcall0 codec st src at_ := ⟨hctx.1.1, hcg.1, hcg.2.2.1⟩
  have hPS := params_same st (nextState wf pcall0 cparams crypto codec st tr qy)
      ⟨hpar, hdel⟩
  have hrlo :
      rLo (nextState wf pcall0 cparams crypto codec st tr qy) = rLo st := by
    unfold rLo; rw [hgl]; exact hlow'
  have hrb :
      rb (nextState wf pcall0 cparams crypto codec st tr qy) = rb st := by
    unfold rb; rw [hrlo, hPS.2.2.2.2.2.2.2]
  have hRB : rb st > rLo st := by unfold rb; exact Nat.lt_add_of_pos_right hp
  by_cases hC : cands st (rb st) = ∅
  · have hC' : cands (nextState wf pcall0 cparams crypto codec st tr qy)
        (rb st) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro h hh
      have hc := Finset.mem_filter.mp hh
      have hhr : h < st.nodes.length := hlen ▸ Finset.mem_range.mp hc.1
      have hs : st.nodes[h]!.isSome = true := (hsome h hhr).symm.trans hc.2.1
      by_cases hd : h = gLeader st
      · subst hd
        have := hc.2.2
        rw [hlow'] at this
        exact absurd this (Nat.not_le.mpr hRB)
      · obtain ⟨base, ab⟩ := tr
        cases base with
        | global g => exact hloc.elim
        | local_ dest ctx lt =>
        simp only at h2
        have hk := mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st
          ⟨.local_ dest ctx lt, ab⟩ qy h
          ⟨hloc, hQ⟩ ⟨hhr, hs, by rw [h2]; exact hd⟩
        simp only at hk
        have hin : h ∈ cands st (rb st) := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_range.mpr hhr, hs, ?_⟩
          have := hc.2.2
          rw [hk.2.2.1] at this
          exact this
        rw [hC] at hin
        exact absurd hin (Finset.notMem_empty h)
    have hRD : roundD pcall0 codec st src = trv pcall0 codec st src +
        tshmax st + 1 := by
      simp only [roundD, hC, ne_eq, not_true_eq_false, ↓reduceIte]
    have hRD' :
        roundD pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy)
        src =
        trv pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy)
          src +
          tshmax (nextState wf pcall0 cparams crypto codec st tr qy) + 1 := by
      simp only [roundD, hrb, hC', ne_eq, not_true_eq_false, ↓reduceIte]
    rw [hRD, hRD', hPS.2.2.1.2.1]
    have hTRV := trv_in wf pcall0 codec st src at_
        ⟨⟨hrf, hcg.2.2.2.2.2.1⟩, hcg.2.2.2.2.2.2.2.2, hagree, hp⟩ hC
    have hx := (hmono (gLeader st) hLOk).2.2.2.1
    have hle :
        trv pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy)
        src ≤ trv pcall0 codec st src := by
      unfold trv
      simp only [hgl, hrb]
      by_cases hx0 : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec < rb st
      · by_cases hx1 :
            (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
            st]!.get!.first.second.first.ledger.exec < rb st
        · simp only [hx1, hx0, ↓reduceIte]; rw [hPS.2.2.2.1]
          exact Nat.add_le_add_right (Nat.add_le_add_right (hTA ⟨hC, hx1⟩) _) _
        · simp only [hx1, hx0, ↓reduceIte]
          have hB := (trvb_in wf pcall0 codec _ src at_ hrf').1
          rw [htime, hPS.2.2.2.1] at hB
          have hA := (ta_in wf pcall0 codec st src at_ ⟨hrf, hcg.2.2.2.2.2.1⟩
              hTRV.1.2 hx0).1
          exact hB.trans (Nat.le_succ_of_le (Nat.add_le_add_right hA _))
      · have hx1 :
            ¬ (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
            st]!.get!.first.second.first.ledger.exec < rb st :=
          fun h => hx0 (lt_of_le_of_lt hx h)
        simp only [hx1, hx0, ↓reduceIte]
        exact trvb_step_l wf pcall0 cparams crypto codec st tr qy src at_ cnt
          ⟨h1, h2, vh_l_setup wf pcall0 cparams crypto codec st tr qy
            src at_ cnt h1 h2 hme' ⟨hLl, hLs, hlow'⟩ (Nat.not_lt.mp hx0)⟩
    exact Nat.add_le_add_right (Nat.add_le_add_right hle _) _
  · have hsub : cands st (rb st) ⊆ cands
        (nextState wf pcall0 cparams crypto codec st tr qy) (rb st) := by
      intro h hh
      have hc := Finset.mem_filter.mp hh
      have hhr := Finset.mem_range.mp hc.1
      have hm := (hmono h ⟨hhr, hc.2.1⟩).2.2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlen ▸ hhr),
        (hsome h hhr).trans hc.2.1, le_trans hc.2.2 hm⟩
    have hC' :
        cands (nextState wf pcall0 cparams crypto codec st tr qy) (rb st) ≠ ∅ :=
      fun he => hC (Finset.subset_empty.mp (he ▸ hsub))
    have hRD : roundD pcall0 codec st src = tsh st src (rb st) := by
      simp only [roundD, hC, ne_eq, not_false_eq_true, ↓reduceIte]
    have hRD' :
        roundD pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy)
        src = tsh (nextState wf pcall0 cparams crypto codec st tr qy)
          src (rb st) := by
      simp only [roundD, hrb, hC', ne_eq, not_false_eq_true, ↓reduceIte]
    rw [hRD, hRD']
    exact tsh_step wf pcall0 cparams crypto codec st tr qy src at_ cnt (rb st) h1
      ⟨hp, le_refl _, hC⟩ ⟨hb', hgl, hlow', hrf'⟩

private theorem tal_ledger {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : match tr.base with | .local_ dest _ _ => dest =
                              gLeader st | .global _ => False)
    (h3 : (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
      st]!.get!.first.second.first.ledger.low = rLo st) :
    (¬
      (match tr.base with | .local_ _ _ (.message _ _ _ _) =>
                           True | _ => False) →
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
        st]!.get!.first.second.first.ledger =
        st.nodes[gLeader st]!.get!.first.second.first.ledger) ∧
    ((match tr.base with | .local_ _ _ (.message _ _ _ _) =>
                          True | _ => False) →
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
        st]!.get!.first.second.first.ledger.exec < rb st →
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
        st]!.get!.first.second.first.ledger.exec ∉
        (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
            st]!.get!.first.second.first.ledger.log) := by
  have hctx := h1
  obtain ⟨hP2, hCG, hloc, -, -⟩ := hctx
  have hIH := hP2.1.1
  have hLOk : LOk st := gBase_lOk st src at_ hCG.1
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hP2.1.2.1 hloc
  have hp : period st > 0 := hP2.1.2.2.2.2.2.2.2.2.2.1
  have hTI : TimeInvar st := hIH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLT := l_node_time st (gLeader st) hTI hLOk
  have hNO : NodesOk wf st := hIH.2.2.2.1
  have hxlo : st.nodes[gLeader st]!.get!.first.second.first.ledger.low ≤
      st.nodes[gLeader st]!.get!.first.second.first.ledger.exec :=
    ((hNO (gLeader st)) hLOk).1.2.2.2.1
  refine ⟨fun hnm => ?_, fun hm => ?_⟩
  · refine (measure_kept wf pcall0 cparams crypto codec st tr qy src
      (gLeader st) cnt hIH hP2.1.2.1 hP2.1.2.2.1 hCG.2.2.1 hLOk ?_).2.2.2.2
    revert hnm h2
    cases tr.base with
    | global _ => intro _ h; exact h.elim
    | local_ dest ctx lt => cases lt <;> simp
  · obtain ⟨base, ab⟩ := tr
    cases base with
    | global g => exact hloc.elim
    | local_ dest ctx lt =>
    simp only at h2
    subst h2
    cases lt with
    | message a b msg sigs =>
      obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
      have hXC := xc_local (hcore := by core_step_ok) wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx (.message a b msg sigs), ab⟩ (some q) hloc rfl
      simp only at hXC
      have hL := (hXC.2 (gLeader st) hLOk).2
      simp only [true_and, EnumeratedNetwork.transitionEvent, not_false_eq_true,
          ↓reduceIte] at hL
      intro hlt
      rw [hL] at hlt h3 ⊢
      unfold stepLedger LeafStep.ledgerAfter at hlt h3 ⊢
      have hE := step_end wf (issuers st) (period st)
        st.nodes[gLeader st]!.get!.first.second.first.ledger
        (decision codec (.message msg (EnumeratedNetwork.signMessages crypto sigs b)) q ctx.checkRequest)
      have hS := step_stop wf (issuers st) (period st)
        st.nodes[gLeader st]!.get!.first.second.first.ledger
        (decision codec (.message msg (EnumeratedNetwork.signMessages crypto sigs b)) q ctx.checkRequest)
          true
      simp only at hE hS
      have h0 : stepLedger0 wf codec st (gLeader st)
          (.message msg (EnumeratedNetwork.signMessages crypto sigs b)) q ctx.checkRequest =
          (ExecutionLedger.step wf (issuers st) (period st)
            st.nodes[gLeader st]!.get!.first.second.first.ledger
            (decision codec (.message msg (EnumeratedNetwork.signMessages crypto sigs b))
                q ctx.checkRequest) true).1 := rfl
      rw [h0] at hlt h3 ⊢
      by_cases hs : LeafStep.Stabilizes (lpc pcall0 codec)
          st.extra.first.second.first.priv
          (ExecutionLedger.step wf (issuers st) (period st)
            st.nodes[gLeader st]!.get!.first.second.first.ledger
            (decision codec (.message msg (EnumeratedNetwork.signMessages crypto sigs b))
                q ctx.checkRequest) true).1.low
          (stepStable codec (.message msg (EnumeratedNetwork.signMessages crypto sigs b))
              q ctx.checkRequest)
      · exfalso
        rw [LeafStep.gd_ite_t _ _ hs, install_low_aux _ _ _ hs.2.1] at h3
        have := hs.2.1
        rw [hE.2.1, h3] at this
        exact lt_irrefl _ this
      rw [LeafStep.gd_ite_f _ _ hs] at hlt ⊢
      rcases hE.2.2 with h | h
      · exact h
      · exfalso
        have hr : (ExecutionLedger.record
            st.nodes[gLeader st]!.get!.first.second.first.ledger
            (decision codec (.message msg (EnumeratedNetwork.signMessages crypto sigs b))
                q ctx.checkRequest)).exec =
            st.nodes[gLeader st]!.get!.first.second.first.ledger.exec := by
          simp only [ExecutionLedger.record]; split <;> rfl
        have hB : ExecutionLedger.boundary
            st.nodes[gLeader st]!.get!.first.second.first.ledger.exec (period st)
            (ExecutionLedger.record
              st.nodes[gLeader st]!.get!.first.second.first.ledger
              (decision codec
                  (.message msg (EnumeratedNetwork.signMessages crypto sigs b))
                  q ctx.checkRequest)).log.size =
            rb st := by
          have hx1 : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec <
              rLo st + period st := lt_of_le_of_lt hS.2.1 hlt
          have hMA := mod_aligned (rLo st) (period st)
            st.nodes[gLeader st]!.get!.first.second.first.ledger.exec
            ⟨hp, hLT.2 hp, hxlo, hx1⟩
          simp only [ExecutionLedger.boundary, Nat.pos_iff_ne_zero.1
              hp, ↓reduceIte]
          exact hMA.2
        rw [hr, hB] at h
        exact absurd hlt (Nat.not_lt.mpr h)
    | _ => exact hm.elim

private theorem tal_key0_msg {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (k : CoreAPI.Key) (y : NodeID)
    (h : DeliversKey0At wf pcall0 cparams crypto codec st tr qy k y)
    (hd : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
      | .global _ => False)
    (hq : qy.isSome = true) :
    (match tr.base with | .local_ _ _ (.message _ _ _ _) => True | _ => False) ∧
    (ReplicatedLogServiceImplementation.slotOf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base)).isNone = true := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global _ => exact hd.elim
  | local_ d ctx l =>
  cases l with
  | timeout t => simp [DeliversKey0At] at h
  | interrupt => simp [DeliversKey0At] at h
  | message a b msg sigs =>
    obtain ⟨-, hmc⟩ := h
    replace hmc := isSelfFetch_mc codec msg _ hmc
    refine ⟨trivial, ?_⟩
    simp only [EnumeratedNetwork.transitionEvent]
    rw [slotOf_none_aux codec msg _ ?_]
    · rfl
    intro hl
    unfold IsLogMsg at hl
    unfold IsMCMsg at hmc
    revert hl hmc
    generalize codec.dec msg = u
    intro hl hmc
    rcases u with _ | u
    · exact hl
    · rcases u with (u | u) | u <;> simp_all

theorem ta_step_l {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False) ∧ ¬ GS5 st src)
    (h3 : CGWinFacts wf pcall0 codec st src at_ ∧ RVAOk pcall0 codec st)
    (h4 : cands st (rb st) = ∅)
    (h5 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      maxEpoch st' = maxEpoch st ∧ GBase st' src at_ ∧
      gLeader st < st'.nodes.length ∧ st'.nodes[gLeader st]!.isSome = true ∧
      st'.nodes[gLeader st]!.get!.first.second.first.ledger.low = rLo st ∧
      st'.nodes[gLeader st]!.get!.first.second.first.ledger.exec < rb st)
    (hC : ¬ GSC pcall0 codec st src) :
    ta (nextState wf pcall0 cparams crypto codec st tr qy) src ≤ ta st src := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨hdl, hn5⟩ := h2
  obtain ⟨hWF, hRVA⟩ := h3
  have h5' := h5
  dsimp only at h5'
  obtain ⟨hme', hb', hLl, hLs, hlow', hex'⟩ := h5'
  have h1' := h1
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1'
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hctx.1.2.1 hloc
  have hC :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx hcg hloc
  dsimp only at hC
  obtain ⟨hlen, hsome, htime, hdel, -, hfresh', hinv', hme, hgl, -, -, -, -,
    hwin', -, -, hdlk, hsk, -, -⟩ := hC
  obtain ⟨-, -, -, -, -, -, -, hpar, -, -, hmono⟩ :=
    p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ hctx
  have hp : period st > 0 := hctx.1.2.2.2.2.2.2.2.2.2.1
  have hpw : period st < st.extra.first.second.second.params.window :=
      hctx.1.2.2.2.2.2.2.2.2.2.2.1
  have hagree : CastsAgreeR st := hctx.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hb := hcg.1
  have hLOk : LOk st := gBase_lOk st src at_ hb
  have hLOk' : LOk (nextState wf pcall0 cparams crypto codec st tr qy) :=
      gBase_lOk _ src at_ hb'
  have hrf : RoundFactsSH wf pcall0 codec st src at_ := ⟨hctx.1.1, hb, hcg.2.2.1⟩
  have hTRV := trv_in wf pcall0 codec st src at_
      ⟨⟨hrf, hcg.2.2.2.2.2.1⟩, hcg.2.2.2.2.2.2.2.2, hagree, hp⟩ h4
  have hML : maxLow st ≤ rLo st := hTRV.1.2
  have hNO : NodesOk wf st := hctx.1.1.2.2.2.1
  have hNO' : NodesOk wf (nextState wf pcall0 cparams crypto codec st tr qy) :=
      hinv'.2.2.2.1
  have hxlo : st.nodes[gLeader st]!.get!.first.second.first.ledger.low ≤
      st.nodes[gLeader st]!.get!.first.second.first.ledger.exec :=
    ((hNO (gLeader st)) hLOk).1.2.2.2.1
  have hNOL' : ∀ n,
      n ∈ (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
      st]!.get!.first.first.done →
      n ∈ (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
        st]!.get!.first.second.first.ledger.log ∨
        n < (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
            st]!.get!.first.second.first.ledger.low :=
    ((hNO' (gLeader st)) ⟨hLl, hLs⟩).2
  have hPS := params_same st (nextState wf pcall0 cparams crypto codec st tr qy)
      ⟨hpar, hdel⟩
  have hrlo :
      rLo (nextState wf pcall0 cparams crypto codec st tr qy) = rLo st := by
    unfold rLo; rw [hgl]; exact hlow'
  have hrb :
      rb (nextState wf pcall0 cparams crypto codec st tr qy) = rb st := by
    unfold rb; rw [hrlo, hPS.2.2.2.2.2.2.2]
  have hRBW : rb st < win st := by unfold rb win; gsh_omega
  have hmL := hmono (gLeader st) hLOk
  have hx : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
          st]!.get!.first.second.first.ledger.exec :=
    hmL.2.2.2.1
  have hlogm : ∀ m, m ∈ st.nodes[gLeader st]!.get!.first.second.first.ledger.log →
      st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤ m →
      m ∈ (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
          st]!.get!.first.second.first.ledger.log :=
    fun m hm he => hmL.1 m ⟨hm, by rw [hlow']; exact le_trans hxlo he⟩
  have hlowk : ∀ h, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      (nextState wf pcall0 cparams crypto codec st tr
        qy).nodes[h]!.get!.first.second.first.ledger.low ≤
        st.nodes[h]!.get!.first.second.first.ledger.low := by
    rintro h ⟨hh, hs⟩
    by_cases hd : h = gLeader st
    · rw [hd, hlow']; exact le_refl _
    · obtain ⟨base, ab⟩ := tr
      cases base with
      | global g => exact hloc.elim
      | local_ dest ctx lt =>
      simp only at hdl
      have hk := mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st
        ⟨.local_ dest ctx lt, ab⟩ qy h
        ⟨hloc, hQ.1⟩ ⟨hh, hs, by rw [hdl]; exact hd⟩
      simp only at hk
      rw [hk.2.2.1]
  have hML' :
      maxLow (nextState wf pcall0 cparams crypto codec st tr qy) ≤ maxLow st :=
    maxLow_mono _ st hlen.symm (fun i hi => (hsome i (hlen ▸ hi)).symm)
      (fun h hh => hlowk h ⟨hlen ▸ hh.1, (hsome h (hlen ▸ hh.1)) ▸ hh.2⟩)
  have hnd : ∀ s,
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
      st]!.get!.first.second.first.ledger.exec ≤ s →
      s ∉ (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
          st]!.get!.first.second.first.ledger.log →
      ¬ AllDone (nextState wf pcall0 cparams crypto codec st tr qy) s := by
    intro s hex hlog hd
    have := hd (gLeader st) ⟨hLl, hLs⟩
    rcases hNOL' s this with h | h
    · exact hlog h
    · rw [hlow'] at h
      have : rLo st ≤ s := le_trans hxlo (le_trans hx hex)
      exact absurd this (Nat.not_le.mpr h)
  have hfs : ∀ s,
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
      st]!.get!.first.second.first.ledger.exec ≤ s →
      s ∉ (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
          st]!.get!.first.second.first.ledger.log →
      st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤ s ∧
        s ∉ st.nodes[gLeader st]!.get!.first.second.first.ledger.log ∧ maxLow st ≤ s ∧
        (Dafny.IMap.Mem st.extra.first.first.sent (s, maxEpoch st) →
          Dafny.IMap.Mem
            (nextState wf pcall0 cparams crypto codec st tr
              qy).extra.first.first.sent (s, maxEpoch st)) := by
    intro s hex hlog
    have hxs := le_trans hx hex
    have hms : maxLow st ≤ s := le_trans hML (le_trans hxlo hxs)
    exact ⟨hxs, fun hm => hlog (hlogm s hm hxs), hms, fun hm =>
        (hsk _ ⟨hm, hms⟩).1⟩
  have hAF :
      aFree (nextState wf pcall0 cparams crypto codec st tr qy) ≤ aFree st := by
    unfold aFree
    rw [hgl, hme, hrb]
    apply Finset.card_le_card
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
    obtain ⟨hsr, hex, hlog, hsn⟩ := hs
    obtain ⟨hxs, hl0, -, hsk'⟩ := hfs s hex hlog
    exact ⟨hsr, hxs, hl0, fun h => hsn (hsk' h)⟩
  have hADl : aDl (nextState wf pcall0 cparams crypto codec st tr qy) ≤
      max2 (aDl st) (tAg st src) := by
    apply aDl_le_pure st _ (tAg st src) ⟨hLOk, hLOk', hgl, hme⟩ ⟨hrb, htime⟩
    · dsimp only
      rintro s ⟨hex, -, hlog, -, hs⟩
      obtain ⟨hxs, hl0, hms, -⟩ := hfs s hex hlog
      obtain ⟨m1, m2, m3⟩ := hdlk s ⟨hms, hs, hnd s hex hlog⟩
      exact ⟨m1, m2, m3, hxs, hl0⟩
    · dsimp only
      rintro s ⟨hex, hsr, hlog, hs', hns, -⟩
      obtain ⟨hxs, hl0, hms, -⟩ := hfs s hex hlog
      have hpos : aFree st > 0 := by
        unfold aFree
        apply Finset.card_pos.mpr
        refine ⟨s, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨hsr, hxs, hl0, hns⟩
      have hg := tAg_lower st src at_ hb hpos
      have hGN : gn st src ≥ st.time := by
        have hite : ∀ raw t : Nat, t ≤ (if raw > t then raw else t) := by
          intro raw t; split <;> omega
        unfold gn; exact hite _ _
      have hw :=
          hwin' s ⟨by rw [hme]; exact hs', hnd s hex hlog, le_trans hML' hms⟩
      rw [hme, htime, hdel] at hw
      have hK : k5 st = 5 * st.delay + 7 := rfl
      unfold max2
      split <;> gsh_omega
  have hTAg : tAg (nextState wf pcall0 cparams crypto codec st tr qy) src ≤
      tAg st src := by
    apply tAg_le st _ src at_ ⟨hb, hb'⟩ ⟨hpar, hdel⟩ hAF
    dsimp only
    rw [hgl]
    intro hor
    by_cases hdk : DeliversKey0At wf pcall0 cparams crypto codec st tr qy
        (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
            src) (gLeader st)
    · exfalso
      obtain ⟨hmsg, hslot⟩ :=
          tal_key0_msg wf pcall0 cparams crypto codec st tr qy _ _ hdk hloc hQ.1
      have hL2 : match tr.base with
          | .local_ dest _ l => dest = gLeader st ∧ ¬ (match
                                 l with | .timeout _ => True | _ => False)
          | .global _ => False := by
        revert hdl hmsg
        cases tr.base with
        | global _ => intro h; exact h.elim
        | local_ d c l => cases l <;> simp
      have hst := hcg.2.2.2.2.2.2.1
      replace hst := cgStages_sf hst hn5
      have hfree : aFree (nextState wf pcall0 cparams crypto codec st tr qy) =
          0 := by
        unfold aFree
        rw [hgl, hme, hrb]
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro s hsr ⟨hex, hlog, hsn⟩
        have hsr' := Finset.mem_range.mp hsr
        obtain ⟨hxs, hl0, -, -⟩ := hfs s hex hlog
        have hns :
            ¬ Dafny.IMap.Mem st.extra.first.first.sent (s, maxEpoch st) :=
          fun h => hsn ((hfs s hex hlog).2.2.2 h)
        have hR := hRVA s ⟨hxs, hsr', hl0, hns⟩
        have hprop : s ∉ st.nodes[gLeader st]!.get!.first.second.second.proposed :=
          fun h => hns ((hst.1 s (le_trans hxlo hxs)).mpr h)
        have hMk :=
          lead_marks_merged wf pcall0 cparams crypto codec st tr qy src at_ cnt
          s h1 ⟨hL2, hn5⟩
          hslot ⟨hWF, hR.1⟩ hR.2 ⟨hxs, lt_trans hsr' hRBW⟩ ⟨hprop, hl0⟩
        obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
        exact hsn (lead_step_sends wf pcall0 cparams crypto codec st tr (some q)
          src at_ cnt s h1 ⟨hL2, hn5⟩ hMk (le_trans hxlo hxs))
      have hnl :=
          (tal_ledger wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 hdl
          hlow').2 hmsg hex'
      rcases hor with h | h
      · rw [hfree] at h; exact absurd h (lt_irrefl 0)
      · exact hnl h
    · refine ⟨?_, (good_l_reach wf pcall0 cparams crypto codec st tr qy
          src at_ cnt h1 hdk).2⟩
      rcases hor with h | h
      · exact Or.inl (lt_of_lt_of_le h hAF)
      · by_cases hmsg :
            (match tr.base with | .local_ _ _ (.message _ _ _ _) =>
                                   True | _ => False)
        · exact absurd h
            ((tal_ledger wf pcall0 cparams crypto codec st tr qy src at_ cnt
            h1 hdl hlow').2 hmsg hex')
        · right
          rw [← (tal_ledger wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
              hdl hlow').1 hmsg]
          exact h
  exact tal_pure st _ src at_ ⟨hb, hb'⟩ hADl hTAg

theorem roundD_step_other {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                             | .global _ => False)) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧
      roundD pcall0 codec st' src ≤ roundD pcall0 codec st src := by
  have hL := l_stage_other wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hL
  obtain ⟨⟨hb', -, hgl, -⟩, hlc, ⟨-, hrb, -⟩, -⟩ := hL
  have h1' := h1
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1'
  obtain ⟨hlen, hsome, -, hfresh', hdel, hinv', -, hpar, -, -, hmono⟩ :=
    p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ hctx
  have htime' :
      (nextState wf pcall0 cparams crypto codec st tr qy).time = st.time :=
    (good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx
        hcg hloc).2.2.1
  have hp : period st > 0 := hctx.1.2.2.2.2.2.2.2.2.2.1
  have hagree : CastsAgreeR st := hctx.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hrf' : RoundFactsSH wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ :=
      ⟨hinv', hb', hfresh'⟩
  have hrf : RoundFactsSH wf pcall0 codec st src at_ := ⟨hctx.1.1, hcg.1, hcg.2.2.1⟩
  have hPS := params_same st (nextState wf pcall0 cparams crypto codec st tr qy)
      ⟨hpar, hdel⟩
  have hsub : cands st (rb st) ⊆ cands
      (nextState wf pcall0 cparams crypto codec st tr qy) (rb st) := by
    intro h hh
    have hc := Finset.mem_filter.mp hh
    have hhr := Finset.mem_range.mp hc.1
    have hm := (hmono h ⟨hhr, hc.2.1⟩).2.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlen ▸ hhr),
      (hsome h hhr).trans hc.2.1, le_trans hc.2.2 hm⟩
  refine ⟨hb', ?_⟩
  by_cases hC : cands st (rb st) = ∅
  · have hTRV := trv_in wf pcall0 codec st src at_
        ⟨⟨hrf, hcg.2.2.2.2.2.1⟩, hcg.2.2.2.2.2.2.2.2, hagree, hp⟩ hC
    by_cases hC' :
        cands (nextState wf pcall0 cparams crypto codec st tr qy) (rb st) = ∅
    · have hRD : roundD pcall0 codec st src = trv pcall0 codec st src +
          tshmax st + 1 := by
        simp only [roundD, hC, ne_eq, not_true_eq_false, ↓reduceIte]
      have hRD' : roundD pcall0 codec
          (nextState wf pcall0 cparams crypto codec st tr qy) src =
          trv pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy)
          src + tshmax (nextState wf pcall0 cparams crypto codec st tr qy) +
          1 := by
        simp only [roundD, hrb, hC', ne_eq, not_true_eq_false, ↓reduceIte]
      rw [hRD, hRD', hPS.2.2.1.2.1]
      have hle :
          trv pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy)
          src ≤ trv pcall0 codec st src := by
        unfold trv
        simp only [hgl, hlc, hrb]
        split
        · rw [hPS.2.2.2.1]
          have := (ta_step_other wf pcall0 cparams crypto codec st tr qy src at_ cnt
              h1 h2 hTRV.1.2).2
          omega
        · exact (trvb_step_other wf pcall0 cparams crypto codec st tr qy src at_ cnt
              h1 ⟨h2, hp⟩ hC hC').2
      omega
    · have hRD : roundD pcall0 codec st src = trv pcall0 codec st src +
          tshmax st + 1 := by
        simp only [roundD, hC, ne_eq, not_true_eq_false, ↓reduceIte]
      have hRD' : roundD pcall0 codec
          (nextState wf pcall0 cparams crypto codec st tr qy) src =
          tsh (nextState wf pcall0 cparams crypto codec st tr qy)
          src (rb st) := by
        simp only [roundD, hrb, hC', ne_eq, not_false_eq_true, ↓reduceIte]
      have hts := (tsh_in wf pcall0 codec
          (nextState wf pcall0 cparams crypto codec st tr qy) src at_
          (rb st) hrf' hC').2
      rw [hRD, hRD']
      rw [htime', hPS.2.2.1.2.1] at hts
      exact hts.trans (Nat.le_succ_of_le (Nat.add_le_add_right hTRV.2 _))
  · have hC' : cands (nextState wf pcall0 cparams crypto codec st tr qy)
        (rb st) ≠ ∅ := fun he => hC (Finset.subset_empty.mp (he ▸ hsub))
    have hRD : roundD pcall0 codec st src = tsh st src (rb st) := by
      simp only [roundD, hC, ne_eq, not_false_eq_true, ↓reduceIte]
    have hRD' :
        roundD pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy)
        src = tsh (nextState wf pcall0 cparams crypto codec st tr qy)
        src (rb st) := by
      simp only [roundD, hrb, hC', ne_eq, not_false_eq_true, ↓reduceIte]
    rw [hRD, hRD']
    exact tsh_step wf pcall0 cparams crypto codec st tr qy src at_ cnt (rb st) h1
      ⟨hp, le_refl _, hC⟩ ⟨hb', hgl, by rw [hlc], hrf'⟩

theorem good_other {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                              | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧
    CGStages wf pcall0 codec st' src at_ ∧
    gdTotal wf pcall0 codec st' src at_ ≤ gdTotal wf pcall0 codec st src at_ := by
  have hL := l_stage_other wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hL
  obtain ⟨⟨hb', hlok', hgl, hme⟩, hlc, ⟨hrlo, hrb, hwin⟩, -, -, hft,
    hca, h5i,
    h1i, hr1⟩ := hL
  have hF :=
      good_other_frame wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hF
  obtain ⟨-, -, -, -, -, hexp, -, -, -, -, hslot⟩ := hF
  have h1' := h1
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1'
  have hC :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx hcg hloc
  dsimp only at hC
  obtain ⟨-, -, htime, hdel, -, hfresh', hinv', -⟩ := hC
  obtain ⟨-, -, -, -, -, -, -, hpar, -⟩ :=
      p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ hctx
  have hinv := hctx.1.1
  have hp : period st > 0 := hctx.1.2.2.2.2.2.2.2.2.2.1
  have hrf' : RoundFactsSH wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ :=
    ⟨hinv', hb', hfresh'⟩
  have hb := hcg.1
  have hCi := gsc_other_iff wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  refine ⟨hb', ?_, ?_⟩
  · by_cases h5 : GS5 st src
    · have h5' : GS5 (nextState wf pcall0 cparams crypto codec st tr qy) src :=
          h5i.2 h5
      simp only [CGStages, h5', ↓reduceIte]
      exact (good_other5 wf pcall0 cparams crypto codec st tr qy src at_
          cnt h1 h2 h5).1
    · have h5' :
          ¬ GS5 (nextState wf pcall0 cparams crypto codec st tr qy) src :=
        fun h => h5 (h5i.1 h)
      obtain ⟨-, hs, hf⟩ :=
          good_other_sent wf pcall0 cparams crypto codec st tr qy
          src at_ cnt h1 h2 h5
      by_cases hCs : GSC pcall0 codec st src
      ·
        simp only [CGStages, h5', hCi.2 hCs, ↓reduceIte]
        exact ⟨hs, hf,
            (good_other_c wf pcall0 cparams crypto codec st tr qy src at_
            cnt h1 h2 hCs).2⟩
      · have hCs' : ¬ GSC pcall0 codec
            (nextState wf pcall0 cparams crypto codec st tr qy) src :=
          fun h => hCs (hCi.1 h)
        simp only [CGStages, h5', hCs', ↓reduceIte]
        exact ⟨hs, hf,
            (cgWinFacts_other wf pcall0 cparams crypto codec st tr qy src at_
            cnt h1 h2 h5 hCs).2⟩
  · have hN := fun (_ : True) =>
        (good_other_n wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2).2
    have hRD := fun (_ : True) =>
        (roundD_step_other wf pcall0 cparams crypto codec st tr qy
        src at_ cnt h1 h2).2
    apply gdTotal_le wf pcall0 codec st _ src at_ ⟨hb, hb'⟩ ⟨hpar, hdel⟩ h5i hCi h1i
    · intro h5
      exact (good_other5 wf pcall0 cparams crypto codec st tr qy src at_
          cnt h1 h2 h5).2
    · intro hCs
      exact dC_step_other wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
          hCs
    · intro ⟨h5, _, h1s⟩
      exact d1_le pcall0 codec st _ src at_ ⟨hb, hb'⟩ ⟨hpar, hdel⟩ ⟨hr1 h5, hca⟩
        (by rw [(hft h5).2, hwin]) (hRD trivial) (hN trivial)
    · intro ⟨h5, hCs, h1s⟩
      exact (good_other0 wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
          h2 ⟨h5, h1s⟩ hCs).2

end ReplicatedLogServiceRestriction
