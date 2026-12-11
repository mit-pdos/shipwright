import Lib4.ReplicatedLogService.GoodGSC
import Framework.Linkaux.OkFrom

open Runtime (NodeID Time)
open ProtocolDefinitions (SeqNum Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

theorem good_bStar_g {P1 P2 P4 : Type} (st : State P1 P2 P4) : bStar st =
      (st.delay + 1) + gk st + bLate st := rfl

theorem good_common_frame {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
      st'.delay = st.delay ∧
    GoodInvar st' ∧
    gk st' = gk st ∧ gp st' = gp st ∧ gBud4 st' = gBud4 st ∧
      bStar st' = bStar st := by
  obtain ⟨hlen, hsome, -, -, hdelay, hinv', -, hpar, -⟩ :=
    p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1
  obtain ⟨⟨hb, hgk, hgp⟩, -, ⟨-, -, -, hg4⟩, -⟩ :=
      params_same st _ ⟨hpar, hdelay⟩
  exact ⟨hlen, hsome, hpar, hdelay, hinv'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hgk, hgp, hg4, hb⟩

theorem good_entry_basics {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) =
        maxEpoch st + 1) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let E := maxEpoch st + 1
    match tr.base, qy with
    | .local_ dest _ l, some q =>
      dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
      ¬ (match l with | .timeout _ => True | _ => False) ∧
      let a := stepAdopting codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
      a.isSome = true ∧ a.get!.1 = E ∧
      st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      st'.nodes[dest]!.get!.first.second.second.epoch = E ∧
          st'.nodes[dest]!.get!.first.second.second.ecert = a.get!.2 ∧
      st.nodes[dest]!.get!.first.second.second.epoch < E ∧
      (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
          st.nodes[i]!.isSome) ∧
      (∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome =
        true ∧ h ≠ dest →
        st'.nodes[h]!.get!.first.second = st.nodes[h]!.get!.first.second)
    | _, _ => False := by
  intro st' E
  have hInv : InvarHelper wf pcall0 codec st := h1.1.1
  have hQV := h1.1.2.1
  have hsame : ∀ s' : State P1 P2 P4, s'.nodes = st.nodes →
      maxEpoch s' = maxEpoch st := by
    intro s' hs
    simp only [maxEpoch]; rw [hs]; exact maxEpoch_same_nodes st s' _ hs
  cases tr with
  | mk base ext =>
  cases base with
  | global g =>
    exfalso
    have := hsame _ (child_step_global wf pcall0 cparams crypto codec st
        ⟨.global g, ext⟩ qy trivial).1
    omega
  | local_ l a lt =>
  by_cases hL : l < st.nodes.length ∧ st.nodes[l]!.isSome = true
  swap
  · exfalso
    have := hsame _ (byzantine_local wf pcall0 cparams crypto codec st
      ⟨.local_ l a lt, ext⟩ qy hL).2.2.2
    omega
  have hq := query_at_local wf pcall0 cparams crypto codec st
      ⟨.local_ l a lt, ext⟩ qy hQV hL
  cases qy with
  | none => simp at hq
  | some q =>
  have hqp :
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st l
      (EnumeratedNetwork.transitionEvent crypto (.local_ l a lt)) q := by
    have := hq.2; simp only at this; exact this
  have hv :=
      stepViewsL_at wf pcall0 cparams crypto codec st ⟨.local_ l a lt, ext⟩
      (some q) hL rfl
  simp only [StepViewsL] at hv
  obtain ⟨hlen, hsome, -, -, hothers⟩ := hv
  have hlead := mc_lead_shape wf pcall0 cparams crypto codec st
    ⟨.local_ l a lt, ext⟩ (some q) hL rfl (by simp only; exact hqp) hInv
  simp only at hlead ⊢
  obtain ⟨-, hsm, hto, hna, hsa⟩ := hlead
  have hle := (maxEpoch_is st l hL).1
  have hL' : l < st'.nodes.length ∧ st'.nodes[l]!.isSome = true :=
    ⟨hlen ▸ hL.1, (hsome l hL.1).trans hL.2⟩
  obtain ⟨h, hh, hhs, hhe⟩ := (maxEpoch_is st' l hL').2
  have hepl : st'.nodes[l]!.get!.first.second.second.epoch = E := by
    by_cases hhl : h = l
    · subst hhl; rw [hhe]; exact h2
    · exfalso
      have hhs0 : st.nodes[h]!.isSome = true :=
          (hsome h (hlen ▸ hh)).symm.trans hhs
      have h1' := congrArg (·.epoch) (hothers h ⟨hlen ▸ hh, hhl, hhs0⟩)
      have := hle h ⟨hlen ▸ hh, hhs0⟩
      simp only [st'] at *
      (leaf_norm at *; omega)
  have hlt : st.nodes[l]!.get!.first.second.second.epoch < E :=
      Nat.lt_succ_of_le (hle l hL)
  have hnt : ¬ (match EnumeratedNetwork.transitionEvent crypto (.local_ l a lt) with
      | .timeout _ => True | _ => False) := by
    intro ht
    have := (hto ht).1
    simp only [st'] at hepl hlt
    (leaf_norm at *; omega)
  have hsome' :
      (stepAdopting codec (EnumeratedNetwork.transitionEvent crypto (.local_ l a lt))
      q).isSome = true := by
    by_contra hn
    have := (hna ⟨hnt, by simpa using hn⟩).1
    simp only [st'] at hepl hlt
    (leaf_norm at *; omega)
  obtain ⟨hep, hec, -⟩ := hsa ⟨hnt, hsome'⟩
  refine ⟨hL.1, hL.2, ?_, hsome', ?_, hlen, hsm, hepl, hec, hlt, hsome,
    fun h hh => hothers h ⟨hh.1, hh.2.2, hh.2.1⟩⟩
  · cases lt with
    | timeout t => exact fun _ => hnt trivial
    | interrupt => simp
    | message c s m ps => simp
  · simp only [st'] at hepl; leaf_norm at *; omega

theorem good_entry_vote {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) =
        maxEpoch st + 1) :
    CGVote (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hb :=
      good_entry_basics wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  have hinv := h1.1.1
  have hgi : GoodInvar st := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hix := hinv.2.2.2.2.1
  have hvb := good_votes_below pcall0 codec st
      ⟨hix, hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · rcases qy <;> exact hb.elim
  rcases qy with _ | q
  · exact hb.elim
  simp only at hb
  obtain ⟨hl, hls, -, -, -, hlen, hsome', -, -, -, hsome, hoth⟩ := hb
  have hqv :
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st l
      (EnumeratedNetwork.transitionEvent crypto (.local_ l ctx lt)) q :=
    (query_at_local wf pcall0 cparams crypto codec st ⟨.local_ l ctx lt, abs⟩
      (some q) h1.1.2.1 ⟨hl, hls⟩).2
  have hsa := good_stop_above wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) ⟨hl, hls⟩ rfl hqv hinv
  have hep := ep_step wf pcall0 cparams crypto codec st ⟨.local_ l ctx lt, abs⟩
    (some q) ⟨hl, hls⟩ rfl hqv
  have hsv := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) ⟨hl, hls⟩ rfl
  simp only at hsa hep hsv
  obtain ⟨-, -, -, hnode, hmlen, -, -⟩ := hsv
  obtain ⟨-, -, hepo, hvoted', -⟩ := hep
  have hme := (maxEpoch_is st l ⟨hl, hls⟩).1
  intro h hh
  rw [h2]
  rw [hlen] at hh
  have hh' : h < st.nodes.length ∧ st.nodes[h]!.isSome = true :=
      ⟨hh.1, (hsome h hh.1) ▸ hh.2⟩
  have hgh := hgi.2.1 h hh'
  have hmeh := hme h hh'
  by_cases hhl : h = l
  · subst hhl
    refine ⟨?_, ?_⟩
    · merge_norm
      rw [hnode]
      have hgl := hgi.2.1 h ⟨hl, hls⟩
      apply good_mc_suspect _ crypto _ _ _ _ (maxEpoch st + 1) st.time 0
      · rcases hmb : (mTr wf pcall0 cparams crypto codec st
          ⟨.local_ h ctx lt, abs⟩ (some q)).base
          with g | ⟨_, _, _⟩
        · exfalso
          have := (stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st
            ⟨.local_ h ctx lt, abs⟩ (some q) ⟨hl, hls⟩ rfl).2.2.1
          simp only [hmb] at this
        · trivial
      · exact ⟨by (leaf_norm at *; omega), by (leaf_norm at *; omega), hgl.2.2.1⟩
      · exact ⟨hgl.1, Nat.le_succ _⟩
      · intro he; (leaf_norm at *; omega)
    · rw [hvoted']
      intro hv
      rcases (Set.mem_union _ _ _).mp hv with hv | hv
      · have := hvb h (maxEpoch st + 1) ⟨hl, hls, hv⟩; omega
      · split at hv
        next hvs =>
          have := hsa.1 hvs
          rw [Set.mem_singleton_iff] at hv
          omega
        · simp at hv
  · rw [hoth h ⟨hh'.1, hh'.2, hhl⟩, hepo h ⟨hh'.1, hh'.2, hhl⟩]
    refine ⟨by omega, fun hv => ?_⟩
    have := hvb h (maxEpoch st + 1) ⟨hh'.1, hh'.2, hv⟩
    omega

private theorem g_ent_honest_propose_dest {Private Nonce : Type}
    (pcall : AbstractLog.PrivateCall Private) (st : AbstractLog.State Private)
    (tr : AbstractLog.Transition Private Nonce) (n : SeqNum)
    (e : Nat) (d : NodeID) (c : LogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractLog.ExtraTransition Private) (htr : tr = ⟨.local_ d c l, a⟩)
    (h : AbstractLog.HonestProposeAt pcall st tr n e) :
    d = AbstractLog.leaderOf st e := by
  subst htr; exact h.2.1

private theorem g_ent_good_entry_no_e {P1 P2 P4 : Type}
    (st : State P1 P2 P4) (E : Nat)
    (h1 : GoodInvar st ∧ GoodStatic st E ∧ E = maxEpoch st + 1) :
    (AbstractLog.leaderOf (lSt st) E = ProtocolDefinitions.leader
      st.extra.first.second.second.params.leader0 st.nodes.length E ∧
      AbstractLog.LeaderHonest (lSt st) E) ∧ (∀ n : SeqNum, n ≥ maxLow st →
        (n, E) ∉ st.extra.first.first.unstable) ∧ (∀ n : SeqNum,
        ¬ Dafny.IMap.Mem st.extra.first.first.sent (n, E)) := by
  obtain ⟨hgi, hgs, hE⟩ := h1
  have hn := nodes_honest st
  have hlo : AbstractLog.leaderOf (lSt st) E =
      ProtocolDefinitions.leader st.extra.first.second.second.params.leader0
        st.nodes.length E := by
    simp only [AbstractLog.leaderOf, hn.1.1]
    exact congrArg (fun x => ProtocolDefinitions.leader x st.nodes.length E)
        hgi.1
  have hlh : AbstractLog.LeaderHonest (lSt st) E := by
    rw [AbstractLog.leaderHonest_iff]
    obtain ⟨hl1, hl2, -⟩ := hgs
    rw [hlo, hn.1.1, (hn.2.1 _ hl1).1]
    exact ⟨hl1, hl2⟩
  refine ⟨⟨hlo, hlh⟩, ?_, ?_⟩
  · intro n hn' hu
    rcases hgi.2.2.2.2.2 (n, E) hu with h | h | h
    · simp only at h; omega
    · exact h hlh
    · exact absurd hn' (Nat.not_le_of_lt h)
  · intro n hs
    have := hgi.2.2.2.2.1 (n, E) hs
    simp only at this; omega

private theorem g_ent_good_entry_win_pure {P1 P2 P4 : Type}
    (st st' : State P1 P2 P4) (E : Nat)
    (h1 : maxEpoch st' = E ∧ st'.time = st.time ∧ st'.delay = st.delay)
    (h2 : maxLow st' ≥ maxLow st)
    (h3 : ∀ n : SeqNum, n ≥ maxLow st → (n, E) ∉ st'.extra.first.first.unstable)
    (h4 : ∀ n : SeqNum, ¬ Dafny.IMap.Mem st.extra.first.first.sent (n, E))
    (h5 : ∀ n : SeqNum,
      n ≥ maxLow st ∧ Dafny.IMap.Mem st'.extra.first.first.sent (n, E) ∧
        ¬ Dafny.IMap.Mem st.extra.first.first.sent (n, E) ∧ ¬ AllDone st' n →
      Dafny.IMap.Mem st'.extra.first.first.deadlines (n, E) ∧
      st.time ≤ (st'.extra.first.first.deadlines (n, E)).get! + 1 ∧
      (st'.extra.first.first.deadlines (n, E)).get! ≤ st.time +
        5 * st.delay + 6) : CGStable st' ∧ CGWin st' := by
  obtain ⟨hmax, ht, hd⟩ := h1
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rw [hmax]; exact h3 n (Nat.le_trans h2 hn)
  · obtain ⟨hs, hnd, hn⟩ := hn
    rw [hmax] at hs ⊢
    rw [ht, hd]
    exact h5 n ⟨Nat.le_trans h2 hn, hs, h4 n, hnd⟩

private theorem g_ent_good_entry_away_sent {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (E : Nat)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (h2 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h3 : InvarHelper wf pcall0 codec st)
    (h4 : AbstractLog.leaderOf (lSt st) E = ProtocolDefinitions.leader
        st.extra.first.second.second.params.leader0 st.nodes.length E)
    (h5 : ∀ n : SeqNum, ¬ Dafny.IMap.Mem st.extra.first.first.sent (n, E))
    (h6 : match tr.base with
      | .local_ dest _ _ => dest ≠ ProtocolDefinitions.leader
          st.extra.first.second.second.params.leader0 st.nodes.length E
      | .global _ => False) :
    ∀ n : SeqNum,
      ¬ Dafny.IMap.Mem (nextState wf pcall0 cparams crypto codec st tr
          qy).extra.first.first.sent (n, E) := by
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · exact h6.elim
  rcases qy with _ | q
  · exact absurd h1.2 (by simp)
  have hqv :
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st l
      (EnumeratedNetwork.transitionEvent crypto (.local_ l ctx lt)) q := h2
  have hlog := good_log_is wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) h1.1 rfl hqv h3
  simp only at hlog h6
  obtain ⟨hext, hcs, hltr⟩ := hlog
  intro n hmem
  rw [hext] at hmem
  simp only [AbstractLog.nextExtra] at hmem
  unfold Dafny.IMap.Mem AbstractLog.nextSent at hmem
  split_ifs at hmem with hc
  all_goals first
    | exact Bool.noConfusion hmem
    | (rcases hc with ⟨hs, -⟩ | ⟨hh, -⟩
       · exact h5 n hs
       · exact h6
          ((g_ent_honest_propose_dest _ _ _ _ _ _ _ _ _ hltr hh).trans h4))

theorem good_entry_log {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : GoodStatic st (maxEpoch st + 1))
    (h3 : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) =
        maxEpoch st + 1) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let E := maxEpoch st + 1
    CGStable st' ∧ CGWin st' ∧
    (∀ n : SeqNum, ¬ Dafny.IMap.Mem st.extra.first.first.sent (n, E)) ∧
    ((match tr.base with
      | .local_ dest _ _ =>
        dest ≠ ProtocolDefinitions.leader st.extra.first.second.second.params.leader0
            st.nodes.length E
      | .global _ => False) →
      ∀ n : SeqNum, ¬ Dafny.IMap.Mem st'.extra.first.first.sent (n, E)) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hb :=
      good_entry_basics wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h3
  have hinv := h1.1.1
  have hgi : GoodInvar st := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnoe := g_ent_good_entry_no_e st (maxEpoch st + 1) ⟨hgi, h2, rfl⟩
  have hfr := step_frame wf pcall0 cparams crypto codec st tr qy
  have hgrow := x_logs_grow (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1.1.2.1
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · rcases qy <;> exact hb.elim
  rcases qy with _ | q
  · exact hb.elim
  simp only at hb hgrow hfr ⊢
  obtain ⟨hl, hls, -⟩ := hb
  have hqv :
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st l
      (EnumeratedNetwork.transitionEvent crypto (.local_ l ctx lt)) q :=
    (query_at_local wf pcall0 cparams crypto codec st ⟨.local_ l ctx lt, abs⟩
      (some q) h1.1.2.1 ⟨hl, hls⟩).2
  have hsa := good_stop_above wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) ⟨hl, hls⟩ rfl hqv hinv
  simp only at hsa
  have hls' := good_log_step_at wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q)
    (maxEpoch st + 1) ⟨hl, hls⟩ rfl hqv hinv (p1_ctxOk h1.1 ⟨hl, hls⟩) h1.1.2.2.1
      (hsa.2 _ (Nat.lt_succ_self _)) hnoe.2.1
  simp only at hls'
  obtain ⟨hlen, hsome, hgr⟩ := hgrow
  obtain ⟨-, hdelay, -, -, htime⟩ := hfr
  have htime' :
      (nextState wf pcall0 cparams crypto codec st ⟨.local_ l ctx lt, abs⟩
      (some q)).time = st.time := by simpa using htime
  have hml := maxLow_mono st _ hlen hsome (fun h hh => (hgr h hh).2.2.2)
  have hwp :=
    g_ent_good_entry_win_pure st _ (maxEpoch st + 1) ⟨h3, htime', hdelay⟩ hml
    hls'.1 hnoe.2.2 hls'.2.2
  refine ⟨hwp.1, hwp.2, hnoe.2.2, fun hne => ?_⟩
  exact g_ent_good_entry_away_sent wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q)
    (maxEpoch st + 1) ⟨⟨hl, hls⟩, rfl⟩ hqv hinv hnoe.1.1 hnoe.2.2 hne

theorem good_entry_gossip_a {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : GoodStatic st (maxEpoch st + 1))
    (h3 : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) =
        maxEpoch st + 1)
    (h4 : match tr.base with
      | .local_ dest _ _ =>
        dest ≠ ProtocolDefinitions.leader st.extra.first.second.second.params.leader0
          st.nodes.length (maxEpoch st + 1)
      | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let E := maxEpoch st + 1
    let l := ProtocolDefinitions.leader st.extra.first.second.second.params.leader0
        st.nodes.length E
    match qy with
    | some q =>
      (stepAdopting codec (EnumeratedNetwork.transitionEvent crypto tr.base) q).isSome =
          true ∧
      Dafny.IMap.Mem st'.extra.first.second.second.learn
        (l, E, (stepAdopting codec (EnumeratedNetwork.transitionEvent crypto tr.base)
            q).get!.2)
    | none => False := by
  have hb :=
      good_entry_basics wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h3
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · exact h4.elim
  rcases qy with _ | q
  · exact hb.elim
  simp only at hb h4 ⊢
  obtain ⟨hl, hls, hto, ha, -, hlen, hsome', hep', hec', hlt, -, -⟩ := hb
  refine ⟨ha, ?_⟩
  have hcs := child_step_local (hcore := by core_step_ok) wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) trivial
  have hsv := stepViewsM_at (hcore := by core_step_ok) wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) ⟨hl, hls⟩ rfl
  simp only at hcs hsv
  obtain ⟨-, -, -, -, hext, -⟩ := hcs
  obtain ⟨-, -, hmb, hnode, -, -, -⟩ := hsv
  have hn := nodes_honest_m st
  obtain ⟨hL1, hL2, -⟩ := h2
  merge_norm
  rw [hext]
  generalize hmtr :
    mTr wf pcall0 cparams crypto codec st ⟨.local_ l ctx lt, abs⟩ (some q) = mtr
    at hmb hnode
  rcases hmtr' : mtr with ⟨mb, mab⟩
  rw [hmtr'] at hmb hnode
  rcases mb with g | ⟨md, mc, ml⟩
  · exact hmb.elim
  obtain ⟨hmd, hmto, -⟩ := hmb
  subst hmd
  have hlM : md < (mSt st).nodes.length ∧ (mSt st).nodes[md]!.isSome = true :=
    ⟨hn.1.2.1 ▸ hl, (hn.2.1 md hl).2.1.trans hls⟩
  have hLM : ProtocolDefinitions.leader st.extra.first.second.second.params.leader0
        st.nodes.length (maxEpoch st + 1) < (mSt st).nodes.length ∧
      (mSt st).nodes[ProtocolDefinitions.leader
        st.extra.first.second.second.params.leader0 st.nodes.length
        (maxEpoch st + 1)]!.isSome = true :=
    ⟨hn.1.2.1 ▸ hL1, (hn.2.1 _ hL1).2.1.trans hL2⟩
  have hnodeM : (mSt st).nodes[md]!.get! = CoreView.mergeNode st.nodes[md]!.get!.first.second :=
      (hn.2.2 md ⟨hl, hls⟩).2.1
  unfold AbstractCore.nextBase
  leaf_norm
  simp only [honestNode_iff_guard, hlM, and_self, not_true_eq_false, ↓reduceIte]
  unfold AbstractCore.nextLearn Dafny.IMap.Mem Dafny.IMap.ofPred
  split
  · rfl
  rename_i hc
  exfalso
  apply hc
  unfold AbstractCore.learnAt
  simp only [honestNode_iff_guard, hLM, and_self, not_true_eq_false,
      ↓reduceIte, h4, false_and]
  have hstab : (mSt st).stable = true := h1.1.2.2.1
  have hgos :
      AbstractCore.Gossips (mpc pcall0 codec)
      crypto (coreCodec codec)
      (mSt st) ⟨.local_ md mc ml, mab⟩ (maxEpoch st + 1)
      (stepAdopting codec (EnumeratedNetwork.transitionEvent crypto (.local_ md ctx lt))
          q).get!.2 := by
    unfold AbstractCore.Gossips
    simp only
    rw [hnodeM, ← hnode]
    leaf_norm at hep' hec' ⊢
    rw [hep', hec']
    refine ⟨rfl, rfl, Or.inl ⟨?_, hlt⟩⟩
    clear hnode hext hmtr hmtr' hep' hec' hnodeM
    cases lt <;> cases ml <;>
        first | exact absurd trivial hto | exact fun h => h.elim |
      exact Bool.noConfusion hmto
  simp only [hstab, hgos, and_self, ↓reduceIte, Option.isSome_some]

theorem good_entry_gossip_b {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : GoodStatic st (maxEpoch st + 1))
    (h3 : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) =
        maxEpoch st + 1)
    (h4 : match tr.base with
      | .local_ dest _ _ =>
        dest ≠ ProtocolDefinitions.leader st.extra.first.second.second.params.leader0
          st.nodes.length (maxEpoch st + 1)
      | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let E := maxEpoch st + 1
    qy.isSome = true ∧
    match qy with
    | some q =>
      (stepAdopting codec (EnumeratedNetwork.transitionEvent crypto tr.base) q).isSome =
          true ∧
      stateCE (pcall0.second (epochCodec codec)) st'.extra.second.priv
        (pcall0.first.first (logCodec codec))
        st'.extra.first.first.priv (mpc pcall0 codec)
          st'.extra.first.second.first.priv st'.extra.first.second.second.params.window E
        (stepAdopting codec (EnumeratedNetwork.transitionEvent crypto tr.base) q).get!.2
          () = true
    | none => True := by
  have hb :=
      good_entry_basics wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h3
  have hinv := h1.1.1
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · exact h4.elim
  rcases qy with _ | q
  · exact hb.elim
  simp only at hb ⊢
  obtain ⟨hl, hls, -, ha, haE, -⟩ := hb
  have hqv :
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st l
      (EnumeratedNetwork.transitionEvent crypto (.local_ l ctx lt)) q :=
    (query_at_local wf pcall0 cparams crypto codec st ⟨.local_ l ctx lt, abs⟩
      (some q) h1.1.2.1 ⟨hl, hls⟩).2
  have hac :=
    (adopting_checks wf pcall0 cparams crypto codec st l _ q hqv ⟨hl, hls⟩
    hinv.2.2.2.2.2.2.2.2.2.1 (by core_invar) ha).1
  have hpw := (step_checks_pointwise wf pcall0 cparams crypto codec st l _ q
      hqv ⟨hl, hls⟩).1
  have hscs := (state_checks_step wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) ⟨hl, hls⟩ rfl hqv hinv).1
  refine ⟨rfl, ha, ?_⟩
  rw [← haE]
  exact hscs _ _ (by rw [← hpw]; exact hac)

theorem good_d5_bound {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h1 : GoodInvar st ∧ GBase st src at_ ∧ GS5 st src ∧ CGS5 pcall0 codec st) :
    gdTotal wf pcall0 codec st src at_ ≤ st.time + bStar st - 1 := by
  obtain ⟨hgi, -, hg5, hcs5⟩ := h1
  have hb : @LE.le Nat _ (gDl5 pcall0 codec st) (st.time + st.delay) :=
    (good_bounds5 pcall0 codec st hgi hcs5).2
  have hgd : gdTotal wf pcall0 codec st src at_ = gDl5 pcall0 codec st + gk st +
      bLate st := gdTotal_5 wf pcall0 codec st src at_ hg5
  rw [hgd, good_bStar_g]
  omega

theorem good_entry_away {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : GoodStatic st (maxEpoch st + 1))
    (h3 : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) =
        maxEpoch st + 1)
    (h4 : match tr.base with
      | .local_ dest _ _ =>
        dest ≠ ProtocolDefinitions.leader st.extra.first.second.second.params.leader0
          st.nodes.length (maxEpoch st + 1)
      | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ GS5 st' src ∧
    CGS5 pcall0 codec st' ∧
    gdTotal wf pcall0 codec st' src at_ ≤ st.time + bStar st - 1 := by
  have hb :=
      good_entry_basics wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h3
  have hlg :=
      good_entry_log wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hga := good_entry_gossip_a wf pcall0 cparams crypto codec st tr qy src at_
      cnt h1 h2 h3 h4
  have hgb := good_entry_gossip_b wf pcall0 cparams crypto codec st tr qy src at_
      cnt h1 h2 h3 h4
  have hfr := step_frame wf pcall0 cparams crypto codec st tr qy
  obtain ⟨hlen, hsome, hpar, hdelay, hgi', -, -, -, hbs⟩ :=
    good_common_frame wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
  obtain ⟨-, hsrc, hsrcs, -⟩ := h1.1.2.2
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · exact h4.elim
  rcases qy with _ | q
  · exact hb.elim
  simp only at hb hlg hga hgb hfr h4 ⊢
  obtain ⟨hl, hls, -, -, -, -, -, -, -, -, -, hoth⟩ := hb
  set st' := nextState wf pcall0 cparams crypto codec st
      ⟨.local_ l ctx lt, abs⟩ (some q)
  have hsame := good_same st st' (maxEpoch st') ⟨hlen, hsome⟩ ⟨hpar, hdelay⟩
  have hgl : gLeader st' =
      ProtocolDefinitions.leader st.extra.first.second.second.params.leader0
      st.nodes.length (maxEpoch st + 1) := by
    unfold gLeader; rw [hpar, hlen, h3]
  have hGB : GBase st' src at_ :=
    ⟨hlen ▸ hsrc, (hsome at_ hsrc) ▸ hsrcs, by rw [hsame.1, h3]; exact h2⟩
  obtain ⟨hL1, hL2, -⟩ := h2
  have hG5 : GS5 st' src := by
    unfold GS5
    rw [hgl, h3, hoth _ ⟨hL1, hL2, Ne.symm h4⟩]
    exact Nat.lt_succ_of_le ((maxEpoch_is st _ ⟨hL1, hL2⟩).1 _ ⟨hL1, hL2⟩)
  have hC5 : CGS5 pcall0 codec st' := by
    refine
      ⟨⟨(stepAdopting codec (EnumeratedNetwork.transitionEvent crypto (.local_ l ctx lt))
      q).get!.2, ?_, ?_⟩, ?_⟩
    · rw [hgl, h3]; exact hga.2
    · rw [h3]; exact hgb.2.2
    · rw [h3]; exact hlg.2.2.2 h4
  refine ⟨hGB, hG5, hC5, ?_⟩
  have hd := good_d5_bound wf pcall0 codec st' src at_ ⟨hgi', hGB, hG5, hC5⟩
  have ht : st'.time = st.time := by simpa using hfr.2.2.2.2
  rw [ht, hbs] at hd
  exact hd

theorem good_entry_at_l {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : GoodStatic st (maxEpoch st + 1))
    (h3 : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) =
        maxEpoch st + 1)
    (h4 : ¬ Runs wf (nextState wf pcall0 cparams crypto codec st tr qy) src at_)
    (h5 : ¬ FetchReady wf (nextState wf pcall0 cparams crypto codec st tr qy)
        src at_)
    (h6 : match tr.base with
      | .local_ dest _ _ =>
        dest = ProtocolDefinitions.leader st.extra.first.second.second.params.leader0
          st.nodes.length (maxEpoch st + 1)
      | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ ¬ GS5 st' src ∧
    CGStages wf pcall0 codec st' src at_ ∧ GoodPre wf pcall0 codec st' src at_ ∧
    gdTotal wf pcall0 codec st' src at_ ≤
      st.time + bLate st := by
  have hb :=
      good_entry_basics wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h3
  have hvote :=
      good_entry_vote wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h3
  have hlg :=
      good_entry_log wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  obtain ⟨-, -, hst', hcf', -, hinv', -⟩ :=
      p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1
  have hinv := h1.1.1
  have hvb := good_votes_below pcall0 codec st ⟨hinv.2.2.2.2.1,
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hctx : AdoptCtx wf pcall0 cparams crypto codec st tr qy src cnt at_ := by
    refine ⟨h1, ?_⟩
    obtain ⟨base, abs⟩ := tr
    rcases base with g | ⟨l, ctx, lt⟩
    · exact h6.elim
    rcases qy with _ | q
    · exact hb.elim
    simp only at hb hlg h6 h3 ⊢
    obtain ⟨hl, hls, hto, ha, haE, -⟩ := hb
    have hqv :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
            crypto codec pcall0) st l
        (EnumeratedNetwork.transitionEvent crypto (.local_ l ctx lt)) q :=
      (query_at_local wf pcall0 cparams crypto codec st ⟨.local_ l ctx lt, abs⟩
        (some q) h1.1.2.1 ⟨hl, hls⟩).2
    have hsa := good_stop_above wf pcall0 cparams crypto codec st
      ⟨.local_ l ctx lt, abs⟩ (some q) ⟨hl, hls⟩ rfl hqv hinv
    simp only at hsa
    rw [haE]
    exact ⟨hl, hls, hto, ha, Nat.le_succ _, h2, h6, hlg.2.2.1,
      fun h v hv => Nat.lt_succ_of_le (hvb h v hv),
        hsa.2 _ (Nat.lt_succ_self _), h3⟩
  have := good_adopt_at_l wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx
    ⟨hvote, hlg.1, hlg.2.1, hst', hcf', hinv'⟩
  exact this

theorem good_now_fresh {P1 P2 P4 Nonce : Type} (st : State P1 P2 P4)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (id : NodeID) (ctx : CoreAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : mtr.base = .local_ id ctx l)
    (h1 : id ∈ st.extra.first.second.second.clocks ∧
        st.time ≤ st.extra.first.second.second.clocks.get! id + st.delay + 1) :
    st.time ≤ mcNow (mSt st) mtr node + st.delay + 1 := by
  have hc : AbstractCore.clockAt (mSt st) id =
      st.extra.first.second.second.clocks.get! id := by
    have hm : id ∈ (mSt st).extra.clocks := h1.1
    simp only [AbstractCore.clockAt, hm, ↓reduceDIte]
    simp only [Dafny.Map.get!, Dafny.Map.get]
    rw [Option.get_eq_get!']
    rfl
  have h2 := h1.2
  simp only [mcNow, hb]
  rw [hc]
  have ht : (mSt st).time = st.time := rfl
  rw [ht]
  unfold Time at *
  split_ifs <;> omega

theorem good_entry_life {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) =
        maxEpoch st + 1)
    (h3 : GBase (nextState wf pcall0 cparams crypto codec st tr qy) src at_)
    (h4 : gdTotal wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ ≤
      st.time + bStar st) :
    CGLife wf pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy)
      src at_ := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hb :=
      good_entry_basics wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  obtain ⟨hlen, hsome, -, hdelay, -, -, -, -, hbs⟩ :=
    good_common_frame wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
  have hcf : ClocksFresh st := h1.2.1
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨l, ctx, lt⟩
  · rcases qy <;> exact hb.elim
  rcases qy with _ | q
  · exact hb.elim
  simp only at hb
  obtain ⟨hl, hls, -, -, -, -, -, hep', -, hlt, -, hoth⟩ := hb
  have hsv := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ l ctx lt, abs⟩ (some q) ⟨hl, hls⟩ rfl
  obtain ⟨-, -, hmb, hnode, -, -, -⟩ := hsv
  have hme := (maxEpoch_is st l ⟨hl, hls⟩).1
  intro h k ⟨hh1, hh2, hhe, hk⟩
  rw [hlen] at hh1
  have hh' : h < st.nodes.length ∧ st.nodes[h]!.isSome = true :=
      ⟨hh1, (hsome h hh1) ▸ hh2⟩
  rw [h2] at hhe
  by_cases hhl : h = l
  · subst hhl
    rw [hdelay, hbs]
    generalize hmtr :
      mTr wf pcall0 cparams crypto codec st ⟨.local_ h ctx lt, abs⟩ (some q) =
      mtr at hmb hnode
    rcases hmtr' : mtr with ⟨mb, mab⟩
    rw [hmtr'] at hmb hnode
    rcases mb with g | ⟨md, mc, ml⟩
    · exact hmb.elim
    obtain ⟨hmd, -, -⟩ := hmb
    subst hmd
    have hss := good_since_step (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ md mc ml, mab⟩ (CoreView.mergeNode (st.nodes[md]!.get!.first.second)) trivial
    rw [← hnode] at hss
    have hnow := good_now_fresh st ⟨.local_ md mc ml, mab⟩
      (CoreView.mergeNode (st.nodes[md]!.get!.first.second)) md mc ml rfl (hcf md ⟨hl, hls⟩)
    rcases hss k hk with hk' | ⟨-, -, he⟩
    · leaf_norm at *; rw [hk']
      have : @LE.le Nat _ (gdTotal wf pcall0 codec
          (nextState wf pcall0 cparams crypto codec st
              ⟨.local_ md ctx lt, abs⟩ (some q)) src at_)
          (st.time + bStar st) := h4
      unfold Time at hnow
      change @LE.le Nat _ _ _
      omega
    · (leaf_norm at *; omega)
  · rw [hoth h ⟨hh'.1, hh'.2, hhl⟩] at hhe
    have := hme h hh'
    omega

theorem good_entry_all {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : GoodStatic st (maxEpoch st + 1))
    (h3 : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) =
        maxEpoch st + 1)
    (h4 : ¬ Runs wf (nextState wf pcall0 cparams crypto codec st tr qy) src at_)
    (h5 : ¬ FetchReady wf (nextState wf pcall0 cparams crypto codec st tr qy)
        src at_) : CurrentGoodAt wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ := by
  have hb :=
      good_entry_basics wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h3
  have hvote :=
      good_entry_vote wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h3
  have hlg :=
      good_entry_log wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  obtain ⟨hlen, hsome, hst', hcf', hdelay, hinv', -, hpar, -⟩ :=
    p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1
  obtain ⟨-, hsrc, hsrcs, -⟩ := h1.1.2.2
  have hsame := good_same st (nextState wf pcall0 cparams crypto codec st tr qy)
    (maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy))
      ⟨hlen, hsome⟩ ⟨hpar, hdelay⟩
  have hGB : GBase (nextState wf pcall0 cparams crypto codec st tr qy) src at_ :=
    ⟨hlen ▸ hsrc, (hsome at_ hsrc) ▸ hsrcs, by rw [hsame.1, h3]; exact h2⟩
  have hstd : CGStages wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ ∧
      gdTotal wf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_ ≤
        st.time + bStar st := by
    obtain ⟨base, abs⟩ := tr
    rcases base with g | ⟨l, ctx, lt⟩
    · rcases qy <;> exact hb.elim
    by_cases hL :
      l = ProtocolDefinitions.leader st.extra.first.second.second.params.leader0
      st.nodes.length (maxEpoch st + 1)
    · obtain ⟨-, -, hstg, -, hd⟩ :=
        good_entry_at_l wf pcall0 cparams crypto codec st _ qy
        src at_ cnt h1 h2 h3 h4 h5 hL
      refine ⟨hstg, ?_⟩
      rw [good_bStar_g]
      omega
    · obtain ⟨-, h5', hc5, hd⟩ :=
        good_entry_away wf pcall0 cparams crypto codec st _ qy
        src at_ cnt h1 h2 h3 hL
      refine ⟨?_, by omega⟩
      unfold CGStages; simp only [h5', ↓reduceIte]; exact hc5
  have hlife := good_entry_life wf pcall0 cparams crypto codec st tr qy src at_ cnt
      h1 h3 hGB hstd.2
  have hvs := cgVotes_of wf pcall0 codec _ ⟨hinv', gBase_lOk _ src at_ hGB⟩
  exact ⟨hGB, hst', hcf', hvote, hlg.1, hlg.2.1, hstd.1, hlife, hvs⟩

theorem good_entry {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : GoodStatic st (maxEpoch st + 1))
    (h3 : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) =
        maxEpoch st + 1)
    (h4 : ¬ Runs wf (nextState wf pcall0 cparams crypto codec st tr qy) src at_)
    (h5 : ¬ FetchReady wf (nextState wf pcall0 cparams crypto codec st tr qy)
        src at_) : CurrentGoodAt wf pcall0 codec
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_ :=
  good_entry_all wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3 h4 h5

theorem good_honest {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : CurrentGoodAt wf pcall0 codec st src at_)
    (h3 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h4 : ¬ Runs wf (nextState wf pcall0 cparams crypto codec st tr qy) src at_)
    (h5 : ¬ FetchReady wf (nextState wf pcall0 cparams crypto codec st tr qy)
        src at_) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    CurrentGoodAt wf pcall0 codec st' src at_ ∧
    gdTotal wf pcall0 codec st' src at_ ≤ gdTotal wf pcall0 codec st src at_ := by
  have hctx : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_ :=
      ⟨h1, h2, h3, h4, h5⟩
  have hgc :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  obtain ⟨-, -, -, -, hst', hcf', hinv', -, -, -, -, hvote', hstab',
      hwin', -⟩ := hgc
  have hstep : GBase (nextState wf pcall0 cparams crypto codec st tr qy) src at_ ∧
      CGStages wf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_ ∧
      gdTotal wf pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_ ≤
        gdTotal wf pcall0 codec st src at_ := by
    obtain ⟨base, abs⟩ := tr
    rcases base with g | ⟨l, ctx, lt⟩
    · exact h3.elim
    by_cases hL : l = gLeader st
    · by_cases h5' : GS5 st src
      · exact good_at_l5 wf pcall0 cparams crypto codec st _ qy src at_
            cnt hctx ⟨hL, h5'⟩
      · by_cases hC : GSC pcall0 codec st src
        · exact good_at_lc wf pcall0 cparams crypto codec st _ qy src at_
              cnt hctx ⟨hL, hC⟩
        · exact good_at_le wf pcall0 cparams crypto codec st _ qy src at_
              cnt hctx ⟨hL, h5'⟩ hC
    · exact good_other wf pcall0 cparams crypto codec st _ qy src at_ cnt hctx hL
  obtain ⟨hgb, hstg, hd⟩ := hstep
  have hlife :=
      good_life_step wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx hgb hd
  have hvs := cgVotes_of wf pcall0 codec _ ⟨hinv', gBase_lOk _ src at_ hgb⟩
  exact ⟨⟨hgb, hst', hcf', hvote', hstab', hwin', hstg, hlife, hvs⟩, hd⟩

theorem good_x2_ext {A B : Type} (x y : JoinToExample.X2 A B)
    (h1 : x.first = y.first) (h2 : x.second = y.second) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

private theorem g_ent_goodTickRel_of {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st st' : State P1 P2 P4)
    (h1 : (cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M)
        (Nonce := Nonce) wf).Tickp st)
    (h2 : st.stable = true)
    (h3 : st'.nodes = st.nodes ∧ st'.extra.first = st.extra.first ∧
      st'.extra.second = st.extra.second ∧
      st'.stable = st.stable ∧ st'.delay = st.delay ∧ st'.time = st.time + 1) :
    GoodTickRel st st' := by
  have hL : AbstractLog.TickOk (lSt st) := h1.1.1
  have hM := tick_mSt (coreCodec codec) st h1.1.2 h2
  have hHon := nodes_honest_m st
  obtain ⟨hn, hv, hc, hs, hd, ht⟩ := h3
  obtain ⟨hclk, hl, hck, hf, hdc, hsr⟩ := hM
  refine ⟨hn, hv, hc, hs, hd, ht, fun k hk => hL k hk,
    fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk =>
      ?_, fun id hid => ?_⟩
  · rw [← Option.get_eq_get!' _ hk]; exact hl k hk
  · rw [← Option.get_eq_get!' _ hk]; exact hck k hk
  · rw [← Option.get_eq_get!' _ hk]; exact hf k hk
  · rw [← Option.get_eq_get!' _ hk]; exact hdc k hk
  · rw [← Option.get_eq_get!' _ hk]; exact hsr k hk
  · obtain ⟨hmem, hle⟩ := (AbstractCore.clocksOk_iff _).1 hclk id
        ⟨hHon.1.2.1 ▸ hid.1, ((hHon.2.1 id hid.1).2.1).trans hid.2⟩
    refine ⟨hmem, ?_⟩
    have e : st.extra.first.second.second.clocks.get! id =
        st.extra.first.second.second.clocks.get id hmem := by
      have e := Dafny.Map.get_eq_get? st.extra.first.second.second.clocks id hmem
      simp only [Dafny.Map.get!, e, Option.get!_some]
    rw [e]; exact hle

theorem g_ent_good_task_step_g {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (h1 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : CurrentGoodAt wf pcall0 codec st src at_)
    (h4 : ¬ Runs wf (nextState wf pcall0 cparams crypto codec st tr qy) src at_)
    (h5 : ¬ FetchReady wf (nextState wf pcall0 cparams crypto codec st tr qy)
        src at_) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    CurrentGoodAt wf pcall0 codec st' src at_ ∧
    ((st'.time = st.time ∧ gdTotal wf pcall0 codec st' src at_ ≤ gdTotal wf
      pcall0 codec st src at_ ∧
          ¬ FairV wf pcall0 cparams crypto codec .tickF st tr qy) ∨
     (st'.time = st.time + 1 ∧
      gdTotal wf pcall0 codec st' src at_ = gdTotal wf pcall0 codec st src at_ ∧
      st.time ≤ gdTotal wf pcall0 codec st src at_)) := by
  intro st' vx
  have hInv : InvarHelper wf pcall0 codec st := h1.1.1
  have hstab : st.stable = true := h1.1.2.2.1
  obtain ⟨-, -, -, -, -, -, -, hper, -, hca, -⟩ := h1.1.2.2
  obtain ⟨-, -, hstab', hcf', -, -, -, -, -⟩ :=
      p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1
  have hfr := step_frame wf pcall0 cparams crypto codec st tr qy
  obtain ⟨-, hdelay, -, -, htm⟩ := hfr
  have hframe : st'.nodes = st.nodes → st'.extra.first.first =
      st.extra.first.first → st'.extra.first.second = st.extra.first.second →
      st'.extra.second = st.extra.second →
      st'.extra.second = st.extra.second → st'.time = st.time →
      CurrentGoodAt wf pcall0 codec st' src at_ ∧
        gdTotal wf pcall0 codec st' src at_ = gdTotal wf pcall0 codec st src at_ := by
    intro hn hvv hvc hc hf ht
    exact good_frame_cg wf pcall0 codec st st' src at_
      ⟨hn, good_x2_ext _ _ hvv hvc, hf, hstab'.trans hstab.symm,
        hdelay, ht⟩ h2
  cases tr with
  | mk base ext =>
  cases base with
  | global g =>
    have hcg := child_step_global wf pcall0 cparams crypto codec st
        ⟨.global g, ext⟩ qy trivial
    obtain ⟨hn, -, -, hvc, -, hvv', hc'⟩ := hcg
    by_cases htk : g = .tick ∧ vx.Tickp st
    · obtain ⟨rfl, htp⟩ := htk
      have htm' : st'.time = st.time + 1 := by
        simp only [true_and] at htm
        split at htm
        · exact htm
        · contradiction
      have hrel :=
        g_ent_goodTickRel_of (Nonce := Nonce) wf pcall0 cparams crypto codec
        st st' htp hstab
        ⟨hn, good_x2_ext _ _ hvv' hvc, hc',
          hstab'.trans hstab.symm, hdelay, htm'⟩
      have hcg' :=
          good_tick_cg wf pcall0 codec st st' src at_ hrel hInv ⟨h2, hca, hper⟩ hcf'
      have hD :=
          good_tick_d wf pcall0 codec st st' src at_ hrel hInv ⟨h2, hca, hper⟩
      exact ⟨hcg', Or.inr ⟨htm', hD.2.2.2.1, hD.2.2.2.2⟩⟩
    · have ht : st'.time = st.time := by
        cases g with
        | tick =>
          have : ¬ vx.Tickp st := fun h => htk ⟨rfl, h⟩
          simp only [true_and] at htm
          split at htm
          · contradiction
          · exact htm
        | stabilize => simpa using htm
        | noop => simpa using htm
      have hfc := hframe hn hvv' hvc hc' hc' ht
      refine ⟨hfc.1, Or.inl ⟨ht, le_of_eq hfc.2, fun hfair => ?_⟩⟩
      simp only [FairV, ProofBuilder.Fair, rTr, ProofBuilder.restrictTransition]
          at hfair
      cases g with
      | tick => exact htk ⟨rfl, tickp_of_tickV wf crypto codec st (by core_invar) hfair.2⟩
      | stabilize => exact hfair.1
      | noop => exact hfair.1
  | local_ l a lt =>
    have ht : st'.time = st.time := by simpa using htm
    have hnf :
        ¬ FairV wf pcall0 cparams crypto codec .tickF st ⟨.local_ l a lt, ext⟩ qy := by
      intro hfair
      simp only [FairV, ProofBuilder.Fair, rTr, ProofBuilder.restrictTransition]
          at hfair
      exact hfair.1
    by_cases hL : l < st.nodes.length ∧ st.nodes[l]!.isSome = true
    · have hH :=
        good_honest wf pcall0 cparams crypto codec st ⟨.local_ l a lt, ext⟩
        qy src at_ cnt h1 h2 hL h4 h5
      exact ⟨hH.1, Or.inl ⟨ht, hH.2, hnf⟩⟩
    · have hb := byzantine_local wf pcall0 cparams crypto codec st
          ⟨.local_ l a lt, ext⟩ qy hL
      obtain ⟨hvv, hvc, hc, hn⟩ := hb
      have hfc := hframe hn hvv hvc hc hc ht
      exact ⟨hfc.1, Or.inl ⟨ht, le_of_eq hfc.2, hnf⟩⟩

end ReplicatedLogServiceRestriction

namespace ReplicatedLogServiceRestriction

theorem bad_epoch_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h2 : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (heq : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) = maxEpoch st)
    (hr : ¬ Runs wf (nextState wf pcall0 cparams crypto codec st tr qy) src at_)
    (hf : ¬ FetchReady wf (nextState wf pcall0 cparams crypto codec st tr qy) src at_) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let bm := badMeasure wf st src at_
    let bm' := badMeasure wf st' src at_
    bm'.1 < bm.1 ∨
    (¬ FairV wf pcall0 cparams crypto codec bm.2 st tr qy ∧ bm' = bm) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  dsimp only
  have hc := h2
  obtain ⟨⟨-, -, -, hs1, hs2, -⟩, -, -⟩ := hc
  obtain ⟨hlen, hsome, -⟩ := p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h2
  have hs' : at_ < (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length ∧ (nextState wf pcall0 cparams crypto codec st tr qy).nodes[at_]!.isSome = true :=
    ⟨hlen ▸ hs1, (hsome _ hs1) ▸ hs2⟩
  have hsame :=
      p2Same_at wf pcall0 cparams crypto codec st tr qy src cnt at_ h2 heq hr hf
  obtain ⟨-, -, -, hT, hTe⟩ :=
    sets_mono wf pcall0 cparams crypto codec st tr qy src at_ cnt hsame
  have hb := bad_t wf st src at_ ⟨hs1, hs2⟩
  have hb' := bad_t wf (nextState wf pcall0 cparams crypto codec st tr qy) src at_ hs'
  rcases Nat.lt_or_ge (tCount (nextState wf pcall0 cparams crypto codec st tr qy)) (tCount st) with hlt' | hge
  · left
    rw [hb, hb']; exact hlt'
  · have hTeq : tCount (nextState wf pcall0 cparams crypto codec st tr qy) = tCount st := by omega
    have hlev : P2Level wf pcall0 cparams crypto codec st tr qy src cnt at_ :=
      ⟨h2, hsame, hTe hTeq⟩
    obtain ⟨-, -, hdec⟩ :=
        bad_levels (hcore := hcore) wf pcall0 cparams crypto codec st tr qy src at_ cnt hlev
    have t1 : (badMeasure wf (nextState wf pcall0 cparams crypto codec st tr qy) src at_).1 = (badMeasure wf st src at_).1 := by
      rw [hb, hb', hTeq]
    obtain ⟨hd1, hd2⟩ := hdec
    exact Or.inr ⟨hd2, Prod.ext t1 hd1⟩

theorem deliver_facts {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (src : NodeID) (cnt : AbstractReplicatedLogService.Counter) (at_ : NodeID)
    (h1 : LedgerLogService.DeliverEnabled (aState wf codec st) src
      cnt at_) :
    CastsAgreeR st ∧
    (0 < ReplicatedLogServiceRestriction.period st ∧
        ReplicatedLogServiceRestriction.period st <
        st.extra.first.second.second.params.window) ∧
    st.extra.first.second.second.params.allotment > 0 ∧
    st.extra.first.second.second.params.allotment * issuers st <
      st.extra.first.second.second.params.capacity ∧
    (at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true) ∧
    ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src = cnt ∧
    (∀ h, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      CaughtUp st src at_ h) ∧
    st.stable = true := by
  obtain ⟨⟨node, hnode⟩, hall, hconf, hagree, hstab⟩ := h1
  obtain ⟨ha1, ha2, ha3⟩ := a_nodes wf codec st
  have hc3 := hconf.2.2.1
  change _ * issuers st < _ at hc3
  obtain ⟨hs1, hs2, hnd⟩ := honestNode_iff_get!.1 hnode
  have hs1' : at_ < st.nodes.length := ha1 ▸ hs1
  have hs2' : st.nodes[at_]!.isSome = true := (ha2 at_ hs1').symm.trans hs2
  have hrd : ∀ h, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      ExecutionLedger.expected st.nodes[h]!.get!.first.second.first.ledger src = cnt ∧
      (src, cnt) ∈ st.nodes[h]!.get!.first.second.second.held := by
    intro h hh
    have hn : HonestNode (aState wf codec st).nodes h
        (aState wf codec st).nodes[h]!.get! :=
      honestNode_iff_get!.2 ⟨ha1 ▸ hh.1, (ha2 h hh.1).trans hh.2, rfl⟩
    obtain ⟨hle, hheld⟩ := hall h _ hn
    rw [ha3 h hh] at hle hheld
    exact ⟨hle, (Dafny.Map.mem_keys _ _).mp hheld⟩
  have hexp := (hrd at_ ⟨hs1', hs2'⟩).1
  refine ⟨fun c1 c2 ⟨a, b, c⟩ => hagree c1 c2 a b c,
    ⟨hconf.2.2.2.1, hconf.2.2.2.2⟩, hconf.2.1, hc3, ⟨hs1', hs2'⟩, hexp,
    fun h hh => ?_, hstab⟩
  obtain ⟨e1, e2⟩ := hrd h hh
  refine ⟨by rw [e1, hexp], by rw [hexp]; exact e2⟩

theorem transition_task_condition_src {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (src at_ : NodeID) (cnt : AbstractReplicatedLogService.Counter) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (hoff : ¬ (st.stable = true ∧ ClocksFresh st ∧ ¬ Runs wf st src at_ ∧
      ¬ FetchReady wf st src at_)) :
    let cparams :=
      ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    TaskAtV wf pcall0 cparams crypto codec (Invar wf pcall0) ULess (interpretExtra wf)
        (interpretNode wf) (interpretTransition wf pcall0 cparams)
        (fun _ (_ : Unit) st => measureDeliver wf st src at_)
        (fun _ => LedgerLogService.FairDeliver wf (interpretPrivateCall wf pcall0 codec)
          crypto src cnt at_)
        (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr)
        () st tr qy := by
  intro cparams vx
  by_cases hiv : InvarHelper wf pcall0 codec st ∧
      ProofBuilder.QueryValidity crypto codec
        (vx.Qyp crypto codec pcall0) st tr.base qy ∧
      AbstractReplicatedLogService.ContextStep (aState wf codec st)
        { base := tr.base, abs := interpretTransition wf pcall0 cparams crypto
            codec st tr qy }
  swap
  · intro h; exact absurd ⟨h.1, h.2.1, h.2.2⟩ hiv
  obtain ⟨hinv, hqv, hcs⟩ := hiv
  suffices H : TaskAtV wf pcall0 cparams crypto codec (Invar wf pcall0) ULess
        (interpretExtra wf) (interpretNode wf) (interpretTransition wf pcall0 cparams)
        (fun _ (_ : Unit) st => measureDeliver wf st src at_)
        (fun _ => LedgerLogService.FairDeliver wf (interpretPrivateCall wf pcall0 codec)
          crypto src cnt at_)
        (fun _ _ => True) () st tr qy by
    exact fun h => H ⟨h.1, h.2.1, trivial⟩
  by_cases hen : LedgerLogService.DeliverEnabled (aState wf codec st)
      src cnt at_
  swap
  · apply task_at_intro_bs
    intro _
    left
    intro node hn h
    exact absurd h hen
  obtain ⟨hca, ⟨hp0, hpw⟩, hall0, hcap, ⟨hs1, hs2⟩, hexp, hcu, hstab⟩ :=
    deliver_facts wf codec st src cnt at_ hen
  by_cases hcf : ClocksFresh st
  swap
  · exact task_phase_w wf pcall0 crypto codec aparams src cnt at_ st tr qy hstab hcf
  by_cases hr : Runs wf st src at_
  · exact task_phase_e wf pcall0 crypto codec aparams st tr qy src at_ cnt
      hinv hqv hstab hcf hr hen hcs
  by_cases hmv : SrcMoves wf pcall0 cparams crypto codec st tr qy src at_
  · exact task_phase_a wf pcall0 crypto codec aparams st tr qy src at_ cnt
      hinv hqv hen hmv
  have hp1 : P1Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_ :=
    ⟨hinv, hqv, hstab, hs1, hs2, hexp, hcu, hall0, hcap, hp0, hpw, hca, hr,
        hmv, hcs⟩
  by_cases hf : FetchReady wf st src at_
  · exact task_phase1 wf pcall0 crypto codec aparams st tr qy src at_ cnt
        hp1 hcf hf
  exact absurd ⟨hstab, hcf, hr, hf⟩ hoff

def tDest {C N : Type} : EnumeratedNetwork.Transition C N → Option NodeID
  | .global _ => none
  | .local_ d _ _ => some d

theorem tDest_restrict {M C C0 N Q : Type}
    (fn : ProgramQuery.TransparentContext M Q C C0) (crypto : Cryptosystem N)
    (codec : Codec.Bytes M) (ctx0 : C) (qy : Option Q)
    (tr : EnumeratedNetwork.Transition C0 N) :
    tDest (ProofBuilder.restrictTransition fn crypto codec ctx0 qy tr) =
      tDest tr := by
  cases tr <;> rfl

theorem tDest_wrap {N C S Nd : Type} (ctx0 : C)
    (st : ProofBuilder.AbstractState S Nd) (tr : EnumeratedNetwork.Transition C N) :
    tDest (AbstractProtocol2Sum.wrapTransition ctx0 st tr) = tDest tr := by
  cases tr with
  | global g => rfl
  | local_ d c l => simp only [AbstractProtocol2Sum.wrapTransition]; split <;>
                     rfl

theorem tDest_lockstep1 {N M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (tr : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) N) :
    tDest (AbstractProtocol2Sum.lockstep1 codec tr) = tDest tr := by
  cases tr with
  | global g => rfl
  | local_ d c l =>
    cases l with
    | message a b m p =>
       simp only [AbstractProtocol2Sum.lockstep1]; split <;> rfl
    | _ => rfl

theorem lTr_dest {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (d : NodeID) (c : LogAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : (lTr wf pcall0 cparams crypto codec st tr qy).base = .local_ d c l) :
    ∃ c0 l0, tr.base = .local_ d c0 l0 := by
  have e := congrArg tDest h
  simp only [lTr, oTr, rTr, AbstractProtocol2OptionalBroadcast.transition1, tDest_lockstep1,
    tDest_wrap, tDest_restrict] at e
  revert e
  cases tr.base with
  | global g => intro e; cases e
  | local_ d0 c0 l0 => intro e; cases e; exact ⟨c0, l0, rfl⟩

theorem child_context_step {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (hinv : InvarHelper wf pcall0 codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (ab : AbstractReplicatedLogService.ExtraTransition (Private P1 P2 P4))
    (hcs : AbstractReplicatedLogService.ContextStep (aState wf codec st)
      { base := tr.base, abs := ab }) :
    AbstractLog.HonestContextStep (pcall0.first.first (logCodec codec)) (lSt st)
      (lTr wf pcall0 cparams crypto codec st tr qy) := by
  rw [AbstractLog.honestContextStep_iff]
  split
  next d c l hb =>
    intro hd
    obtain ⟨c0, l0, htb⟩ := lTr_dest wf pcall0 cparams crypto codec st tr qy
      d c l hb
    obtain ⟨⟨hlen, -, -⟩, hsome, -⟩ := nodes_honest st
    have h1 : d < st.nodes.length ∧ st.nodes[d]!.isSome = true :=
      ⟨hlen ▸ hd.1, by rw [← (hsome d (hlen ▸ hd.1)).1]; exact hd.2⟩
    have hq := hqv.1.mp (by rw [htb]; exact h1)
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
    have h3 := hqv.2 q rfl
    exact context_ok wf pcall0 cparams crypto codec st tr (some q)
      (by rw [htb]; exact h1) hq (by rw [htb] at h3 ⊢; exact h3) hinv
      (ctxOk_of_contextStep wf codec st tr ab (by rw [htb]; exact h1) hcs)
  · trivial

theorem epoch_context_step {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (hinv : InvarHelper wf pcall0 codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy) :
    AbstractEpochs.ContextStep (eSt st)
      (eTr wf pcall0 cparams crypto codec st tr qy) := by
  have hix : IXInvar st := hinv.2.2.2.2.1
  have hep : EpInvar pcall0 codec st := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨base, abs⟩ := tr
  by_cases hd : (match base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
                             st.nodes[dest]!.isSome = true
      | .global _ => False)
  swap
  ·
    have hne :=
        eTr_not_honest wf pcall0 cparams crypto codec st ⟨base, abs⟩ qy hd
    unfold AbstractEpochs.ContextStep
    revert hne
    generalize eTr wf pcall0 cparams crypto codec st ⟨base, abs⟩ qy = etr
    intro hne
    dsimp only at hne
    rcases hb : etr.base with g | ⟨d, c, l⟩
    · trivial
    · rw [hb] at hne
      exact fun h => absurd (honestNode_iff_guard.1 h) hne
  rcases base with g | ⟨id, ctx, l⟩
  · exact hd.elim
  obtain ⟨q, hq, hqv'⟩ := query_at_aux_bs wf pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ qy hqv id ctx l rfl hd
  subst hq
  obtain ⟨-, hetr⟩ :=
    child_labels_le wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
    (some q) trivial hd rfl
  have hcp :=
      (cCtx_shape2 wf crypto codec ⟨.local_ id ctx l, abs⟩ q trivial).2.2.2.2.2
  have hcs :=
      checkSummary_is_state wf pcall0 cparams crypto codec st id _ q hqv' hd
  unfold AbstractEpochs.ContextStep
  rw [hetr]
  dsimp only
  intro _ e i hi
  rw [hcp, hcs]
  exact hep.2.1 e i hi

end ReplicatedLogServiceRestriction
