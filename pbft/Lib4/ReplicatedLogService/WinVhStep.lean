import Lib4.EpochVote.RemoveNetwork
import Lib4.ReplicatedLogService.WinVh

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep
open CoreKept

namespace ReplicatedLogServiceRestriction

local macro "tomega" : tactic =>
  `(tactic| ((try simp only [Time, NodeID, SeqNum, Counter] at *) <;> omega))

private theorem min2_le_right' (a b : Nat) :
    min2 a b ≤ b := by unfold min2; split <;> tomega
private theorem min2_le_left' (a b : Nat) :
    min2 a b ≤ a := by unfold min2; split <;> tomega
private theorem le_max2_right' (a b : Nat) :
    b ≤ max2 a b := by unfold max2; split <;> tomega
private theorem le_max2_left' (a b : Nat) :
    a ≤ max2 a b := by unfold max2; split <;> tomega
private theorem le_min2' {x a b : Nat} (h1 : x ≤ a) (h2 : x ≤ b) :
    x ≤ min2 a b := by
  unfold min2; split <;> tomega
private theorem max2_le' {x a b : Nat} (h1 : a ≤ x) (h2 : b ≤ x) :
    max2 a b ≤ x := by
  unfold max2; split <;> tomega
private theorem max2_mono' {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) :
    max2 a b ≤ max2 c d :=
  max2_le' (Nat.le_trans h1 (le_max2_left' _ _))
    (Nat.le_trans h2 (le_max2_right' _ _))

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

theorem merged_checks {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event)
    (q : Query) (e : Nat) (cert : ViewProof)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st)
    (h4 : edgeCheckEpoch q e cert () = true ∧
        (edgeMerge q e cert).isSome = true) :
    let md := (edgeMerge q e cert).get!
    ∀ n, n ∈ md.m →
      (q.first.first.checkCert n (md.m.get! n).epoch (md.m.get! n).kind
        (md.m.get! n).cert ()).isSome = true := by
  intro md
  rcases edgeMerge_of_check wf pcall0 cparams crypto codec st id evt q e cert h1
      h2 h4.1 with
    ⟨_, hm⟩ | ⟨ss, hm, hss⟩
  · intro n hn
    have : md =
        { m := Dafny.Map.empty, hi := 0, low := 0, lowcert := ByteArray.empty,
           limit := 0 } := by
      show (edgeMerge q e cert).get! = _; rw [hm]; rfl
    rw [this] at hn
    exact absurd hn (by simp [Dafny.Map.empty])
  · have hmd : md =
        SummaryCodec.merge ss := by show (edgeMerge q e cert).get! =
                                     _; rw [hm]; rfl
    obtain ⟨hkey, _, hent, _, _⟩ := merge_facts ss
    intro n hn
    rw [hmd] at hn ⊢
    obtain ⟨j, i, hj, hi, hji⟩ := hent n hn
    have hsl := hkey n hn
    have hck := (hss j hj).2
    unfold ReplicatedLogServiceImplementation.entriesCheck at hck
    have := (of_decide_eq_true hck i hi).2.2
    rw [← getElem!_pos _ i hi, hji, hsl] at this
    exact this

private theorem higherStable_ge (a b : Option
        (SeqNum × Runtime.Message × Runtime.Message)) : (a.isSome = true →
      (ReplicatedLogServiceImplementation.higherStable a b).isSome = true ∧
      (ReplicatedLogServiceImplementation.higherStable a b).get!.1 ≥ a.get!.1) ∧
    (b.isSome = true →
      (ReplicatedLogServiceImplementation.higherStable a b).isSome = true ∧
      (ReplicatedLogServiceImplementation.higherStable a b).get!.1 ≥
        b.get!.1) := by
  unfold ReplicatedLogServiceImplementation.higherStable
  cases a with
  | none => simp
  | some x =>
    cases b with
    | none => simp
    | some y =>
      by_cases hxy : x.1 ≥ y.1
      · simp [hxy]
      · simp only [Option.isSome_some, Option.isNone_some,
          Option.get!_some, Bool.false_or,
          Bool.true_and, decide_eq_true_eq, hxy, ↓reduceIte, le_refl,
            and_true, forall_const]
        exact ⟨trivial, by tomega⟩

private theorem higherStable_mid (a b c : Option
        (SeqNum × Runtime.Message × Runtime.Message))
    (t : Nat) (h1 : b.isSome = true) (h2 : b.get!.1 ≥ t) :
    (ReplicatedLogServiceImplementation.higherStable
        (ReplicatedLogServiceImplementation.higherStable a b) c).isSome = true ∧
      (ReplicatedLogServiceImplementation.higherStable
        (ReplicatedLogServiceImplementation.higherStable a b)
          c).get!.1 ≥ t := by
  obtain ⟨hb1, hb2⟩ := (higherStable_ge a b).2 h1
  obtain ⟨hc1, hc2⟩ :=
      (higherStable_ge (ReplicatedLogServiceImplementation.higherStable a b)
      c).1 hb1
  exact ⟨hc1, by tomega⟩

theorem mc_counts_at {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (h : NodeID) (c : Nat)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : match mtr.base with
      | .local_ dest _ _ => AbstractCore.DeliversVote pcall crypto mst
          mtr (h, dest, c)
      | .global _ => False)
    (h3 : h < mst.nodes.length ∧ node.ledger.low < c ∧
      c ≤ node.ledger.low + mst.extra.params.window)
    (h4 : mst.extra.params.period > 0 ∧ c % mst.extra.params.period = 0 ∧
      h ∉ AbstractCore.votes node c) :
    let evt := EnumeratedNetwork.transitionEvent crypto mtr.base
    let cv :=
        AbstractCore.countedVote pcall mst.extra.priv mst.extra.params
        mst.nodes.length node evt
    (match mtr.base with
     | .local_ _ _ l =>
       ¬ (match l with | .timeout _ => True | _ => False) ∧
       ¬ (match l with | .interrupt => True | _ => False)
     | .global _ => True) ∧
    cv.isSome = true ∧ cv.get!.1 = h ∧ cv.get!.2.1 = c := by
  obtain ⟨base, abs⟩ := mtr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases l with
  | message a s msg presigs =>
    simp only [AbstractCore.DeliversVote, EnumeratedNetwork.transitionEvent] at h2
    obtain ⟨_, hv, hv1, hv2⟩ := h2
    obtain ⟨hh, hlo, hhi⟩ := h3
    obtain ⟨hp, hm, hnv⟩ := h4
    simp only [EnumeratedNetwork.transitionEvent, AbstractCore.countedVote]
    refine ⟨⟨by simp, by simp⟩, ?_⟩
    rw [ite_eq_left ⟨hv, by rw [hv1]; exact hh, by rw [hv2]; exact hlo, by rw
                                                                            [hv2]; exact hhi, hp,
      by rw [hv2]; exact hm, by rw [hv1, hv2]; exact hnv⟩]
    exact ⟨hv, hv1, hv2⟩
  | _ => simp [AbstractCore.DeliversVote, EnumeratedNetwork.transitionEvent] at h2

private theorem map_size_pos {K V : Type} [DecidableEq K] (m : Dafny.Map K V)
    (k : K) (h : k ∈ m) : m.size > 0 := by
  rw [Dafny.Map.size_eq_card_keys]
  exact Finset.card_pos.mpr ⟨k, (Dafny.Map.mem_keys m k).mpr h⟩

private theorem mc_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (lab : EnumeratedNetwork.LocalTransition Nonce) (ext : ExtraTransition P1 P2 P4)
    (qy : Option Query) (hqv : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st (EnumeratedNetwork.Transition.local_ dest ctx lab) qy)
    (hloc : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (hcore : CoreStepOk wf pcall0 crypto codec st ⟨.local_ dest ctx lab, ext⟩ qy) :
    let tr : Transition P1 P2 P4 Nonce := ⟨.local_ dest ctx lab, ext⟩
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let mpcall := mpc pcall0 codec
    ∃ mctx ml mabs, mTr wf pcall0 cparams crypto codec st tr qy =
      ⟨.local_ dest mctx ml, mabs⟩ ∧
      (mSt st).extra = mergeX st.extra.first.second ∧ (mSt st).time = st.time ∧
        (mSt st).delay = st.delay ∧
      (mSt st).stable = st.stable ∧ (mSt st).nodes.length = st.nodes.length ∧
      (∀ i : Nat, i < st.nodes.length →
        (mSt st).nodes[i]!.isSome = st.nodes[i]!.isSome ∧
        (st.nodes[i]!.isSome = true → (mSt st).nodes[i]! =
            some (CoreView.mergeNode st.nodes[i]!.get!.first.second))) ∧
      st'.extra.first.second.first.ckreach = AbstractCore.nextCkreach mpcall
        crypto (coreCodec codec) (mSt st) ⟨.local_ dest mctx ml, mabs⟩ ∧
      st'.extra.first.second.first.fetchreach =
        AbstractCore.nextFetchreach mpcall crypto (coreCodec codec)
        (mSt st) ⟨.local_ dest mctx ml, mabs⟩ ∧
      st'.extra.first.second.first.decreach = AbstractCore.nextDecreach mpcall
        crypto (coreCodec codec) (mSt st) ⟨.local_ dest mctx ml, mabs⟩ ∧
      st'.extra.first.second.first.stablereach =
        AbstractCore.nextStablereach mpcall crypto
        (coreCodec codec) (mSt st) ⟨.local_ dest mctx ml, mabs⟩ ∧
      st'.extra.first.second.second.clocks = AbstractCore.nextClocks (mSt st)
        ⟨.local_ dest mctx ml, mabs⟩ ∧
      st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      CoreView.mergeNode st'.nodes[dest]!.get!.first.second =
        AbstractCore.nextNodeLocal mpcall crypto (coreCodec codec)
        (mSt st) ⟨.local_ dest mctx ml, mabs⟩
          (CoreView.mergeNode st.nodes[dest]!.get!.first.second) ∧
      st'.time = st.time ∧ st'.delay = st.delay := by
  intro tr st' mpcall
  have hq := query_at_local wf pcall0 cparams crypto codec st tr qy hqv hloc
  have hms := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st tr qy ⟨hloc, hq.1⟩
  dsimp only at hms
  obtain ⟨⟨hmx, hmt, hmd, hmstab⟩, hmlen, hmi, hmatch⟩ := hms
  revert hmatch
  generalize hm : mTr wf pcall0 cparams crypto codec st tr qy = mtr
  intro hmatch
  obtain ⟨mbase, mabs⟩ := mtr
  cases mbase with
  | global _ => exact absurd hmatch id
  | local_ md mctx ml =>
  obtain ⟨hmd', hb, hck, hfe, hde, hsr, hclk, hl, hs, hnode, ht, hdl⟩ := hmatch
  subst hmd'
  refine ⟨mctx, ml, mabs, rfl, hmx, hmt, hmd, hmstab, hmlen, fun i hi =>
    ⟨(hmi i hi).1, fun hs => ?_⟩,
    hck, hfe, hde, hsr, hclk, hl, hs, hnode, ht, hdl⟩
  rw [Option.eq_some_get! ((mSt st).nodes[i]!) (by rw [(hmi i hi).1]; exact hs),
      (hmi i hi).2 hs]

private theorem fetchedCert_checks {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (log : LogAPI.Query) (f : SeqNum × Nat × ValueCertificate)
    (h : ReplicatedLogServiceImplementation.fetchedCert codec evt
        log = some f) : (log.checkCert f.1 f.2.1 1 f.2.2 ()).isSome = true := by
  unfold ReplicatedLogServiceImplementation.fetchedCert at h
  dsimp only at h
  cases hF : ReplicatedLogServiceImplementation.fetched codec evt log with
  | none => rw [hF] at h; exact absurd h (by simp)
  | some fv =>
    rw [hF] at h
    cases h
    unfold ReplicatedLogServiceImplementation.fetched at hF
    dsimp only at hF
    split at hF
    · split at hF
      · split at hF
        · rename_i hv; cases hF; simp [hv]
        · exact absurd hF (by simp)
      · exact absurd hF (by simp)
    · exact absurd hF (by simp)

theorem l_answers_decision {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (x : SeqNum) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False))
    (h4 : match tr.base with
      | .local_ dest _ _ =>
        st.nodes[dest]!.get!.first.second.first.ledger.low ≤ x ∧
            x < st.nodes[dest]!.get!.first.second.first.ledger.exec
      | .global _ => False)
    (h5 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let mtr := mTr wf pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ dest _ _ =>
      (match mtr.base with | .local_ mdest _ _ => mdest =
                            dest | .global _ => False) ∧
      (mSt st).nodes.length = st.nodes.length ∧
          (mSt st).nodes[dest]!.isSome = true ∧
      (let a := AbstractCore.answeredDecision (mSt st) mtr x
       a.isSome = true ∧
       (certX (pcall0.first.first (logCodec codec)) st.extra.first.first.priv x
           a.get!.1 1 a.get!.2).isSome = true)
    | .global _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨base, ext⟩ := tr
  cases base with
  | global g => exact absurd h3 id
  | local_ id ctx lab =>
  have hloc : id < st.nodes.length ∧ st.nodes[id]!.isSome = true := h3
  have hqa := query_at_local wf pcall0 cparams crypto codec st
      ⟨.local_ id ctx lab, ext⟩ qy h2 hloc
  cases qy with
  | none => exact absurd hqa.1 (by simp)
  | some q =>
  have hq :
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st id
      (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ id ctx lab))
        q := hqa.2
  obtain ⟨mctx, ml, mabs, hmtr, _, _, _, _, hmlen, hmi, _⟩ :=
    mc_at (hcore := by core_step_ok) wf pcall0 cparams crypto codec st _ ctx lab ext (some q) h2 hloc
  have hsv :=
      stepViewsM_at (hcore := by core_step_ok) wf pcall0 cparams crypto codec st ⟨.local_ id ctx lab, ext⟩
      (some q) hloc rfl
  unfold StepViewsM at hsv
  dsimp only at hsv
  rw [hmtr] at hsv
  obtain ⟨_, _, ⟨_, _, hctx⟩, _⟩ := hsv
  intro mtr
  have hm2 : mtr = _ := hmtr
  rw [hm2]
  refine ⟨rfl, hmlen, by rw [(hmi _ hloc.1).1]; exact hloc.2, ?_⟩
  have hcs := cCtx_shape3 wf crypto codec ⟨.local_ id ctx lab, ext⟩ q trivial
  dsimp only at hcs
  obtain ⟨_, _, hfet, hdecof, _⟩ := hcs
  subst hctx
  have hmn : (mSt st).nodes[id]!.get! = CoreView.mergeNode st.nodes[id]!.get!.first.second := by
    rw [(hmi _ hloc.1).2 hloc.2]; rfl
  obtain ⟨_, hqp⟩ :=
      query_parts wf pcall0 cparams crypto codec st id _ q hq hloc
  obtain ⟨hpin, _, _, _, _, hqv, _, _⟩ := hqp
  obtain ⟨hmono, hchk, _, hheld, _⟩ :=
      query_parts2 wf pcall0 cparams crypto codec st id _ q hq hloc
  have hih := h1
  obtain ⟨_, _, _, hnodes, _, _, _, _, _, _, hlive, _⟩ := hih
  have hlv := liveInvar_at pcall0 codec st id hlive hloc
  obtain ⟨_, _, hlogd, hent, hfok⟩ := hlv
  have hno := hnodes id hloc
  dsimp only at hno
  have hxlog : x ∈ st.nodes[id]!.get!.first.second.first.ledger.log :=
      hno.1.2.2.2.2.1 x h4
  have hcx : ∀ n e k c, q.first.first.checkCert n e k c () =
      (pcall0.first.first (logCodec codec)).certx st.extra.first.first.priv n e
        k c := hpin.2.2.1
  simp only [AbstractCore.answeredDecision]
  rw [hmn, hfet, hdecof]
  generalize hfc : ReplicatedLogServiceImplementation.fetchedCert codec
    (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ id ctx lab))
      q.first.first = fc
  split
  next hk =>
    rw [Option.isSome_some, Option.get!_some]
    by_cases hf : x ∈ st.nodes[id]!.get!.first.second.first.fetched
    · have := store_keeps (CoreView.mergeNode st.nodes[id]!.get!.first.second) fc x hf
      have hg : ((AbstractCore.store (CoreView.mergeNode st.nodes[id]!.get!.first.second)
          fc).fetched.get x hk)
          = st.nodes[id]!.get!.first.second.first.fetched.get! x := by
        merge_norm
        rw [← this.2]; unfold Dafny.Map.get!; rw
            [Dafny.Map.get_eq_get? _ _ hk]; rfl
      refine ⟨rfl, ?_⟩
      rw [hg]; exact hfok x hf
    · refine ⟨rfl, ?_⟩
      cases fc with
      | none => exact absurd hk hf
      | some f =>
      have hck := fetchedCert_checks codec _ q.first.first f hfc
      by_cases hc : f.1 ≥ st.nodes[id]!.get!.first.second.first.ledger.low ∧
          f.1 ∉ st.nodes[id]!.get!.first.second.first.fetched
      · have hS : (AbstractCore.store (CoreView.mergeNode st.nodes[id]!.get!.first.second)
            (some f)).fetched =
            st.nodes[id]!.get!.first.second.first.fetched.insert f.1
              (f.2.1, f.2.2) := by
          simp only [AbstractCore.store, CoreView.mergeNode_ledger, CoreView.mergeNode_fetched, hc,
            not_false_eq_true, and_self, ↓reduceIte]
        have hx : x = f.1 := by
          have hk' := hk; rw [hS, Dafny.Map.mem_insert] at hk'
          rcases hk' with e | e
          · exact e
          · exact absurd e hf
        have hg : (AbstractCore.store (CoreView.mergeNode st.nodes[id]!.get!.first.second)
            (some f)).fetched.get x hk = (f.2.1, f.2.2) := by
          have e1 : (AbstractCore.store (CoreView.mergeNode st.nodes[id]!.get!.first.second)
              (some f)).fetched.get? x = some (f.2.1, f.2.2) := by
            rw [hS, hx, Dafny.Map.get?_insert]
          rw [Dafny.Map.get_eq_get? _ _ hk] at e1
          exact Option.some.inj e1
        rw [hg, hx]
        unfold certX; rw [← hcx]; exact hck
      · have hS :
            AbstractCore.store (CoreView.mergeNode st.nodes[id]!.get!.first.second) (some f) =
            CoreView.mergeNode st.nodes[id]!.get!.first.second := by
          simp only [AbstractCore.store, CoreView.mergeNode_ledger, CoreView.mergeNode_fetched, hc,
            ↓reduceIte]
        rw [hS] at hk; exact absurd hk hf
  next hk =>
    have hf : x ∉ st.nodes[id]!.get!.first.second.first.fetched := fun hf =>
      hk (store_keeps (CoreView.mergeNode st.nodes[id]!.get!.first.second) fc x hf).1
    have hdone : x ∈ st.nodes[id]!.get!.first.first.done := by
      rcases hlogd x hxlog with e | e
      · exact e
      · exact absurd e hf
    obtain ⟨w, hw, hcw⟩ := (hheld).1 x hdone
    have hwt : w ≤ st.nodes[id]!.get!.first.second.second.top := hent (x, w) hw
    have htop : q.first.second.second.top () = st.nodes[id]!.get!.first.second.second.top :=
        hqv.2.2.2.1
    have hst : stepTop codec
        (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ id ctx lab))
        q ≥ st.nodes[id]!.get!.first.second.second.top := by
      unfold stepTop; dsimp only; split <;> tomega
    have hsome := hmono x w _ ⟨Nat.le_trans hwt hst, hcw⟩
    exact ⟨hsome, (hchk x _ hsome).2⟩

theorem vh_l_cop {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (h : NodeID) (k : NodeID × NodeID × SeqNum)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False))
    (h3 : VhLFacts wf pcall0 codec st
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_)
    (h4 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true)
    (h5 : k = (gLeader st, h, rb st) ∧
      ¬ AbstractCore.DeliversVote
        (mpc pcall0 codec) crypto (mSt st)
        (mTr wf pcall0 cparams crypto codec st tr qy) k) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    CkOk st st' k ∧
    (¬ Dafny.IMap.Mem st'.extra.first.second.first.ckreach k →
        dueBound st' (gLeader st) ≤ dueBound st (gLeader st)) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  intro st'
  obtain ⟨base, ext⟩ := tr
  cases base with
  | global g => exact absurd h2 id
  | local_ dest ctx lab =>
  have hd : dest = gLeader st := h2
  subst hd
  obtain ⟨hfr, hlen, hsome, hp0, hpw, hsh, hsh', hgi, hgi', hti, hti', hcf,
    hcf', hstab, hdue, hdec, hex, hex', hrlm, hrbm, hoth⟩ := h3
  have hloc : gLeader st < st.nodes.length ∧ st.nodes[gLeader st]!.isSome =
      true := h1.2.2.1
  have hq :=
      query_at_local wf pcall0 cparams crypto codec st _ qy h1.1.1.2.1 hloc
  have hms := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lab, ext⟩ qy ⟨hloc, hq.1⟩
  dsimp only at hms
  obtain ⟨⟨hmx, hmt, hmd, hmstab⟩, hmlen, hmi, hmatch⟩ := hms
  obtain ⟨hk, hndv⟩ := h5
  subst hk
  revert hndv hmatch
  generalize mTr wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx lab, ext⟩ qy = mtr
  intro hmatch hndv
  obtain ⟨mbase, mabs⟩ := mtr
  cases mbase with
  | global _ => exact absurd hmatch id
  | local_ md mctx ml =>
  obtain ⟨hmd', hbase, hck, _, _, _, hclk, _, _, hnode, _, _⟩ := hmatch
  subst hmd'
  have hmloc : gLeader st < (mSt st).nodes.length ∧
      (mSt st).nodes[gLeader st]!.isSome = true :=
    ⟨by rw [hmlen]; exact hloc.1, by rw [(hmi _ hloc.1).1]; exact hloc.2⟩
  have hhloc : h < (mSt st).nodes.length ∧ (mSt st).nodes[h]!.isSome = true :=
    ⟨by rw [hmlen]; exact h4.1, by rw [(hmi _ h4.1).1]; exact h4.2⟩
  obtain ⟨hk1, hk2, hk3⟩ :=
    ck_kept (mpc pcall0 codec) crypto (coreCodec codec)
    (mSt st) ⟨.local_ (gLeader st) mctx ml, mabs⟩ (gLeader st, h, rb st)
      hmloc hhloc hndv
  have hst' : st'.extra.first.second.first.ckreach = AbstractCore.nextCkreach
      (mpc pcall0 codec)
      crypto (coreCodec codec) (mSt st)
        ⟨.local_ (gLeader st) mctx ml, mabs⟩ := hck
  rw [hmx] at hk1 hk2
  rw [hmt, hmd] at hk2 hk3
  rw [hmstab] at hk3
  rw [← hst'] at hk1 hk2 hk3
  refine ⟨⟨hk1, fun hm => le_of_eq (hk2 hm)⟩, fun hnm => ?_⟩
  set mn := CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second with hmn
  have hmnode : (mSt st).nodes[gLeader st]! = some mn := by
    rw [Option.eq_some_get! _ hmloc.2, (hmi _ hloc.1).2 hloc.2]
  have hsnap := snaps_at_rb st ⟨hti, hfr.1, hp0⟩ hex
  have hlowrb : mn.ledger.low < rb st := by
    show rLo st < rb st; unfold rb; tomega
  by_cases htd :
      AbstractCore.TicksDue (mSt st) ⟨.local_ (gLeader st) mctx ml, mabs⟩
      mn
  · have hsv := mc_vote_due (mSt st) ⟨.local_ (gLeader st) mctx ml, mabs⟩ mn
      (gLeader st, h, rb st) ⟨hmloc.1, hmnode⟩ htd ⟨rfl, hsnap, hlowrb, hex⟩
    exact absurd (hk3 ⟨hstab, hsv⟩).1 hnm
  · have hclkd : AbstractCore.Clocked mn :=
      Or.inr (map_size_pos _ _ hsnap)
    rcases mc_due_step (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ (gLeader st) mctx ml, mabs⟩ mn ⟨trivial, hclkd⟩ with htd' | hle
    · exact absurd htd' htd
    · dsimp only at hle
      obtain ⟨hl, hl', hg, hlo, ht, hdl, hpar⟩ := hfr
      unfold dueBound
      merge_norm
      rw [hnode]
      simp only [mergeX_clocks, mergeX_params]
      rw [hclk, hpar, hdl]
      rw [hmx, hmd] at hle
      leaf_norm at hle ⊢
      exact hle

private theorem askS_le_nxt {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) : askS st h ≤ nextFH st h + st.delay + 2 := by
  dsimp only [askS]; split
  · exact min2_le_right' _ _
  · exact le_refl _

private theorem nextFH_le {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) : nextFH st h ≤ cop st h + cm st := by
  dsimp only [nextFH]; split
  · exact Nat.le_add_right _ _
  · exact le_refl _

private theorem cop_ge_time {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) : st.time ≤ cop st h := by
  unfold cop; exact le_max2_right' _ _

private theorem askS_ge_time {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) : st.time ≤ askS st h := by
  have hn : st.time ≤ nextFH st h + st.delay + 2 := by
    have := cop_ge_time st h
    dsimp only [nextFH]; split <;> tomega
  dsimp only [askS]; split
  next hne =>
    have hs := (gMin_spec (fAsksL st h)).2 hne
    have hall : ∀ y ∈ fAsksL st h, st.time ≤ y := by
      intro y hy; simp only [fAsksL, Finset.mem_image] at hy
      obtain ⟨s, _, hs⟩ := hy; rw [← hs]; exact le_max2_right' _ _
    have hm : st.time ≤ gMin (fAsksL st h) := hall _ hs.1
    unfold min2; split <;> tomega
  · exact hn

private theorem catS_ans {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID)
    (ha : AnsHAny st h) : catS st h = min2 (max2 (ansH st h + 1) st.time)
      (max2 (askS st h) (rll st h + ask2 st) + st.delay + 1) := by
  unfold catS; simp only [ha, ↓reduceIte]

private theorem catS_noans {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) (ha : ¬ AnsHAny st h) :
    catS st h = max2 (askS st h) (rll st h + ask2 st) + st.delay + 1 := by
  unfold catS; simp only [ha, ↓reduceIte]

private theorem catD_ans {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (h : NodeID) (s : Nat) (ha : DAnsAny pcall0 codec st h s) :
    catD pcall0 codec st h s =
      min2 (max2 (dAns pcall0 codec st h s + 1) st.time) (c1 st h s) := by
  unfold catD; simp only [ha, ↓reduceIte]

private theorem catD_noans {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (h : NodeID) (s : Nat) (ha : ¬ DAnsAny pcall0 codec st h s) :
    catD pcall0 codec st h s = c1 st h s := by
  unfold catD; simp only [ha, ↓reduceIte]

private theorem catS_le_c {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) :
    catS st h ≤ max2 (askS st h) (rll st h + ask2 st) + st.delay + 1 := by
  dsimp only [catS]; split
  · exact min2_le_right' _ _
  · exact le_refl _

theorem rll_limited {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID)
    (mn : AbstractCore.Node) (now : Time)
    (h1 : LOk st ∧ mn = CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)
    (h2 : ¬ AbstractCore.MayAnswer mn st.extra.first.second.second.params h
        now ∧ st.time ≤ now + st.delay + 1) : rll st h ≥ st.time + 1 := by
  obtain ⟨_, rfl⟩ := h1
  obtain ⟨hm, ht⟩ := h2
  unfold AbstractCore.MayAnswer at hm
  simp only [not_or, not_not, not_lt] at hm
  obtain ⟨ha, hlow, hdur⟩ := hm
  leaf_norm at ha hlow hdur
  unfold rll rLo
  simp only []
  rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨ha, hlow⟩ hn)]
  unfold Time at *
  tomega

theorem catS_limited {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : NodeID) (h1 : RFrame st st')
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true)
    (h3 : rll st h ≥ st.time + 1 ∧ rll st' h = rll st h)
    (h4 : cop st' h ≤ st.time + cm st) (h5 : ∀ y : Nat, y ≥ rLo st ∧
      Dafny.IMap.Mem st.extra.first.second.first.stablereach (h, y) →
      Dafny.IMap.Mem st'.extra.first.second.first.stablereach (h, y) ∧
        (st'.extra.first.second.first.stablereach (h, y)).get! ≤
        (st.extra.first.second.first.stablereach (h, y)).get!) :
    catS st' h ≤ catS st h := by
  obtain ⟨hl, hl', hg, hlo, ht, hd, hp⟩ := h1
  have hcm : cm st' = cm st := by unfold cm; rw [hp, hd]
  have ha2 : ask2 st' = ask2 st := by unfold ask2; rw [hcm, hd]
  have hask : askS st' h ≤ nextFH st' h + st.delay + 2 := hd ▸ askS_le_nxt st' h
  have hnf : nextFH st' h ≤ cop st' h + cm st := hcm ▸ nextFH_le st' h
  have hc' : max2 (askS st' h) (rll st' h + ask2 st') + st'.delay + 1 =
      rll st h + ask2 st + st.delay + 1 := by
    rw [h3.2, ha2, hd]; unfold max2; unfold ask2 at *; split <;> tomega
  have hcs := catS_le_c st' h
  rw [hc'] at hcs
  have hc : rll st h + ask2 st + st.delay + 1 ≤
      max2 (askS st h) (rll st h + ask2 st) + st.delay + 1 := by
    have := le_max2_right' (askS st h) (rll st h + ask2 st); tomega
  by_cases han : AnsHAny st h
  · obtain ⟨han', hle⟩ := ansH_mono st st' h ⟨hl, hl', hlo⟩ h5 han
    rw [catS_ans st h han]
    have e2 : catS st' h ≤ max2 (ansH st' h + 1) st.time := by
      rw [catS_ans st' h han', ht]; exact min2_le_left' _ _
    exact le_min2' (Nat.le_trans e2 (max2_mono' (by tomega) (le_refl _)))
        (by tomega)
  · rw [catS_noans st h han]; tomega

theorem catS_answered {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : NodeID) (h1 : RFrame st st')
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true)
    (h3 : Dafny.IMap.Mem st'.extra.first.second.first.stablereach (h, rLo st) ∧
      (st'.extra.first.second.first.stablereach (h, rLo st)).get! ≤
        st.time + st.delay) (h4 : ∀ y : Nat, y ≥ rLo st ∧
      Dafny.IMap.Mem st.extra.first.second.first.stablereach (h, y) →
      Dafny.IMap.Mem st'.extra.first.second.first.stablereach (h, y) ∧
        (st'.extra.first.second.first.stablereach (h, y)).get! ≤
        (st.extra.first.second.first.stablereach (h, y)).get!) :
    catS st' h ≤ catS st h := by
  obtain ⟨hl, hl', hg, hlo, ht, hd, hp⟩ := h1
  obtain ⟨han', hle'⟩ := ansH_new st' h (rLo st) hl' ⟨by tomega, h3.1⟩
  have h3' : (st'.extra.first.second.first.stablereach (h, rLo st)).get! ≤
      @HAdd.hAdd Nat Nat Nat _ st.time st.delay := h3.2
  have hs : askS st h ≥ st.time := askS_ge_time st h
  have hc : st.time + st.delay + 1 ≤ max2 (askS st h) (rll st h + ask2 st) +
      st.delay + 1 := by
    have := le_max2_left' (askS st h) (rll st h + ask2 st); tomega
  have hcs' : catS st' h ≤ max2 (ansH st' h + 1) st.time := by
    rw [catS_ans st' h han', ht]; exact min2_le_left' _ _
  have hb : max2 (ansH st' h + 1) st.time ≤ st.time + st.delay + 1 :=
    max2_le' (by tomega) (by tomega)
  by_cases han : AnsHAny st h
  · obtain ⟨_, hle⟩ := ansH_mono st st' h ⟨hl, hl', hlo⟩ h4 han
    rw [catS_ans st h han]
    exact le_min2' (Nat.le_trans hcs' (max2_mono' (by tomega) (le_refl _)))
        (by tomega)
  · rw [catS_noans st h han]; tomega

theorem catD_answered {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st st' : State P1 P2 P4) (h : NodeID)
    (k : NodeID × SeqNum × Nat × ValueCertificate) (h1 : RFrame st st')
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true)
    (h3 : k.1 = h ∧ Dafny.IMap.Mem st'.extra.first.second.first.decreach k ∧
      (st'.extra.first.second.first.decreach k).get! ≤ st.time + st.delay ∧
      DecOk pcall0 codec st' k)
    (h4 : ∀ k' : NodeID × SeqNum × Nat × ValueCertificate,
        Dafny.IMap.Mem st.extra.first.second.first.decreach k' ∧ k'.1 = h ∧
        k'.2.1 = k.2.1 ∧ DecOk pcall0 codec st k' →
      Dafny.IMap.Mem st'.extra.first.second.first.decreach k' ∧
        (st'.extra.first.second.first.decreach k').get! ≤
        (st.extra.first.second.first.decreach k').get! ∧ DecOk pcall0 codec st' k') :
    catD pcall0 codec st' h k.2.1 ≤ catD pcall0 codec st h k.2.1 := by
  obtain ⟨hl, hl', hg, hlo, ht, hd, hp⟩ := h1
  obtain ⟨hk1, hm, hdl, hok⟩ := h3
  replace hdl : (st'.extra.first.second.first.decreach k).get! ≤
      @HAdd.hAdd Nat Nat Nat _ st.time st.delay := hdl
  obtain ⟨han', hle'⟩ := dAns_new pcall0 codec st' k ⟨hm, hok⟩
  rw [hk1] at han' hle'
  have hc1 : st.time + st.delay + 1 ≤ c1 st h k.2.1 := by
    have h0 := cop_ge_time st h
    have hn : st.time ≤ nextFH st h := by dsimp only [nextFH]; split <;> tomega
    dsimp only [c1]; split
    · have := le_max2_right'
          (((st.extra.first.second.first.fetchreach (h, gLeader st, k.2.1)).get! + 1))
          st.time
      unfold min2; split <;> tomega
    · tomega
  have hcs' : catD pcall0 codec st' h k.2.1 ≤
      max2 (dAns pcall0 codec st' h k.2.1 + 1) st.time := by
    rw [catD_ans pcall0 codec st' h _ han', ht]; exact min2_le_left' _ _
  have hb : max2 (dAns pcall0 codec st' h k.2.1 + 1) st.time ≤ st.time +
      st.delay + 1 := max2_le' (by tomega) (by tomega)
  by_cases han : DAnsAny pcall0 codec st h k.2.1
  · obtain ⟨_, hle⟩ := dAns_mono pcall0 codec st st' h k.2.1 h4 han
    rw [catD_ans pcall0 codec st h _ han]
    exact le_min2' (Nat.le_trans hcs' (max2_mono' (by tomega) (le_refl _)))
        (by tomega)
  · rw [catD_noans pcall0 codec st h _ han]; tomega

theorem vh_lv_cop {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (h : NodeID)
    (h1 : VhLCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        h ∉ AbstractCore.votes (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)
        (rb st))
    (h3 : h = gLeader st ∨ st.nodes[h]!.get!.first.second.first.ledger.exec ≥ rb st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    h ∈ AbstractCore.votes (CoreView.mergeNode st'.nodes[gLeader st]!.get!.first.second)
      (rb st) ∨ vCop st' h ≤ vCop st h := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  intro st'
  obtain ⟨h1g, h1d, h1f⟩ := h1
  obtain ⟨base, ext⟩ := tr
  cases base with
  | global g => exact absurd h1d id
  | local_ dest ctx lab =>
  have hd : dest = gLeader st := h1d
  subst hd
  have hloc : gLeader st < st.nodes.length ∧ st.nodes[gLeader st]!.isSome =
      true := h1g.2.2.1
  obtain ⟨mctx, ml, mabs, hmtr, hmx, hmt, hmd, hmstab, hmlen, hmi, hck, _, _, _,
    _, _, _, hnode,
    _, _⟩ := mc_at (hcore := hcore) wf pcall0 cparams crypto codec st _ ctx lab ext qy
      h1g.1.1.2.1 hloc
  have h1f' := h1f
  obtain ⟨hfr, hlen, hsome, hp0, hpw, _, _, _, _, _, _, _, _, hstab, hdue, _,
    hex, _, _, hrbm, hoth⟩ := h1f
  have hmn := (hmi _ hloc.1).2 hloc.2
  have hhm : h < (mSt st).nodes.length ∧ (mSt st).nodes[h]!.isSome = true :=
    ⟨by rw [hmlen]; exact h2.1, by rw [(hmi _ h2.1).1]; exact h2.2.1⟩
  have hlm : gLeader st < (mSt st).nodes.length ∧
      (mSt st).nodes[gLeader st]!.isSome = true :=
    ⟨by rw [hmlen]; exact hloc.1, by rw [(hmi _ hloc.1).1]; exact hloc.2⟩
  have hlowrb : st.nodes[gLeader st]!.get!.first.second.first.ledger.low < rb st := by
    show rLo st < rb st; unfold rb; tomega
  by_cases hdv :
      AbstractCore.DeliversVote (mpc pcall0 codec)
      crypto (mSt st)
      (mTr wf pcall0 cparams crypto codec st ⟨.local_ (gLeader st) ctx lab, ext⟩
          qy) (h, gLeader st, rb st)
  · left
    rw [hmtr] at hdv
    have hcount :=
      mc_counts_at (mpc pcall0 codec) crypto (mSt st)
      ⟨.local_ (gLeader st) mctx ml, mabs⟩
        (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) h (rb st) trivial hdv
      ⟨hhm.1, hlowrb, by
        rw [hmx]
        have e : rb st = rLo st + period st := rfl
        have e2 : rLo st = st.nodes[gLeader st]!.get!.first.second.first.ledger.low :=
            rfl
        have e3 : period st = st.extra.first.second.second.params.period := rfl
        leaf_norm
        tomega⟩
      ⟨by rw [hmx]; exact hp0, by rw [hmx]; exact hrbm, h2.2.2⟩
    obtain ⟨⟨hnt, hni⟩, hcv, hcv1, hcv2⟩ := hcount
    have hlow' : (AbstractCore.nextNodeLocal
        (mpc pcall0 codec) crypto
        (coreCodec codec) (mSt st) ⟨.local_ (gLeader st) mctx ml, mabs⟩
        (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)).ledger.low < rb st := by
      rw [← hnode]
      leaf_norm
      have : rLo st' = rLo st := hfr.2.2.2.1
      unfold rLo at this; rw [hfr.2.2.1] at this
      rw [this]; exact hlowrb
    have hvs := (mc_votes_step (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st) ⟨.local_ (gLeader st) mctx ml, mabs⟩
        (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) (rb st) trivial hlow').2
      ⟨hnt, hni, hcv, hcv2⟩
    rw [hcv1, ← hnode] at hvs
    exact hvs
  · right
    have hcko : CkOk st st' (h, gLeader st, rb st) ∧
        (¬ Dafny.IMap.Mem st'.extra.first.second.first.ckreach
          (h, gLeader st, rb st) → dueBound st' h ≤ dueBound st h) := by
      by_cases hhl : h = gLeader st
      · subst hhl
        exact vh_l_cop wf pcall0 cparams crypto codec st _ qy src at_ cnt _ _ h1g
          h1d h1f' ⟨h2.1, h2.2.1⟩ ⟨rfl, hdv⟩
      · rw [hmtr] at hdv
        obtain ⟨hk1, hk2, _⟩ :=
          ck_kept (mpc pcall0 codec) crypto
          (coreCodec codec) (mSt st) ⟨.local_ (gLeader st) mctx ml, mabs⟩
            (h, gLeader st, rb st) hlm hlm hdv
        rw [hmx] at hk1 hk2
        rw [hmt, hmd] at hk2
        rw [← hck] at hk1 hk2
        exact ⟨⟨hk1, fun hm => le_of_eq (hk2 hm)⟩, fun _ => le_of_eq
            (hoth h ⟨h2.1, h2.2.1, hhl⟩).2⟩
    exact vCop_mono st st' h hfr ⟨h2.1,
      h2.2.1, by rw [hlen]; exact h2.1, by rw [hsome _ h2.1]; exact h2.2.1⟩
      hcko.1 hcko.2 (hdue h ⟨h2.1, h2.2.1⟩)

private theorem rll_frame {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : NodeID) (hrlo : rLo st' = rLo st)
    (hp : st'.extra.first.second.second.params = st.extra.first.second.second.params)
    (hd : st'.delay = st.delay)
    (ha : (st'.nodes[gLeader st']!.get!.first.second.first.answered).get? h =
      (st.nodes[gLeader st]!.get!.first.second.first.answered).get? h) :
    rll st' h = rll st h := by
  unfold rll
  simp only [Dafny.Map.mem_iff_get?_isSome, Dafny.Map.get!, ha, hrlo, hp, hd]

theorem vh_l_catS {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (h : NodeID)
    (h1 : VhLCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧ h ≠ gLeader st) :
    catS (nextState wf pcall0 cparams crypto codec st tr qy) h ≤ catS st h := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨h1g, h1d, h1f⟩ := h1
  obtain ⟨base, ext⟩ := tr
  cases base with
  | global g => exact absurd h1d id
  | local_ dest ctx lab =>
  have hd : dest = gLeader st := h1d
  subst hd
  have hloc : gLeader st < st.nodes.length ∧ st.nodes[gLeader st]!.isSome =
      true := h1g.2.2.1
  obtain ⟨mctx, ml, mabs, hmtr, hmx, hmt, hmd, hmstab, hmlen, hmi, _, hfe, _,
    hsr, _, _, _, hnode,
    _, _⟩ := mc_at (hcore := hcore) wf pcall0 cparams crypto codec st _ ctx lab ext qy
      h1g.1.1.2.1 hloc
  have h1f' := h1f
  obtain ⟨hfr, hlen, hsome, hp0, hpw, _, _, hgi, hgi', hti, hti', hcf, hcf',
    hstab, hdue, _, hex, _, _, hrbm, hoth⟩ := h1f
  generalize hst' : nextState wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lab, ext⟩ qy = st' at *
  obtain ⟨hl, hl', hg, hlo, ht, hdl, hpar⟩ := hfr
  have hfr : RFrame st st' := ⟨hl, hl', hg, hlo, ht, hdl, hpar⟩
  have hmn := (hmi _ hloc.1).2 hloc.2
  have hhm : h < (mSt st).nodes.length ∧ (mSt st).nodes[h]!.isSome = true :=
    ⟨by rw [hmlen]; exact h2.1, by rw [(hmi _ h2.1).1]; exact h2.2.1⟩
  have hlm : gLeader st < (mSt st).nodes.length ∧
      (mSt st).nodes[gLeader st]!.isSome = true :=
    ⟨by rw [hmlen]; exact hloc.1, by rw [(hmi _ hloc.1).1]; exact hloc.2⟩
  have hh' : h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true :=
    ⟨by rw [hlen]; exact h2.1, by rw [hsome _ h2.1]; exact h2.2.1⟩
  have hhn := hoth h ⟨h2.1, h2.2.1, h2.2.2⟩
  have hndv : ¬ AbstractCore.DeliversVote
      (mpc pcall0 codec) crypto (mSt st)
      (mTr wf pcall0 cparams crypto codec st
          ⟨.local_ (gLeader st) ctx lab, ext⟩ qy)
      (gLeader st, h, rb st) := by
    rw [hmtr]; intro hv; exact h2.2.2 hv.1.symm
  have hcop := vh_l_cop wf pcall0 cparams crypto codec st _ qy src at_ cnt h _ h1g
    h1d (hst' ▸ h1f') ⟨h2.1, h2.2.1⟩ ⟨rfl, hndv⟩
  rw [hst'] at hcop
  have hcm := cop_mono st st' h hfr hcop.1 hcop.2 (hdue _ hloc)
  have hcin := (cop_in st' h ⟨hgi', hcf', hti'⟩ hl').2
  have hcmeq : cm st' = cm st := by unfold cm; rw [hpar, hdl]
  rw [ht, hcmeq] at hcin
  have hst : ∀ y : Nat, y ≥ rLo st ∧
      Dafny.IMap.Mem st.extra.first.second.first.stablereach (h, y) →
      Dafny.IMap.Mem st'.extra.first.second.first.stablereach (h, y) ∧
        (st'.extra.first.second.first.stablereach (h, y)).get! ≤
          (st.extra.first.second.first.stablereach (h, y)).get! := by
    intro y hy
    have := (st_kept (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ (gLeader st) mctx ml, mabs⟩ (h, y) hlm hhm (by
        intro hv; exact h2.2.2 hv.1.symm)).1
    rw [hmx, ← hsr] at this
    exact this hy.2
  have hmn' : (mSt st).nodes[gLeader st]!.get! =
      CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second := by rw [hmn]; rfl
  have hfnow := mcNow_fresh st (mSt st) ⟨.local_ (gLeader st) mctx ml, mabs⟩
    (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) hcf hloc ⟨hmx, hmt⟩
  by_cases hA : ¬ (match (generalizing := false)
      ml with | .timeout _ => True | _ => False) ∧
      AbstractCore.staleAsker (mpc pcall0 codec)
        (mSt st).extra.priv
        (mSt st).nodes.length (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)
          (gLeader st)
        (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) mctx ml)) =
          some h ∧
      AbstractCore.MayAnswer (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)
        (mSt st).extra.params h
        (mcNow (mSt st) ⟨.local_ (gLeader st) mctx ml, mabs⟩
            (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second))
  swap
  · have hans :=
      next_answered_at (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      (gLeader st) mctx ml mabs (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) h hA
    rw [← hnode] at hans
    by_cases hB : ∃ s : Nat, s < rLo st ∧
        (match EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ (gLeader st) mctx ml) with
         | .message msg _ =>
            (mpc pcall0 codec).fetch msg = some (h, s)
         | _ => False)
    ·
      obtain ⟨s, hs, hf⟩ := hB
      have hrll : rll st' h = rll st h :=
          rll_frame st st' h hlo hpar hdl (by rw [hg]; exact hans)
      have hna : ¬ AbstractCore.MayAnswer
          (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) st.extra.first.second.second.params h
          (mcNow (mSt st) ⟨.local_ (gLeader st) mctx ml, mabs⟩
              (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)) := by
        intro hm
        apply hA
        cases ml with
        | timeout _ => exact hf.elim
        | interrupt => exact hf.elim
        | message c sr msg p =>
          refine ⟨fun h => h, ?_, by rw [hmx]; exact hm⟩
          simp only [EnumeratedNetwork.transitionEvent] at hf ⊢
          unfold AbstractCore.staleAsker
          dsimp only
          rw [hf, ite_eq_left ⟨rfl, by rw [hmlen]; exact h2.1, hs⟩]
          rfl
      have hlim := rll_limited st h (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second) _
          ⟨hl, rfl⟩ ⟨hna, hfnow⟩
      exact catS_limited st st' h hfr ⟨h2.1, h2.2.1, hh'.1, hh'.2⟩
          ⟨hlim, hrll⟩ hcin hst
    ·
      have hfk : ∀ s : Nat, s < rLo st ∧
          Dafny.IMap.Mem st.extra.first.second.first.fetchreach (h, gLeader st, s) →
          Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (h, gLeader st, s) ∧
            (st'.extra.first.second.first.fetchreach (h, gLeader st, s)).get! ≤
              (st.extra.first.second.first.fetchreach (h, gLeader st, s)).get! := by
        intro s hs
        have := (fetch_kept (mpc pcall0 codec) crypto
          (coreCodec codec) (mSt st)
          ⟨.local_ (gLeader st) mctx ml, mabs⟩ (h, gLeader st, s) hlm hlm (by
            intro hf
            apply hB
            refine ⟨s, hs.1, ?_⟩
            revert hf
            cases EnumeratedNetwork.transitionEvent crypto
                (EnumeratedNetwork.Transition.local_ (gLeader st) mctx ml) with
            | message msg _ => exact fun hf => hf.2
            | _ => exact fun hf => hf.elim)).1
        rw [hmx, ← hfe] at this
        exact this hs.2
      have hrll : rll st' h = rll st h :=
          rll_frame st st' h hlo hpar hdl (by rw [hg]; exact hans)
      have hnf :=
          nextFH_mono st st' h hfr ⟨h2.1, h2.2.1, hh'.1, hh'.2⟩ ⟨hhn.1, hcm⟩
      have has :=
          askS_mono st st' h hfr ⟨h2.1, h2.2.1, hh'.1, hh'.2⟩ hfk (Or.inl hnf)
      exact catS_mono st st' h hfr ⟨h2.1, h2.2.1, hh'.1, hh'.2⟩
          ⟨has, le_of_eq hrll⟩ hst
  ·
    have hss : AbstractCore.SendsStable
        (mpc pcall0 codec) crypto (mSt st)
        ⟨.local_ (gLeader st) mctx ml, mabs⟩
          (h, st.nodes[gLeader st]!.get!.first.second.first.ledger.low) := by
      refine Or.inl ?_
      show _ ∧ _ ∧ _
      rw [hmn']
      exact ⟨hA.2.1, hA.2.2, rfl⟩
    have := (st_kept (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st) ⟨.local_ (gLeader st) mctx ml, mabs⟩
        (h, st.nodes[gLeader st]!.get!.first.second.first.ledger.low) hlm hhm
      (by intro hv; exact h2.2.2 hv.1.symm)).2.2
        ⟨by rw [hmstab]; exact hstab, hss⟩
    rw [hmt, hmd, ← hsr] at this
    exact catS_answered st st' h hfr ⟨h2.1, h2.2.1, hh'.1, hh'.2⟩ this hst

theorem vh_l_catD {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (h : NodeID)
    (h1 : VhLCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧ h ≠ gLeader st)
    (h3 : rLo st ≤ st.nodes[h]!.get!.first.second.first.ledger.exec ∧
        st.nodes[h]!.get!.first.second.first.ledger.exec < rb st) :
    let x := st.nodes[h]!.get!.first.second.first.ledger.exec
    catD pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) h x ≤
      catD pcall0 codec st h x := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  intro x
  obtain ⟨h1g, h1d, h1f⟩ := h1
  obtain ⟨base, ext⟩ := tr
  cases base with
  | global g => exact absurd h1d id
  | local_ dest ctx lab =>
  have hd : dest = gLeader st := h1d
  subst hd
  have hloc : gLeader st < st.nodes.length ∧ st.nodes[gLeader st]!.isSome =
      true := h1g.2.2.1
  have hshape := (mTr_shape wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx lab, ext⟩ qy).2.2
  obtain ⟨mctx, ml, mabs, hmtr, hmx, hmt, hmd, hmstab, hmlen, hmi, _, hfe, hde,
    _, _, _, _, hnode,
    _, _⟩ := mc_at (hcore := hcore) wf pcall0 cparams crypto codec st _ ctx lab ext qy
      h1g.1.1.2.1 hloc
  have h1f' := h1f
  obtain ⟨hfr, hlen, hsome, hp0, hpw, _, _, hgi, hgi', hti, hti', hcf, hcf',
    hstab, hdue, hdec, hex, _, _, hrbm, hoth⟩ := h1f
  have hLA := fun hnt => l_answers_decision wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lab, ext⟩ qy x h1g.1.1.1 h1g.1.1.2.1 hloc
    ⟨by show rLo st ≤ x; exact h3.1, by have : rb st ≤ _ := hex; tomega⟩ hnt
  rw [hmtr] at hshape hLA
  generalize hst' : nextState wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx lab, ext⟩ qy = st' at *
  obtain ⟨hl, hl', hg, hlo, ht, hdl, hpar⟩ := hfr
  have hfr : RFrame st st' := ⟨hl, hl', hg, hlo, ht, hdl, hpar⟩
  have hhm : h < (mSt st).nodes.length ∧ (mSt st).nodes[h]!.isSome = true :=
    ⟨by rw [hmlen]; exact h2.1, by rw [(hmi _ h2.1).1]; exact h2.2.1⟩
  have hlm : gLeader st < (mSt st).nodes.length ∧
      (mSt st).nodes[gLeader st]!.isSome = true :=
    ⟨by rw [hmlen]; exact hloc.1, by rw [(hmi _ hloc.1).1]; exact hloc.2⟩
  have hh' : h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true :=
    ⟨by rw [hlen]; exact h2.1, by rw [hsome _ h2.1]; exact h2.2.1⟩
  have hhn := hoth h ⟨h2.1, h2.2.1, h2.2.2⟩
  have hndv : ¬ AbstractCore.DeliversVote
      (mpc pcall0 codec) crypto (mSt st)
      (mTr wf pcall0 cparams crypto codec st
          ⟨.local_ (gLeader st) ctx lab, ext⟩ qy)
      (gLeader st, h, rb st) := by
    rw [hmtr]; intro hv; exact h2.2.2 hv.1.symm
  have hcop := vh_l_cop wf pcall0 cparams crypto codec st _ qy src at_ cnt h _ h1g
    h1d (hst' ▸ h1f') ⟨h2.1, h2.2.1⟩ ⟨rfl, hndv⟩
  rw [hst'] at hcop
  have hcm := cop_mono st st' h hfr hcop.1 hcop.2 (hdue _ hloc)
  have hdk : ∀ k : NodeID × SeqNum × Nat × ValueCertificate,
      Dafny.IMap.Mem st.extra.first.second.first.decreach k ∧ k.1 = h ∧ k.2.1 = x ∧
        DecOk pcall0 codec st k →
      Dafny.IMap.Mem st'.extra.first.second.first.decreach k ∧
        (st'.extra.first.second.first.decreach k).get! ≤
        (st.extra.first.second.first.decreach k).get! ∧ DecOk pcall0 codec st' k := by
    rintro k ⟨hm, hk1, _, hok⟩
    have := (dec_kept (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ (gLeader st) mctx ml, mabs⟩ k hlm (by rw [hk1]; exact hhm) (by
        revert hk1
        cases EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ (gLeader st) mctx ml) with
        | message msg _ => exact fun hk1 hv => h2.2.2 (hv.1.trans hk1).symm
        | _ => exact fun _ hv => hv.elim)).1
    rw [hmx, ← hde] at this
    exact ⟨(this hm).1, (this hm).2, hdec k hok⟩
  by_cases hB : (match (generalizing := false) EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ (gLeader st) mctx ml) with
      | .message msg _ =>
         (mpc pcall0 codec).fetch msg = some (h, x)
      | _ => False)
  ·
    cases ml with
    | timeout _ => exact hB.elim
    | interrupt => exact hB.elim
    | message c sr msg p =>
    cases lab with
    | timeout _ => exact hshape.elim
    | interrupt => exact hshape.elim
    | message c' sr' msg' p' =>
    obtain ⟨_, _, _, ha, hcert⟩ := hLA (fun hh => hh)
    have hmn' : (mSt st).nodes[gLeader st]!.get! =
        CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second := by
      rw [(hmi _ hloc.1).2 hloc.2]; rfl
    have hsd : AbstractCore.SendsDecision
        (mpc pcall0 codec) crypto (mSt st)
        ⟨.local_ (gLeader st) mctx (.message c sr msg p), mabs⟩
        (h, x, (AbstractCore.answeredDecision (mSt st)
          ⟨.local_ (gLeader st) mctx (.message c sr msg p), mabs⟩ x).get!.1,
          (AbstractCore.answeredDecision (mSt st)
          ⟨.local_ (gLeader st) mctx (.message c sr msg p), mabs⟩
            x).get!.2) := by
      simp only [AbstractCore.SendsDecision, EnumeratedNetwork.transitionEvent]
      refine ⟨hB, hhm.1, ?_, ?_⟩
      · rw [hmn']; exact h3.1
      · exact Option.eq_some_get! _ ha
    have hdr := (dec_kept (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ (gLeader st) mctx (.message c sr msg p), mabs⟩ _ hlm hhm (by
        intro hv; exact h2.2.2 hv.1.symm)).2.2
            ⟨by rw [hmstab]; exact hstab, hsd⟩
    rw [hmt, hmd, ← hde] at hdr
    exact catD_answered pcall0 codec st st' h _ hfr ⟨h2.1, h2.2.1, hh'.1, hh'.2⟩
      ⟨rfl, hdr.1, hdr.2, hdec _ hcert⟩ hdk
  · have hfk := (fetch_kept (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ (gLeader st) mctx ml, mabs⟩ (h, gLeader st, x) hlm hlm (by
        intro hf
        apply hB
        revert hf
        cases EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ (gLeader st) mctx ml) with
        | message msg _ => exact fun hf => hf.2
        | _ => exact fun hf => hf.elim)).1
    rw [hmx, ← hfe] at hfk
    have hnf :=
        nextFH_mono st st' h hfr ⟨h2.1, h2.2.1, hh'.1, hh'.2⟩ ⟨hhn.1, hcm⟩
    have hc1 :=
        c1_mono st st' h x hfr ⟨h2.1, h2.2.1, hh'.1, hh'.2⟩ hfk (Or.inl hnf)
    exact catD_mono pcall0 codec st st' h x hfr
        ⟨h2.1, h2.2.1, hh'.1, hh'.2⟩ hc1 hdk

theorem vh_step_l {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (h : NodeID)
    (h1 : VhLCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes[h]!.isSome = true ∧
      vh pcall0 codec st' h ≤ vh pcall0 codec st h := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  intro st'
  have h1c := h1
  obtain ⟨h1g, h1d, h1f⟩ := h1
  obtain ⟨base, ext⟩ := tr
  cases base with
  | global g => exact absurd h1d id
  | local_ dest ctx lab =>
  have hd : dest = gLeader st := h1d
  subst hd
  have hloc : gLeader st < st.nodes.length ∧ st.nodes[gLeader st]!.isSome =
      true := h1g.2.2.1
  obtain ⟨mctx, ml, mabs, hmtr, hmx, hmt, hmd, hmstab, hmlen, hmi, _, _, _, _,
    _, _, _, hnode,
    _, _⟩ := mc_at (hcore := hcore) wf pcall0 cparams crypto codec st _ ctx lab ext qy
      h1g.1.1.2.1 hloc
  have h1f' := h1f
  obtain ⟨hfr, hlen, hsome, hp0, hpw, _, _, hgi, hgi', hti, hti', hcf, hcf',
    hstab, hdue, hdec, hex, hex', _, hrbm, hoth⟩ := h1f
  have hfr' := hfr
  obtain ⟨hl, hl', hg, hlo, ht, hdl, hpar⟩ := hfr'
  have hh' : h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true :=
    ⟨by rw [hlen]; exact h2.1, by rw [hsome _ h2.1]; exact h2.2⟩
  refine ⟨hh'.2, ?_⟩
  have hrb : rb st' = rb st := by unfold rb period; rw [hlo, hpar]
  have hlowrb : st.nodes[gLeader st]!.get!.first.second.first.ledger.low < rb st := by
    show rLo st < rb st; unfold rb; tomega
  have hlow' : (AbstractCore.nextNodeLocal
      (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st) ⟨.local_ (gLeader st) mctx ml, mabs⟩
      (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)).ledger.low < rb st := by
    rw [← hnode]
    leaf_norm
    have : rLo st' = rLo st := hlo
    unfold rLo at this; rw [hg] at this
    rw [this]; exact hlowrb
  have hvs := (mc_votes_step (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    ⟨.local_ (gLeader st) mctx ml, mabs⟩ (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)
      (rb st) trivial hlow').1
  rw [← hnode] at hvs
  rw [vh_eq pcall0 codec st' h, vh_eq pcall0 codec st h, hg, hrb]
  by_cases hin :
      h ∈ AbstractCore.votes (CoreView.mergeNode st.nodes[gLeader st]!.get!.first.second)
      (rb st)
  · rw [ite_eq_left (hvs h hin)]; exact Nat.zero_le _
  rw [ite_eq_right hin]
  by_cases hin' :
      h ∈ AbstractCore.votes (CoreView.mergeNode st'.nodes[gLeader st]!.get!.first.second)
      (rb st)
  · rw [ite_eq_left hin']; exact Nat.zero_le _
  rw [ite_eq_right hin']
  by_cases hab : h = gLeader st ∨
      st.nodes[h]!.get!.first.second.first.ledger.exec ≥ rb st
  · have hx : st.nodes[h]!.get!.first.second.first.ledger.exec ≥ rb st := by
      rcases hab with e | e
      · rw [e]; exact hex
      · exact e
    have hx' : st'.nodes[h]!.get!.first.second.first.ledger.exec ≥ rb st := by
      by_cases e : h = gLeader st
      · rw [e]; exact hex'
      · rw [(hoth h ⟨h2.1, h2.2, e⟩).1]; exact hx
    rw [ite_eq_left hx, ite_eq_left hx']
    rcases vh_lv_cop wf pcall0 cparams crypto codec st _ qy src at_ cnt h h1c
        ⟨h2.1, h2.2, hin⟩ hab with
      e | e
    · exact absurd e hin'
    · exact e
  have hne : h ≠ gLeader st := fun e => hab (Or.inl e)
  have hx : ¬ st.nodes[h]!.get!.first.second.first.ledger.exec ≥ rb st :=
      fun e => hab (Or.inr e)
  have hn := (hoth h ⟨h2.1, h2.2, hne⟩).1
  have hx' : ¬ st'.nodes[h]!.get!.first.second.first.ledger.exec ≥ rb st := by
    rw [hn]; exact hx
  rw [ite_eq_right hx, ite_eq_right hx']
  have hrem : rem st' h = rem st h := by unfold rem; rw [hn, hrb, hlo]
  have hcf : cf2 st' = cf2 st := by unfold cf2 cm; rw [hpar, hdl]
  have hvm : vm st' = vm st := by unfold vm; rw [hdl]
  rw [hrem, hcf, hvm]
  apply Nat.add_le_add_right; apply Nat.add_le_add_right
  rw [cat_eq pcall0 codec st' h, cat_eq pcall0 codec st h, hn, hlo]
  by_cases hxl : st.nodes[h]!.get!.first.second.first.ledger.exec < rLo st
  · rw [ite_eq_left hxl, ite_eq_left hxl]
    exact vh_l_catS wf pcall0 cparams crypto codec st _ qy src at_ cnt h h1c
        ⟨h2.1, h2.2, hne⟩
  rw [ite_eq_right hxl, ite_eq_right hxl]
  by_cases hlog : st.nodes[h]!.get!.first.second.first.ledger.exec ∈
      st.nodes[h]!.get!.first.second.first.ledger.log
  · rw [ite_eq_left hlog, ite_eq_left hlog]
    have hndv : ¬ AbstractCore.DeliversVote
        (mpc pcall0 codec) crypto (mSt st)
        (mTr wf pcall0 cparams crypto codec st
            ⟨.local_ (gLeader st) ctx lab, ext⟩ qy)
        (gLeader st, h, rb st) := by
      rw [hmtr]; intro hv; exact hne hv.1.symm
    have hcop :=
      vh_l_cop wf pcall0 cparams crypto codec st _ qy src at_ cnt h _ h1g h1d h1f'
      ⟨h2.1, h2.2⟩ ⟨rfl, hndv⟩
    exact cop_mono st st' h hfr hcop.1 hcop.2 (hdue _ hloc)
  · rw [ite_eq_right hlog, ite_eq_right hlog]
    have hcm : cm st' = cm st := by unfold cm; rw [hpar, hdl]
    rw [hcm]
    have := vh_l_catD wf pcall0 cparams crypto codec st _ qy src at_ cnt h h1c
      ⟨h2.1, h2.2, hne⟩ ⟨by tomega, by tomega⟩
    exact Nat.add_le_add_right this _

theorem trvb_step_l {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : VhLCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    trvb pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) ≤
      trvb pcall0 codec st := by
  unfold trvb
  apply wg_max_le
  intro x hx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
  obtain ⟨h, ⟨hl, hs⟩, rfl⟩ := hx
  obtain ⟨_, hlen, hsome, _⟩ := h1.2.2
  have hl0 : h < st.nodes.length := by rw [← hlen]; exact hl
  have hs0 : st.nodes[h]!.isSome = true := by rw [← hsome _ hl0]; exact hs
  have := (vh_step_l wf pcall0 cparams crypto codec st tr qy src at_ cnt h
      h1 ⟨hl0, hs0⟩).2
  refine Nat.le_trans this (wg_max_ge _ _ ?_)
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  exact ⟨h, ⟨hl0, hs0⟩, rfl⟩

theorem repro_covers (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (num limit : SeqNum) (woken : SeqNum → Bool)
    (epoch : Nat) (cert : ViewProof) (n : SeqNum)
    (h1 : num ≤ n ∧ n < merged.hi ∧ n < limit ∧ n ∈ merged.m ∧ ¬ woken n = true)
    (h2 : (log.checkCert n (merged.m.get! n).epoch (merged.m.get! n).kind
      (merged.m.get! n).cert ()).isSome = true) :
    n ∈ AbstractLog.slotsOf
      (ReplicatedLogServiceImplementation.reproposals log merged num limit
        woken epoch cert) :=
  reproposals_cover log merged num limit woken epoch cert n
    ⟨h1.2.2.2.1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2⟩ h2

theorem slotsOf_cat (a b : List LogAPI.Proposal) :
    AbstractLog.slotsOf (a ++ b) =
      AbstractLog.slotsOf a ∪ AbstractLog.slotsOf b := by
  ext n
  simp only [AbstractLog.slotsOf, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨i, hi, hn⟩
    rw [List.length_append] at hi
    by_cases hia : i < a.length
    · left; refine ⟨i, hia, ?_⟩
      rwa [getElem!_pos (a ++ b) i (by simp; omega),
        List.getElem_append_left hia, ← getElem!_pos a i hia] at hn
    · right; refine ⟨i - a.length, by omega, ?_⟩
      rwa [getElem!_pos (a ++ b) i (by simp; omega),
        List.getElem_append_right (by omega),
        ← getElem!_pos b _ (by omega)] at hn
  · rintro (⟨i, hi, hn⟩ | ⟨i, hi, hn⟩)
    · refine ⟨i, by simp; omega, ?_⟩
      rwa
        [getElem!_pos (a ++ b) i (by simp; omega), List.getElem_append_left hi,
        ← getElem!_pos a i hi]
    · refine ⟨a.length + i, by simp; omega, ?_⟩
      rw [getElem!_pos (a ++ b) _ (by simp; omega),
          List.getElem_append_right (by omega)]
      rw [getElem!_pos b i hi] at hn
      simpa using hn

theorem repro_in_merged (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (num limit : SeqNum) (woken : SeqNum → Bool)
    (epoch : Nat) (cert : ViewProof) :
    ∀ n, n ∈ AbstractLog.slotsOf
      (ReplicatedLogServiceImplementation.reproposals log merged num limit
      woken epoch cert) → n ∈ merged.m := by
  rintro n ⟨i, hi, hn⟩
  have := (reproposals_shape log merged num limit woken epoch cert i hi).1
  rwa [hn] at this

private theorem freshProposal_shape
    (held : ReplicatedLogServiceImplementation.Held)
    (rest : List (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key))
    (fslot fill : SeqNum) (epoch : Nat) (cert : ViewProof) :
    (ReplicatedLogServiceImplementation.freshProposal held rest fslot fill epoch
        cert).length ≤ 1 ∧
    ((ReplicatedLogServiceImplementation.freshProposal held rest fslot fill
      epoch cert).length = 1 →
      ((ReplicatedLogServiceImplementation.freshProposal held rest fslot fill
          epoch cert)[0]!).1 = fslot) := by
  unfold ReplicatedLogServiceImplementation.freshProposal
  split
  · simp
  · split <;> simp

open ReplicatedLogServiceImplementation in
private theorem repro_unfold (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (num limit : SeqNum) (woken : SeqNum → Bool)
    (epoch : Nat) (cert : ViewProof) (h : ¬ (num ≥ merged.hi ∨ num ≥ limit)) :
    ∃ here : List LogAPI.Proposal, (here = [] ∨ ∃ x, here = [x] ∧ x.1 = num) ∧
      reproposals log merged num limit woken epoch cert =
        here ++ reproposals log merged (num + 1) limit woken epoch cert := by
  rw [reproposals]
  simp only [h, ↓reduceDIte]
  refine ⟨_, ?_, rfl⟩
  split
  · split
    · right; exact ⟨_, rfl, rfl⟩
    · left; rfl
  · left; rfl

open ReplicatedLogServiceImplementation in
private theorem repro_asc (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (num limit : SeqNum) (woken : SeqNum → Bool)
    (epoch : Nat) (cert : ViewProof) (i j : Nat) (hij : i < j)
    (hj : j < (reproposals log merged num limit woken epoch cert).length) :
    ((reproposals log merged num limit woken epoch cert)[i]!).1 <
      ((reproposals log merged num limit woken epoch cert)[j]!).1 := by
  by_cases h : num ≥ merged.hi ∨ num ≥ limit
  · rw [reproposals] at hj; simp [h] at hj
  · obtain ⟨here, hh, he⟩ :=
        repro_unfold log merged num limit woken epoch cert h
    rw [he] at hj ⊢
    rcases hh with rfl | ⟨x, rfl, hx⟩
    · simpa using repro_asc log merged (num + 1) limit woken epoch cert i j hij
          (by simpa using hj)
    · simp only [List.singleton_append, List.length_cons] at hj ⊢
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hs :=
          (reproposals_shape log merged (num + 1) limit woken epoch cert j'
          (by omega)).2.2.2.2.1
      cases i with
      | zero =>
        simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
        unfold SeqNum at *; omega
      | succ i =>
        simp only [List.getElem!_cons_succ]
        exact repro_asc log merged (num + 1) limit woken epoch cert i j'
            (by omega) (by omega)
termination_by merged.hi - num
decreasing_by all_goals (unfold SeqNum at *; omega)

private theorem get_app_l {α : Type} [Inhabited α] (a b : List α) (i : Nat)
    (h : i < a.length) : (a ++ b)[i]! = a[i]! := by
  rw [getElem!_pos (a ++ b) i (by simp; omega), List.getElem_append_left h,
      getElem!_pos a i h]

private theorem get_app_r {α : Type} [Inhabited α] (a b : List α) (i : Nat)
    (h : a.length ≤ i)
    (h2 : i < a.length + b.length) : (a ++ b)[i]! = b[i - a.length]! := by
  rw [getElem!_pos (a ++ b) i (by simp; omega), List.getElem_append_right h,
    getElem!_pos b _ (by omega)]

private theorem stepRepro_asc_aux {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (q : Query) :
    let rp := stepRepro codec evt q
    ∀ i j : Nat, 0 ≤ i ∧ i < j ∧ j < rp.length → (rp[i]!).1 < (rp[j]!).1 := by
  intro rp i j hij
  have e : rp = stepRepro codec evt q := rfl
  rw [e] at hij ⊢
  unfold stepRepro at hij ⊢
  dsimp only at hij ⊢
  split at hij
  · rename_i hc; simp only [hc, ↓reduceIte]
    exact repro_asc _ _ _ _ _ _ _ i j hij.2.1 hij.2.2
  · simp at hij

private theorem props_distinct_pure_aux (rp fp : List LogAPI.Proposal)
    (h1 : ∀ i j : Nat, 0 ≤ i ∧ i < j ∧ j < rp.length → (rp[i]!).1 < (rp[j]!).1)
    (h2 : fp.length ≤ 1)
    (h3 : fp.length = 1 ∧ rp.length > 0 → (fp[0]!).1 ∉ AbstractLog.slotsOf rp) :
    AbstractLog.DistinctSlots (rp ++ fp) := by
  intro i j hij
  have hl := List.length_append (as := rp) (bs := fp)
  by_cases hj : j < rp.length
  · rw [get_app_l rp fp i (by omega), get_app_l rp fp j hj]
    have := h1 i j ⟨Nat.zero_le _, hij.1, hj⟩
    tomega
  · have hj' : j = rp.length := by omega
    have hf : fp.length = 1 := by omega
    rw [get_app_l rp fp i (by omega), get_app_r rp fp j (by omega) (by omega),
        hj', Nat.sub_self]
    intro he
    exact h3 ⟨hf, by omega⟩ ⟨i, by omega, he⟩

theorem lead_props_distinct {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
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
    (hci : CoreInvar codec st := by core_invar) :
    match qy with
    | some q => AbstractLog.DistinctSlots
        ((cCtx wf crypto codec tr q).first.first.proposals ())
    | none => True := by
  obtain ⟨base, ext⟩ := tr
  cases base with
  | global g => exact absurd h1.1 id
  | local_ id ctx lab =>
  cases qy with
  | none => exact absurd h1.2 (by simp)
  | some q =>
  show AbstractLog.DistinctSlots
      ((cCtx wf crypto codec ⟨.local_ id ctx lab, ext⟩ q).first.first.proposals
      ())
  rw [(proposals_shape wf crypto codec ⟨.local_ id ctx lab, ext⟩ q trivial).2]
  generalize hevt :
      EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ id ctx lab) =
      evt at h2
  have hq :
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
      crypto codec pcall0) st id evt q := h2
  have hfp := (fun
        (hc : (stepLeads codec evt q && (stepAdopting codec evt q).isNone &&
        !stepKraise codec evt q &&
        !((ReplicatedLogServiceImplementation.slotOf codec evt).isSome &&
          (LogImplementation.proposalAt (stepRepro codec evt q)
            (ReplicatedLogServiceImplementation.slotOf codec
                evt).get!).isSome) &&
        (decide (stepFslot codec evt q < stepLimit codec evt q) &&
          stepUnderCap codec evt q ctx)) = true) =>
      (show stepFresh wf codec evt q ctx =
        ReplicatedLogServiceImplementation.freshProposal
        (stepHeld wf codec evt q ctx) (stepRest wf codec evt q ctx.checkRequest)
        (stepFslot codec evt q) (stepFill codec evt q)
        (stepEpoch codec evt q) (stepPayCert codec evt q) by
          unfold stepFresh; dsimp only; rw [ite_eq_left hc]))
  have hfp0 : (stepFresh wf codec evt q ctx).length ≤ 1 ∧
      ((stepFresh wf codec evt q ctx).length = 1 →
        ((stepFresh wf codec evt q ctx)[0]!).1 = stepFslot codec evt q ∧
          stepLeads codec evt q = true) := by
    by_cases hc : (stepLeads codec evt q && (stepAdopting codec evt q).isNone &&
        !stepKraise codec evt q &&
        !((ReplicatedLogServiceImplementation.slotOf codec evt).isSome &&
          (LogImplementation.proposalAt (stepRepro codec evt q)
            (ReplicatedLogServiceImplementation.slotOf codec
                evt).get!).isSome) &&
        (decide (stepFslot codec evt q < stepLimit codec evt q) &&
          stepUnderCap codec evt q ctx)) = true
    · rw [hfp hc]
      have :=
        freshProposal_shape (stepHeld wf codec evt q ctx) (stepRest wf codec evt q ctx.checkRequest)
        (stepFslot codec evt q)
        (stepFill codec evt q) (stepEpoch codec evt q) (stepPayCert codec evt q)
      simp only [Bool.and_eq_true] at hc
      exact ⟨this.1, fun h1 => ⟨this.2 h1, hc.1.1.1.1⟩⟩
    · have : stepFresh wf codec evt q ctx = [] := by
        unfold stepFresh; dsimp only; rw [ite_eq_right hc]
      rw [this]; simp
  apply props_distinct_pure_aux _ _ (stepRepro_asc_aux codec evt q) hfp0.1
  rintro ⟨hf1, hrp⟩ hin
  obtain ⟨hfs, hlead⟩ := hfp0.2 hf1
  rw [hfs] at hin
  have hrpe : stepRepro codec evt q =
      ReplicatedLogServiceImplementation.reproposals q.first.first
      (stepOm codec evt q).get! (stepStart codec evt q) (stepLimit codec evt q)
      (ReplicatedLogServiceImplementation.woken (mqy q))
        (stepEpoch codec evt q)
      (stepPayCert codec evt q) ∧ (stepOm codec evt q).isSome = true := by
    unfold stepRepro at hrp ⊢; dsimp only at hrp ⊢
    split at hrp
    · rename_i hc; simp only [Bool.and_eq_true] at hc; rw [ite_eq_left
                                                    (by simp [hc])]; exact ⟨rfl,
        hc.2⟩
    · simp at hrp
  rw [hrpe.1] at hin
  have hm := repro_in_merged _ _ _ _ _ _ _ _ hin
  obtain ⟨_, hqp⟩ :=
      query_parts wf pcall0 cparams crypto codec st id evt q hq h1.1
  obtain ⟨_, _, _, _, _, hqv, hlq, _⟩ := hqp
  set mn := st.nodes[id]!.get!.first.second
  set om := stepOm codec evt q
  have hw : ∀ n : SeqNum, n ≥ stepStart codec evt q ∧
      ReplicatedLogServiceImplementation.wokenOrMerged (mqy q) om n =
        true →
      n ∈ mn.proposed ∪ mn.ledger.log.keys ∪ om.get!.m.keys := by
    rintro n ⟨_, hn⟩
    simp only [ReplicatedLogServiceImplementation.wokenOrMerged,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hn
    simp only [Finset.mem_union, Dafny.Map.mem_keys]
    rcases hn with (hn | hn) | ⟨_, hn⟩
    · left; left
      have := hqv.2.2.2.2.2.2.1 n
      rw [mqy_woken, this]
          at hn; exact
              (of_decide_eq_true (p := AbstractCoreReq.WokenAt mn.second n) hn : _)
    · left; right
      have := hlq.2.2.2.2.2.2.1 n
      rw [mqy_recorded, this] at hn; exact (Dafny.Map.mem_iff_contains _ _).mpr hn
    · right; exact hn
  have hcard : (mn.proposed ∪ mn.ledger.log.keys ∪ om.get!.m.keys).card <
      ReplicatedLogServiceImplementation.budgetWithin (mqy q) om := by
    unfold ReplicatedLogServiceImplementation.budgetWithin
        ReplicatedLogServiceImplementation.budget
    rw [ite_eq_left hrpe.2, mqy_pending, mqy_recordedCount, hqv.2.2.2.2.2.2.2.1, hlq.2.2.2.2.2.2.2.1,
      Dafny.Map.size_eq_card_keys, Dafny.Map.size_eq_card_keys]
    have :=
        Finset.card_union_le (mn.proposed ∪ mn.ledger.log.keys) om.get!.m.keys
    have := Finset.card_union_le mn.proposed mn.ledger.log.keys
    (leaf_norm at *; omega)
  have hnw := freshFrom_unwoken _ _ _ _ hw hcard
  apply hnw
  show ReplicatedLogServiceImplementation.wokenOrMerged (mqy q) om
    (LogImplementation.freshFrom
      (ReplicatedLogServiceImplementation.wokenOrMerged (mqy q) om)
      (stepStart codec evt q)
        (ReplicatedLogServiceImplementation.budgetWithin (mqy q) om)) =
        true
  simp only [ReplicatedLogServiceImplementation.wokenOrMerged, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨hrpe.2, hm⟩

theorem execute_end (wf : Runtime.Message → Bool) (size : Nat)
    (l : ExecutionLedger.Ledger) (budget : Nat) (stop : SeqNum)
    (h1 : budget ≥ (l.log.keys.filter (fun n => n ≥ l.exec)).card) :
    let l' := (ExecutionLedger.execute wf size l budget stop).1
    l'.exec ∉ l'.log ∨ l'.exec ≥ stop := by
  intro l'
  by_cases hc : budget = 0 ∨ l.exec ∉ l.log ∨ l.exec ≥ stop
  · have hl : l' = l := by
      show (ExecutionLedger.execute wf size l budget stop).1 = l
      rw [ExecutionLedger.execute]; simp only [hc, ↓reduceDIte]
    rw [hl]
    rcases hc with h0 | h0 | h0
    · left; intro hm
      have hin : l.exec ∈ l.log.keys.filter (fun n => n ≥ l.exec) := by
        simp only [Finset.mem_filter, Dafny.Map.mem_keys]; exact ⟨hm, le_refl _⟩
      have := Finset.card_pos.mpr ⟨_, hin⟩
      omega
    · left; exact h0
    · right; exact h0
  · have hl : l' = (ExecutionLedger.execute wf size
        (ExecutionLedger.executeOne wf size l).1 (budget - 1) stop).1 := by
      show (ExecutionLedger.execute wf size l budget stop).1 = _
      rw [ExecutionLedger.execute]; simp only [hc, ↓reduceDIte]
    rw [hl]
    simp only [not_or, not_not, not_le] at hc
    obtain ⟨hb, hm, _⟩ := hc
    obtain ⟨he, hlog⟩ := executeOne_shape wf size l hm
    apply execute_end wf size _ (budget - 1) stop
    rw [he, hlog]
    have hs : l.log.keys.filter (fun n => n ≥ l.exec + 1) =
        (l.log.keys.filter (fun n => n ≥ l.exec)).erase l.exec := by
      ext n; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by tomega, h1, by tomega⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by tomega⟩
    have hin : l.exec ∈ l.log.keys.filter (fun n => n ≥ l.exec) := by
      simp only [Finset.mem_filter, Dafny.Map.mem_keys]; exact ⟨hm, le_refl _⟩
    rw [hs, Finset.card_erase_of_mem hin]
    omega
termination_by budget
decreasing_by omega

theorem step_end (wf : Runtime.Message → Bool) (size : Nat) (p : SeqNum)
    (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) :
    let l0 := ExecutionLedger.record l d
    let l' := (ExecutionLedger.step wf size p l d true).1
    l'.log = l0.log ∧ l'.low = l.low ∧
    (l'.exec ∉ l'.log ∨ l'.exec ≥ ExecutionLedger.boundary l0.exec p
        l0.log.size) := by
  intro l0 l'
  have hl' : l' = (ExecutionLedger.execute wf size l0 l0.log.size
      (ExecutionLedger.boundary l0.exec p l0.log.size)).1 := rfl
  obtain ⟨hlog, _, hlow⟩ := execute_shape wf size 0 l0 l0.log.size
    (ExecutionLedger.boundary l0.exec p l0.log.size)
  have hend := execute_end wf size l0 l0.log.size
    (ExecutionLedger.boundary l0.exec p l0.log.size)
    (by rw [Dafny.Map.size_eq_card_keys]; exact Finset.card_filter_le _ _)
  have hlow0 : l0.low = l.low := by
    show (ExecutionLedger.record l d).low = l.low
    unfold ExecutionLedger.record; split <;> rfl
  rw [hl']
  exact ⟨hlog, hlow.trans hlow0, hend⟩

theorem tAg_lower {P1 P2 P4 : Type} (st : State P1 P2 P4) (src at_ : NodeID)
    (h1 : GBase st src at_) : aFree st > 0 → tAg st src ≥ gn st src + k5 st := by
  intro ha
  unfold tAg; dsimp only
  simp only [ha, true_or, ↓reduceIte]
  have := Nat.zero_le (aFree st * gp st)
  omega

theorem tal_pure {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (src at_ : NodeID) (h1 : GBase st src at_ ∧ GBase st' src at_)
    (h2 : aDl st' ≤ max2 (aDl st) (tAg st src))
    (h3 : tAg st' src ≤ tAg st src) : ta st' src ≤ ta st src := by
  have e1 : ta st' src = max2 (aDl st') (tAg st' src) := rfl
  have e2 : ta st src = max2 (aDl st) (tAg st src) := rfl
  rw [e1, e2]
  exact max2_le' h2 (Nat.le_trans h3 (le_max2_right' _ _))

theorem tAg_le {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (src at_ : NodeID) (h1 : GBase st src at_ ∧ GBase st' src at_)
    (h2 : st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
        st'.delay = st.delay) (h3 : aFree st' ≤ aFree st)
    (h4 : let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
      let xl' := st'.nodes[gLeader st']!.get!.first.second.first.ledger
      (aFree st' > 0 ∨ xl'.exec ∈ xl'.log) →
        (aFree st > 0 ∨ xl.exec ∈ xl.log) ∧ gn st' src ≤ gn st src) :
    tAg st' src ≤ tAg st src := by
  have hgp : gp st' = gp st := by unfold gp; rw [h2.1, h2.2]
  have hk5 : k5 st' = k5 st := by unfold k5; rw [h2.2]
  unfold tAg; dsimp only at h4 ⊢
  by_cases hc : aFree st' > 0 ∨
      st'.nodes[gLeader st']!.get!.first.second.first.ledger.exec ∈
      st'.nodes[gLeader st']!.get!.first.second.first.ledger.log
  · obtain ⟨hc0, hgn⟩ := h4 hc
    simp only [hc, hc0, ↓reduceIte]; rw [hgp, hk5]
    have := Nat.mul_le_mul_right (gp st) h3
    omega
  · simp only [hc, ↓reduceIte]; exact Nat.zero_le _

theorem aDl_le_pure {P1 P2 P4 : Type} (st st' : State P1 P2 P4) (g : Nat)
    (h1 : LOk st ∧ LOk st' ∧ gLeader st' = gLeader st ∧
        maxEpoch st' = maxEpoch st) (h2 : rb st' = rb st ∧ st'.time = st.time)
    (h3 : let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
      let xl' := st'.nodes[gLeader st]!.get!.first.second.first.ledger
      let e := maxEpoch st
      ∀ s : Nat, xl'.exec ≤ s ∧ s < rb st ∧ s ∉ xl'.log ∧
          Dafny.IMap.Mem st'.extra.first.first.sent (s, e) ∧
            Dafny.IMap.Mem st.extra.first.first.sent (s, e) →
        Dafny.IMap.Mem st.extra.first.first.deadlines (s, e) ∧
          Dafny.IMap.Mem st'.extra.first.first.deadlines (s, e) ∧
        (st'.extra.first.first.deadlines (s, e)).get! ≤
          (st.extra.first.first.deadlines (s, e)).get! ∧
        xl.exec ≤ s ∧ s ∉ xl.log)
    (h4 : let xl' := st'.nodes[gLeader st]!.get!.first.second.first.ledger
      let e := maxEpoch st
      ∀ s : Nat, xl'.exec ≤ s ∧ s < rb st ∧ s ∉ xl'.log ∧
          Dafny.IMap.Mem st'.extra.first.first.sent (s, e) ∧
            ¬ Dafny.IMap.Mem st.extra.first.first.sent (s, e) ∧
          Dafny.IMap.Mem st'.extra.first.first.deadlines (s, e) →
        max2 ((st'.extra.first.first.deadlines (s, e)).get! + 1) st.time ≤ g) :
    aDl st' ≤ max2 (aDl st) g := by
  obtain ⟨_, _, hg, he⟩ := h1
  obtain ⟨hrb, ht⟩ := h2
  dsimp only at h3 h4
  unfold aDl; dsimp only
  rw [hg, he, hrb, ht]
  apply wg_max_le
  intro x hx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
  obtain ⟨s, ⟨hs, h1s, h2s, h3s, h4s⟩, rfl⟩ := hx
  by_cases hsent : Dafny.IMap.Mem st.extra.first.first.sent (s, maxEpoch st)
  · obtain ⟨hd, _, hle, hx1, hx2⟩ := h3 s ⟨h1s, hs, h2s, h3s, hsent⟩
    have hin : max2 ((st.extra.first.first.deadlines (s, maxEpoch st)).get! + 1)
        st.time ∈
        ((Finset.range (rb st)).filter (fun s =>
          st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤ s ∧
          s ∉ st.nodes[gLeader st]!.get!.first.second.first.ledger.log ∧
          Dafny.IMap.Mem st.extra.first.first.sent (s, maxEpoch st) ∧
          Dafny.IMap.Mem st.extra.first.first.deadlines (s, maxEpoch st))).image
        (fun s => max2 ((st.extra.first.first.deadlines (s, maxEpoch st)).get! +
            1) st.time) := by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact ⟨s, ⟨hs, hx1, hx2, hsent, hd⟩, rfl⟩
    have := wg_max_ge _ _ hin
    exact Nat.le_trans (max2_mono' (Nat.add_le_add_right hle 1) (le_refl _))
      (Nat.le_trans this (le_max2_left' _ _))
  · exact Nat.le_trans (h4 s ⟨h1s, hs, h2s, h3s, hsent, h4s⟩)
        (le_max2_right' _ _)

private theorem freeFrom_le_aux (taken : Finset Nat) (n fuel x : Nat)
    (h1 : n ≤ x ∧ x ∉ taken) : freeFrom taken n fuel ≤ x := by
  induction fuel generalizing n with
  | zero => exact h1.1
  | succ fuel ih =>
    unfold freeFrom
    split
    · exact h1.1
    next hn =>
      have : n ≠ x := fun e => hn (e ▸ h1.2)
      exact ih (n + 1) ⟨by omega, h1.2⟩

private theorem rvaOk1_aux {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h1 : GBase st src at_ ∧ ¬ GS5 st src)
    (h2 : CGSent wf st src ∧ CGWinFacts wf pcall0 codec st src at_)
    (h3 : 0 < period st ∧ period st < st.extra.first.second.second.params.window)
    (h4 : st.nodes[gLeader st]!.get!.first.second.first.ledger.low ≤
        st.nodes[gLeader st]!.get!.first.second.first.ledger.exec)
    (h5 : fsOf pcall0 codec st ≥ win st) : RVAOk pcall0 codec st := by
  obtain ⟨hcs, hcw⟩ := h2
  have hcw1 := hcw.1
  intro s ⟨hs1, hs2, hs3, hs4⟩
  have hsl : s ≥ st.nodes[gLeader st]!.get!.first.second.first.ledger.low := by tomega
  have hsp : s ∉ st.nodes[gLeader st]!.get!.first.second.second.proposed :=
      fun hp => hs4 ((hcs s hsl).mpr hp)
  have hbase : fsOf pcall0 codec st = freeFrom (taken pcall0 codec st)
      st.nodes[gLeader st]!.get!.first.second.first.ledger.exec
        ((taken pcall0 codec st).card + 1) := by
    unfold fsOf; dsimp only
    rw [ite_eq_right]
    intro ⟨he, hs, hlt⟩
    have := (hcw1 ⟨he, hs⟩).1
    leaf_norm at *
    tomega
  by_contra hno
  have hst : s ∉ taken pcall0 codec st := by
    simp only [taken, Finset.mem_union, Dafny.Map.mem_keys, not_or]
    refine ⟨⟨hsp, hs3⟩, ?_⟩
    split
    · rename_i hc; intro hmm; exact hno ⟨hc.1, hc.2, by simpa using hmm⟩
    · simp
  have := freeFrom_le_aux (taken pcall0 codec st) _
      ((taken pcall0 codec st).card + 1) s ⟨hs1, hst⟩
  rw [← hbase] at this
  have : rb st < win st := by unfold rb win; tomega
  tomega

theorem rvaOk_stage {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h1 : GBase st src at_ ∧ ¬ GS5 st src)
    (h2 : CGSent wf st src ∧ CGWinFacts wf pcall0 codec st src at_)
    (h3 : 0 < period st ∧ period st < st.extra.first.second.second.params.window)
    (h4 : st.nodes[gLeader st]!.get!.first.second.first.ledger.low ≤
        st.nodes[gLeader st]!.get!.first.second.first.ledger.exec)
    (h5 : fsOf pcall0 codec st ≥ win st) :
    RVAOk pcall0 codec st :=
  rvaOk1_aux wf pcall0 codec st src at_ h1 h2 h3 h4 h5

private theorem lag_cands_aux {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h1 : LOk st ∧ TimeInvar st ∧ period st > 0 ∧ Lag st) :
    cands st (rb st) ≠ ∅ := by
  obtain ⟨hl, hti, hp, hlag⟩ := h1
  unfold Lag at hlag
  rcases (maxLow_is st).2 with h0 | ⟨h, hh, hs, he⟩
  · tomega
  have hm1 := (l_node_time st h hti ⟨hh, hs⟩).2 hp
  have hm2 := (l_node_time st (gLeader st) hti hl).2 hp
  have := aligned_above (st.nodes[h]!.get!.first.second.first.ledger.low)
    (rLo st) (period st) ⟨hp, hm1, hm2, by rw [he]; exact hlag⟩
  intro hc
  have hin : h ∈ cands st (rb st) := by
    simp only [cands, Finset.mem_filter, Finset.mem_range]
    exact ⟨hh, hs, by unfold rb; tomega⟩
  rw [hc] at hin; simp at hin

theorem trv_in {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h1 : RoundFacts wf pcall0 codec st src at_ ∧ CGVotes st ∧
        CastsAgreeR st ∧ period st > 0)
    (h2 : cands st (rb st) = ∅) : (¬ Lag st ∧ maxLow st ≤ rLo st) ∧
    st.time ≤ trv pcall0 codec st src := by
  obtain ⟨⟨⟨hih, hgb, hcf⟩, hcgw⟩, hcgv, hca, hp⟩ := h1
  have hlok : LOk st := ⟨hgb.2.2.1, hgb.2.2.2.1⟩
  have hti : TimeInvar st := hih.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlag : ¬ Lag st := fun hl => lag_cands_aux st ⟨hlok, hti, hp, hl⟩ h2
  have hml : maxLow st ≤ rLo st := by unfold Lag at hlag; tomega
  refine ⟨⟨hlag, hml⟩, ?_⟩
  unfold trv; dsimp only
  split
  next hx =>
    have := (ta_in wf pcall0 codec st src at_ ⟨⟨hih, hgb, hcf⟩, hcgw⟩ hml hx).1
    tomega
  · have hrb : rb st > rLo st := by unfold rb; tomega
    exact (trvb_in wf pcall0 codec st src at_ ⟨hih, hgb, hcf⟩).2
        (hcgv hca (rb st) hrb)

theorem ta_mono_pure {P1 P2 P4 : Type} (st st' : State P1 P2 P4) (src at_ : NodeID)
    (h1 : GBase st src at_ ∧ GBase st' src at_ ∧ gLeader st' = gLeader st)
    (h2 : st'.nodes[gLeader st]!.get!.first.second.first.ledger =
        st.nodes[gLeader st]!.get!.first.second.first.ledger)
    (h3 : st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
        st'.delay = st.delay)
    (h4 : aDl st' ≤ aDl st ∧ aFree st' = aFree st ∧ gn st' src ≤ gn st src) :
    ta st' src ≤ ta st src := by
  have e1 : ta st' src = max2 (aDl st') (tAg st' src) := rfl
  have e2 : ta st src = max2 (aDl st) (tAg st src) := rfl
  rw [e1, e2]
  refine max2_mono' h4.1
      (tAg_le st st' src at_ ⟨h1.1, h1.2.1⟩ h3 (le_of_eq h4.2.1) ?_)
  dsimp only; intro hc
  rw [h1.2.2, h2, h4.2.1] at hc
  exact ⟨hc, h4.2.2⟩

end ReplicatedLogServiceRestriction
