import Lib4.ReplicatedLogService.Bad
import Lib4.ReplicatedLogService.WinDefs

open Runtime (NodeID Event)
open ProtocolDefinitions (ViewProof Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

theorem nextClocks_grow_aux_bs {P2 Nonce : Type}
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce) :
    ∀ id, id ∈ mst.extra.clocks → id ∈ AbstractCore.nextClocks mst mtr ∧
        mst.extra.clocks.get! id ≤
          (AbstractCore.nextClocks mst mtr).get! id := by
  intro id hid
  unfold AbstractCore.nextClocks
  split
  next dest ctx ltime _ =>
    split_ifs with hc
    · by_cases he : id = dest
      · subst he
        refine ⟨by simp, ?_⟩
        rcases hc with ⟨-, hc | ⟨h, hgt⟩⟩
        · exact absurd hid hc
        · simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some]
          have := Dafny.Map.get_eq_get? _ _ h
          rw [this, Option.get!_some]
          exact le_of_lt hgt
      · refine ⟨by simp [hid], ?_⟩
        simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _
            _ _ he, le_refl]
    · exact ⟨hid, le_refl _⟩
  · exact ⟨hid, le_refl _⟩

theorem clocks_grow_aux_bs {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    ∀ id, id ∈ st.extra.first.second.second.clocks →
      id ∈ st'.extra.first.second.second.clocks ∧
        st.extra.first.second.second.clocks.get! id ≤
        st'.extra.first.second.second.clocks.get! id
    := clocks_grow_aux wf pcall0 cparams crypto codec st tr qy

theorem clocksFresh_kept_aux_bs {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (h1 : st.stable = true)
    (h2 : ClocksFresh st ∨
        (match tr.base with | .global .tick => True | _ => False)) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let cvx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    (ClocksFresh st ∨ cvx.Tickp st) → ClocksFresh st' := by
  intro st' cvx hpre
  obtain ⟨-, hdel, hlen, hsome, htime⟩ :=
      step_frame_aux_bs wf pcall0 cparams crypto codec st tr qy
  have hgrow := clocks_grow_aux_bs wf pcall0 cparams crypto codec st tr qy
  split_ifs at htime with hT
  · obtain ⟨htk, htp⟩ := hT
    have hmc : AbstractCore.TickOk (mSt st) := tick_mSt (coreCodec codec) st htp.1.2
    have hco := (AbstractCore.clocksOk_iff _).1 (hmc h1).1
    have hn := nodes_honest_m st
    have hg :
        match tr.base with | .global _ => True | .local_ _ _ _ => False := by
      rcases hb : tr.base with g | _ <;> simp only [hb] at htk ⊢
    have hcg := child_step_global wf pcall0 cparams crypto codec st tr qy hg
    intro id ⟨hi, hs⟩
    have hi0 : id < st.nodes.length := hlen ▸ hi
    have hs0 : st.nodes[id]!.isSome = true := (hsome id hi0) ▸ hs
    have hm : id < (mSt st).nodes.length ∧ (mSt st).nodes[id]!.isSome = true :=
      ⟨hn.1.2.1 ▸ hi0, (hn.2.1 id hi0).2.1 ▸ hs0⟩
    obtain ⟨hmem, hle⟩ := hco id hm
    have hc' : st'.extra.first.second = st.extra.first.second := hcg.2.2.2.1
    refine ⟨hc' ▸ hmem, ?_⟩
    rw [hc', htime, hdel]
    have : st.extra.first.second.second.clocks.get! id =
        st.extra.first.second.second.clocks.get id hmem := by
      have e := Dafny.Map.get_eq_get? st.extra.first.second.second.clocks id hmem
      simp only [Dafny.Map.get!, e, Option.get!_some]
    rw [this]
    exact Nat.add_le_add_right hle 1
  · have hcf : ClocksFresh st := by
      rcases hpre with h | h
      · exact h
      · rcases h2 with h' | h'
        · exact h'
        · exact absurd ⟨h', h⟩ hT
    intro id ⟨hi, hs⟩
    have hi0 : id < st.nodes.length := hlen ▸ hi
    have hs0 : st.nodes[id]!.isSome = true := (hsome id hi0) ▸ hs
    obtain ⟨hmem, hle⟩ := hcf id ⟨hi0, hs0⟩
    obtain ⟨hmem', hle'⟩ := hgrow id hmem
    refine ⟨hmem', ?_⟩
    rw [htime, hdel]
    exact le_trans hle (Nat.add_le_add_right (Nat.add_le_add_right hle' _) 1)

theorem query_at_aux_bs {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l)
    (hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    ∃ q, qy = some q ∧
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st dest
        (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
  obtain ⟨hiff, hq⟩ := h1
  rw [hb] at hiff hq
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp (hiff.mp hd)
  exact ⟨q, rfl, by rw [hb]; exact hq q rfl⟩

theorem ep_certs_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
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
    (hci : CoreInvar codec st := by core_invar) :
    match qy with
    | some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let c := q.second.nowCertificate
          (ReplicatedLogServiceImplementation.checkSummary q.first.first
          (mqy q))
      ∀ e, e ∈ st'.extra.second.certs → e ∈ st.extra.second.certs ∨
          (c.isSome = true ∧ e = c.get!.1)
    | none => True := by
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨id, ctx, l⟩
  · exact h1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h2
  intro e he
  have hcs := child_step_frame wf pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) trivial
  have hext := hcs.2.2.2.2.2.1
  obtain ⟨-, hetr⟩ :=
    child_labels_le wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
    (some q) trivial h1 rfl
  have hn := nodes_honest st
  have hdE : id < (eSt st).nodes.length ∧ (eSt st).nodes[id]!.isSome = true :=
    ⟨hn.1.2.2 ▸ h1.1, (hn.2.1 id h1.1).2.2.trans h1.2⟩
  rw [hext, hetr] at he
  simp only [AbstractEpochs.nextBase_old, hdE, and_self,
    not_true_eq_false, ↓reduceIte,
    AbstractEpochs.nextExtra, AbstractEpochs.nextCerts] at he
  have hcp :=
      (cCtx_shape2 wf crypto codec ⟨.local_ id ctx l, abs⟩ q trivial).2.2.2.2.2
  rw [hcp] at he
  have hqe :=
      (query_parts wf pcall0 cparams crypto codec st id _ q h3 h1).2.2.2.2.2.2.2
  unfold AbstractEpochs.QueryValid at hqe
  rw [ifHonest_eq_ite_get!] at hqe
  simp only [hdE, and_self, ↓reduceIte] at hqe
  obtain ⟨-, -, -, -, -, -, -, -, -, hsec⟩ := hqe
  have hnow := (hsec.2
      (ReplicatedLogServiceImplementation.checkSummary q.first.first
      (mqy q))).1
  have hcA' : ∀ (k : Prop) (cx : EpochMultiviewAPI.Context),
      (AbstractEpochs.certificateAt (pcall0.second (epochCodec codec))
        (eSt st).extra.priv
        (ReplicatedLogServiceImplementation.checkSummary q.first.first
            (mqy q)) id
        (EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ id cx (relabel l k)))).isSome =
        true →
      AbstractEpochs.certificateAt (pcall0.second (epochCodec codec))
        (eSt st).extra.priv
        (ReplicatedLogServiceImplementation.checkSummary q.first.first
            (mqy q)) id
        (EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ id cx (relabel l k))) =
      q.second.nowCertificate
        (ReplicatedLogServiceImplementation.checkSummary q.first.first
          (mqy q)) := by
    intro k cx hs
    rw [relabel_event crypto id ctx cx l k] at hs ⊢
    split_ifs at hs ⊢ with hc
    · simp [AbstractEpochs.certificateAt] at hs
    · exact hnow.symm
  split_ifs at he with hs
  · rcases he with he | he
    · exact Or.inl he
    · right
      rw [← hcA' _ _ hs]
      exact ⟨hs, he⟩
  · exact Or.inl he

theorem maxEpoch_grows_aux_bs {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (h0 : NodeID)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : h0 < st.nodes.length ∧ st.nodes[h0]!.isSome = true) :
    maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) ≥
      maxEpoch st := by
  obtain ⟨hlen, hsome, hmono⟩ :=
      nodes_grow wf pcall0 cparams crypto codec st tr qy h1 h2
  set st' := nextState wf pcall0 cparams crypto codec st tr qy with hst'
  obtain ⟨-, h, hh1, hh2, hh3⟩ := maxEpoch_is st h0 h3
  have h0' : h0 < st'.nodes.length ∧ st'.nodes[h0]!.isSome = true :=
    ⟨hlen ▸ h3.1, (hsome h0 h3.1) ▸ h3.2⟩
  have := (maxEpoch_is st' h0 h0').1 h ⟨hlen ▸ hh1, (hsome h hh1) ▸ hh2⟩
  have := (hmono h ⟨hh1, hh2⟩).1
  omega

theorem mc_adopts_cert_aux_bs {M P1 P2 P4 Nonce : Type}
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
    (h4 : InvarHelper wf pcall0 codec st) :
    match tr.base, qy with
    | .local_ id _ _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let c := q.second.nowCertificate
          (ReplicatedLogServiceImplementation.checkSummary q.first.first
          (mqy q))
      st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
      (c.isSome = true → st'.nodes[id]!.get!.first.second.second.epoch ≥ c.get!.1)
    | _, _ => True := by
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨id, ctx, l⟩
  · exact h1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h2
  have hsv := stepViewsL_at wf pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) h1 rfl
  obtain ⟨hlen, hsome, -, hcr, -⟩ := hsv
  refine ⟨hlen, (hsome id h1.1) ▸ h1.2, fun hc => ?_⟩
  rw [hcr]
  set cn := st.nodes[id]!.get!.first.second.second with hcn
  have hqp := query_parts wf pcall0 cparams crypto codec st id _ q h3 h1
  have hqe := hqp.2.2.2.2.2.2.2
  have hqh := hqp.2.2.2.2.2.2.1
  have hn := nodes_honest st
  have hdE : id < (eSt st).nodes.length ∧ (eSt st).nodes[id]!.isSome = true :=
    ⟨hn.1.2.2 ▸ h1.1, (hn.2.1 id h1.1).2.2.trans h1.2⟩
  unfold AbstractEpochs.QueryValid at hqe
  rw [ifHonest_eq_ite_get!] at hqe
  simp only [hdE, and_self, ↓reduceIte] at hqe
  obtain ⟨-, -, -, -, -, -, -, -, -, hsec⟩ := hqe
  have hnow := (hsec.2
    (ReplicatedLogServiceImplementation.checkSummary q.first.first
        (mqy q))).2.1 hc
  cases l with
  | interrupt => exact hnow.elim
  | timeout t => exact hnow.elim
  | message a b m p =>
  set CC := (ReplicatedLogServiceImplementation.contextJ wf codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx (.message a b m p))) q
      ctx).first.second with hCC
  obtain ⟨l2, hT2, hnt⟩ := tr2Of_base (coreCodec codec) id CC
    (coreLabel codec (.message a b m p)) abs.first.second.second
    (relabel_nt _ _ (relabel_nt _ _ (fun h => h)))
  simp only at hT2 ⊢
  rw [hT2]
  have he4 := (LeafStep.cr_post (cpc pcall0 codec) crypto
    (AbstractProtocol2Sum.codec2 (coreCodec codec)) (crSt st) id CC.second l2
    abs.first.second.second cn hnt).1.2.2.1
  have h4 := LeafStep.crNode4_epoch (cpc pcall0 codec) crypto (crSt st) id CC.second l2
    abs.first.second.second cn
  have h2e := LeafStep.crNode2_epoch (crSt st) id CC.second l2 abs.first.second.second cn
  dsimp only at he4 h4
  rw [he4]
  have hsh :=
      (cCtx_shape3 wf crypto codec ⟨.local_ id ctx (.message a b m p), abs⟩ q
      trivial).2.2.2.2.1
  have hnc : CC.second.newCertificate =
      stepAdopting codec (EnumeratedNetwork.transitionEvent crypto
        (.local_ id ctx (.message a b m p))) q := hsh
  rw [hnc] at h2e
  have hep : q.first.second.second.epoch () = cn.epoch := hqh.1
  have h4ge : (LeafStep.crNode4 (cpc pcall0 codec) crypto (crSt st)
      ⟨.local_ id CC.second l2, abs.first.second.second⟩ cn).epoch ≥
      (LeafStep.crNode2 (crSt st) ⟨.local_ id CC.second l2, abs.first.second.second⟩ cn).epoch := by
    rcases h4 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  by_cases hgt : (q.second.nowCertificate
      (ReplicatedLogServiceImplementation.checkSummary q.first.first
          (mqy q))).get!.1 > cn.epoch
  · have hsa : stepAdopting codec (EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ id ctx
            (EnumeratedNetwork.LocalTransition.message a b m p))) q =
        q.second.nowCertificate
          (ReplicatedLogServiceImplementation.checkSummary q.first.first
            (mqy q)) := by
      simp only [stepAdopting, ReplicatedLogServiceImplementation.adopting,
        hc, ↓reduceIte]
      leaf_norm at *
      simp only [hep, hgt, Bool.true_and, decide_true, ↓reduceIte]
    rw [hsa] at h2e
    simp only [hc, hgt, true_and, ↓reduceIte] at h2e
    omega
  · have : (LeafStep.crNode2 (crSt st) ⟨.local_ id CC.second l2, abs.first.second.second⟩ cn).epoch ≥
        cn.epoch := by rw [h2e]; split_ifs <;> omega
    omega

theorem stateCP_mono_bs {P1 P2 : Type} (lpcall : AbstractLog.PrivateCall P1)
    (lp lp' : P1) (mpcall : AbstractCore.PrivateCall P2) (mp mp' : P2)
    (h : ∀ n e k c, (certX lpcall lp n e k c).isSome = true →
      certX lpcall lp' n e k c = certX lpcall lp n e k c)
    (hm : ∀ num cert, (mpcall.ckcheck mp num cert).isSome = true →
      mpcall.ckcheck mp' num cert = mpcall.ckcheck mp num cert)
    (w : Nat) (e : Nat) (pay : Runtime.Message)
    (hp : stateCP lpcall lp mpcall mp w e pay () = true) :
    stateCP lpcall lp' mpcall mp' w e pay () = true := by
  simp only [stateCP, decide_eq_true_eq] at hp ⊢
  obtain ⟨hs, hc, hall⟩ := hp
  refine ⟨hs, by rw [hm _ _ hc]; exact hc, fun i hi =>
    ⟨(hall i hi).1, (hall i hi).2.1, ?_⟩⟩
  rw [h _ _ _ _ (hall i hi).2.2]
  exact (hall i hi).2.2

theorem stateCP_summary_bs {P1 P2 : Type} (lpcall : AbstractLog.PrivateCall P1)
    (lp : P1) (mpcall : AbstractCore.PrivateCall P2) (mp : P2)
    (s : SummaryCodec.Summary) (w : Nat) (e : Nat)
    (hc : (mpcall.ckcheck mp s.ckpt s.ckcert).isSome = true)
    (h : ∀ i : Nat, i < s.entries.length → (s.entries[i]!).epoch ≤ e ∧
      (s.ckpt ≤ (s.entries[i]!).slot ∧ (s.entries[i]!).slot < s.ckpt + w ∧
        (i + 1 < s.entries.length →
          (s.entries[i]!).slot < (s.entries[i + 1]!).slot)) ∧
      (certX lpcall lp (s.entries[i]!).slot (s.entries[i]!).epoch
        (s.entries[i]!).kind (s.entries[i]!).cert).isSome = true) :
    stateCP lpcall lp mpcall mp w e (SummaryCodec.encode s) () = true := by
  simp only [stateCP, decide_eq_true_eq, summary_invertible, Option.isSome_some,
    Option.get!_some, true_and]
  exact ⟨hc, h⟩

theorem cast_below_max_step_aux_bs {M P1 P2 P4 Nonce : Type}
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
    (h5 : EpInvar pcall0 codec st)
    (h6 : maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) ≥
        maxEpoch st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    ∀ (e : Nat) (i : NodeID), i ∈ st'.extra.second.cast e ∧
        i < st'.nodes.length ∧ st'.nodes[i]!.isSome = true →
      e ≤ maxEpoch st' := by
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨id, ctx, l⟩
  · exact h1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h2
  have hix : IXInvar st := h4.2.2.2.2.1
  have hep := ep_step wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
    (some q) h1 rfl h3
  obtain ⟨hlen, hsome, -, hvot, -, -, hcast⟩ := hep
  dsimp only
  rintro e i ⟨hi, hil, his⟩
  have hil' : i < st.nodes.length := hlen ▸ hil
  have his' : st.nodes[i]!.isSome = true := (hsome i hil').symm.trans his
  rw [hcast e] at hi
  have hold : i ∈ st.extra.second.cast e → e ≤ maxEpoch st := fun h =>
    h5.2.2.1 e i ⟨h, hil', his'⟩
  have hn := nodes_honest st
  have hdE : id < (eSt st).nodes.length ∧ (eSt st).nodes[id]!.isSome = true :=
    ⟨hn.1.2.2 ▸ h1.1, (hn.2.1 id h1.1).2.2.trans h1.2⟩
  have hqp := query_parts wf pcall0 cparams crypto codec st id _ q h3 h1
  have hqh := hqp.2.2.2.2.2.2.1
  have hqe := hqp.2.2.2.2.2.2.2
  unfold AbstractEpochs.QueryValid at hqe
  rw [ifHonest_eq_ite_get!] at hqe
  simp only [hdE, and_self, ↓reduceIte] at hqe
  obtain ⟨-, -, -, -, -, -, -, hamp, hnv, -⟩ := hqe
  have hmaxid := (maxEpoch_is st id h1).1 id h1
  have hvoting : ∀ v, voting codec
      (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ id ctx l))
      q = some v → v ≤ maxEpoch st := by
    intro v hv
    unfold voting at hv
    dsimp only at hv
    split_ifs at hv with hw
    · unfold wake at hv
      dsimp only at hv
      split_ifs at hv
      have hve : v = q.first.second.second.epoch () := (Option.some.inj hv).symm
      leaf_norm at hqh hve
      rw [hve, hqh.1]
      exact hmaxid
    · rw [hnv] at hv
      cases l with
      | interrupt => simp [EnumeratedNetwork.transitionEvent] at hv
      | timeout t => simp [EnumeratedNetwork.transitionEvent] at hv
      | message a b m p =>
        simp only [EnumeratedNetwork.transitionEvent] at hv
        split_ifs at hv with hd
        have hc := hamp _ _ _ (by rw [hv]; rfl)
        rw [hv] at hc
        obtain ⟨h, hh1, hh2, hh3⟩ := (AbstractEpochs.honestCastAt_iff _ _).1 hc
        exact h5.2.2.1 v h
            ⟨hh3, hn.1.2.2 ▸ hh1, (hn.2.1 h (hn.1.2.2 ▸ hh1)).2.2 ▸ hh2⟩
  refine le_trans ?_ h6
  dsimp only at hi
  have key : ∀ V : Option Nat, (∀ v, V = some v → v ≤ maxEpoch st) →
      i ∈ (if e ∈ st.nodes[id]!.get!.second.voted ∪
          (if V.isSome = true then {V.get!} else ∅) ∧
          e ∉ st.nodes[id]!.get!.second.voted then
        (st.extra.second.cast e).insert id
            (ReplicatedLogServiceImplementation.summary q.first.first
            (mqy q) e)
      else st.extra.second.cast e) → e ≤ maxEpoch st := by
    intro V hV hi
    rcases V with _ | v
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hi
      split_ifs at hi with hnew
      · rw [Set.union_empty] at hnew
        exact absurd hnew.1 hnew.2
      · exact hold hi
    · simp only [Option.isSome_some, ↓reduceIte, Option.get!_some] at hi
      split_ifs at hi with hnew
      · rw [Dafny.Map.mem_insert] at hi
        rcases hi with hi | hi
        · rcases (Set.mem_union _ _ _).mp hnew.1 with h | h
          · exact absurd h hnew.2
          · rw [Set.mem_singleton_iff] at h
            rw [h]; exact hV v rfl
        · exact hold hi
      · exact hold hi
  exact key _ hvoting hi

theorem epInvar_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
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
    (h5 : EpInvar pcall0 codec st) :
    EpInvar pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨id, ctx, l⟩
  · exact h1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h2
  have hix : IXInvar st := h4.2.2.2.2.1
  have hqv : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
      (⟨.local_ id ctx l, abs⟩ : Transition P1 P2 P4 Nonce).base (some q) :=
    ⟨⟨fun _ => rfl, fun _ => h1⟩, fun q' hq' => by cases hq'; exact h3⟩
  have hmax := maxEpoch_grows_aux_bs wf pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) id h4 hqv h1
  have hcb := cast_below_max_step_aux_bs wf pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) h1 rfl h3 h4 h5 hmax
  have hcert := ep_certs_step wf pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) h1 rfl h3
  have hadopt := mc_adopts_cert_aux_bs wf pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) h1 rfl h3 h4
  obtain ⟨hpure, -⟩ :=
    pure_step_clauses wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
    (some q) h1 rfl h3 h4
  obtain ⟨hlen, hsome, hgrow⟩ := nodes_grow wf pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) h4 hqv
  have hep := ep_step wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
    (some q) h1 rfl h3
  obtain ⟨-, -, -, -, -, -, hcast⟩ := hep
  have hsc :=
      (query_parts2 wf pcall0 cparams crypto codec st id _ q h3 h1).2.2.1
  refine ⟨?_, ?_, hcb, ?_⟩
  rotate_left 2
  ·
    have hcore : CoreStepOk wf pcall0 crypto codec st ⟨.local_ id ctx l, abs⟩ (some q) := by
      core_step_ok
    have hWL := wm_local (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ id ctx l, abs⟩ (some q) h1 rfl
    have hck := (mc_local wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
        (some q) h1 rfl).2.1
    simp only at hWL hck
    intro h ⟨hh, hsh⟩
    rw [hlen] at hh
    have hh0 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true :=
      ⟨hh, by rw [← hsome h hh]; exact hsh⟩
    have hold := h5.2.2.2 h hh0
    have keep : (st.nodes[h]!.get!.first.second.second.wm = 0 ∧
          st.nodes[h]!.get!.first.second.second.wmcert = ByteArray.empty) ∨
        ((mpc pcall0 codec).ckcheck
          (nextState wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
            (some q)).extra.first.second.first.priv
          st.nodes[h]!.get!.first.second.second.wm
          st.nodes[h]!.get!.first.second.second.wmcert).isSome = true := by
      rcases hold with h0 | hc
      · exact Or.inl h0
      · right; rw [hck _ _ hc]; exact hc
    obtain ⟨w1, w2⟩ := hWL h hh0
    rw [w1, w2]
    split_ifs with hc
    · obtain ⟨rfl, -⟩ := hc
      have hr := AbstractCore.raise_wm_eq
        (CoreView.mergeNode st.nodes[h]!.get!.first.second)
        (stepCertified codec (EnumeratedNetwork.transitionEvent crypto
          (.local_ h ctx l)) q ctx.checkRequest)
      have hsc := stepCertified_checks wf pcall0 cparams crypto codec st h
        (EnumeratedNetwork.transitionEvent crypto (.local_ h ctx l)) q ctx.checkRequest
        h3 h1 h4
      generalize stepCertified codec (EnumeratedNetwork.transitionEvent crypto
          (.local_ h ctx l)) q ctx.checkRequest = c at hr hsc
      generalize AbstractCore.raise (CoreView.mergeNode st.nodes[h]!.get!.first.second) c = r
        at hr
      simp only [CoreView.mergeNode_wm, CoreView.mergeNode_wmcert] at hr
      rcases c with _ | ⟨k, cert⟩
      · simp only [Prod.mk.injEq] at hr
        rw [hr.1, hr.2]; exact keep
      · dsimp only at hr
        by_cases hk : k > st.nodes[h]!.get!.first.second.second.wm
        · simp only [hk, ↓reduceIte, Prod.mk.injEq] at hr
          rw [hr.1, hr.2]; right
          have := hsc (k, cert) rfl
          rw [hck _ _ this]; exact this
        · simp only [hk, ↓reduceIte, Prod.mk.injEq] at hr
          rw [hr.1, hr.2]; exact keep
    · exact keep
  · intro e he
    rcases hcert e he with he | ⟨hc, rfl⟩
    · obtain ⟨h, hh1, hh2, hh3⟩ := h5.1 e he
      exact ⟨h, hlen ▸ hh1, (hsome h hh1).trans hh2,
        le_trans hh3 (hgrow h ⟨hh1, hh2⟩).1⟩
    · exact ⟨id, hlen ▸ h1.1, hadopt.2.1, hadopt.2.2 hc⟩
  · have hmcl :=
        mc_local wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
        (some q) h1 rfl
    have hck := hmcl.2.1
    have hpar : (nextState wf pcall0 cparams crypto codec st
        ⟨.local_ id ctx l, abs⟩ (some q)).extra.first.second.second.params =
        st.extra.first.second.second.params := hmcl.1
    have hsen :=
      ((query_parts2 wf pcall0 cparams crypto codec st id _ q h3 h1).2.2.2.1).2.1
    have hsrt :=
      ((query_parts2 wf pcall0 cparams crypto codec st id _ q h3 h1).2.2.2.1).2.2.1
    have hret : RetiredBelow st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1
    have hwin : WinInvar st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hqvh := (query_parts_m wf pcall0 cparams crypto codec st id _ q h3
        h1).2.2.2.2.2.2.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hcq, -⟩ := hqvh
    obtain ⟨hlow, hsc', -, -, -, -, -, -, hsec, -, hckc, -⟩ := hcq
    have hwmq := (query_ck_wm wf pcall0 cparams crypto codec st id _ q h3 h1).2
    have hck0 : ((mpc pcall0 codec).ckcheck
        st.extra.first.second.first.priv (q.first.second.second.wm ())
        (q.first.second.second.wmCert ())).isSome = true := by
      rw [hwmq.1, hwmq.2]
      rcases h5.2.2.2 id h1 with ⟨h0, hc0⟩ | hc
      · have hlw := (hwin id h1).2.2
        rw [h0] at hlw ⊢
        rw [hc0]
        have hl0 : st.nodes[id]!.get!.first.second.first.ledger.low = 0 := by
          try unfold ProtocolDefinitions.SeqNum at *
          omega
        have hs := hsec _ _ _ hckc
        leaf_norm at hs hckc
        simp only [hl0, ↓reduceIte] at hs hckc
        rw [hs.1] at hckc
        exact Option.isSome_iff_exists.mpr ⟨_, hckc⟩
      · exact hc
    rintro e i hi
    rw [hcast e] at hi ⊢
    rw [hpar]
    have hold : i ∈ st.extra.second.cast e →
        stateCP (pcall0.first.first (logCodec codec))
          (nextState wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
              (some q)).extra.first.first.priv
          (mpc pcall0 codec)
          (nextState wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
              (some q)).extra.first.second.first.priv
          st.extra.first.second.second.params.window
          e ((st.extra.second.cast e).get! i) () = true := fun h =>
      stateCP_mono_bs _ _ _ _ _ _ hpure hck _ e _ (h5.2.1 e i h)
    have key : ∀ (P : Prop) (inst : Decidable P),
        i ∈ (@ite _ P inst ((st.extra.second.cast e).insert id
          (ReplicatedLogServiceImplementation.summary q.first.first
              (mqy q) e)) (st.extra.second.cast e)) →
        stateCP (pcall0.first.first (logCodec codec))
          (nextState wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
              (some q)).extra.first.first.priv
          (mpc pcall0 codec)
          (nextState wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
              (some q)).extra.first.second.first.priv
          st.extra.first.second.second.params.window
          e ((@ite _ P inst ((st.extra.second.cast e).insert id
          (ReplicatedLogServiceImplementation.summary q.first.first
              (mqy q) e)) (st.extra.second.cast e)).get! i)
          () = true := by
      intro P inst hi
      by_cases hp : P
      · simp only [hp, ite_true] at hi ⊢
        by_cases hid : i = id
        · subst hid
          simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some,
            ReplicatedLogServiceImplementation.summary]
          apply stateCP_summary_bs
          · dsimp only
            leaf_norm
            rw [hck _ _ hck0]
            exact hck0
          intro k hk
          dsimp only at hk ⊢
          leaf_norm at hk ⊢
          obtain ⟨a, ⟨hlo, -⟩, b⟩ :=
              hsc (q.first.second.second.wm ()) (q.first.second.second.slots ()) e k hk
          have hen := hsen (q.first.second.second.wm ()) (q.first.second.second.slots ()) e k
            hk
          set sl := ((q.first.first.summary (q.first.second.second.wm ())
              (q.first.second.second.slots ()) e)[k]!).slot with hsl
          have hlw := (hwin i h1).2.2
          have hnr : sl ∉ st.nodes[i]!.get!.first.first.retired := fun hr => by
            have := hret i _ ⟨h1.1, h1.2, hr⟩
            rw [hwmq.1] at hlo
            try unfold ProtocolDefinitions.SeqNum at *
            omega
          have hw : sl < st.nodes[i]!.get!.first.second.second.wm +
              st.extra.first.second.second.params.window :=
            (hwin i h1).2.1 _ ⟨hen, hnr⟩
          rw [← hwmq.1] at hw
          have hso := hsrt (q.first.second.second.wm ()) (q.first.second.second.slots ()) e k
          refine ⟨a, ⟨hlo, hw, hso⟩, ?_⟩
          · leaf_norm
            rw [hpure _ _ _ _ b]
            exact b
        · rw [Dafny.Map.mem_insert] at hi
          have hi' := hi.resolve_left hid
          simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hid]
          exact hold hi'
      · simp only [hp, ite_false] at hi ⊢
        exact hold hi
    exact key _ _ hi

theorem checked_below_max {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (cp : EpochMultiviewAPI.CheckPayloadAtQ) (e' : Nat)
    (pf : ViewProof) (h1 : IXInvar st) (h2 : EpInvar pcall0 codec st)
    (h3 : AbstractEpochs.CheckSecure (pcall0.second (epochCodec codec))
        (eSt st)) (h4 : e' > 0)
    (h5 : (pcall0.second (epochCodec codec)).Check
        st.extra.second.priv cp e' pf) : e' ≤ maxEpoch st + 1 ∧
    ∃ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
      e' - 1 ∈ st.nodes[h]!.get!.second.voted := by
  have hc := h3 cp e' pf h5
  simp only [show e' ≠ 0 by omega, ↓reduceIte] at hc
  obtain ⟨hrs, hsm, hrec, hauth⟩ := hc
  set recs := ((pcall0.second (epochCodec codec)).records (eSt st).extra.priv e'
      pf).get! with hrecs
  have hn := nodes_honest st
  obtain ⟨hpl, hpe⟩ := honestPart_of st
  have hsuper : Quorum.supermajority (lSt st).nodes.length
      (Partition.count (honestPart (lSt st).nodes)) = true := by
    rw [hpl, hn.1.1]; exact h1.1
  obtain ⟨i, hi1, hi2, hi3⟩ :=
    honest_voter (lSt st) (eSt st) (honestPart st.nodes) recs
    ⟨hn.1.2.2.trans hn.1.1.symm, (honestPartLength _).trans hn.1.1.symm⟩
    (fun i ⟨a, b⟩ => by
      rw [honestPartLength] at a
      rw [honestPartGet _ i a] at b
      exact ((hn.2.1 i a).1).trans b)
    hsuper
    (by
      rw [hpl]
      have hs := h1.1
      simp only [HonestSuper, Quorum.supermajority, Quorum.majority,
          decide_eq_true_eq] at hs ⊢
      omega)
    hsm (fun i hi => (hrec i hi).1)
  rw [honestPartLength] at hi2
  rw [honestPartGet _ _ hi2] at hi3
  have hie : (recs[i]!).1 < (eSt st).nodes.length := hn.1.2.2 ▸ hi2
  have hise : (eSt st).nodes[(recs[i]!).1]!.isSome = true :=
      (hn.2.1 _ hi2).2.2.trans hi3
  obtain ⟨hmem, -⟩ := hauth i ⟨hi1, honestNode_iff_guard.2 ⟨hie, hise⟩⟩
  have hle := h2.2.2.1 (e' - 1) (recs[i]!).1 ⟨hmem, hi2, hi3⟩
  have hv := (h1.2.2.1 (recs[i]!).1 (e' - 1) ⟨hi2, hi3⟩).mp hmem
  exact ⟨by omega, (recs[i]!).1, hi2, hi3, hv⟩

theorem no_skip {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy) :
    maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) ≤
      maxEpoch st + 1 := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hix : IXInvar st := h1.2.2.2.2.1
  have hep : EpInvar pcall0 codec st := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hlen, hsome, -⟩ :=
      step_frame_aux_bs wf pcall0 cparams crypto codec st tr qy
  obtain ⟨h0, h01, h02⟩ := honest_exists st hix.1
  have hon : ∀ h, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      h < (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[h]!.isSome =
        true :=
    fun h hh => ⟨hlen ▸ hh.1, (hsome _ hh.1) ▸ hh.2⟩
  obtain ⟨hm, hm1, hm2, hm3⟩ := (maxEpoch_is _ h0 (hon h0 ⟨h01, h02⟩)).2
  rw [← hm3]
  have hmax := (maxEpoch_is st h0 ⟨h01, h02⟩).1
  have hm1' : hm < st.nodes.length := hlen ▸ hm1
  have hm2' : st.nodes[hm]!.isSome = true := (hsome _ hm1').symm.trans hm2
  have hle := hmax hm ⟨hm1', hm2'⟩
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨dest, ctx, l⟩
  · obtain ⟨hn, -⟩ := child_step_global wf pcall0 cparams crypto codec st
        ⟨.global g, abs⟩ qy trivial
    rw [hn]; omega
  by_cases hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  swap
  · obtain ⟨-, -, -, hn⟩ := byzantine_local wf pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy hd
    rw [hn]; omega
  obtain ⟨q, hq, hqv⟩ :=
    query_at_aux_bs wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
    qy h2 dest ctx l rfl hd
  subst hq
  have hsv := stepViewsL_at wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) hd rfl
  obtain ⟨-, -, -, -, hoth⟩ := hsv
  by_cases hmd : hm = dest
  · subst hmd
    have hea := mc_epoch_after wf pcall0 cparams crypto codec st
      ⟨.local_ hm ctx l, abs⟩ (some q) hd rfl hqv h1
    obtain ⟨-, -, hea⟩ := hea
    rcases hea with ⟨he, -⟩ | ⟨hgt, hck⟩
    · leaf_norm at he
      rw [he]; omega
    · have hqe := (query_parts wf pcall0 cparams crypto codec st hm _ q hqv
          hd).2.2.2.2.2.2.2.2
      have hn := nodes_honest st
      have hdE : hm < (eSt st).nodes.length ∧
          (eSt st).nodes[hm]!.isSome = true :=
        ⟨hn.1.2.2 ▸ hd.1, (hn.2.1 hm hd.1).2.2.trans hd.2⟩
      unfold AbstractEpochs.QueryValid at hqe
      rw [ifHonest_eq_ite_get!] at hqe
      simp only [hdE, and_self, ↓reduceIte] at hqe
      obtain ⟨-, -, hchk, -, -, -, -, -, hsec⟩ := hqe
      have hcs := hsec.1
      unfold edgeCheckEpoch at hck
      have := (checked_below_max pcall0 codec st _ _ _ hix hep hcs (by omega)
        ((hchk _ _ _).mp hck)).1
      exact this
  · have := hoth hm ⟨hm1', hmd, hm2'⟩
    rw [this]; omega

theorem mc_adopts_cert {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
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
    (h4 : InvarHelper wf pcall0 codec st) :
    match tr.base, qy with
    | .local_ id _ _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let c := q.second.nowCertificate
          (ReplicatedLogServiceImplementation.checkSummary q.first.first
          (mqy q))
      st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
      (c.isSome = true → st'.nodes[id]!.get!.first.second.second.epoch ≥ c.get!.1)
    | _, _ => True :=
  mc_adopts_cert_aux_bs wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4

theorem maxEpoch_same_nodes {P1 P2 P4 : Type}
    (st st' : State P1 P2 P4) (n : Nat)
    (h : st'.nodes = st.nodes) : maxEpochUpTo st' n = maxEpochUpTo st n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [maxEpochUpTo, ih, h]

theorem epInvar_nonlocal {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : ¬ (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False))
    (h3 : EpInvar pcall0 codec st) :
    EpInvar pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have key : ∀ st' : State P1 P2 P4, st'.extra.first.first =
      st.extra.first.first → st'.extra.first.second = st.extra.first.second →
      st'.extra.second = st.extra.second → st'.nodes = st.nodes →
        EpInvar pcall0 codec st' := by
    intro st' hv hvc hc hn
    have hm : maxEpoch st' = maxEpoch st := by
      unfold maxEpoch; rw [hn]; exact maxEpoch_same_nodes st st' _ hn
    unfold EpInvar
    simp only [hv, hvc, hc, hn, hm]
    exact h3
  rcases hb : tr.base with g | ⟨dest, ctx, l⟩
  · obtain ⟨hn, -, -, hvc, -, hv, hc⟩ :=
      child_step_global wf pcall0 cparams crypto codec st tr qy
        (by rw [hb]; trivial)
    exact key _ (hv) hvc hc hn
  · rw [hb] at h1
    obtain ⟨hv, hvc, hc, hn⟩ :=
      byzantine_local wf pcall0 cparams crypto codec st tr qy
        (by rw [hb]; exact h1)
    exact key _ hv hvc hc hn

theorem fair_ep_is {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (t : AbstractEpochs.Task) :
    let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let _rtr := rTr wf pcall0 cparams crypto codec tr qy
    (FairV wf pcall0 cparams crypto codec (.extraF (.client t)) st tr qy ↔
      AbstractEpochs.FairHelper (pcall0.second (epochCodec codec)) crypto
        (epochCodec codec) t (eSt st)
        (eTr wf pcall0 cparams crypto codec st tr qy)) :=
  Iff.rfl

theorem bs_wrap_dest {Nonce C S N : Type} (c0 : C)
    (s : ProofBuilder.AbstractState S N) (d : NodeID) (c : C)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∃ c', AbstractProtocol2OptionalBroadcast.wrapTransition c0 s
      (.local_ d c l) = .local_ d c' l := by
  unfold AbstractProtocol2OptionalBroadcast.wrapTransition
  dsimp only
  split_ifs
  · exact ⟨c, rfl⟩
  · exact ⟨c0, rfl⟩

theorem bs_lockstep2_dest {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (d : NodeID)
    (c : JoinProgram2Sum.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ c' l', AbstractProtocol2OptionalBroadcast.lockstep2 codec
      (.local_ d c l) = .local_ d c' l' := by
  cases l with
  | interrupt => exact ⟨_, _, rfl⟩
  | timeout t => exact ⟨_, _, rfl⟩
  | message cr sr msg ps =>
    unfold AbstractProtocol2OptionalBroadcast.lockstep2
    dsimp only
    split
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

theorem eTr_dest {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    match tr.base, (eTr wf pcall0 cparams crypto codec st tr qy).base with
    | .local_ dest _ _, .local_ edest _ _ => edest = dest
    | .global _, .global _ => True
    | _, _ => False := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact trivial
  | local_ d ctx l =>
    have hm : (eTr wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩ qy).base =
        AbstractProtocol2OptionalBroadcast.lockstep2 codec
          (AbstractProtocol2OptionalBroadcast.wrapTransition
            (cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M)
                (Nonce := Nonce) wf).ctx0 st
            (ProofBuilder.restrictTransition
              (ReplicatedLogServiceImplementation.contextJ wf) crypto codec
                (cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M)
                    (Nonce := Nonce) wf).ctx0 qy
              (.local_ d ctx l))) := rfl
    obtain ⟨c1, hc1⟩ : ∃ c1, ProofBuilder.restrictTransition
        (ReplicatedLogServiceImplementation.contextJ wf) crypto codec
        (cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).ctx0
          qy (.local_ d ctx l) =
        .local_ d c1 l := ⟨_, rfl⟩
    rw [hc1] at hm
    obtain ⟨c2, hc2⟩ := bs_wrap_dest (cVx (P1 := P1) (P2 := P2) (P4 := P4)
      (M := M) (Nonce := Nonce) wf).ctx0 st d c1 l
    rw [hc2] at hm
    obtain ⟨c5, l5, hc5⟩ := bs_lockstep2_dest codec d c2 l
    rw [hc5] at hm
    show match EnumeratedNetwork.Transition.local_ d ctx l,
      (eTr wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩ qy).base with
      | .local_ dest _ _, .local_ edest _ _ => edest = dest
      | .global _, .global _ => True
      | _, _ => False
    rw [hm]

theorem eTr_not_honest {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : ¬ (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)) :
    let etr := eTr wf pcall0 cparams crypto codec st tr qy
    ¬ (match etr.base with
       | .local_ dest _ _ => dest < (eSt st).nodes.length ∧
           (eSt st).nodes[dest]!.isSome = true
       | .global _ => False) := by
  dsimp only
  have hn := nodes_honest st
  have hD := eTr_dest wf pcall0 cparams crypto codec st tr qy
  cases he : (eTr wf pcall0 cparams crypto codec st tr qy).base with
  | global g' => exact fun h => h
  | local_ d' c' l' =>
    rw [he] at hD
    rcases hb : tr.base with g | ⟨dest, ctx, l⟩
    · rw [hb] at hD; exact hD.elim
    · rw [hb] at h1 hD
      simp only at hD h1
      subst hD
      rintro ⟨a, b⟩
      have a' : d' < st.nodes.length := hn.1.2.2 ▸ a
      exact h1 ⟨a', (hn.2.1 d' a').2.2 ▸ b⟩

theorem certify_owed {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : st.stable = true)
    (h4 : ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      maxEpoch st ∈ st.nodes[h]!.get!.second.voted) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let _rtr := rTr wf pcall0 cparams crypto codec tr qy
    FairV wf pcall0 cparams crypto codec (.extraF (.client (.certifyF (maxEpoch st)))) st tr qy →
      maxEpoch st' > maxEpoch st := by
  intro st' vx rtr hf
  have hf' := (fair_ep_is wf pcall0 cparams crypto codec st tr qy _).mp hf
  clear hf
  have hix : IXInvar st := h1.2.2.2.2.1
  have hep : EpInvar pcall0 codec st := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn := nodes_honest st
  obtain ⟨h0, h01, h02⟩ := honest_exists st hix.1
  have hmaxst := maxEpoch_is st h0 ⟨h01, h02⟩
  have hen : AbstractEpochs.CertifyEnabled (eSt st) (maxEpoch st) := by
    refine ⟨?_, ?_, h3⟩
    · rw [AbstractEpochs.allVoted_iff]
      intro i ⟨hi1, hi2⟩
      have hi1' : i < st.nodes.length := hn.1.2.2 ▸ hi1
      have hi2' : st.nodes[i]!.isSome = true :=
          ((hn.2.1 i hi1').2.2).symm.trans hi2
      rw [(hn.2.2 i ⟨hi1', hi2'⟩).2.2]
      exact h4 i ⟨hi1', hi2'⟩
    · intro hc
      obtain ⟨h, hh1, hh2, hh3⟩ := hep.1 _ hc
      have := hmaxst.1 h ⟨hh1, hh2⟩
      omega
  obtain ⟨base, abs⟩ := tr
  by_cases hd : (match base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
                             st.nodes[dest]!.isSome = true
      | .global _ => False)
  swap
  · exfalso
    have hne :=
        eTr_not_honest wf pcall0 cparams crypto codec st ⟨base, abs⟩ qy hd
    simp only [AbstractEpochs.FairHelper] at hf'
    revert hne hf'
    generalize eTr wf pcall0 cparams crypto codec st ⟨base, abs⟩ qy = etr
    intro hf' hne
    dsimp only at hne hf'
    rcases hb : etr.base with g | ⟨d, c, l⟩
    · rw [hb] at hf'
      exact hf' hen
    · rw [hb] at hne hf'
      have := hf' hen
      cases l with
      | interrupt => exact this
      | timeout t => exact this
      | message a b m p => exact hne (honestNode_iff_guard.1 this.1)
  rcases base with g | ⟨id, ctx, l⟩
  · exact hd.elim
  obtain ⟨q, hq, hqv⟩ := query_at_aux_bs wf pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ qy h2 id ctx l rfl hd
  subst hq
  obtain ⟨-, hetr⟩ :=
    child_labels_le wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
    (some q) trivial hd rfl
  have hcp :=
      (cCtx_shape2 wf crypto codec ⟨.local_ id ctx l, abs⟩ q trivial).2.2.2.2.2
  have hdE : id < (eSt st).nodes.length ∧ (eSt st).nodes[id]!.isSome = true :=
    ⟨hn.1.2.2 ▸ hd.1, (hn.2.1 id hd.1).2.2.trans hd.2⟩
  have hqe := (query_parts wf pcall0 cparams crypto codec st id _ q hqv
      hd).2.2.2.2.2.2.2.2
  unfold AbstractEpochs.QueryValid at hqe
  rw [ifHonest_eq_ite_get!] at hqe
  simp only [hdE, and_self, ↓reduceIte] at hqe
  obtain ⟨-, -, -, -, -, -, -, -, hsec⟩ := hqe
  have hnow := (hsec.2
      (ReplicatedLogServiceImplementation.checkSummary q.first.first
      (mqy q))).1
  simp only [AbstractEpochs.FairHelper] at hf'
  rw [hetr] at hf'
  dsimp only at hf'
  have hc := hf' hen
  have hadopt := mc_adopts_cert wf pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) hd rfl hqv h1
  obtain ⟨hl', hs', hge⟩ := hadopt
  have hm' := (maxEpoch_is st' id ⟨hl' ▸ hd.1, hs'⟩).1 id ⟨hl' ▸ hd.1, hs'⟩
  have hnc : (q.second.nowCertificate
      (ReplicatedLogServiceImplementation.checkSummary q.first.first
      (mqy q))).isSome = true ∧
        (q.second.nowCertificate
          (ReplicatedLogServiceImplementation.checkSummary q.first.first
          (mqy q))).get!.1 =
      maxEpoch st + 1 := by
    rw [hnow]
    generalize hcx :
        (cCtx wf crypto codec ⟨.local_ id ctx l, abs⟩ q).second = cx at hc hcp
    cases l with
    | interrupt =>
      have e : ∀ k : Prop, relabel (Nonce := Nonce) .interrupt k =
          .interrupt := by intro k; unfold relabel; simp
      rw [e] at hc; exact hc.elim
    | timeout t =>
      have e : ∀ k : Prop, relabel (Nonce := Nonce) (.timeout t) k =
          .timeout t := by intro k; unfold relabel; simp
      rw [e] at hc; exact hc.elim
    | message a b m p =>
      by_cases hk : IsEPMsg codec m
      · have e : relabel (Nonce := Nonce) (.message a b m p) (IsEPMsg codec m) =
            .message a b m p := by
          unfold relabel; simp [hk]
        dsimp only at hc
        rw [e] at hc
        obtain ⟨-, hc1, hc2⟩ := hc
        rw [hcp] at hc1 hc2
        exact ⟨hc1, hc2⟩
      · have e : relabel (Nonce := Nonce) (.message a b m p) (IsEPMsg codec m) =
            .interrupt := by unfold relabel; simp [hk]
        dsimp only at hc
        rw [e] at hc; exact hc.elim
  have := hge hnc.1
  rw [hnc.2] at this
  show maxEpoch st' > maxEpoch st
  have : st'.nodes[id]!.get!.first.second.second.epoch ≥ maxEpoch st + 1 := this
  omega

theorem p1_src_lt {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src : NodeID) (cnt : Counter) (at_ : NodeID)
    (h1 : P1Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    src < issuers st := by
  obtain ⟨hinv, -, -, hs1, hs2, -, hcu, -⟩ := h1
  exact (hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 at_ ⟨hs1, hs2⟩ _ (hcu at_ ⟨hs1, hs2⟩).2).1

theorem sets_mono {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h2 : P2Same wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    s2Set st' ⊆ s2Set st ∧
    s3Set st' ⊆ s3Set st ∧
    s4Set st' ⊆ s4Set st ∧
    tCount st' ≤ tCount st ∧
    (tCount st' = tCount st →
      s2Set st' = s2Set st ∧ s3Set st' = s3Set st ∧ s4Set st' = s4Set st) := by
  dsimp only
  have h2' := h2
  obtain ⟨hlen, hsome, -, -, -, -, -, -, -, hmax, hmono⟩ := h2'
  set st' := nextState wf pcall0 cparams crypto codec st tr qy with hst'
  have hh : ∀ h, h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true →
      h < st.nodes.length ∧ st.nodes[h]!.isSome = true := by
    intro h ⟨a, b⟩
    have a' : h < st.nodes.length := hlen ▸ a
    exact ⟨a', (hsome h a') ▸ b⟩
  have s2 : s2Set st' ⊆ s2Set st := by
    intro h hm
    simp only [s2Set, Finset.mem_filter, Finset.mem_range] at hm ⊢
    obtain ⟨a, b⟩ := hh h ⟨hm.1, hm.2.1⟩
    have := (hmono h ⟨a, b⟩).2.2.2.2.2.1
    refine ⟨a, b, ?_⟩
    have := hm.2.2
    rw [hmax] at this
    omega
  have s3 : s3Set st' ⊆ s3Set st := by
    intro h hm
    simp only [s3Set, Finset.mem_filter, Finset.mem_range] at hm ⊢
    obtain ⟨a, b⟩ := hh h ⟨hm.1, hm.2.1⟩
    have := (hmono h ⟨a, b⟩).2.2.2.2.2.2.1
    refine ⟨a, b, ?_⟩
    have := hm.2.2
    rw [hmax] at this
    omega
  have s4 : s4Set st' ⊆ s4Set st := by
    intro h hm
    simp only [s4Set, Finset.mem_filter, Finset.mem_range] at hm ⊢
    obtain ⟨a, b⟩ := hh h ⟨hm.1, hm.2.1⟩
    have hv := (hmono h ⟨a, b⟩).2.2.2.2.2.2.2.1
    refine ⟨a, b, fun hc => hm.2.2 ?_⟩
    rw [hmax]
    exact hv hc
  have c2 := Finset.card_le_card s2
  have c3 := Finset.card_le_card s3
  have c4 := Finset.card_le_card s4
  refine ⟨s2, s3, s4, ?_, ?_⟩
  · unfold tCount; omega
  · intro heq
    unfold tCount at heq
    exact ⟨Finset.eq_of_subset_of_card_le s2 (by omega),
      Finset.eq_of_subset_of_card_le s3 (by omega),
      Finset.eq_of_subset_of_card_le s4 (by omega)⟩

theorem held_pos_bs {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID)
    (k : CoreAPI.Key) (hk : k ∈ st.nodes[h]!.get!.first.second.second.held) :
    st.nodes[h]!.get!.first.second.second.held.size > 0 := by
  unfold Dafny.Map.size
  exact Finset.card_pos.mpr ⟨k, (Dafny.Map.mem_keys _ _).mpr hk⟩

theorem held_kept_unless_run_any_aux_bs {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (y : NodeID)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : y < st.nodes.length ∧ st.nodes[y]!.isSome = true) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧ st'.nodes[y]!.isSome = true ∧
    (st.nodes[y]!.get!.first.second.second.held.size > 0 →
      st'.nodes[y]!.get!.first.second.second.held.size > 0 ∨
        st'.nodes[y]!.get!.first.second.first.ledger.exec >
          st.nodes[y]!.get!.first.second.first.ledger.exec) := by
  obtain ⟨-, -, hlen, hsome, -⟩ :=
      step_frame_aux_bs wf pcall0 cparams crypto codec st tr qy
  refine ⟨hlen, (hsome y h3.1) ▸ h3.2, fun hpos => ?_⟩
  unfold Dafny.Map.size at hpos
  obtain ⟨k, hk0⟩ := Finset.card_pos.mp hpos
  have hk : k ∈ st.nodes[y]!.get!.first.second.second.held :=
      (Dafny.Map.mem_keys _ _).mp hk0
  obtain ⟨-, -, hkk⟩ :=
      held_kept_unless_run wf pcall0 cparams crypto codec st tr qy
      y k h1 h2 h3 hk
  rcases hkk with hk' | hgt
  · left
    exact held_pos_bs _ y k hk'
  · right
    have hlive := (h1.2.2.2.2.2.2.2.2.2.2.1 y h3).2.1 k hk
    obtain ⟨-, -, hmv⟩ :=
        exec_moves_at wf pcall0 cparams crypto codec st tr qy y k.1 h1 h2 h3
    exact hmv (lt_of_le_of_lt hlive hgt).ne'

noncomputable def atEBS {P1 P2 P4 : Type} (st : State P1 P2 P4) : Finset Nat :=
  (Finset.range st.nodes.length).filter (fun h =>
    st.nodes[h]!.isSome = true ∧
        st.nodes[h]!.get!.first.second.second.epoch = maxEpoch st)

theorem badMeasure_l2_bs {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID) (h : s2Set st ≠ ∅) :
    badMeasure wf st src at_ = (tCount st,
      .extraF (.view
        (.client (.view (.gossipF (if atEBS st ≠ ∅ then leastOf (atEBS st) else 0)
        (leastOf (s2Set st)) (maxEpoch st)))))) := by
  unfold badMeasure
  simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
  rfl

theorem bad_l2 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Level wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : s2Set st ≠ ∅) :
    BadStepOk wf pcall0 cparams crypto codec st tr qy src at_ := by
  obtain ⟨hctx, hsame, he2, he3, he4⟩ := h1
  have hctx' := hctx
  obtain ⟨⟨hinv, hqv, hstab, hs1, hs2, -, hcuA, -⟩, -, -⟩ := hctx'
  obtain ⟨hlen, hsome, -, -, hinv', -, hsrc, -, hnf', hmax, hmono⟩ := hsame
  unfold BadStepOk
  dsimp only
  set st' := nextState wf pcall0 cparams crypto codec st tr qy with hst'
  have hy := (leastOf_spec (s2Set st) h2).1
  set y := leastOf (s2Set st) with hydef
  have hy' := hy
  simp only [s2Set, Finset.mem_filter, Finset.mem_range] at hy'
  obtain ⟨hy1, hy2, hy3⟩ := hy'
  have hon : ∀ h, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true :=
    fun h hh => ⟨hlen ▸ hh.1, (hsome _ hh.1) ▸ hh.2⟩
  have hatE : atEBS st' = atEBS st := by
    ext h
    simp only [atEBS, Finset.mem_filter, Finset.mem_range, hmax]
    constructor
    · rintro ⟨a, b, c⟩
      have a' : h < st.nodes.length := hlen ▸ a
      have b' : st.nodes[h]!.isSome = true := (hsome _ a') ▸ b
      refine ⟨a', b', ?_⟩
      have hle := (hmono h ⟨a', b'⟩).2.2.2.2.2.1
      have hge : ¬ st.nodes[h]!.get!.first.second.second.epoch < maxEpoch st := by
        intro hc
        have : h ∈ s2Set st' := by
          rw [he2]
          simp only [s2Set, Finset.mem_filter, Finset.mem_range];
              exact ⟨a', b', hc⟩
        simp only [s2Set, Finset.mem_filter, Finset.mem_range, hmax] at this
        omega
      have := (maxEpoch_is st h ⟨a', b'⟩).1 h ⟨a', b'⟩
      omega
    · rintro ⟨a, b, c⟩
      obtain ⟨a', b'⟩ := hon h ⟨a, b⟩
      refine ⟨a', b', ?_⟩
      have hle := (hmono h ⟨a, b⟩).2.2.2.2.2.1
      have := (maxEpoch_is st' h ⟨a', b'⟩).1 h ⟨a', b'⟩
      rw [hmax] at this
      omega
  obtain ⟨h0, h01, h02, h03⟩ := (maxEpoch_is st y ⟨hy1, hy2⟩).2
  have hne : atEBS st ≠ ∅ := by
    intro hc
    have : h0 ∈ atEBS st := by
      simp only [atEBS, Finset.mem_filter, Finset.mem_range]; exact
          ⟨h01, h02, h03⟩
    rw [hc] at this; simp at this
  have hn := (leastOf_spec (atEBS st) hne).1
  set n := leastOf (atEBS st) with hndef
  have hn' := hn
  simp only [atEBS, Finset.mem_filter, Finset.mem_range] at hn'
  obtain ⟨hn1, hn2, hn3⟩ := hn'
  have hcu : CaughtUp st src at_ n := hcuA n ⟨hn1, hn2⟩
  have hclk : st.nodes[n]!.get!.first.second.second.held.size > 0 :=
    held_pos_bs st n _ hcu.2
  obtain ⟨-, -, hgo⟩ :=
    gossip_owed wf pcall0 cparams crypto codec st tr qy n y hinv hqv hstab
    ⟨hn1, hn2, hy1, hy2⟩ (by omega) hclk
  rw [← hst', hn3] at hgo
  have hb := badMeasure_l2_bs wf st src at_ h2
  have hb' := badMeasure_l2_bs wf st' src at_ (he2 ▸ h2)
  have hs' := hon at_ ⟨hs1, hs2⟩
  refine ⟨hs'.1, hs'.2, ?_⟩
  rw [hb, hb', he2, hmax, hatE, ← hydef]
  simp only [BadRestDec, true_and]
  intro hf
  have hy'' : y ∈ s2Set st' := he2 ▸ hy
  simp only [s2Set, Finset.mem_filter, Finset.mem_range, hmax] at hy''
  simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte, ← hndef] at hf
  have := hgo hf
  omega

theorem badMeasure_l3_bs {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h : s2Set st = ∅ ∧ s3Set st ≠ ∅) :
    badMeasure wf st src at_ =
      (tCount st, .extraF (.view (.client (.view (.suspectF
      (leastOf (s3Set st))
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
          src) (maxEpoch st)))))) := by
  unfold badMeasure
  simp only [h.1, h.2, ne_eq, not_true_eq_false,
      not_false_eq_true, ↓reduceIte]

theorem bad_l3 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Level wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : s2Set st = ∅ ∧ s3Set st ≠ ∅) :
    BadStepOk wf pcall0 cparams crypto codec st tr qy src at_ := by
  obtain ⟨hctx, hsame, he2, he3, he4⟩ := h1
  have hctx' := hctx
  obtain ⟨⟨hinv, hqv, hstab, hs1, hs2, -, hcuA, -⟩, -, -⟩ := hctx'
  obtain ⟨hlen, hsome, -, -, hinv', -, hsrc, -, hnf', hmax, -⟩ := hsame
  unfold BadStepOk
  dsimp only
  set st' := nextState wf pcall0 cparams crypto codec st tr qy with hst'
  have hy := (leastOf_spec (s3Set st) h2.2).1
  set y := leastOf (s3Set st) with hydef
  have hy' := hy
  simp only [s3Set, Finset.mem_filter, Finset.mem_range] at hy'
  obtain ⟨hy1, hy2, hy3⟩ := hy'
  have hyE := (maxEpoch_is st y ⟨hy1, hy2⟩).1 y ⟨hy1, hy2⟩
  have hy4 : ¬ st.nodes[y]!.get!.first.second.second.epoch < maxEpoch st := by
    intro hc
    have : y ∈ s2Set st := by
      simp only [s2Set, Finset.mem_filter, Finset.mem_range];
          exact ⟨hy1, hy2, hc⟩
    rw [h2.1] at this; simp at this
  have hcu : CaughtUp st src at_ y := hcuA y ⟨hy1, hy2⟩
  obtain ⟨hcu1, hcu2⟩ := hcu
  obtain ⟨-, -, hso⟩ := suspect_owed wf pcall0 cparams crypto codec st tr qy y
    (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src)
      hinv hqv hstab
    ⟨hy1, hy2⟩ (by omega) hcu2 hcu1
  rw [← hst'] at hso
  have hyEq : st.nodes[y]!.get!.first.second.second.epoch = maxEpoch st := by omega
  rw [hyEq] at hso
  have hb := badMeasure_l3_bs wf st src at_ h2
  have hb' := badMeasure_l3_bs wf st' src at_
      ⟨he2.trans h2.1, he3 ▸ h2.2⟩
  have hs' : at_ < st'.nodes.length ∧ st'.nodes[at_]!.isSome = true :=
    ⟨hlen ▸ hs1, (hsome _ hs1) ▸ hs2⟩
  have hy' : y < st'.nodes.length ∧ st'.nodes[y]!.isSome = true :=
    ⟨hlen ▸ hy1, (hsome _ hy1) ▸ hy2⟩
  refine ⟨hs'.1, hs'.2, ?_⟩
  rw [hb, hb', he3, hmax, hsrc]
  simp only [BadRestDec, true_and]
  intro hf
  rcases hso hf with hsu | hgt
  · have : y ∈ s3Set st' := he3 ▸ hy
    simp only [s3Set, Finset.mem_filter, Finset.mem_range] at this
    have := this.2.2
    rw [hsu, hmax] at this
    omega
  · rw [← hsrc] at hgt
    exact hnf' (not_ahead wf st' src at_ y hinv'.2.2.2.1
      ((issuers_step wf pcall0 cparams crypto codec st tr qy).symm ▸
        p1_src_lt wf pcall0 cparams crypto codec st tr qy src cnt at_ hctx.1)
      hs' hy' hgt)

theorem badMeasure_l5_bs {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h : s2Set st = ∅ ∧ s3Set st = ∅ ∧ s4Set st = ∅) :
    badMeasure wf st src at_ = (tCount st,
        .extraF (.client (.certifyF (maxEpoch st)))) := by
  unfold badMeasure
  simp only [h.1, h.2.1, h.2.2, ne_eq, not_true_eq_false, ↓reduceIte]

theorem bad_l5 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Level wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : s2Set st = ∅ ∧ s3Set st = ∅ ∧ s4Set st = ∅) :
    BadStepOk wf pcall0 cparams crypto codec st tr qy src at_ := by
  obtain ⟨hctx, hsame, he2, he3, he4⟩ := h1
  have hctx' := hctx
  obtain ⟨⟨hinv, hqv, hstab, hs1, hs2, -⟩, -, -⟩ := hctx'
  obtain ⟨hlen, hsome, -, -, -, -, -, -, -, hmax, -⟩ := hsame
  unfold BadStepOk
  dsimp only
  set st' := nextState wf pcall0 cparams crypto codec st tr qy with hst'
  have hvoted : ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      maxEpoch st ∈ st.nodes[h]!.get!.second.voted := by
    intro h hh
    by_contra hc
    have : h ∈ s4Set st := by
      simp only [s4Set, Finset.mem_filter, Finset.mem_range]
      exact ⟨hh.1, hh.2, hc⟩
    rw [h2.2.2] at this
    simp at this
  have hc :=
      certify_owed wf pcall0 cparams crypto codec st tr qy hinv hqv hstab hvoted
  rw [← hst'] at hc
  have hb := badMeasure_l5_bs wf st src at_ h2
  have hb' := badMeasure_l5_bs wf st' src at_
    ⟨he2.trans h2.1, he3.trans h2.2.1, he4.trans h2.2.2⟩
  refine ⟨hlen ▸ hs1, (hsome _ hs1) ▸ hs2, ?_⟩
  simp only [hb, hb', hmax, BadRestDec, true_and]
  intro hf
  have := hc hf
  omega

theorem fair_tick_is_bs {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (hci : CoreInvar codec st := by core_invar) :
    let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    (FairV wf pcall0 cparams crypto codec .tickF st tr qy ↔
      (match tr.base with | .global .tick => True | _ => False) ∧
        vx.Tickp st) := by
  intro vx
  simp only [FairV, ProofBuilder.Fair]
  rcases hb : tr.base with g | _
  · cases g <;> simp [vx, rTr, ProofBuilder.restrictTransition, hb];
      exact ⟨tickp_of_tickV wf crypto codec st hci, tickV_of_tickp wf codec st⟩
  · simp [rTr, ProofBuilder.restrictTransition, hb]

theorem badMeasure_l4_bs {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h : s2Set st = ∅ ∧ s3Set st = ∅ ∧ s4Set st ≠ ∅) :
    badMeasure wf st src at_ =
      (tCount st,
        .extraF (.view (.client (.client (.heartbeatF (leastOf (s4Set st))))))) := by
  unfold badMeasure
  simp only [h.1, h.2.1, h.2.2, ne_eq, not_true_eq_false,
    not_false_eq_true, ↓reduceIte]

theorem bad_l4 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Level wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : s2Set st = ∅ ∧ s3Set st = ∅ ∧ s4Set st ≠ ∅)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    BadStepOk wf pcall0 cparams crypto codec st tr qy src at_ := by
  obtain ⟨hctx, hsame, he2, he3, he4⟩ := h1
  have hctx' := hctx
  obtain ⟨⟨hinv, hqv, hstab, hs1, hs2, -, hcu, -⟩, -, -⟩ := hctx'
  obtain ⟨hlen, hsome, -, -, hinv', -, hsrc, -, hnf', hmax, hmono⟩ := hsame
  unfold BadStepOk
  dsimp only
  obtain ⟨-, hdel, -, -, htime⟩ :=
      step_frame_aux_bs wf pcall0 cparams crypto codec st tr qy
  have hfair := fair_tick_is_bs wf pcall0 cparams crypto codec st tr qy
  set st' := nextState wf pcall0 cparams crypto codec st tr qy with hst'
  have hy := (leastOf_spec (s4Set st) h2.2.2).1
  set y := leastOf (s4Set st) with hydef
  have hy' := hy
  simp only [s4Set, Finset.mem_filter, Finset.mem_range] at hy'
  obtain ⟨hy1, hy2, hy3⟩ := hy'
  have hy4 : ¬ st.nodes[y]!.get!.first.second.second.epoch < maxEpoch st := by
    intro hc
    have : y ∈ s2Set st := by
      simp only [s2Set, Finset.mem_filter, Finset.mem_range];
          exact ⟨hy1, hy2, hc⟩
    rw [h2.1] at this; simp at this
  have hy5 : ¬ st.nodes[y]!.get!.first.second.second.suspected ≤ maxEpoch st := by
    intro hc
    have : y ∈ s3Set st := by
      simp only [s3Set, Finset.mem_filter, Finset.mem_range];
          exact ⟨hy1, hy2, hc⟩
    rw [h2.2.1] at this; simp at this
  have hyE := (maxEpoch_is st y ⟨hy1, hy2⟩).1 y ⟨hy1, hy2⟩
  have hyeq : st.nodes[y]!.get!.first.second.second.epoch = maxEpoch st := by omega
  have hon : ∀ h, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true :=
    fun h hh => ⟨hlen ▸ hh.1, (hsome _ hh.1) ▸ hh.2⟩
  have hyS4' : y ∈ s4Set st' := he4 ▸ hy
  simp only [s4Set, Finset.mem_filter, Finset.mem_range, hmax] at hyS4'
  have hheld : st.nodes[y]!.get!.first.second.second.held.size > 0 :=
    held_pos_bs st y _ (hcu y ⟨hy1, hy2⟩).2
  have hs' := hon at_ ⟨hs1, hs2⟩
  refine ⟨hs'.1, hs'.2, ?_⟩
  by_cases hmsg : (match tr.base with
      | .local_ dest _ (.message _ _ msg _) => dest = y ∧ IsSelfFetch codec msg y
      | _ => False)
  · exfalso
    rcases hb : tr.base with g | ⟨dest, ctx, l⟩
    · rw [hb] at hmsg; exact hmsg
    · cases l with
      | interrupt => rw [hb] at hmsg; exact hmsg
      | timeout _ => rw [hb] at hmsg; exact hmsg
      | message c sr msg ps =>
        rw [hb] at hmsg
        obtain ⟨hd, hsf⟩ := hmsg
        have hmc := isSelfFetch_mc codec msg _ hsf
        subst hd
        have hdv :=
          delivery_votes wf pcall0 cparams crypto codec st tr qy hinv hqv
          (by rw [hb]; exact ⟨hy1, hy2⟩) (by rw [hb]; exact bad_mc_not_ep codec msg hmc)
          (by rw [hb]; dsimp only; omega)
            (by rw [hb]; dsimp only; rw [hyeq]; exact hy3)
        rw [hb] at hdv
        obtain ⟨-, -, hdv⟩ := hdv
        rw [← hst', hyeq] at hdv
        have := (maxEpoch_is st' y (hon y ⟨hy1, hy2⟩)).1 y (hon y ⟨hy1, hy2⟩)
        rw [hmax] at this
        rcases hdv with hv | hv
        · exact hyS4'.2.2 hv
        · omega
  · have hnf := hb_unfair (hcore := hcore) wf pcall0 cparams crypto codec st tr qy y hqv hstab
      ⟨hy1, hy2⟩ hheld hmsg
    have hb := badMeasure_l4_bs wf st src at_ h2
    have hb' := badMeasure_l4_bs wf st' src at_
      ⟨he2.trans h2.1, he3.trans h2.2.1, he4 ▸ h2.2.2⟩
    rw [he4, ← hydef] at hb'
    rw [← hydef] at hb
    rw [hb, hb']
    simp only [BadRestDec, true_and]
    exact hnf

theorem bad_t {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h : at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true) :
    (badMeasure wf st src at_).1 = tCount st := by
  have _ := h.1
  unfold badMeasure
  dsimp only
  simp only [apply_ite Prod.fst, ite_self]

theorem good_same {P1 P2 P4 : Type} (st st' : State P1 P2 P4) (e : Nat)
    (h1 : st'.nodes.length = st.nodes.length ∧
      ∀ i : Nat, i < st.nodes.length →
        st'.nodes[i]!.isSome = st.nodes[i]!.isSome)
    (h2 : st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
        st'.delay = st.delay) :
    (∀ k : Nat, GoodStatic st' k ↔ GoodStatic st k) ∧
    nextGood st' e = nextGood st e := by
  have hb : bStar st' = bStar st := by
    simp only [bStar, bLate, cC, tsgmax, gk, gMul, uu, bPost, cm, tr, qb, tshmax,
      gBud4, rmax1, tamax,
      tbmax, askmax, gp, period, k5, cf2, vm, cf, h2.1, h2.2]
  have hk : ∀ k : Nat, GoodStatic st' k ↔ GoodStatic st k := by
    intro k
    simp only [GoodStatic, h2.1, h1.1, hb, h2.2]
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨a, (h1.2 _ a) ▸ b, c⟩
    · rintro ⟨a, b, c⟩
      exact ⟨a, (h1.2 _ a).symm ▸ b, c⟩
  refine ⟨hk, ?_⟩
  have hf : GoodStatic st' = GoodStatic st := funext fun k => propext (hk k)
  unfold nextGood
  simp only [hf]

theorem maxEpoch_grows {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h0 : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : h0 < st.nodes.length ∧ st.nodes[h0]!.isSome = true) :
    maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) ≥ maxEpoch
      st :=
  maxEpoch_grows_aux_bs wf pcall0 cparams crypto codec st tr qy h0 h1 h2 h3

theorem params_kept_aux_bs {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    (nextState wf pcall0 cparams crypto codec st tr
      qy).extra.first.second.second.params = st.extra.first.second.second.params := by
  rcases hb : tr.base with g | ⟨dest, ctx, l⟩
  · have hc := child_step_global wf pcall0 cparams crypto codec st tr qy
        (by rw [hb]; trivial)
    rw [hc.2.2.2.1]
  · obtain ⟨S1, T1, S2, T2, e1, e2, -, -, -, -, hx⟩ :=
      core_extra_step wf pcall0 cparams crypto codec st tr qy dest ctx l hb
    rw [hx, cr_nextBase_params, e2]

theorem bad_levels {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : P2Level wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    BadStepOk wf pcall0 cparams crypto codec st tr qy src at_ := by
  by_cases hs2 : s2Set st ≠ ∅
  · exact bad_l2 wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 hs2
  · rw [not_not] at hs2
    by_cases hs3 : s3Set st ≠ ∅
    · exact bad_l3 wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
          ⟨hs2, hs3⟩
    · rw [not_not] at hs3
      by_cases hs4 : s4Set st ≠ ∅
      · exact bad_l4 (hcore := hcore) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
            ⟨hs2, hs3, hs4⟩
      · rw [not_not] at hs4
        exact bad_l5 wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
            ⟨hs2, hs3, hs4⟩

theorem task_at_intro_bs {M P1 P2 P4 Nonce Task2 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (measure : Codec.Bytes (Message M) → Task2 → State P1 P2 P4 →
      UPfx × ProofBuilder.AbstractTask AbstractLogServiceChild.Task)
    (fair2 : Task2 → LedgerLogService.State (Private P1 P2 P4) →
      AbstractReplicatedLogService.Transition (Private P1 P2 P4) Nonce → Prop)
    (atask : Task2) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h : Invar wf pcall0 crypto codec st ∧
        ProofBuilder.QueryValidity crypto codec
          ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
              wf).Qyp crypto codec pcall0)
          st tr.base qy →
      let cparams :=
        ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
      let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M)
        (Nonce := Nonce) wf
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let m := measure codec atask st
      let m' := measure codec atask st'
      fair2 atask
          (ProofBuilder.semiInterpretStateExtra codec (interpretExtra wf)
              (interpretNode wf) st)
          { base := tr.base, abs := interpretTransition wf pcall0 cparams crypto
              codec st tr qy } ∨
        ULess m'.1 m.1 ∨
        (¬ FairU wf pcall0 cparams crypto codec m.2 st tr qy ∧
              m.1 = m'.1 ∧ m.2 = m'.2)) :
    let cparams :=
      ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    TaskAtV wf pcall0 cparams crypto codec (Invar wf pcall0) ULess (interpretExtra wf)
        (interpretNode wf) (interpretTransition wf pcall0 cparams) measure fair2
        (fun _ _ => True) atask st tr qy := by
  intro cparams vx hi
  have h' := h ⟨hi.1, hi.2.1⟩
  dsimp only at h' ⊢
  exact h'

theorem clocksFresh_kept {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : st.stable = true)
    (h2 : ClocksFresh st ∨
        (match tr.base with | .global .tick => True | _ => False)) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let cvx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    (ClocksFresh st ∨ cvx.Tickp st) → ClocksFresh st' :=
  clocksFresh_kept_aux_bs wf pcall0 cparams crypto codec st tr qy h1 h2

theorem task_phase_w {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (src : NodeID) (cnt : Counter) (dst : NodeID) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : st.stable = true)
    (h2 : ¬ ClocksFresh st) :
    let cparams :=
      ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    TaskAtV wf pcall0 cparams crypto codec (Invar wf pcall0) ULess (interpretExtra wf)
        (interpretNode wf) (interpretTransition wf pcall0 cparams)
        (fun _ (_ : Unit) st => measureDeliver wf st src dst)
        (fun _ => LedgerLogService.FairDeliver wf (interpretPrivateCall wf pcall0 codec)
          crypto src cnt dst)
        (fun _ _ => True) () st tr qy := by
  apply task_at_intro_bs
  intro hIQ cparams vx st' m m'
  obtain ⟨hstab, -, -, -, htime⟩ :=
      step_frame wf pcall0 cparams crypto codec st tr qy
  have hm : m = ((.staleClocks, 0), .tickF) := by
    simp only [m, measureDeliver, h1, h2, not_true_eq_false,
        not_false_eq_true, ↓reduceIte]
  have hs' : st'.stable = true := hstab h1
  by_cases hT : (match tr.base with | .global .tick => True | _ => False) ∧
      vx.Tickp st
  · have hcf : ClocksFresh st' :=
      clocksFresh_kept wf pcall0 cparams crypto codec st tr qy h1
        (Or.inr hT.1) (Or.inr hT.2)
    right; left
    rw [hm]
    exact uLess_rank (mAt_fresh_rank wf st' src dst hs' hcf)
  · have hnf : ¬ FairU wf pcall0 cparams crypto codec m.2 st tr qy := by
      rw [hm]
      simp only [FairU, FairV, ProofBuilder.Fair]
      rintro ⟨ha, hb⟩
      apply hT
      refine ⟨?_, tickp_of_tickV wf crypto codec st (invarHelper_core hIQ.1) hb⟩
      revert ha
      rcases hb' : tr.base with g | _
      · cases g <;> simp [rTr, ProofBuilder.restrictTransition, hb']
      · simp [rTr, ProofBuilder.restrictTransition, hb']
    by_cases hcf : ClocksFresh st'
    · right; left
      rw [hm]
      exact uLess_rank (mAt_fresh_rank wf st' src dst hs' hcf)
    · have hm' : m' = ((.staleClocks, 0), .tickF) := by
        simp only [m', measureDeliver, hs', hcf, not_true_eq_false,
            not_false_eq_true, ↓reduceIte]
      right; right
      exact ⟨hnf, by rw [hm, hm'], by rw [hm, hm']⟩

theorem runs_executes {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : st.stable = true)
    (h4 : ClocksFresh st)
    (h5 : Runs wf st src at_) (hsrc : src < issuers st)
    (h6 : ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src ≤
        cnt)
    (h7 : match tr.base with
      | .local_ dest _ (.message _ _ _ _) => dest = at_
      | _ => False) :
    SrcMoves wf pcall0 cparams crypto codec st tr qy src at_ := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  set st' := nextState wf pcall0 cparams crypto codec st tr qy with hst'
  obtain ⟨-, -, hlen, hsome, -⟩ :=
      step_frame_aux_bs wf pcall0 cparams crypto codec st tr qy
  obtain ⟨hs1, hs2, hrun⟩ := h5
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨dest, ctx, l⟩
  · exact h7.elim
  cases l with
  | interrupt => exact h7.elim
  | timeout _ => exact h7.elim
  | message c s m p =>
  have hd : dest = at_ := h7
  subst hd
  obtain ⟨q, hq, hqv⟩ :=
    query_at_aux_bs wf pcall0 cparams crypto codec st _ qy h2 dest ctx _ rfl
    ⟨hs1, hs2⟩
  subst hq
  obtain ⟨msg, sigs, hev⟩ : ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx (.message c s m p)) =
        .message msg sigs :=
    ⟨_, _, rfl⟩
  obtain ⟨-, hx⟩ := xc_local (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx (.message c s m p), abs⟩ (some q) ⟨hs1, hs2⟩ rfl
  have hl := (hx dest ⟨hs1, hs2⟩).2
  simp only [hev, not_false_eq_true, and_self, ↓reduceIte] at hl
  have hge := stepLedger_ge wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx (.message c s m p), abs⟩ (some q) ⟨hs1, hs2⟩ rfl
      hqv h1 (by simp)
  simp only [hev] at hge
  have hqv' :
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st dest
      (.message msg sigs) q := by rw [← hev]; exact hqv
  set xn := st.nodes[dest]!.get!.first.second.first.ledger with hxn
  set evt : Event := .message msg sigs with hevt
  set d := ReplicatedLogServiceRestriction.decision codec evt q ctx.checkRequest with hd
  have hdis := decision_is_state wf pcall0 cparams crypto codec st dest evt q
      ctx.checkRequest hqv' ⟨hs1, hs2⟩ h1
  have hok := (h1.2.2.2.1 dest ⟨hs1, hs2⟩).1
  have hrm :=
    (run_mono wf st.extra.first.first.log (issuers st) (period st) xn d hok
    (fun hh => by
      obtain ⟨hm, he⟩ := hdis.2.1 ⟨hh.1, hh.2.2⟩
      exact ⟨hm, he.symm⟩)).2 src hsrc
  have hsc := (step_counts wf (issuers st) (period st) xn d true).1
  simp only [↓reduceIte] at hsc
  have h0 : ExecutionLedger.expected (stepLedger0 wf codec st dest evt q ctx.checkRequest) src =
      ExecutionLedger.expected (runOf wf (issuers st) (period st) xn d).1
        src := by
    have e : stepLedger0 wf codec st dest evt q ctx.checkRequest =
        (ExecutionLedger.step wf (issuers st) (period st) xn d true).1 := rfl
    rw [e]
    unfold ExecutionLedger.expected
    simp only [hsc]
  have hE :
      ExecutionLedger.expected st'.nodes[dest]!.get!.first.second.first.ledger src >
      ExecutionLedger.expected xn src := by
    have h5 := hge src hsrc
    simp only [st', hl]
    rw [h0] at h5
    exact lt_of_lt_of_le (lt_of_lt_of_le hrun hrm) h5
  have hs' : dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true :=
    ⟨hlen ▸ hs1, (hsome _ hs1) ▸ hs2⟩
  exact ⟨hs1, hs2, hs'.1, hs'.2, Nat.ne_of_gt hE⟩

end ReplicatedLogServiceRestriction
