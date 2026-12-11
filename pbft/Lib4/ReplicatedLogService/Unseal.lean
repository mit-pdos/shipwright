import Lib4.ReplicatedLogService.ChildStep

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

theorem epochUnseal_monotone (cc : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (cc' : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u' : LogAPI.UnsealQ) (c' : LogAPI.CheckEpochQ) (m' : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof)
    (h1 : ∀ n e0 k ct, (cc n e0 k ct ()).isSome = true → cc' n e0 k ct () =
        cc n e0 k ct ()) (h2 : ∀ p, (u p ()).isSome = true → u' p () = u p ())
    (h3 : ∀ e0 p, c e0 p () = true → c' e0 p () = true)
    (h4 : ∀ e0 p, (m e0 p).isSome = true → m' e0 p = m e0 p)
    (h5 : (epochUnseal cc u c m num e pf).isSome = true) :
    epochUnseal cc' u' c' m' num e pf = epochUnseal cc u c m num e pf := by
  unfold epochUnseal at h5 ⊢
  dsimp only at h5 ⊢
  generalize EpochProofCodec.decode pf = op at h5 ⊢
  by_cases hop : (op.isNone || op.get!.epoch != e) = true
  · simp [hop] at h5
  · simp only [hop, Bool.false_eq_true, ↓reduceIte] at h5 ⊢
    by_cases hom : ((m e op.get!.cert).isNone || !c e op.get!.cert ()) = true
    · simp [hom] at h5
    · have hms : (m e op.get!.cert).isSome = true := by
        cases hx : m e op.get!.cert <;> simp_all
      have hcs : c e op.get!.cert () = true := by
        cases hx : c e op.get!.cert () <;> simp_all
      rw [h4 _ _ hms, h3 _ _ hcs]
      have hn : (m e op.get!.cert).isNone = false := by simpa using hms
      simp only [hn, hcs, Bool.false_eq_true, ↓reduceIte,
        Bool.not_true, Bool.or_false] at h5 ⊢
      by_cases hb : num ∈ (m e op.get!.cert).get!.m
      · simp only [hb, ↓reduceIte] at h5 ⊢
        by_cases hr : op.get!.request.isSome = true
        · simp [hr] at h5
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h5 ⊢
          by_cases hv : (cc num ((m e op.get!.cert).get!.m.get! num).epoch
              ((m e op.get!.cert).get!.m.get! num).kind
              ((m e op.get!.cert).get!.m.get! num).cert ()).isSome = true
          · rw [h1 _ _ _ _ hv]
          · simp [hv] at h5
      · simp only [hb, ↓reduceIte] at h5 ⊢
        by_cases hr : op.get!.request.isNone = true
        · simp only [hr, ↓reduceIte]
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h5 ⊢
          by_cases hv : (u op.get!.request.get! ()).isSome = true
          · rw [h2 _ hv]
          · simp [hv] at h5

theorem epochUnseal_u_at (cc : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u u' : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof)
    (h : (epochUnseal cc u c m num e pf).isSome = true)
    (hu : ∀ ep P, EpochProofCodec.decode pf = some ep → ep.request = some P →
      (u P ()).isSome = true → u' P () = u P ()) :
    epochUnseal cc u' c m num e pf = epochUnseal cc u c m num e pf := by
  cases hd : EpochProofCodec.decode pf with
  | none => simp [epochUnseal, hd] at h
  | some ep =>
    cases hr : ep.request with
    | none =>
      unfold epochUnseal
      simp only [hd, Option.get!_some, hr, Option.isNone_none, Option.isSome_none,
        ↓reduceIte, Bool.false_eq_true]
    | some P =>
      have hx := hu ep P hd hr
      unfold epochUnseal at h ⊢
      simp only [hd, hr, Option.isNone_some, Option.get!_some, Bool.false_or,
        Option.isSome_some] at h ⊢
      split_ifs at h ⊢ <;> first | rfl | simp_all

theorem epochUnseal_req_val (cc : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof) (ep : EpochProofCodec.EpochProof)
    (P : ViewProof) (hd : EpochProofCodec.decode pf = some ep)
    (hr : ep.request = some P)
    (h : (epochUnseal cc u c m num e pf).isSome = true) :
    u P () = some (epochUnseal cc u c m num e pf).get!.1 := by
  unfold epochUnseal at h ⊢
  simp only [hd, hr, Option.isNone_some, Option.get!_some, Bool.false_or,
    Option.isSome_some] at h ⊢
  split_ifs at h ⊢ <;> try contradiction
  all_goals try simp at h
  rename_i hs
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
  simp [hy]

theorem epochUnseal_req_agree (cc : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u u' : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof)
    (h : (epochUnseal cc u c m num e pf).isSome = true)
    (hu : ∀ ep P, EpochProofCodec.decode pf = some ep → ep.request = some P →
      u P () = some (epochUnseal cc u c m num e pf).get!.1 → u' P () = u P ()) :
    epochUnseal cc u' c m num e pf = epochUnseal cc u c m num e pf :=
  epochUnseal_u_at cc u u' c m num e pf h fun ep P hd hr _ =>
    hu ep P hd hr (epochUnseal_req_val cc u c m num e pf ep P hd hr h)

theorem unsealsTo_const (cc : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof) (w : ViewValue)
    (h : UnsealsTo cc u c m num e pf w) :
    UnsealsTo cc (constUnseal w) c m num e pf w := by
  unfold UnsealsTo at h ⊢
  rw [epochUnseal_req_agree cc u (constUnseal w) c m num e pf h.1
    (fun _ _ _ _ hv => by rw [hv, h.2]; rfl)]
  exact h

theorem epochUnseal_vouchedF (cc : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (V : Set (ViewProof × ProtocolDefinitions.Value))
    (hF : ∀ P v v', (P, v) ∈ V → (P, v') ∈ V → v = v')
    (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof) (w : ViewValue)
    (h : UnsealsTo cc (stateU chk) c m num e pf w)
    (hp : ∀ x ∈ proofPieces pf w, x ∈ V) :
    UnsealsTo cc (stateU (vouchedCheck V)) c m num e pf w := by
  unfold UnsealsTo at h ⊢
  rw [epochUnseal_req_agree cc (stateU chk) (stateU (vouchedCheck V)) c m num e
    pf h.1 ?_]
  · exact h
  intro ep P hd hr hv
  rw [h.2] at hv
  simp only [stateU] at hv ⊢
  obtain ⟨x, hx, hxw⟩ := Option.map_eq_some_iff.1 hv
  subst hxw
  rw [batchUnseal_vouchedF V hF _ P x hx (fun y hy => hp y (by
    simp only [proofPieces, hd, hr]; exact hy)), hx]

theorem stateCP_mono_aux {P1 P2 : Type} (lpcall : AbstractLog.PrivateCall P1)
    (lp lp' : P1) (mpcall : AbstractCore.PrivateCall P2) (mp mp' : P2)
    (h : ∀ n e k c, (certX lpcall lp n e k c).isSome = true →
      certX lpcall lp' n e k c = certX lpcall lp n e k c)
    (hk : ∀ num cert, (mpcall.ckcheck mp num cert).isSome = true →
      mpcall.ckcheck mp' num cert = mpcall.ckcheck mp num cert)
    (w w' : Nat) (hw : w' = w) (e0 : Nat) (pay : Runtime.Message)
    (hp : stateCP lpcall lp mpcall mp w e0 pay () = true) :
    stateCP lpcall lp' mpcall mp' w' e0 pay () = true := by
  subst hw
  simp only [stateCP, decide_eq_true_eq] at hp ⊢
  refine ⟨hp.1, by rw [hk _ _ hp.2.1]; exact hp.2.1, fun i hi => ?_⟩
  obtain ⟨ha, hs, hb⟩ := hp.2.2 i hi
  exact ⟨ha, hs, by rw [h _ _ _ _ hb]; exact hb⟩

theorem mergeOf_stable_aux {P4 : Type} (epcall : AbstractEpochs.PrivateCall P4)
    (ep ep' : P4) (h : ∀ e pf, (epcall.records ep e pf).isSome = true →
      epcall.records ep' e pf = epcall.records ep e pf)
    (e0 : Nat) (p : ViewProof)
    (hs : (AbstractEpochs.mergeOf epcall ep e0 p).isSome = true) :
    AbstractEpochs.mergeOf epcall ep' e0 p =
      AbstractEpochs.mergeOf epcall ep e0 p := by
  unfold AbstractEpochs.mergeOf at hs ⊢
  by_cases h0 : e0 = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte] at hs ⊢
    have hr : (epcall.records ep e0 p).isSome = true := by
      by_contra hn
      simp only [Bool.not_eq_true, Option.isSome_eq_false_iff] at hn
      simp [hn] at hs
    rw [h _ _ hr]

theorem stateUnsealWith_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (u : LogAPI.UnsealQ) (num : SeqNum) (e : Nat) (pf : ViewProof)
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
    (h5 : (stateUnsealWith pcall0 codec st u num e pf).isSome = true) :
    stateUnsealWith pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy)
        u num e pf = stateUnsealWith pcall0 codec st u num e pf := by
  obtain ⟨hcx, hck, hrec, -⟩ :=
      pure_step_clauses wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hmcl := mc_local wf pcall0 cparams crypto codec st tr qy h1 h2
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases qy with
  | none => exact absurd h2 (by simp)
  | some q =>
  dsimp only at h1 h3 hmcl
  obtain ⟨hpar, hmk, -, -⟩ := hmcl
  obtain ⟨-, hmono, -⟩ :=
      pure_query_clauses_aux wf pcall0 cparams crypto codec st dest _ q h3 h1
  have hcp := stateCP_mono_aux _ _ _ _ _ _ hcx hmk
    st.extra.first.second.second.params.window _ rfl
  unfold stateUnsealWith at h5 ⊢
  rw [hpar]
  apply epochUnseal_monotone _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h5
  · intro n e0 k ct hs
    exact hcx n e0 k ct hs
  · intro p _; rfl
  · intro e0 p hs
    simp only [stateCEW, decide_eq_true_eq] at hs ⊢
    obtain ⟨hp1, hp2, hp3⟩ := hs
    refine ⟨hp1, hck _ _ _ (hmono _ _ _ _ ⟨hp2, hcp⟩), by
        rw [hmk _ _ hp3]; exact hp3⟩
  · intro e0 p hs
    simp only [stateMergeW] at hs ⊢
    split
    · rfl
    next hn =>
      simp only [hn, Bool.false_eq_true, ↓reduceIte] at hs
      have hms : (AbstractEpochs.mergeOf (pcall0.second (epochCodec codec))
          st.extra.second.priv e0
          (RuntimeLibrary.unpackPair p).get!.1).isSome = true := by
        cases hx : AbstractEpochs.mergeOf (pcall0.second (epochCodec codec))
          st.extra.second.priv e0 (RuntimeLibrary.unpackPair p).get!.1 with
        | none => simp [hx] at hs
        | some _ => rfl
      rw [mergeOf_stable_aux _ _ _ hrec _ _ hms]

theorem pfsInvar_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    (hVF' : VouchedFunctional (nextState wf pcall0 cparams crypto codec st tr qy)) :
    PfsInvar pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨-, -, -, hpf, -⟩ :=
      pure_step_clauses wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hstep := fun u num e pf => stateUnsealWith_step wf pcall0 cparams crypto
    codec st tr qy u num e pf h1 h2 h3 h4
  have hinv := h4.2.2.2.2.2.1
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases qy with
  | none => exact absurd h2 (by simp)
  | some q =>
  have hcl := child_labels_le wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial h1 h2
  dsimp only at hcl h1 h3
  obtain ⟨hltr, -⟩ := hcl
  have hpin := log_unsealPinned wf pcall0 cparams crypto codec st dest _ q h3 h1
  obtain ⟨hcu, hcc, hcm, -⟩ :=
      cCtx_shape wf crypto codec ⟨.local_ dest ctx l, abs⟩ q trivial
  intro p hp
  have hold : ∃ chk : ReplicatedLogServiceAPI.CheckQ,
      (stateUnsealWith pcall0 codec st (stateU chk) p.1 p.2.1
        p.2.2.1).isSome = true ∧
      (stateUnsealWith pcall0 codec st (stateU chk) p.1 p.2.1
        p.2.2.1).get!.1 = p.2.2.2 := by
    rcases hpf p hp with hp' | hp'
    · exact ⟨_, hinv p hp'⟩
    · refine ⟨stepCheck (⟨.local_ dest ctx l, abs⟩ : Transition P1 P2 P4 Nonce), ?_⟩
      rw [hltr] at hp'
      simp only [AbstractLog.unsealCtx] at hp'
      rw [hcu, hcc, hcm] at hp'
      have hpin' :
          ∀ u c m num e pf, (pcall0.first.first (logCodec codec)).unseal_
          st.extra.first.first.priv
          u c m num e pf = epochUnseal q.first.first.checkCert u c m num e pf :=
            hpin
      rw [hpin', step_checks_are_state wf pcall0 cparams crypto codec st dest
        _ q _ _ _ _ h3 h1] at hp'
      have he' : edgeUnseal (stepCheck (⟨.local_ dest ctx l, abs⟩ : Transition P1 P2 P4 Nonce)) =
          stateU (stepCheck (⟨.local_ dest ctx l, abs⟩ : Transition P1 P2 P4 Nonce)) :=
        funext fun P => RuntimeLibrary.FutureOption.ext <| funext fun _ => edgeUnseal_is_stateU _ _
      rw [he'] at hp'
      exact hp'
  obtain ⟨chk, hold⟩ := hold
  have hnew := hstep (stateU chk) _ _ _ hold.1
  rw [← hnew] at hold
  unfold stateUnsealWith at hold
  exact epochUnseal_vouchedF _ chk _ hVF' _ _ _ _ _ _ hold
    (fun x hx => Or.inr ⟨p, hp, hx⟩)

theorem propsSealed_local {M P1 P2 P4 Nonce : Type}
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
    PropsSealed pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨-, -, -, -, hpr⟩ :=
      pure_step_clauses wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hstep := fun u num e pf => stateUnsealWith_step wf pcall0 cparams crypto
    codec st tr qy u num e pf h1 h2 h3 h4
  have hinv := h4.2.2.2.2.2.2.1
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases qy with
  | none => exact absurd h2 (by simp)
  | some q =>
  have hcl := child_labels_le wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial h1 h2
  dsimp only at hcl h1 h3
  obtain ⟨hltr, -⟩ := hcl
  have hpin := log_unsealPinned wf pcall0 cparams crypto codec st dest _ q h3 h1
  obtain ⟨hcu, hcc, hcm, -⟩ :=
      cCtx_shape wf crypto codec ⟨.local_ dest ctx l, abs⟩ q trivial
  intro p hp
  have hold : ∃ pf, PropSealedBy pcall0 codec st p pf := by
    rcases hpr p hp with hp' | ⟨-, pf, hp'⟩
    · exact hinv p hp'
    · refine ⟨pf, ?_⟩
      unfold AbstractLog.ValidContextPfAt at hp'
      rw [hltr] at hp'
      simp only [AbstractLog.unsealCtx] at hp'
      rw [hcu, hcc, hcm] at hp'
      have hpin' :
          ∀ u c m num e pf, (pcall0.first.first (logCodec codec)).unseal_
          st.extra.first.first.priv
          u c m num e pf = epochUnseal q.first.first.checkCert u c m num e pf :=
            hpin
      rw [hpin', step_checks_are_state wf pcall0 cparams crypto codec st dest
        _ q _ _ _ _ h3 h1] at hp'
      exact unsealsTo_const _ _ _ _ _ _ _ _ hp'
  obtain ⟨pf, hpf⟩ := hold
  refine ⟨pf, ?_⟩
  unfold PropSealedBy at hpf ⊢
  dsimp only at hpf ⊢
  rw [hstep _ _ _ _ hpf.1]
  exact hpf

theorem state_checks_step {M P1 P2 P4 Nonce : Type}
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
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let lpcall := pcall0.first.first (logCodec codec)
    let epcall := pcall0.second (epochCodec codec)
    (∀ (e0 : Nat) (p : ViewProof),
      stateCE epcall st.extra.second.priv lpcall st.extra.first.first.priv
          (mpc pcall0 codec)
          st.extra.first.second.first.priv st.extra.first.second.second.params.window e0 p () = true →
      stateCE epcall st'.extra.second.priv lpcall st'.extra.first.first.priv
          (mpc pcall0 codec)
          st'.extra.first.second.first.priv st'.extra.first.second.second.params.window e0 p () = true) ∧
    (∀ (e0 : Nat) (p : ViewProof),
      (stateMerge epcall st.extra.second.priv e0 p).isSome = true →
      stateMerge epcall st'.extra.second.priv e0 p =
        stateMerge epcall st.extra.second.priv e0 p) ∧
    (∀ (e0 : Nat) (p : ViewProof),
      stateCEW epcall st.extra.second.priv lpcall st.extra.first.first.priv
          (mpc pcall0 codec)
          st.extra.first.second.first.priv st.extra.first.second.second.params.window e0 p () = true →
      stateCEW epcall st'.extra.second.priv lpcall st'.extra.first.first.priv
          (mpc pcall0 codec)
          st'.extra.first.second.first.priv st'.extra.first.second.second.params.window e0 p () = true) ∧
    st'.extra.first.second.second.params = st.extra.first.second.second.params ∧
    (∀ (e0 : Nat) (p : ViewProof), (stateMergeW epcall st.extra.second.priv
          st.extra.first.second.second.params.window e0 p).isSome = true →
      stateMergeW epcall st'.extra.second.priv
        st'.extra.first.second.second.params.window e0 p =
        stateMergeW epcall st.extra.second.priv
          st.extra.first.second.second.params.window e0 p) := by
  obtain ⟨hcx, hck, hrec, -⟩ :=
      pure_step_clauses wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hmcl := mc_local wf pcall0 cparams crypto codec st tr qy h1 h2
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases qy with
  | none => exact absurd h2 (by simp)
  | some q =>
  dsimp only at h1 h3 hmcl
  obtain ⟨hpar, hmk, -, -⟩ := hmcl
  obtain ⟨-, hmono, -⟩ :=
      pure_query_clauses_aux wf pcall0 cparams crypto codec st dest _ q h3 h1
  have hcp := stateCP_mono_aux _ _ _ _ _ _ hcx hmk _ _
    (congrArg (·.window) hpar)
  refine
    ⟨fun e0 p hs => ?_, fun e0 p hs => mergeOf_stable_aux _ _ _ hrec e0 p hs,
    fun e0 p hs => ?_, hpar, fun e0 p hs => ?_⟩
  · simp only [stateCE, decide_eq_true_eq] at hs ⊢
    exact hck _ _ _ (hmono _ _ _ _ ⟨hs, hcp⟩)
  · simp only [stateCEW, decide_eq_true_eq] at hs ⊢
    obtain ⟨hp1, hp2, hp3⟩ := hs
    exact ⟨hp1, hck _ _ _ (hmono _ _ _ _ ⟨hp2, hcp⟩), by
        rw [hmk _ _ hp3]; exact hp3⟩
  · rw [hpar]
    simp only [stateMergeW] at hs ⊢
    split
    · rfl
    next hn =>
      simp only [hn, Bool.false_eq_true, ↓reduceIte] at hs
      have hms : (AbstractEpochs.mergeOf (pcall0.second (epochCodec codec))
          st.extra.second.priv e0
          (RuntimeLibrary.unpackPair p).get!.1).isSome = true := by
        cases hx : AbstractEpochs.mergeOf (pcall0.second (epochCodec codec))
          st.extra.second.priv e0 (RuntimeLibrary.unpackPair p).get!.1 with
        | none => simp [hx] at hs
        | some _ => rfl
      rw [mergeOf_stable_aux _ _ _ hrec _ _ hms]

theorem checked_merges {P4 : Type} (epcall : AbstractEpochs.PrivateCall P4)
    (est : AbstractEpochs.State P4) (cp : EpochMultiviewAPI.CheckPayloadAtQ)
    (e : Nat) (pf : ViewProof) (h1 : AbstractEpochs.CheckSecure epcall est)
    (h2 : epcall.Check est.extra.priv cp e pf)
    (h3 : ∀ (e0 : Nat) (pay : Runtime.Message), cp e0 pay () = true →
      (SummaryCodec.decode pay).isSome = true) :
    (AbstractEpochs.mergeOf epcall est.extra.priv e pf).isSome = true :=
  checked_merges_aux epcall est cp e pf h1 h2 h3

theorem mark_proposed_aux (node : AbstractCore.Node)
    (marks : List (SeqNum × Option CoreAPI.Key)) :
    (AbstractCore.mark node marks).proposed =
      node.proposed ∪ markSlots marks := by
  induction marks generalizing node with
  | nil => rw [AbstractCore.mark, markSlots]; simp
  | cons a l ih =>
    rw [AbstractCore.mark, markSlots]
    obtain ⟨slot, okey⟩ := a
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    rw [ih]
    cases okey with
    | none => simp [Finset.insert_union]
    | some k => dsimp only; split_ifs <;> simp [Finset.insert_union]

theorem mc_timeout_keeps_aux {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    n'.epoch = node.epoch ∧ n'.ecert = node.ecert ∧
        n'.proposed = node.proposed := by
  obtain ⟨base, abs⟩ := mtr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases l with
  | timeout t =>
    unfold AbstractCore.nextNodeLocal AbstractCore.suspect
    dsimp only
    split_ifs <;> simp
  | _ => exact absurd h1 id

theorem cCtx_leaf_aux {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (qy : Query) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let c := cCtx wf crypto codec tr qy
    c.first.second.newCertificate = stepAdopting codec evt qy ∧
    c.first.second.checkEpoch = edgeCheckEpoch qy := by
  unfold cCtx
  split <;> exact ⟨rfl, rfl⟩

theorem relabel_timeout_aux {Nonce : Type} (l : EnumeratedNetwork.LocalTransition Nonce)
    (keep : Prop) :
    (match relabel l keep with | .timeout _ => True | _ => False) ↔
      (match l with | .timeout _ => True | _ => False) := by
  unfold relabel
  cases l <;> simp
  split_ifs <;> simp

theorem install_low_aux (l : ExecutionLedger.Ledger) (h : SeqNum)
    (cnts : List ExecutionLedger.Counter) (hl : h > l.low) :
    (ExecutionLedger.install l h cnts).low = h := by
  unfold ExecutionLedger.install ExecutionLedger.compact
  split <;> simp_all

theorem mc_post_proposed_aux {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    let node4 := mcNode4 pcall crypto mst mtr node
    n'.ledger.low ≥ node.ledger.low ∧
    n'.proposed = keptAbove node4.proposed node.ledger.low n'.ledger.low := by
  obtain ⟨base, abs⟩ := mtr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  have hstep := mc_step pcall crypto codec mst ⟨.local_ dest ctx l, abs⟩ node h1
  dsimp only at hstep ⊢
  rw [hstep]
  dsimp only
  have h5 :=
      mcNode5_frame pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node trivial
  have h5p := congrArg (·.proposed) h5
  dsimp only at h5p
  have h5l := mcNode5_low_aux pcall crypto mst dest ctx l abs node
  generalize mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node =
      n5 at h5p h5l
  have hsn := snapshot_frame mst.extra.params mst.extra.params.issuers node.ledger n5
    (⟨.local_ dest ctx l, abs⟩ : AbstractCore.Transition P2 Nonce)
      trivial
  have hsp := congrArg (·.proposed) hsn
  have hsl := congrArg (·.ledger) hsn
  dsimp only at hsp hsl
  generalize AbstractCore.snapshot mst.extra.params
    mst.extra.params.issuers node.ledger n5 ⟨.local_ dest ctx l, abs⟩ = ns at hsp hsl
  have hst := stabilize_shape pcall mst.extra.priv ns (ctx.stable)
  dsimp only at hst
  split at hst
  next hstab =>
    obtain ⟨hl, -, -, hp, -⟩ := hst
    have hgt : (ctx.stable).get!.1 > ns.ledger.low := hstab.2.1
    rw [hl, hp, install_low_aux _ _ _ hgt, hsp, h5p]
    rw [hsl, h5l] at hgt
    refine ⟨by unfold SeqNum at *; omega, ?_⟩
    simp only [keptAbove, hgt, ↓reduceIte]
  · rw [hst, hsl, h5l, hsp, h5p]
    refine ⟨le_refl _, ?_⟩
    simp [keptAbove]

theorem mc_epoch_after {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
      st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
      let mn := st.nodes[id]!.get!.first.second
      let mn' := st'.nodes[id]!.get!.first.second
      ((mn'.epoch = mn.epoch ∧ mn'.ecert = mn.ecert) ∨
       (mn'.epoch > mn.epoch ∧ edgeCheckEpoch q mn'.epoch mn'.ecert () = true))
    | _, _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hcsl := child_step_local (hcore := hcore) wf pcall0 cparams crypto codec st tr qy
  have hcl := child_labels wf pcall0 cparams crypto codec st tr qy
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases qy with
  | none => exact absurd h2 (by simp)
  | some q =>
  specialize hcsl trivial
  specialize hcl trivial h1 h2
  dsimp only at h1 h3 hcl ⊢
  obtain ⟨-, hmtr, -⟩ := hcl
  obtain ⟨-, -, -, -, -, -, hlen, hsome, hnode⟩ := hcsl
  refine ⟨hlen, by rw [hsome dest h1.1]; exact h1.2, ?_⟩
  merge_norm
  rw [(hnode dest h1).2.1]
  unfold AbstractCore.nextNode
  rw [hmtr]
  simp only [↓reduceIte]
  rw [← hmtr]
  obtain ⟨hnc, hce⟩ := cCtx_leaf_aux wf crypto codec ⟨.local_ dest ctx l, abs⟩ q
  by_cases ht : (match l with | .timeout _ => True | _ => False)
  · left
    have hk :=
      mc_timeout_keeps_aux (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      (mTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q))
      (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
        (by rw [hmtr]; exact (coreLabel_timeout_iff codec l).mpr ht)
    exact ⟨hk.1, hk.2.1⟩
  · have hp :=
      mc_epoch_pure_aux (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      (mTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q))
      (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
        (by rw [hmtr]; exact fun h => ht ((coreLabel_timeout_iff codec l).mp h))
      (by
        rw [hmtr]
        dsimp only
        rw [hnc, hce]
        intro hs
        exact (adopting_checks wf pcall0 cparams crypto codec st dest _ q h3 h1
          h4.2.2.2.2.2.2.2.2.2.1 (hci := by core_invar) hs).1)
    rw [hmtr] at hp
    dsimp only at hp
    rw [hce] at hp
    rw [hmtr]
    exact hp

theorem other_node_aux {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4)
    (dest : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P2 P4)
    (qy : Option Query) (h : NodeID)
    (hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (hq : qy.isSome = true)
    (hh : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) (hne : h ≠ dest) :
    let st' := nextState wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy
    st'.nodes[h]!.get!.first.second = st.nodes[h]!.get!.first.second ∧
      st'.nodes[h]!.get!.second = st.nodes[h]!.get!.second
    := by
  obtain ⟨-, -, -, -, -, -, -, -, hnode⟩ :=
    child_step_frame wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy trivial
  obtain ⟨-, -, he⟩ := hnode h hh
  have hcl :=
    child_labels_le wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy
    trivial hd hq
  cases qy with
  | none => exact absurd hq (by simp)
  | some q =>
  dsimp only at hcl
  obtain ⟨-, hetr⟩ := hcl
  refine ⟨childStepOtherCore wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
    (some q) dest ctx l rfl h hh hne, ?_⟩
  rw [he]; unfold AbstractEpochs.nextNode; rw [hetr]
  simp only [hne, ↓reduceIte]

theorem ecertInvar_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    EcertInvar pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hcsl := child_step_frame wf pcall0 cparams crypto codec st tr qy
  obtain ⟨hsce, hsme, -⟩ :=
      state_checks_step wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hafter :=
      mc_epoch_after wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hinv := h4.2.2.2.2.2.2.2.1
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases qy with
  | none => exact absurd h2 (by simp)
  | some q =>
  specialize hcsl trivial
  dsimp only at h1 h3 hafter
  obtain ⟨-, -, -, -, -, -, hlen, hsome, -⟩ := hcsl
  obtain ⟨-, -, hcl⟩ := hafter
  leaf_norm at hcl
  obtain ⟨hpw1, hpw2, -⟩ :=
      step_checks_pointwise_aux wf pcall0 cparams crypto codec st dest _ q h3 h1
  intro h hh
  rw [hlen] at hh
  have hh' : h < st.nodes.length ∧ st.nodes[h]!.isSome = true :=
    ⟨hh.1, by rw [← hsome h hh.1]; exact hh.2⟩
  by_cases hne : h = dest
  · subst hne
    rcases hcl with ⟨he, hc⟩ | ⟨hgt, hce⟩
    · rw [he, hc]
      obtain ⟨i1, i2⟩ := hinv h hh'
      exact ⟨i1, fun hp =>
          let ⟨a, b⟩ := i2 hp; ⟨hsce _ _ a, by rw [hsme _ _ b]; exact b⟩⟩
    · refine ⟨fun h0 => absurd h0 (by omega), fun _ => ?_⟩
      refine ⟨hsce _ _ (by rw [← hpw1]; exact hce), ?_⟩
      obtain ⟨-, -, hcev, -, -, -, hsec, -⟩ :=
        ep_qv_aux wf pcall0 cparams crypto codec st h _ q h3 h1
      have hck := (hcev _ _ _).mp hce
      have hm := checked_merges _ (eSt st) _ _ _ hsec hck
          (fun e0 pay hp => by
            unfold ReplicatedLogServiceImplementation.checkSummary at hp
            cases hd : SummaryCodec.decode pay with
            | none => simp [hd, RuntimeLibrary.futureFalse] at hp
            | some _ => rfl)
      rw [hsme _ _ hm]; exact hm
  · obtain ⟨hmc, -⟩ :=
      other_node_aux wf pcall0 cparams crypto codec st dest ctx l abs (some q) h
      h1 rfl hh' hne
    rw [hmc]
    obtain ⟨i1, i2⟩ := hinv h hh'
    exact ⟨i1, fun hp =>
        let ⟨a, b⟩ := i2 hp; ⟨hsce _ _ a, by rw [hsme _ _ b]; exact b⟩⟩

theorem invars_transfer_aux {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st st' : State P1 P2 P4)
    (h1 : st'.extra.first.first = st.extra.first.first)
    (h2 : st'.extra.first.second = st.extra.first.second)
    (h3 : st'.extra.second = st.extra.second) (h4 : st'.nodes = st.nodes)
    (i1 : EcertInvar pcall0 codec st) (i2 : PfsInvar pcall0 codec st)
    (i3 : PropsSealed pcall0 codec st) :
    EcertInvar pcall0 codec st' ∧ PfsInvar pcall0 codec st' ∧
      PropsSealed pcall0 codec st' := by
  unfold EcertInvar PfsInvar PropsSealed PropSealedBy stateUnseal
    stateUnsealWith vouchedOf pfs at *
  rw [h1, h2, h3, h4]
  exact ⟨i1, i2, i3⟩

theorem ecertInvar_nonlocal {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : ¬ (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False))
    (h3 : EcertInvar pcall0 codec st)
    (h4 : PfsInvar pcall0 codec st)
    (h5 : PropsSealed pcall0 codec st) :
    EcertInvar pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) ∧
    PfsInvar pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) ∧
    PropsSealed pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) := by
  cases hb : tr.base with
  | local_ dest ctx l =>
    have hbl : match tr.base with
        | .local_ dest _ _ =>
           ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
        | .global _ => False := by
      rw [hb]; rw [hb] at h1; exact h1
    obtain ⟨e1, e2, e3, e4⟩ :=
      byzantine_local wf pcall0 cparams crypto codec st tr qy hbl
    exact invars_transfer_aux pcall0 codec st _ e1 e2 e3 e4
      h3 h4 h5
  | global g =>
    have hbg :
        match tr.base with | .global _ => True | .local_ _ _ _ => False := by
      rw [hb]; trivial
    obtain ⟨e4, -, -, e2, -, e1, e3⟩ :=
      child_step_global wf pcall0 cparams crypto codec st tr qy hbg
    exact invars_transfer_aux pcall0 codec st _ (e1) e2 e3 e4
      h3 h4 h5

theorem mcEpochCert_pinned {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    ∀ msg, (mpc pcall0 codec).epochcert msg =
      AbstractCore.epochCertOf (coreCodec codec) msg
    := by
  intro msg
  rw [(query_parts_m wf pcall0 cparams crypto codec st id evt qy h1 h2).2.2.2.2.1
      msg]

theorem markSlots_has (marks : List (SeqNum × Option CoreAPI.Key))
    (k : Nat) (h : k < marks.length) : (marks[k]!).1 ∈ markSlots marks := by
  induction marks generalizing k with
  | nil => simp at h
  | cons a l ih =>
    rw [markSlots]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero,
      List.drop_succ_cons, List.drop_zero, Finset.mem_union,
        Finset.mem_singleton]
    cases k with
    | zero => left; simp
    | succ k =>
      right
      simp only [List.length_cons] at h
      have := ih k (by omega)
      simpa [getElem!_pos, h, show k < l.length by omega] using this

theorem mergeEntries_hi (md : SummaryCodec.Merged) (s : List SummaryCodec.Entry)
    (h : ∀ n, n ∈ md.m → n < md.hi) :
    ∀ n, n ∈ (SummaryCodec.mergeEntries md s).m →
      n < (SummaryCodec.mergeEntries md s).hi := by
  induction s generalizing md with
  | nil => rw [SummaryCodec.mergeEntries]; simpa using h
  | cons e l ih =>
    rw [SummaryCodec.mergeEntries]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    apply ih
    intro n hn
    unfold SeqNum at *
    dsimp only at hn ⊢
    split at hn
    · have := h n hn; split <;> omega
    · rw [Dafny.Map.mem_insert] at hn
      rcases hn with hn | hn
      · subst hn; split <;> omega
      · have := h n hn; split <;> omega

theorem mergeAll_hi (ss : List SummaryCodec.Summary) :
    ∀ n, n ∈ (SummaryCodec.mergeAll ss).m →
      n < (SummaryCodec.mergeAll ss).hi := by
  induction ss with
  | nil => rw [SummaryCodec.mergeAll]; simp [Dafny.Map.empty]
  | cons s l ih =>
    rw [SummaryCodec.mergeAll]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    unfold SummaryCodec.mergeInto
    apply mergeEntries_hi
    split <;> exact ih

theorem merge_hi (ss : List SummaryCodec.Summary) :
    ∀ n, n ∈ (SummaryCodec.merge ss).m → n < (SummaryCodec.merge ss).hi := by
  intro n hn
  simp only [SummaryCodec.merge, Dafny.Map.mem_filter] at hn ⊢
  exact mergeAll_hi ss n hn.1

theorem merged_entriesCheck {P4 : Type} (epcall : AbstractEpochs.PrivateCall P4)
    (est : AbstractEpochs.State P4) (log : LogAPI.Query)
    (mc : CoreAPI.Query) (e : Nat) (pf : ViewProof)
    (h1 : AbstractEpochs.CheckSecure epcall est)
    (h2 : epcall.Check est.extra.priv
        (ReplicatedLogServiceImplementation.checkSummary log mc) e pf)
    (h3 : (AbstractEpochs.mergeOf epcall est.extra.priv e pf).isSome = true) :
    let md := (AbstractEpochs.mergeOf epcall est.extra.priv e pf).get!
    ∀ n, n ∈ md.m → n < md.hi ∧
      (log.checkCert n (md.m.get! n).epoch (md.m.get! n).kind (md.m.get! n).cert
          ()).isSome = true
    := by
  intro md n hn
  have hs := h1 _ e pf h2
  by_cases h0 : e = 0
  · have : md =
        { m := Dafny.Map.empty, hi := 0, low := 0, lowcert := ByteArray.empty,
           limit := 0 } := by
      simp only [md, AbstractEpochs.mergeOf, h0, ↓reduceIte]
      simp only [h0, ↓reduceIte] at hs
      simp [hs]
    rw [this] at hn
    simp [Dafny.Map.empty] at hn
  · simp only [h0, ↓reduceIte] at hs
    obtain ⟨hr, -, hpay, -⟩ := hs
    set recs := (epcall.records est.extra.priv e pf).get! with hrecs
    have hmd : AbstractEpochs.mergeOf epcall est.extra.priv e pf =
        if (AbstractEpochs.decodeSummaries recs).isNone = true then none
        else some
                                                                     (SummaryCodec.merge (AbstractEpochs.decodeSummaries recs).get!) := by
      have hr' : (epcall.records est.extra.priv e pf).isNone =
          false := by simpa using hr
      simp only [AbstractEpochs.mergeOf, h0, ↓reduceIte, hr',
          Bool.false_eq_true]
      rfl
    have hd : (AbstractEpochs.decodeSummaries recs).isSome = true := by
      by_contra hn'
      have : (AbstractEpochs.decodeSummaries recs).isNone =
          true := by simpa using hn'
      rw [hmd, this] at h3; simp at h3
    have hd' : (AbstractEpochs.decodeSummaries recs).isNone =
        false := by simpa using hd
    set ss := (AbstractEpochs.decodeSummaries recs).get! with hss
    have hmd2 : md = SummaryCodec.merge ss := by
      simp only [md, hmd, hd', Bool.false_eq_true, ↓reduceIte, Option.get!_some]
    rw [hmd2] at hn ⊢
    refine ⟨merge_hi ss n hn, ?_⟩
    obtain ⟨hkey, -, hfrom, -, -⟩ := merge_facts ss
    obtain ⟨j, i, hj, hi, heq⟩ := hfrom n hn
    obtain ⟨hlen, hdec⟩ := decodeSummaries_facts recs hd
    have hj' : j < recs.length := by rw [← hlen]; exact hj
    have hc := (hpay j hj').2
    unfold ReplicatedLogServiceImplementation.checkSummary at hc
    rw [hdec j hj'] at hc
    simp only [ReplicatedLogServiceImplementation.entriesCheck,
      decide_eq_true_eq, Bool.and_eq_true] at hc
    have hi' : i < (ss[j]!).entries.length := hi
    obtain ⟨-, -, hcc⟩ := hc.2 i hi'
    have hslot := hkey n hn
    rw [← heq] at hslot ⊢
    rw [← getElem!_pos (ss[j]!).entries i hi'] at hcc
    rw [hslot] at hcc
    exact hcc

theorem reproposals_cover (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (num limit : SeqNum) (woken : SeqNum → Bool)
    (epoch : Nat) (cert : ViewProof) (n : SeqNum)
    (h1 : n ∈ merged.m ∧ num ≤ n ∧ n < merged.hi ∧ n < limit ∧ ¬ woken n = true)
    (h2 : (log.checkCert n (merged.m.get! n).epoch (merged.m.get! n).kind
      (merged.m.get! n).cert ()).isSome = true) :
    ∃ i : Nat,
      i < (ReplicatedLogServiceImplementation.reproposals log merged num limit
          woken epoch cert).length ∧
      ((ReplicatedLogServiceImplementation.reproposals log merged num limit
          woken epoch cert)[i]!).1 = n := by
  suffices hm : ∃ p ∈ ReplicatedLogServiceImplementation.reproposals log merged
      num limit woken epoch cert, p.1 = n by
    obtain ⟨p, hp, hpn⟩ := hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨i, hi, by rw [getElem!_pos _ i hi]; exact hpn⟩
  rw [ReplicatedLogServiceImplementation.reproposals]
  have hlt : ¬ (num ≥ merged.hi ∨ num ≥ limit) := by
    unfold SeqNum at *; omega
  simp only [hlt, ↓reduceDIte]
  by_cases hn : n = num
  · subst hn
    have hg : merged.m.get! n = merged.m.get n h1.1 := by
      unfold Dafny.Map.get!; rw [Dafny.Map.get_eq_get? _ _ h1.1]; rfl
    rw [hg] at h2
    obtain ⟨vv, hv⟩ := Option.isSome_iff_exists.mp h2
    refine ⟨(n, vv, EpochProofCodec.encode
      { epoch := epoch, cert := cert, request := none }),
      List.mem_append_left _ ?_, rfl⟩
    have hw : woken n = false := by simpa using h1.2.2.2.2
    simp only [h1.1, hw, and_self, ↓reduceDIte]
    rw [hv]
    exact List.mem_singleton_self _
  · obtain ⟨i, hi, he⟩ :=
      reproposals_cover log merged (num + 1) limit woken epoch cert n
      ⟨h1.1, by unfold SeqNum at *; omega, h1.2.2⟩ h2
    rw [getElem!_pos _ i hi] at he
    exact ⟨_, List.mem_append_right _ (List.getElem_mem hi), he⟩
termination_by merged.hi - num
decreasing_by unfold SeqNum at *; omega

theorem freshFrom_unwoken (w : SeqNum → Bool)
    (ws : Finset SeqNum) (num : SeqNum) (budget : Nat)
    (h1 : ∀ n : SeqNum, n ≥ num ∧ w n = true → n ∈ ws) (h2 : ws.card < budget) :
    ¬ w (LogImplementation.freshFromHelper w num budget) = true :=
  freshFrom_unwoken_aux w ws num budget h1 h2

theorem client_dec_aux {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) (m : ReplicatedLogServiceAPI.SplitMessage)
    (h : (coreCodec codec).dec msg = some m) :
    codec.dec msg = some (.view (.client m)) := by
  rw [coreCodec_dec] at h
  rcases hd : codec.dec msg with _ | ((_ | c) | _) <;> simp only [hd] at h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · obtain rfl := Option.some.inj h
    rfl
  · exact absurd h (by simp)

theorem mc_msg_not_ep_aux {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) (h : IsMCMsg codec msg) : ¬ IsEPMsg codec msg := by
  unfold IsMCMsg at h; unfold IsEPMsg
  dsimp only at h ⊢
  rcases hd : codec.dec msg with _ | ((_ | _) | _) <;> simp_all

theorem gt_of_ite_aux {α : Type} [Inhabited α] {c : Option (Nat × α)}
    {n : Nat} {a : Nat × α}
    (h : (if (c.isSome && decide (c.get!.1 > n)) = true then c else none) =
        some a) : a.1 > n := by
  by_cases hc : (c.isSome && decide (c.get!.1 > n)) = true
  · rw [ite_eq_left hc] at h
    subst h
    simp only [Bool.and_eq_true, Option.isSome_some, Option.get!_some] at hc
    exact of_decide_eq_true hc.2
  · rw [ite_eq_right hc] at h
    exact absurd h (by simp)

theorem adopting_gt_aux {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (q : Query) (a : Nat × ViewProof)
    (h : stepAdopting codec evt q = some a) :
    a.1 > q.first.second.second.epoch () := by
  unfold stepAdopting ReplicatedLogServiceImplementation.adopting at h
  exact gt_of_ite_aux h

private theorem timeout_event_iff_u {C Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (dest : Nat) (ctx : C) (l : EnumeratedNetwork.LocalTransition Nonce) :
    (match EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ dest ctx l) with
      | .timeout _ => True | _ => False) ↔
          (match l with | .timeout _ => True | _ => False) := by
  cases l <;> simp [EnumeratedNetwork.transitionEvent]

theorem slotOf_none_aux {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) (sigs : List Signature) (h : ¬ IsLogMsg codec msg) :
    ReplicatedLogServiceImplementation.slotOf codec (.message msg sigs) =
      none := by
  unfold IsLogMsg at h
  unfold ReplicatedLogServiceImplementation.slotOf
  dsimp only at h ⊢
  rcases hd : codec.dec msg with _ | (((_ | _) | _) | _) <;> simp_all

theorem mc_shape_pure {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h2 : let node2 := mcNode2 mst mtr node
      let node3 := mcNode3 pcall crypto mst mtr node
      node3.epoch = node2.epoch ∧ node3.ecert = node2.ecert ∧
        node3.proposed = node2.proposed) :
    match mtr.base with
    | .local_ _ ctx _ =>
      let n' :=
          AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
      let nc := ctx.newCertificate
      let marks := ctx.proposed
      let lo := node.ledger.low
      n'.ledger.low ≥ lo ∧
      (nc.isSome = true ∧ nc.get!.1 > node.epoch →
        n'.epoch = nc.get!.1 ∧ n'.ecert = nc.get!.2 ∧
        n'.proposed = keptAbove (markSlots marks) lo n'.ledger.low) ∧
      (¬ (nc.isSome = true ∧ nc.get!.1 > node.epoch) →
        n'.epoch = node.epoch ∧ n'.ecert = node.ecert ∧
        n'.proposed = keptAbove (node.proposed ∪ markSlots marks)
          lo n'.ledger.low)
    | .global _ => True := by
  obtain ⟨-, -, hde, hdc, -⟩ :=
      mc_decompose pcall crypto codec mst mtr node h1
  have hpp := mc_post_proposed_aux pcall crypto codec mst mtr node h1
  obtain ⟨base, abs⟩ := mtr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
  dsimp only at h2 hde hdc hpp ⊢
  obtain ⟨hlo, hprop⟩ := hpp
  obtain ⟨h3e, h3c, h3p⟩ := h2
  obtain ⟨h2e, h2c, h2p⟩ := mcNode2_shape_aux mst dest ctx l abs node
  have ht := track_keeps_aux (AbstractCore.mark
    (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node) (ctx.proposed))
    (ctx.entered) (ctx.voting)
  have hm :=
      mark_bounds (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node)
      (ctx.proposed)
  have hmp :=
    mark_proposed_aux (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node)
    (ctx.proposed)
  have h4 : mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node =
      AbstractCore.track (AbstractCore.mark
        (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node)
          (ctx.proposed))
        (ctx.entered) (ctx.voting) := rfl
  rw [h4, ht.1, hm.2.1, h3e, h2e] at hde
  rw [h4, ht.2.1, hm.2.2.2.1, h3c, h2c] at hdc
  rw [h4, ht.2.2, hmp, h3p, h2p] at hprop
  obtain ⟨ha1, ha2⟩ := adopt_shape_aux node (ctx.newCertificate)
    (mcNow mst ⟨.local_ dest ctx l, abs⟩ node)
  refine ⟨hlo, fun hA => ?_, fun hA => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := ha1 hA
    rw [e1] at hde; rw [e2] at hdc; rw [e3, Finset.empty_union] at hprop
    exact ⟨hde, hdc, hprop⟩
  · obtain ⟨e1, e2, e3⟩ := ha2 hA
    rw [e1] at hde; rw [e2] at hdc; rw [e3] at hprop
    exact ⟨hde, hdc, hprop⟩

theorem admit4_aux
    (params : AbstractCore.Parameters) (node : AbstractCore.Node)
    (size : NodeID) (expected : CoreAPI.ExpectedQ)
    (wellformed : Runtime.Message → Bool) (oc : Option CoreAPI.Candidate)
    (now : Time) :
    let n := AbstractCore.admit_ params node size expected wellformed oc now
    n.epoch = node.epoch ∧ n.ecert = node.ecert ∧ n.proposed = node.proposed ∧
      n.inflight = node.inflight := by
  unfold AbstractCore.admit_
  split
  · split <;> simp
  · simp

theorem learn_keeps_aux {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    (h5 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (hci : CoreInvar codec st := by core_invar) :
    match tr.base with
    | .local_ dest _ _ =>
      let mtr := mTr wf pcall0 cparams crypto codec st tr qy
      let mpcall := mpc pcall0 codec
      let mn := st.nodes[dest]!.get!.first.second
      let node2 := mcNode2 (mSt st) mtr (CoreView.mergeNode mn)
      let node3 := mcNode3 mpcall crypto (mSt st) mtr (CoreView.mergeNode mn)
      let node4 := mcNode4 mpcall crypto (mSt st) mtr (CoreView.mergeNode mn)
      node3.epoch = node2.epoch ∧ node3.ecert = node2.ecert ∧
          node3.proposed = node2.proposed ∧
      node3.inflight = node2.inflight ∧
      node4.epoch = node2.epoch ∧ node4.ecert = node2.ecert
    | .global _ => True := by
  have hcl := child_labels wf pcall0 cparams crypto codec st tr qy
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases qy with
  | none => exact absurd h2 (by simp)
  | some q =>
  specialize hcl trivial h1 h2
  dsimp only at h1 h3 h5 hcl ⊢
  obtain ⟨-, hmtr, -⟩ := hcl
  rw [hmtr]
  have hfin : ∀ L : EnumeratedNetwork.LocalTransition Nonce,
      (let mtr' : AbstractCore.Transition P2 Nonce := ⟨.local_ dest
            (cCtx wf crypto codec ⟨.local_ dest ctx l, abs⟩ q).first.second
            L, (mergeT abs.first.second)⟩
      let n2 := mcNode2 (mSt st) mtr' (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
      let n3 := mcNode3 (mpc pcall0 codec)
        crypto (mSt st) mtr' (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
      n3.epoch = n2.epoch ∧ n3.ecert = n2.ecert ∧ n3.proposed = n2.proposed ∧
        n3.inflight = n2.inflight) →
      (let mtr' : AbstractCore.Transition P2 Nonce := ⟨.local_ dest
            (cCtx wf crypto codec ⟨.local_ dest ctx l, abs⟩ q).first.second
            L, (mergeT abs.first.second)⟩
      let n2 := mcNode2 (mSt st) mtr' (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
      let n3 := mcNode3 (mpc pcall0 codec)
        crypto (mSt st) mtr' (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
      let n4 := mcNode4 (mpc pcall0 codec)
        crypto (mSt st) mtr' (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
      n3.epoch = n2.epoch ∧ n3.ecert = n2.ecert ∧ n3.proposed = n2.proposed ∧
        n3.inflight = n2.inflight ∧ n4.epoch = n2.epoch ∧
          n4.ecert = n2.ecert) := by
    intro L hk
    obtain ⟨e3, c3, p3, i3⟩ := hk
    have h4 := mcNode4_keeps_aux (mpc pcall0 codec)
      crypto (mSt st) dest
      (cCtx wf crypto codec ⟨.local_ dest ctx l, abs⟩ q).first.second
        L (mergeT abs.first.second)
      (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
    exact ⟨e3, c3, p3, i3, h4.1.trans e3, h4.2.trans c3⟩
  have hint : ∀ L : EnumeratedNetwork.LocalTransition Nonce, L = .interrupt →
      (let mtr' : AbstractCore.Transition P2 Nonce := ⟨.local_ dest
            (cCtx wf crypto codec ⟨.local_ dest ctx l, abs⟩ q).first.second
            L, (mergeT abs.first.second)⟩
      let n2 := mcNode2 (mSt st) mtr' (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
      let n3 := mcNode3 (mpc pcall0 codec)
        crypto (mSt st) mtr' (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
      n3.epoch = n2.epoch ∧ n3.ecert = n2.ecert ∧ n3.proposed = n2.proposed ∧
        n3.inflight = n2.inflight) := by
    intro L hk
    simp only [mcNode3]
    rw [hk]
    exact admit4_aux _ _ _ _ _ _ _
  cases l with
  | interrupt =>
     exact hfin _ (hint _ (coreLabel_interrupt codec))
  | timeout t => exact absurd trivial h5
  | message created src msg presigs =>
  by_cases hmc : IsMCMsg codec msg
  swap
  · exact hfin _ (hint _ (by rw [coreLabel_msg, ite_eq_right hmc]))
  apply hfin
  have hkk : IsMCMsg codec msg := hmc
  have hrl : coreLabel codec (EnumeratedNetwork.LocalTransition.message created src msg presigs
      (Nonce := Nonce)) = .message created src msg presigs := by
    rw [coreLabel_msg, ite_eq_left hkk]
  dsimp only
  rw [hrl]
  simp only [mcNode3]
  generalize hn2 : mcNode2 (mSt st) _ (CoreView.mergeNode st.nodes[dest]!.get!.first.second) = n2
  generalize hna : AbstractCore.admit_ _ n2 _ _ _ _ _ = na
  have ha : na.epoch = n2.epoch ∧ na.ecert = n2.ecert ∧
      na.proposed = n2.proposed ∧ na.inflight = n2.inflight := by
    subst hna; exact admit4_aux _ _ _ _ _ _ _
  generalize hnl : AbstractCore.learn _ na _ _ _ = nl
  have hnl' : nl = na := by
    rw [← hnl]
    unfold AbstractCore.learn
    apply ite_eq_right
    intro hok
    unfold AbstractCore.LearnOk at hok
    simp only [EnumeratedNetwork.transitionEvent] at hok
    rw [mcEpochCert_pinned wf pcall0 cparams crypto codec st dest _ q h3 h1 (hci := by core_invar) msg]
        at hok
    obtain ⟨hnc, hce⟩ := cCtx_leaf_aux wf crypto codec
      ⟨.local_ dest ctx (.message created src msg presigs), abs⟩ q
    rw [hce] at hok
    unfold AbstractCore.epochCertOf at hok
    cases hdc : (coreCodec codec).dec msg with
    | none => simp [hdc] at hok
    | some m =>
    rcases m with m | m
    · simp [hdc] at hok
    cases m with
    | epochCert e cert =>
      simp only [hdc, Option.isSome_some, Option.get!_some, true_and] at hok
      obtain ⟨hgt, hchk⟩ := hok
      have hd := client_dec_aux codec msg _ hdc
      rw [ha.1, ← hn2] at hgt
      obtain ⟨h2e, -, -⟩ := mcNode2_shape_aux (mSt st) dest
        (cCtx wf crypto codec
            ⟨.local_ dest ctx (.message created src msg presigs), abs⟩
            q).first.second
        (.message created src msg presigs) (mergeT abs.first.second)
          (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
      rw [h2e, hnc] at hgt
      obtain ⟨hmc', -⟩ :=
          mcqv_aux wf pcall0 cparams crypto codec st dest _ q h3 h1
      have hep := hmc'.1
      obtain ⟨-, -, -, -, -, -, hokE⟩ :=
          ep_qv_aux wf pcall0 cparams crypto codec st dest _ q h3 h1
      have hc0 : q.second.nowCertificate
          (ReplicatedLogServiceImplementation.checkSummary q.first.first
              (mqy q)) = none := by
        cases hc : q.second.nowCertificate
            (ReplicatedLogServiceImplementation.checkSummary q.first.first
                (mqy q)) with
        | none => rfl
        | some c =>
          have hm := (hokE.2
            (ReplicatedLogServiceImplementation.checkSummary q.first.first
                (mqy q))).2.1
          rw [hc] at hm
          have hm' := (hm rfl)
          simp only [EnumeratedNetwork.transitionEvent] at hm'
          exact absurd ((epochCodec_is codec msg).mp hm'.1)
              (mc_msg_not_ep_aux codec msg hmc)
      have hadopt : stepAdopting codec (EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ dest ctx
                (.message created src msg presigs))) q =
          if e > q.first.second.second.epoch () then some (e, cert) else none := by
        unfold stepAdopting ReplicatedLogServiceImplementation.adopting
          ReplicatedLogServiceImplementation.learnedCert
          ReplicatedLogServiceImplementation.clientMessage
        simp only [hc0, EnumeratedNetwork.transitionEvent, hd, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte]
        rw [edgeCheckEpoch] at hchk
        simp only [hchk, ↓reduceIte, Option.isSome_some,
            Option.get!_some, Bool.true_and]
        by_cases hge : e > q.first.second.second.epoch ()
        · simp [hge]
        · simp [hge]
      rw [hadopt] at hgt
      leaf_norm at hep
      rw [hep] at hgt
      unfold AbstractCore.adopt at hgt
      leaf_norm at hgt
      by_cases hge : e > st.nodes[dest]!.get!.first.second.second.epoch
      · simp only [hge, ↓reduceIte] at hgt
        omega
      · simp only [hge, ↓reduceIte] at hgt; leaf_norm at hgt; exact hge hgt
    | _ => simp [hdc] at hok
  subst hnl'
  generalize hnk : AbstractCore.keepAnswer _ nl _ _ _ = nk
  have hkf :=
    keep_frame (Nonce := Nonce) (mpc pcall0 codec) nl
    (mSt st).nodes.length ⟨.local_ dest (cCtx wf crypto codec
          ⟨.local_ dest ctx (.message created src msg presigs), abs⟩
          q).first.second
      (.message created src msg presigs), mergeT abs.first.second⟩
    (EnumeratedNetwork.transitionEvent crypto (.local_ dest (cCtx wf crypto codec
          ⟨.local_ dest ctx (.message created src msg presigs), abs⟩
          q).first.second
      (.message created src msg presigs))) trivial
  rw [hnk] at hkf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(count_keeps_aux _ _ _ _ _ _).1]; exact
        (congrArg (·.epoch) hkf).trans ha.1
  · rw [(count_keeps_aux _ _ _ _ _ _).2.1]; exact
        (congrArg (·.ecert) hkf).trans ha.2.1
  · rw [(count_keeps_aux _ _ _ _ _ _).2.2.1]; exact
        (congrArg (·.proposed) hkf).trans ha.2.2.1
  · rw [(count_keeps_aux _ _ _ _ _ _).2.2.2]; exact
        (congrArg (·.inflight) hkf).trans ha.2.2.2

theorem mc_lead_shape {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let adopting := stepAdopting codec evt q
      let marks := (cCtx wf crypto codec tr q).first.second.proposed
      st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
      let mn := st.nodes[id]!.get!.first.second
      let mn' := st'.nodes[id]!.get!.first.second
      let isTimeout : Prop := match evt with | .timeout _ => True | _ => False
      (isTimeout → mn'.epoch = mn.epoch ∧ mn'.ecert = mn.ecert ∧
          mn'.proposed = mn.proposed) ∧
      (¬ isTimeout ∧ adopting.isNone = true →
        mn'.epoch = mn.epoch ∧ mn'.ecert = mn.ecert ∧
        mn'.proposed = keptAbove (mn.proposed ∪ markSlots marks) mn.ledger.low
          mn'.ledger.low) ∧
      (¬ isTimeout ∧ adopting.isSome = true →
        mn'.epoch = adopting.get!.1 ∧ mn'.ecert = adopting.get!.2 ∧
        mn'.proposed = keptAbove (markSlots marks) mn.ledger.low mn'.ledger.low)
    | _, _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hcsl := child_step_local (hcore := hcore) wf pcall0 cparams crypto codec st tr qy
  have hcl := child_labels wf pcall0 cparams crypto codec st tr qy
  have hlk := learn_keeps_aux wf pcall0 cparams crypto codec st tr qy h1 h2 h3
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases qy with
  | none => exact absurd h2 (by simp)
  | some q =>
  specialize hcsl trivial
  specialize hcl trivial h1 h2
  dsimp only at h1 h3 hcl hlk ⊢
  obtain ⟨-, hmtr, -⟩ := hcl
  obtain ⟨-, -, -, -, -, -, hlen, hsome, hnode⟩ := hcsl
  refine ⟨hlen, by rw [hsome dest h1.1]; exact h1.2, ?_⟩
  merge_norm
  rw [(hnode dest h1).2.1]
  unfold AbstractCore.nextNode
  rw [hmtr]
  simp only [↓reduceIte]
  rw [← hmtr]
  obtain ⟨hnc, -⟩ := cCtx_leaf_aux wf crypto codec ⟨.local_ dest ctx l, abs⟩ q
  dsimp only at hnc
  obtain ⟨hmc, -⟩ := mcqv_aux wf pcall0 cparams crypto codec st dest _ q h3 h1
  have hep := hmc.1
  by_cases ht : (match l with | .timeout _ => True | _ => False)
  · have hk :=
      mc_timeout_keeps_aux (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      (mTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q))
      (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
        (by rw [hmtr]; exact (coreLabel_timeout_iff codec l).mpr ht)
    have hte : (match EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ dest ctx l) with
        | .timeout _ => True | _ => False) :=
            (timeout_event_iff_u crypto dest ctx l).mpr ht
    refine ⟨fun _ => ⟨hk.1, hk.2.1, hk.2.2⟩, fun h => absurd hte h.1,
        fun h => absurd hte h.1⟩
  · have hnt : ¬ (match EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ dest ctx l) with
        | .timeout _ => True | _ => False) :=
            fun h => ht ((timeout_event_iff_u crypto dest ctx l).mp h)
    obtain ⟨he3, hc3, hp3, -⟩ := hlk ht
    have hsp := mc_shape_pure (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      (mTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ (some q))
      (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
        (by rw [hmtr]; exact fun h => ht ((coreLabel_timeout_iff codec l).mp h))
      ⟨he3, hc3, hp3⟩
    rw [hmtr] at hsp
    dsimp only at hsp
    rw [hnc] at hsp
    obtain ⟨-, hs1, hs2⟩ := hsp
    rw [hmtr]
    refine ⟨fun h => absurd h hnt, fun ⟨_, hn⟩ => ?_, fun ⟨_, hs⟩ => ?_⟩
    · rw [Option.isNone_iff_eq_none] at hn
      exact hs2 (fun ⟨hs, _⟩ => by rw [hn] at hs; exact absurd hs (by simp))
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
      have hgt := adopting_gt_aux codec _ q a ha
      leaf_norm at hep
      rw [hep] at hgt
      exact hs1 ⟨hs, by rw [ha]; exact hgt⟩

theorem mc_timeout_keeps {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    n'.epoch = node.epoch ∧ n'.ecert = node.ecert ∧
        n'.proposed = node.proposed ∧
    n'.ledger = node.ledger ∧ n'.sstate = node.sstate ∧
    n'.scert = node.scert := by
  obtain ⟨base, abs⟩ := mtr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases l with
  | timeout t =>
    unfold AbstractCore.nextNodeLocal AbstractCore.suspect
    dsimp only
    split_ifs <;> simp
  | _ => exact absurd h1 id

theorem learn_keeps {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    (h5 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (hci : CoreInvar codec st := by core_invar) :
    match tr.base with
    | .local_ dest _ _ =>
      let mtr := mTr wf pcall0 cparams crypto codec st tr qy
      let mpcall := mpc pcall0 codec
      let mn := st.nodes[dest]!.get!.first.second
      let node2 := mcNode2 (mSt st) mtr (CoreView.mergeNode mn)
      let node3 := mcNode3 mpcall crypto (mSt st) mtr (CoreView.mergeNode mn)
      let node4 := mcNode4 mpcall crypto (mSt st) mtr (CoreView.mergeNode mn)
      node3.epoch = node2.epoch ∧ node3.ecert = node2.ecert ∧
          node3.proposed = node2.proposed ∧
      node3.inflight = node2.inflight ∧
      node4.epoch = node2.epoch ∧ node4.ecert = node2.ecert
    | .global _ => True :=
  learn_keeps_aux wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h5

end ReplicatedLogServiceRestriction
