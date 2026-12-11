import Lib4.ReplicatedLogService.Unseal
import Lib4.ReplicatedLogService.LiveDefs
import Lib4.ReplicatedLogService.CoreView.Tasks

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep
open CoreWindow (dueBoundOf)

namespace ReplicatedLogServiceRestriction

theorem liveInvar_at {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (h : NodeID)
    (h1 : LiveInvar pcall0 codec st)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    LiveNodeOk (pcall0.first.first (logCodec codec)) st.extra.first.first.priv
      st.extra.first.second.second.params (issuers st) h
      st.nodes[h]!.get!.first.first st.nodes[h]!.get!.first.second
        st.nodes[h]!.get!.first.second.first.ledger :=
  h1 h h2

theorem live_expected_insert (l xl : ExecutionLedger.Ledger) (src : NodeID)
    (c : Counter) (s : NodeID)
    (hl : l.cnts = xl.cnts.insert src c) : ExecutionLedger.expected l s = if s =
      src then c else ExecutionLedger.expected xl s := by
  rw [ExecutionLedger.expected_eq_get?, ExecutionLedger.expected_eq_get?, hl,
    NatMap.get?_insert_eq]
  split <;> rfl

theorem live_expected_cnts (l xl : ExecutionLedger.Ledger) (s : NodeID)
    (hl : l.cnts = xl.cnts) :
    ExecutionLedger.expected l s = ExecutionLedger.expected xl s := by
  unfold ExecutionLedger.expected; rw [hl]

theorem live_executeBatch_keys (wf : Runtime.Message → Bool) (size : Nat)
    (s : NodeID) : ∀ (cvs : List ClientValueCodec.ClientValue)
    (xn : ExecutionLedger.Ledger),
    let r := ExecutionLedger.executeBatch wf size xn cvs
    ExecutionLedger.expected r.1 s ≥ ExecutionLedger.expected xn s ∧
    ∀ j : Nat, ExecutionLedger.expected xn s ≤ j ∧
      j < ExecutionLedger.expected r.1 s → (s, j) ∈ r.2.2 := by
  intro cvs
  induction cvs with
  | nil =>
    intro xn
    exact ⟨le_refl _, fun j hj => absurd hj.2 (Nat.not_lt.mpr hj.1)⟩
  | cons cv cvs ih =>
    intro xn
    rw [ExecutionLedger.executeBatch]
    split
    next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have hcnt := hc.1.2
      generalize hl1 : ({ xn with cnts := xn.cnts.insert cv.src (cv.cnt + 1) } :
        ExecutionLedger.Ledger) = l1
      have he1 := live_expected_insert l1 xn cv.src (cv.cnt + 1) s
        (by rw [← hl1])
      obtain ⟨ih1, ih2⟩ := ih l1
      simp only at ih1 ih2 ⊢
      have hge :
          ExecutionLedger.expected l1 s ≥ ExecutionLedger.expected xn s := by
        rw [he1]; split
        · next hs => subst hs; rw [← hcnt]; exact Nat.le_succ _
        · exact le_refl _
      refine ⟨le_trans hge ih1, fun j hj => ?_⟩
      by_cases hj1 : j < ExecutionLedger.expected l1 s
      · rw [he1] at hj1
        split at hj1
        · next hs =>
          subst hs
          have h0 := hj.1
          rw [← hcnt] at h0
          have : j = cv.cnt := Nat.le_antisymm (Nat.lt_succ_iff.mp hj1) h0
          subst this
          exact List.mem_cons_self ..
        · exact absurd hj1 (Nat.not_lt.mpr hj.1)
      · exact List.mem_cons_of_mem _ (ih2 j ⟨Nat.not_lt.mp hj1, hj.2⟩)
    next => exact ih xn

theorem live_executeOne_keys (wf : Runtime.Message → Bool) (size : Nat)
    (xn : ExecutionLedger.Ledger) (s : NodeID) :
    let r := ExecutionLedger.executeOne wf size xn
    ExecutionLedger.expected r.1 s ≥ ExecutionLedger.expected xn s ∧
    ∀ j : Nat, ExecutionLedger.expected xn s ≤ j ∧
      j < ExecutionLedger.expected r.1 s → (s, j) ∈ r.2.2 := by
  unfold ExecutionLedger.executeOne
  simp only
  split
  · rw [live_expected_cnts _ xn s rfl]
    exact ⟨le_refl _, fun j hj => absurd hj.2 (Nat.not_lt.mpr hj.1)⟩
  · have h := live_executeBatch_keys wf size s
      (ClientValueCodec.decodeBatch (xn.log.get! xn.exec).get!)
      { xn with exec := xn.exec + 1 }
    rw [live_expected_cnts { xn with exec := xn.exec + 1 } xn s rfl] at h
    exact h

theorem execute_keys (wf : Runtime.Message → Bool) (size : Nat)
    (id : NodeID) (xn : ExecutionLedger.Ledger) (budget : Nat) (stop : SeqNum) :
    let r := ExecutionLedger.execute wf size xn budget stop
    let xn' := r.1
    let ks := r.2.2
    (∀ s : NodeID, ExecutionLedger.expected xn' s ≥
        ExecutionLedger.expected xn s) ∧
    (∀ (s : NodeID) (j : Nat),
      ExecutionLedger.expected xn s ≤ j ∧ j < ExecutionLedger.expected xn' s →
        (s, j) ∈ ks) := by
  induction budget generalizing xn with
  | zero =>
    rw [ExecutionLedger.execute]
    simp
  | succ b ih =>
    rw [ExecutionLedger.execute]
    by_cases hx : xn.exec ∈ xn.log ∧ ¬ xn.exec ≥ stop
    · have hc :
          ¬ (b + 1 = 0 ∨ xn.exec ∉ xn.log ∨ xn.exec ≥ stop) := by simp [hx]
      rw [dite_eq_right_of_eq_false (eq_false hc)]
      have h1 := live_executeOne_keys wf size xn
      generalize ExecutionLedger.executeOne wf size xn = e at h1
      obtain ⟨xn1, cs1, ks1⟩ := e
      have h2 := ih xn1
      simp only [Nat.add_sub_cancel] at h2 ⊢
      generalize ExecutionLedger.execute wf size xn1 b stop = e2 at h2
      obtain ⟨xn2, cs2, ks2⟩ := e2
      simp only at h1 h2 ⊢
      refine ⟨fun s => le_trans (h1 s).1 (h2.1 s), fun s j hj => ?_⟩
      rw [List.mem_append]
      by_cases hj1 : j < ExecutionLedger.expected xn1 s
      · exact Or.inl ((h1 s).2 j ⟨hj.1, hj1⟩)
      · exact Or.inr (h2.2 s j ⟨Nat.not_lt.mp hj1, hj.2⟩)
    · have hc : b + 1 = 0 ∨ xn.exec ∉ xn.log ∨ xn.exec ≥ stop := by
        by_cases h : xn.exec ∈ xn.log <;> simp_all
      rw [dite_eq_left_of_eq_true (eq_true hc)]
      simp

theorem cCtx_shape3 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (qy : Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let c := cCtx wf crypto codec tr qy
    let isMessage : Bool := match evt with | .message _ _ => true | _ => false
    c.first.second.expected = ReplicatedLogServiceImplementation.expected wf
                                            (mqy qy) isMessage
                                            (decision codec evt qy (stepCheck tr)) ∧
    c.first.second.executed =
      (if isMessage then qy.first.second.first.executed wf
                          (decision codec evt qy (stepCheck tr)) else []) ∧
    c.first.second.fetched = ReplicatedLogServiceImplementation.fetchedCert
      codec evt qy.first.first ∧
    c.first.second.decisionOf = ReplicatedLogServiceImplementation.decisionOf
      qy.first.first (stepTop codec evt qy) ∧
    c.first.second.newCertificate = stepAdopting codec evt qy ∧
    c.first.second.base = qy.first.second.first.progress () ∧
    c.first.second.behind = stepBehind codec evt qy ∧
    c.first.second.wellformed = wf ∧
    c.first.first.epoch = stepEpoch codec evt qy := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | local_ d ctx l =>
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [cCtx]
    delta ReplicatedLogServiceImplementation.contextHelper
    simp only [ReplicatedLogServiceImplementation.executed]
    rfl
  | global g => exact h1.elim

theorem cCtx_low {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (qy : Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    (cCtx wf crypto codec tr qy).first.first.low = qy.first.second.first.low () := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | local_ d ctx l => rfl
  | global g => exact h1.elim

theorem query_parts2 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    let node := st.nodes[id]!.get!
    let lpcall := pcall0.first.first (logCodec codec)
    let mpcall := mpc pcall0 codec
    AbstractLog.CommitCertMonotone qy.first.first.commitCert ∧
    AbstractLog.CommitCertChecks lpcall (lSt st) qy.first.first.commitCert ∧
    AbstractLog.SummaryChecks lpcall (lSt st) qy.first.first.summary ∧
    (AbstractLog.CommitCertHeld node.first.first qy.first.first.commitCert ∧
      AbstractLog.SummaryEntered node.first.first qy.first.first.summary ∧
      AbstractLog.SummarySorted qy.first.first.summary ∧
      AbstractLog.SentIsCertified lpcall (lSt st)) ∧
    (∀ msg, mpcall.fetch msg = AbstractCore.fetchOf
        (coreCodec codec) msg) ∧
    (∀ msg, mpcall.decision msg = AbstractCore.decisionOf
        (coreCodec codec) msg) := by
  intro node lpcall mpcall
  have hv := nodeViews_at st id h2
  obtain ⟨hlL, hlM, -, hnL, hnM, -⟩ := hv
  obtain ⟨hl, hm, -⟩ :=
      query_children wf pcall0 cparams crypto codec st id evt qy h1
  change AbstractLog.QueryValid (pcall0.first.first (logCodec codec))
      (logCodec codec) (lSt st) id evt qy.first.first at hl
  change AbstractCore.QueryValid
    (mpc pcall0 codec) (coreCodec codec)
    (mSt st) id evt (mqy qy) at hm
  have c1 : id < (lSt st).nodes.length ∧ (lSt st).nodes[id]!.isSome = true :=
    ⟨by rw [hlL]; exact h2.1, by rw [hnL]; rfl⟩
  have c2 : id < (mSt st).nodes.length ∧ (mSt st).nodes[id]!.isSome = true :=
    ⟨by rw [hlM]; exact h2.1, by rw [hnM]; rfl⟩
  simp only [AbstractLog.QueryValid, ifHonest_eq_ite_get!, c1, and_self,
      ↓reduceIte] at hl
  simp only [AbstractCore.queryValid_eq, c2, and_self, ↓reduceDIte] at hm
  rw [hnL] at hl
  simp only [Option.get!_some] at hl
  obtain ⟨-, -, -, hs, hmono, hchk, hheld, -⟩ := hl
  obtain ⟨-, -, -, hf, -, hd, -⟩ := hm
  exact ⟨hmono, hchk, hs, hheld, hf, hd⟩

theorem stepViewsM_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    StepViewsM wf pcall0 cparams crypto codec st tr qy := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  have hc :=
      child_step_local (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) trivial
  have hl :=
    child_labels wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
    (some q) trivial h1 rfl
  obtain ⟨-, hmtr, -⟩ := hl
  obtain ⟨-, -, -, -, -, -, hlen, hsome, hnodes⟩ := hc
  show StepViewsM wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ (some q)
  refine ⟨hlen, hsome, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmtr]
    refine ⟨rfl, ?_, rfl⟩
    cases l with
    | interrupt => simp only [coreLabel_interrupt]; rfl
    | timeout t => simp only [coreLabel_timeout]; rfl
    | message c s m p => rcases coreLabel_message codec c s m p with h | h <;> rw [h] <;> rfl
  · rw [(hnodes d h1).2.1, hmtr]
    simp [AbstractCore.nextNode]
  · simp [mSt]
  · rfl
  · intro i hi
    exact childStepOtherCore wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩ (some q)
      d ctx l rfl i ⟨hi.1, hi.2.2⟩ hi.2.1

noncomputable def StepViewsL {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) : Prop :=
  match tr.base, qy with
  | .local_ id ctx l, some q =>
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let C := (ReplicatedLogServiceImplementation.contextJ wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx).first.second
    let L := coreLabel codec l
    let n := st.nodes[id]!.get!.first.second
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    st'.nodes[id]!.get!.first.second.first =
      AbstractLogManager.nextNodeLocal (lpc pcall0 codec) crypto
        (AbstractProtocol2Sum.codec1 (coreCodec codec)) (lmSt st)
        (CoreView.tr1Of (coreCodec codec) id C L tr.abs.first.second.first) n.first ∧
    st'.nodes[id]!.get!.first.second.second =
      AbstractCoreReq.nextNodeLocal (cpc pcall0 codec) crypto
        (AbstractProtocol2Sum.codec2 (coreCodec codec)) (crSt st)
        (CoreView.tr2Of (coreCodec codec) id C L tr.abs.first.second.second) n.second ∧
    (∀ i : Nat, i < st.nodes.length ∧ i ≠ id ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.first.second = st.nodes[i]!.get!.first.second)
  | _, _ => False

theorem stepViewsL_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true) :
    StepViewsL wf pcall0 cparams crypto codec st tr qy := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  have hc :=
      child_step_frame wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) trivial
  obtain ⟨-, -, -, -, -, -, hlen, hsome, -⟩ := hc
  have hd := childStepDestCore wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩ q
    d ctx l rfl h1
  refine ⟨hlen, hsome, by rw [hd], by rw [hd], fun i hi => ?_⟩
  exact childStepOtherCore wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩ (some q)
    d ctx l rfl i ⟨hi.1, hi.2.2⟩ hi.2.1

noncomputable def crTr {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (q : Query) : AbstractCoreReq.Transition Nonce :=
  match tr.base with
  | .local_ id ctx l => CoreView.tr2Of (coreCodec codec) id
      (ReplicatedLogServiceImplementation.contextJ wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx).first.second
      (coreLabel codec l) tr.abs.first.second.second
  | .global g => ⟨.global g, tr.abs.first.second.second⟩

theorem stepViewsL_cr {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (q : Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    match tr.base with
    | .local_ id _ _ =>
      (nextState wf pcall0 cparams crypto codec st tr (some q)).nodes[id]!.get!.first.second.second =
        AbstractCoreReq.nextNodeLocal (cpc pcall0 codec) crypto
          (AbstractProtocol2Sum.codec2 (coreCodec codec)) (crSt st)
          (crTr wf crypto codec tr q) st.nodes[id]!.get!.first.second.second
    | .global _ => True := by
  have h := stepViewsL_at wf pcall0 cparams crypto codec st tr (some q) h1 rfl
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => trivial
  | local_ d ctx l => exact h.2.2.2.1

theorem crTr_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (d : NodeID) (ctx : ReplicatedLogServiceAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (ab : ExtraTransition P1 P2 P4) (q : Query)
    (h : ¬ (match l with | .timeout _ => True | _ => False)) :
    ∃ l', crTr wf crypto codec (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce) q =
      ⟨.local_ d (ReplicatedLogServiceImplementation.contextJ wf codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q ctx).first.second.second
        l', ab.first.second.second⟩ ∧
      ¬ (match l' with | .timeout _ => True | _ => False) :=
  tr2Of_base _ _ _ _ _ ((coreLabel_timeout_iff codec l).not.mpr h)

noncomputable def lmTr {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (q : Query) : AbstractLogManager.Transition P2 Nonce :=
  match tr.base with
  | .local_ id ctx l => CoreView.tr1Of (coreCodec codec) id
      (ReplicatedLogServiceImplementation.contextJ wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx).first.second
      (coreLabel codec l) tr.abs.first.second.first
  | .global g => ⟨.global g, tr.abs.first.second.first⟩

theorem core_extra_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (q : Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    (nextState wf pcall0 cparams crypto codec st tr (some q)).extra.first.second =
      ⟨AbstractLogManager.nextBase (lpc pcall0 codec) crypto
          (AbstractProtocol2Sum.codec1 (coreCodec codec)) (lmSt st) (lmTr wf crypto codec tr q),
        AbstractCoreReq.nextBase (cpc pcall0 codec) crypto
          (AbstractProtocol2Sum.codec2 (coreCodec codec)) (crSt st) (crTr wf crypto codec tr q)⟩ := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
  have hl : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := h1
  simp only [nextState, ProofBuilder.next, rTr, ProofBuilder.restrictTransition]
  simp only [cVx, childSpec, LogServiceJoin.spec, LogServiceJoin.coreSpec,
        AbstractProtocol2Sum.spec, AbstractProtocol2Sum.extra,
        AbstractLogManager.spec, AbstractCoreReq.spec,
        AbstractProtocol2Sum.state1,
        AbstractProtocol2Sum.state2, AbstractProtocol2Sum.transition1,
        AbstractProtocol2Sum.transition2,
        wrap_honest _ _ _ _ _ hl, lockstep1_local,
    lockstep2_local, lmTr, crTr, CoreView.tr1Of, CoreView.tr2Of, Bool.false_eq_true, false_and, ↓reduceIte]
  simp only [AbstractProtocol2Sum.wrapTransition, AbstractProtocol2OptionalBroadcast.wrapTransition, AbstractProtocol2Sum.nodes1_length, AbstractProtocol2Sum.nodes2_length, AbstractProtocol2Sum.nodes1_getElem!, AbstractProtocol2Sum.nodes2_getElem!, Option.map_map, Option.isSome_map, hl, and_self, ↓reduceIte, lockstep1_local, lockstep2_local, lmSt, crSt, coreSt, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2]
  rfl

theorem lm_step_is {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (q : Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr (some q)
    let ltr := lmTr wf crypto codec tr q
    let lst := lmSt st
    let lp := lpc pcall0 codec
    let cd := AbstractProtocol2Sum.codec1 (coreCodec codec)
    (lst.extra = st.extra.first.second.first ∧ lst.time = st.time ∧
      lst.delay = st.delay ∧ lst.stable = st.stable) ∧
    lst.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length →
      lst.nodes[i]!.isSome = st.nodes[i]!.isSome ∧
      (st.nodes[i]!.isSome = true → lst.nodes[i]!.get! =
          st.nodes[i]!.get!.first.second.first)) ∧
    (match tr.base, ltr.base with
     | .local_ dest _ _, .local_ mdest _ _ =>
       mdest = dest ∧
       st'.extra.first.second.first = AbstractLogManager.nextBase lp crypto cd lst ltr ∧
       st'.extra.first.second.first.ckreach = AbstractLogManager.nextCkreach lp
           crypto cd lst ltr ∧
       st'.extra.first.second.first.fetchreach = AbstractLogManager.nextFetchreach
           lp crypto cd lst ltr ∧
       st'.extra.first.second.first.decreach = AbstractLogManager.nextDecreach lp
           crypto cd lst ltr ∧
       st'.extra.first.second.first.stablereach =
         AbstractLogManager.nextStablereach lp crypto cd lst ltr ∧
       st'.extra.first.second.first.clocks = AbstractLogManager.nextClocks lst ltr ∧
       st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
       st'.nodes[dest]!.get!.first.second.first =
         AbstractLogManager.nextNodeLocal lp crypto cd lst ltr
           st.nodes[dest]!.get!.first.second.first ∧
       st'.time = st.time ∧ st'.delay = st.delay
     | _, _ => False) := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  have hl : d < st.nodes.length ∧ st.nodes[d]!.isSome = true := h1
  have hx := core_extra_at wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩ q h1
  obtain ⟨hlen, hsome, hlm, -, -⟩ :=
    stepViewsL_at wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩ (some q) h1 rfl
  obtain ⟨hs, ht, hd, -⟩ :=
    child_step_frame wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩ (some q) trivial
  have hn := nodes_honest st
  intro st' ltr lst lp cd
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, hn.1.2.1.1, fun i hi => ⟨(hn.2.1 i hi).2.1.1,
    fun hs => (hn.2.2 i ⟨hi, hs⟩).2.1.1⟩, ?_⟩
  have hg : ∃ node, HonestNode lst.nodes d node := by
    rw [honestNode_iff_guard, hn.1.2.1.1, (hn.2.1 d hl.1).2.1.1]; exact hl
  have hb : ∃ c' l', ltr.base = .local_ d c' l' := ⟨_, _, by
    simp only [ltr, lmTr, CoreView.tr1Of, lockstep1_local]; rfl⟩
  obtain ⟨c', l', hb⟩ := hb
  have hX : st'.extra.first.second.first = AbstractLogManager.nextBase lp crypto cd lst ltr := by
    simp only [st', hx]; rfl
  have hX' := hX
  simp only [AbstractLogManager.nextBase, hb, hg, not_true_eq_false, ↓reduceIte] at hX'
  rw [hb]
  refine ⟨rfl, hX, by rw [hX'], by rw [hX'], by rw [hX'], by rw [hX'], by rw [hX'], hlen,
    (hsome d hl.1).trans hl.2, hlm, ht, hd⟩

theorem lmTr_shape {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (q : Query) :
    let ltr := lmTr (P2 := P2) wf crypto codec tr q
    ((match ltr.base with | .local_ _ _ _ => True | .global _ => False) ↔
      (match tr.base with | .local_ _ _ _ => True | .global _ => False)) ∧
    (match tr.base, ltr.base with
     | .local_ dest _ _, .local_ mdest _ _ => mdest = dest
     | _, _ => True) ∧
    (match ltr.base with
     | .local_ _ _ (.message _ _ _ _) =>
       match tr.base with
       | .local_ _ _ (.message _ _ msg _) =>
         IsMCMsg codec msg ∧
         EnumeratedNetwork.transitionEvent crypto ltr.base =
             EnumeratedNetwork.transitionEvent crypto tr.base
       | _ => False
     | _ => True) := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact ⟨Iff.rfl, trivial, trivial⟩
  | local_ d ctx l =>
    intro ltr
    simp only [ltr, lmTr, CoreView.tr1Of, lockstep1_local]
    refine ⟨trivial, trivial, ?_⟩
    cases l with
    | message cr sr msg ps =>
      by_cases hmc : IsMCMsg codec msg
      · rw [coreLabel_keep codec cr sr msg ps hmc]
        unfold relabel; split_ifs
        · trivial
        · exact ⟨hmc, rfl⟩
      · rw [coreLabel_drop codec cr sr msg ps hmc]; simp only [relabel_interrupt]
    | interrupt => simp only [coreLabel_interrupt, relabel_interrupt]
    | timeout t => simp only [coreLabel_timeout, relabel_timeout]

theorem timeout_keeps {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (d : NodeID)
    (ctx : ReplicatedLogServiceAPI.Context) (t : Time) (q : Query)
    (hb : tr.base = .local_ d ctx (.timeout t))
    (h1 : d < st.nodes.length ∧ st.nodes[d]!.isSome = true) :
    let n' := (nextState wf pcall0 cparams crypto codec st tr (some q)).nodes[d]!.get!.first.second
    let n := st.nodes[d]!.get!.first.second
    n'.first.ledger = n.first.ledger ∧
    n'.second.inflight = n.second.inflight ∧ n'.second.held = n.second.held ∧
    n'.second.arrivals = n.second.arrivals ∧ n'.second.proposed = n.second.proposed ∧
    n'.second.epoch = n.second.epoch ∧ n'.second.ecert = n.second.ecert := by
  obtain ⟨base, ab⟩ := tr
  simp only at hb
  subst hb
  obtain ⟨-, -, hlm, hcr, -⟩ := stepViewsL_at wf pcall0 cparams crypto codec st
    ⟨.local_ d ctx (.timeout t), ab⟩ (some q) h1 rfl
  dsimp only at hlm hcr ⊢
  rw [hlm, hcr, tr2Of_eq]
  simp only [AbstractProtocol2Sum.lockstep1, coreLabel_timeout, relabel_timeout,
    AbstractLogManager.nextNodeLocal, AbstractCoreReq.nextNodeLocal, AbstractCoreReq.suspect,
    true_and]
  split_ifs <;> simp

theorem stepViewsX_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    StepViewsX wf pcall0 cparams crypto codec st tr qy := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  have hc :=
      child_step_frame wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) trivial
  have hx := xc_local (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ (some q) h1 h2
  obtain ⟨-, -, -, -, -, -, -, hsome, -⟩ := hc
  obtain ⟨hlen, hn⟩ := hx
  show StepViewsX wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ (some q)
  refine ⟨hlen, hsome, ?_, ?_⟩
  · rw [(hn d h1).2]
    cases l <;> simp [EnumeratedNetwork.transitionEvent]
  · intro i hi
    rw [(hn i ⟨hi.1, hi.2.2⟩).2]
    simp [hi.2.1]

theorem xc_step_facts (wf : Runtime.Message → Bool) (size : Nat)
    (period : SeqNum) (id : NodeID)
    (xn : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool)
    (q : Query)
    (h : AbstractLogManager.LedgerQueryValid size period q.first.second.first xn) :
    let xn' := (ExecutionLedger.step wf size period xn d run).1
    (∀ s : NodeID, ExecutionLedger.expected xn' s ≥
        ExecutionLedger.expected xn s) ∧
    (∀ s : NodeID, ReplicatedLogServiceImplementation.expected wf (mqy q) run d s =
        ExecutionLedger.expected xn' s) ∧
    (∀ (s : NodeID) (j : Nat),
      ExecutionLedger.expected xn s ≤ j ∧ j < ExecutionLedger.expected xn' s →
      (s, j) ∈ (if run then (mqy q).executed wf d else [])) := by
  intro xn'
  obtain ⟨-, hex, hexp, hafter, -⟩ := h
  have hrec : ∀ s, ExecutionLedger.expected (ExecutionLedger.record xn d) s =
      ExecutionLedger.expected xn s := by
    intro s; apply live_expected_cnts
    unfold ExecutionLedger.record; split <;> rfl
  have hk := execute_keys wf size id (ExecutionLedger.record xn d)
    (ExecutionLedger.record xn d).log.size
    (ExecutionLedger.boundary (ExecutionLedger.record xn d).exec period
      (ExecutionLedger.record xn d).log.size)
  cases run with
  | false =>
    have e : xn' = ExecutionLedger.record xn d := rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun s => by rw [e, hrec], fun s => by
      rw [e, hrec]; simp [ReplicatedLogServiceImplementation.expected, hexp],
                         fun s j hj => ?_⟩
    rw [e, hrec] at hj
    exact absurd hj.2 (Nat.not_lt.mpr hj.1)
  | true =>
    simp only [↓reduceIte]
    have e :
        xn' = (ExecutionLedger.execute wf size (ExecutionLedger.record xn d)
        (ExecutionLedger.record xn d).log.size
        (ExecutionLedger.boundary (ExecutionLedger.record xn d).exec period
          (ExecutionLedger.record xn d).log.size)).1 := rfl
    refine ⟨fun s => by rw [e, ← hrec]; exact hk.1 s, fun s => by
      simp [ReplicatedLogServiceImplementation.expected, hafter, xn'],
                         fun s j hj => ?_⟩
    rw [mqy_executed, hex]
    rw [e, ← hrec] at hj
    exact hk.2 s j hj

theorem live_dest_mc {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    (h4 : LiveInvar pcall0 codec st)
    (h5 : InvarHelper wf pcall0 codec st) :
    match tr.base with
    | .local_ id _ _ =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let allot := st.extra.first.second.second.params.allotment
      st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
      let mn' := st'.nodes[id]!.get!.first.second
      let xn' := st'.nodes[id]!.get!.first.second.first.ledger
      AllocOk (CoreView.mergeNode mn') (issuers st) allot ∧
      (∀ k, k ∈ mn'.held → k.2 ≥ ExecutionLedger.expected xn' k.1)
    | .global _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hGI : GoodInvar st := h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  have hM := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ (some q) h1 h2
  have hX := stepViewsX_at (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ (some q) h1 h2
  have hGe := stepLedger_ge wf pcall0 cparams crypto codec st
    ⟨.local_ d ctx l, ab⟩ (some q) h1 h2 h3 h5
  have hArr : ArrOk (CoreView.mergeNode st.nodes[d]!.get!.first.second) := (hGI.2.1 d h1).2.2.2
  simp only [StepViewsM] at hM
  simp only [StepViewsX] at hX
  obtain ⟨hlen, hsome, hmb, hnode, hmlen, hpar, -⟩ := hM
  obtain ⟨-, -, hxn, -⟩ := hX
  have hinv := liveInvar_at pcall0 codec st d h4 h1
  have hq := (query_parts wf pcall0 cparams crypto codec st d _ q h3 h1).2
  obtain ⟨-, -, -, -, -, -, hlqv, -⟩ := hq
  have hcc := cCtx_shape3 wf crypto codec
    (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨hcexp, hcex, -⟩ := hcc
  have hcs := cCtx_shape wf crypto codec
    (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨-, -, -, hcrec, hcrun, hcwf, -⟩ := hcs
  have hxs := xc_step_facts wf (issuers st) (period st) d
    st.nodes[d]!.get!.first.second.first.ledger
    (decision codec
        (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d ctx l)) q
        ctx.checkRequest)
    (match EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ d ctx l) with
      | .message _ _ => true | _ => false) q hlqv
  obtain ⟨hx1, hx2, hx3⟩ := hxs
  rcases hmtr : mTr wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) with ⟨mb, mab⟩
  rw [hmtr] at hmb hnode
  cases mb with
  | global g => exact hmb.elim
  | local_ md mctx ml =>
  obtain ⟨hmd, htm, hctx⟩ := hmb
  subst md
  subst hctx
  refine ⟨hlen, by rw [hsome d h1.1]; exact h1.2, ?_⟩
  simp only
  merge_norm at hxn ⊢
  rw [hnode] at hxn ⊢
  obtain ⟨hA, hH, -⟩ := hinv
  rw [← hpar] at hA
  have hd : d < (mSt st).nodes.length := by rw [hmlen]; exact h1.1
  refine held_fresh_core (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
        mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second)
    trivial ⟨hA, hArr⟩ hH hd ?_
  intro ht
  have hlt : ¬ (match (generalizing := false)
      l with | .timeout _ => True | _ => False) := by
    cases ml <;> (try exact absurd trivial ht) <;> cases l <;>
      simp [EnumeratedNetwork.transitionEvent] at htm ⊢
  have hpost := mc_post (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
        mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second) ht
  obtain ⟨-, hx0, -⟩ := hpost
  rw [hcwf, hcrec, hcrun, hpar] at hx0
  have hx0' : (mcNode5 (mpc pcall0 codec) crypto (mSt st)
      ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
          mab⟩
      (CoreView.mergeNode st.nodes[d]!.get!.first.second)).ledger =
      stepLedger0 wf codec st d
        (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d ctx l))
        q ctx.checkRequest :=
    hx0
  have hxn' : (AbstractCore.nextNodeLocal
      (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
          mab⟩
      (CoreView.mergeNode st.nodes[d]!.get!.first.second)).ledger =
      stepLedger wf pcall0 codec st d
        (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d ctx l))
        q ctx.checkRequest := by
    rw [hxn]
    cases l <;> simp [EnumeratedNetwork.transitionEvent] at hlt ⊢
  dsimp only
  rw [hx0', hxn']
  refine ⟨fun s => hx1 s, fun s hs => ?_, fun s => ?_, fun s j hj => ?_⟩
  · exact hGe hlt s hs
  · rw [hcexp]; exact hx2 s
  · rw [hcex]; exact hx3 s j hj

theorem live_if_pos {α : Sort _} {c : Prop} {_ : Decidable c}
    (h : c) {a b : α} : (if c then a else b) = a := by simp [h]

theorem live_if_neg {α : Sort _} {c : Prop} {_ : Decidable c}
    (h : ¬ c) {a b : α} : (if c then a else b) = b := by simp [h]

theorem live_step_records (wf : Runtime.Message → Bool) (size : Nat)
    (period : SeqNum) (xn : ExecutionLedger.Ledger)
    (d : ExecutionLedger.Decision) (run : Bool) (m : SeqNum)
    (hm : m ∈ (ExecutionLedger.step wf size period xn d run).1.log) :
    m ∈ xn.log ∨ (d.isSome = true ∧ m = d.get!.1 ∧ d.get!.1 ≥ xn.low) := by
  have hlog : (ExecutionLedger.step wf size period xn d run).1.log =
      (ExecutionLedger.record xn d).log := by
    simp only [ExecutionLedger.step]
    cases run with
    | false => rfl
    | true => exact (execute_shape wf size 0 _ _ _).1
  rw [hlog] at hm
  unfold ExecutionLedger.record at hm
  split at hm
  next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Dafny.Map.mem_insert] at hm
    rcases hm with hm | hm
    · exact Or.inr ⟨hc.1.1, hm, hc.1.2⟩
    · exact Or.inl hm
  · exact Or.inl hm

theorem live_ledgerAfter_low {P2 : Type}
    (mpcall : AbstractCore.PrivateCall P2) (mpriv : P2)
    (l : ExecutionLedger.Ledger) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message))
    (h : MCStabilizes mpcall mpriv l.low stable) :
    (ledgerAfter mpcall mpriv l stable).low = stable.get!.1 := by
  unfold ledgerAfter
  rw [live_if_pos h]
  have hgt := h.2.1
  unfold ExecutionLedger.install
  split
  · unfold ExecutionLedger.compact
    rw [live_if_pos hgt]
  · unfold ExecutionLedger.compact
    rw [live_if_pos hgt]

theorem live_fetched_dec_cert {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (log : LogAPI.Query) (h :
        (ReplicatedLogServiceImplementation.fetchedDecision codec evt
        log).isSome = true) :
    (ReplicatedLogServiceImplementation.fetchedCert codec evt log).isSome =
      true ∧
    (ReplicatedLogServiceImplementation.fetchedCert codec evt log).get!.1 =
      (ReplicatedLogServiceImplementation.fetchedDecision codec evt
          log).get!.1 := by
  unfold ReplicatedLogServiceImplementation.fetchedDecision at h ⊢
  unfold ReplicatedLogServiceImplementation.fetchedCert
  revert h
  cases ReplicatedLogServiceImplementation.fetched codec evt log with
  | none => intro h; simp at h
  | some fv => intro _; simp

theorem live_store_has (node : AbstractCore.Node) (f : Option
        (SeqNum × Nat × ValueCertificate))
    (h : f.isSome = true ∧ f.get!.1 ≥ node.ledger.low) :
    f.get!.1 ∈ (AbstractCore.store node f).fetched := by
  cases f with
  | none => simp at h
  | some f =>
    simp only [Option.get!_some] at h ⊢
    unfold AbstractCore.store
    dsimp only
    split_ifs with hf
    · simp [Dafny.Map.mem_insert]
    · by_contra hn
      exact hf ⟨h.2, hn⟩

theorem live_dest_recorded {M P1 P2 P4 Nonce : Type}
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
    (h5 : LiveInvar pcall0 codec st) :
    match tr.base with
    | .local_ id _ _ =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
      (∀ m, m ∈ st'.nodes[id]!.get!.first.second.first.ledger.log →
        m ∈ st'.nodes[id]!.get!.first.first.done ∨
          m ∈ st'.nodes[id]!.get!.first.second.first.fetched) ∧
      (∀ m, m ∈ st.nodes[id]!.get!.first.second.first.fetched ∧
        m ≥ st'.nodes[id]!.get!.first.second.first.ledger.low →
        m ∈ st'.nodes[id]!.get!.first.second.first.fetched ∧
        st'.nodes[id]!.get!.first.second.first.fetched.get! m =
          st.nodes[id]!.get!.first.second.first.fetched.get! m)
    | .global _ => True := by
  have hNO : NodesOk wf st := h4.2.2.2.1
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  have hM := stepViewsM_at (hcore := by core_step_ok) wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ (some q) h1 h2
  have hX := stepViewsX_at (hcore := by core_step_ok) wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ (some q) h1 h2
  simp only [StepViewsM] at hM
  simp only [StepViewsX] at hX
  obtain ⟨hlen, hsome, hmb, hnode, hmlen, hpar, -⟩ := hM
  obtain ⟨-, -, hxn, -⟩ := hX
  have hinv := liveInvar_at pcall0 codec st d h5 h1
  obtain ⟨hA, -, hrec, -⟩ := hinv
  have hLL := log_local wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) h1 h2 h3 h4
  obtain ⟨-, -, -, -, -, -, hdone⟩ := hLL
  have hDF := decision_facts wf pcall0 cparams crypto codec st
    ⟨.local_ d ctx l, ab⟩ (some q) h1 h2 h3 h4
  obtain ⟨-, hd0, -⟩ := hDF
  have hlow :
      q.first.second.first.low () = st.nodes[d]!.get!.first.second.first.ledger.low :=
    (query_low_win wf pcall0 crypto codec st d _ q h3 h1).1
  have hxlow : ∀ m, m ∈ st.nodes[d]!.get!.first.second.first.ledger.log →
      m ≥ st.nodes[d]!.get!.first.second.first.ledger.low := ((hNO d h1).1).2.2.1
  have hdn := (hdone d h1).2.2
  simp only [hlow] at hdn
  have hdsub : ∀ m, m ∈ st.nodes[d]!.get!.first.first.done →
      m ≥ st.nodes[d]!.get!.first.second.first.ledger.low →
      m ∈ (nextState wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
        (some q)).nodes[d]!.get!.first.first.done := by
    intro m hm hge
    apply hdn m
    refine ⟨?_, hge⟩
    split_ifs
    · exact Or.inl hm
    · exact hm
  have hcc := cCtx_shape3 wf crypto codec
    (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨-, -, hcf, -⟩ := hcc
  have hcs := cCtx_shape wf crypto codec
    (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨-, -, -, hcrec, hcrun, hcwf, -, hcst, -⟩ := hcs
  refine ⟨hlen, by rw [hsome d h1.1]; exact h1.2, ?_⟩
  rcases hmtr : mTr wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) with ⟨mb, mab⟩
  rw [hmtr] at hmb hnode
  cases mb with
  | global g => exact hmb.elim
  | local_ md mctx ml =>
  obtain ⟨hmd, htm, hctx⟩ := hmb
  subst md
  subst hctx
  merge_norm at hxn ⊢
  rw [hnode] at hxn ⊢
  rw [← hpar] at hA
  by_cases ht :
      (match (generalizing := false) ml with | .timeout _ => True | _ => False)
  · have hT := mc_live_timeout (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
          mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second) ht
    obtain ⟨-, -, -, hf, -⟩ := hT
    have hL : (AbstractCore.nextNodeLocal
        (mpc pcall0 codec) crypto
        (coreCodec codec) (mSt st)
        ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second
            ml, mab⟩
        (CoreView.mergeNode st.nodes[d]!.get!.first.second)).ledger =
          st.nodes[d]!.get!.first.second.first.ledger := by
      rw [hxn]
      cases ml <;> (try exact ht.elim)
      cases l <;> simp [EnumeratedNetwork.transitionEvent] at htm ⊢
    rw [hL, hf]
    refine ⟨fun m hm => ?_, fun m hm => ⟨hm.1, rfl⟩⟩
    rcases hrec m hm with h | h
    · exact Or.inl (hdsub m h (hxlow m hm))
    · exact Or.inr h
  have hlt : ¬ (match (generalizing := false)
      l with | .timeout _ => True | _ => False) := by
    cases ml <;> (try exact absurd trivial ht) <;> cases l <;>
      simp [EnumeratedNetwork.transitionEvent] at htm ⊢
  have hP := mc_post (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
        mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second) ht
  obtain ⟨hpl, hx5, -, -, -, -, -, -, -, hif, -⟩ := hP
  rw [hcwf, hcrec, hcrun, hpar] at hx5
  have hF5 :=
    mcNode5_frame (mpc pcall0 codec) crypto (mSt st)
    ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
        mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second) trivial
  have e5f : (mcNode5 (mpc pcall0 codec) crypto (mSt st)
      ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
          mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second)).fetched =
      (mcNode4 (mpc pcall0 codec) crypto (mSt st)
      ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
          mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second)).fetched := by
    have := congrArg AbstractCore.Node.fetched hF5; simpa using this
  have h3' := mc_live3 (mSt st)
      ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
      mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second) trivial hA
  obtain ⟨hA3, -, -, hf3, -⟩ := h3'
  have h4' := mc_live4 (mpc pcall0 codec) crypto (mSt st)
    ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
        mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second) trivial hA3
  obtain ⟨-, -, -, -, hk4, -⟩ := h4'
  generalize mcNode5 (mpc pcall0 codec) crypto (mSt st)
    ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
        mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second) = node5 at hpl hx5 hif e5f
  generalize AbstractCore.nextNodeLocal
    (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
      ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
        mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second) = n' at hpl hif hxn ⊢
  have hkeep4 : ∀ m,
      m ∈ (mcNode4 (mpc pcall0 codec) crypto (mSt st)
      ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
          mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second)).fetched ∧ m ≥ n'.ledger.low →
      m ∈ n'.fetched ∧ n'.fetched.get! m =
        (mcNode4 (mpc pcall0 codec) crypto
        (mSt st)
          ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second
            ml, mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second)).fetched.get! m := by
    intro m hm
    rw [← e5f] at hm ⊢
    split_ifs at hif with hS
    · obtain ⟨-, -, -, hff⟩ := hif
      have hlo := live_ledgerAfter_low _ _ _ _ hS
      rw [← hpl] at hlo
      rw [hff]
      have hge : decide (m ≥
          ((cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second.stable
          ).get!.1) = true := by rw [← hlo]; exact decide_eq_true hm.2
      exact ⟨(Dafny.Map.mem_filter _ _ _).2 ⟨hm.1, hge⟩,
          Dafny.Map.get!_filter_of _ _ m hge⟩
    · have := congrArg AbstractCore.Node.fetched hif
      simp only at this
      rw [this]
      exact ⟨hm.1, rfl⟩
  have hB : ∀ m, m ∈ st.nodes[d]!.get!.first.second.first.fetched ∧
      m ≥ n'.ledger.low →
      m ∈ n'.fetched ∧
        n'.fetched.get! m = st.nodes[d]!.get!.first.second.first.fetched.get! m := by
    intro m hm
    obtain ⟨a, b⟩ := store_keeps (CoreView.mergeNode st.nodes[d]!.get!.first.second)
      ((cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second.fetched) m
        hm.1
    rw [← hf3] at a b
    obtain ⟨c, e⟩ := hk4 m a
    obtain ⟨f, g⟩ := hkeep4 m ⟨c, hm.2⟩
    exact ⟨f, g.trans (e.trans b)⟩
  refine ⟨fun m hm => ?_, hB⟩
  have hG := ledgerAfter_grows (lpc pcall0 codec)
    (mSt st).extra.priv node5.ledger
    ((cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second.stable)
  obtain ⟨-, -, -, -, g5, -, -, g8⟩ := hG
  rw [ledgerAfter_mpc] at hpl
  rw [← hpl] at g5 g8
  have hK : node5.ledger.low = st.nodes[d]!.get!.first.second.first.ledger.low := by
    rw [hx5]; exact LeafStep.step_low _ _ _ _ _ _
  have hall : ∀ m, m ∈ node5.ledger.log → m ≥ node5.ledger.low := by
    intro m hm
    rw [hK]
    rw [hx5] at hm
    rcases live_step_records _ _ _ _ _ _ m hm with h | ⟨-, rfl, h⟩
    · exact hxlow m h
    · exact h
  have hm5 := (g5 m hm).1
  have hmlo := g8 hall m hm
  rw [hx5] at hm5
  rcases live_step_records _ _ _ _ _ _ m hm5 with h | ⟨hds, hmd, hge⟩
  · rcases hrec m h with h' | h'
    · exact Or.inl (hdsub m h' (hxlow m h))
    · exact Or.inr (hB m ⟨h', hmlo⟩).1
  · unfold ReplicatedLogServiceRestriction.decision at hds hmd hge
    by_cases h0 : (decision0 q (stepCheck (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce))).isSome = true
    · rw [live_if_pos h0] at hds hmd hge
      have hres := hd0 ⟨h0, hge⟩
      left
      apply hdn m
      refine ⟨?_, by rw [hmd]; exact hge⟩
      rw [live_if_pos ⟨trivial, by rw [hres]; exact h0⟩, hres, hmd]
      exact Or.inr rfl
    · rw [live_if_neg h0] at hds hmd hge
      right
      obtain ⟨hcs, hc1⟩ := live_fetched_dec_cert codec _ q.first.first hds
      have hst := live_store_has (CoreView.mergeNode st.nodes[d]!.get!.first.second)
        ((cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second.fetched)
        ⟨by rw [hcf]; exact hcs, by rw [hcf, hc1]; exact hge⟩
      rw [← hf3] at hst
      rw [hcf, hc1, ← hmd] at hst
      exact (hkeep4 m ⟨(hk4 m hst).1, hmlo⟩).1

theorem live_adopting_gt {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) (h : (stepAdopting codec evt qy).isSome = true) :
    (stepAdopting codec evt qy).get!.1 > qy.first.second.second.epoch () := by
  have key : ∀ (c : Option (Nat × ViewProof)) (e : Nat),
      (if (c.isSome && decide (c.get!.1 > e)) = true then c else none).isSome =
        true →
      (if (c.isSome && decide (c.get!.1 > e)) = true then c else none).get!.1 >
        e := by
    intro c e hc
    by_cases hh : (c.isSome && decide (c.get!.1 > e)) = true
    · rw [live_if_pos hh]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      exact hh.2
    · rw [live_if_neg hh] at hc; simp at hc
  exact key _ _ h

theorem live_relabel_timeout {Nonce : Type} (t : Time) (keep : Prop) :
    relabel (Nonce := Nonce) (.timeout t) keep = .timeout t := by
  unfold relabel; exact live_if_neg (fun h => h.1)

theorem live_relabel_interrupt {Nonce : Type} (keep : Prop) :
    relabel (Nonce := Nonce) .interrupt keep = .interrupt := by
  unfold relabel; exact live_if_neg (fun h => h.1)

theorem live_relabel_keep {Nonce : Type} (c : Time) (s : NodeID)
    (msg : Runtime.Message)
    (ps : List (Runtime.Message × Nonce)) (keep : Prop) (h : keep) :
    relabel (.message c s msg ps) keep = .message c s msg ps := by
  unfold relabel; exact live_if_neg (fun hh => hh.2 h)

theorem live_relabel_drop {Nonce : Type} (c : Time) (s : NodeID)
    (msg : Runtime.Message)
    (ps : List (Runtime.Message × Nonce)) (keep : Prop) (h : ¬ keep) :
    relabel (.message c s msg ps) keep = .interrupt := by
  unfold relabel; exact live_if_pos ⟨trivial, h⟩

theorem live_destEntered {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    (h5 : LiveInvar pcall0 codec st) :
    match tr.base with
    | .local_ id _ _ =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
      (∀ p, p ∈ st'.nodes[id]!.get!.first.first.entered →
          p.2 ≤ st'.nodes[id]!.get!.first.second.second.top)
    | .global _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  have hM := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ (some q) h1 h2
  simp only [StepViewsM] at hM
  obtain ⟨hlen, hsome, -, hnode, hmlen, hpar, -⟩ := hM
  have hc :=
      child_step_frame wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) trivial
  obtain ⟨-, -, -, -, -, -, -, -, hnodes⟩ := hc
  have hln := (hnodes d h1).1
  have hl :=
    child_labels wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
    (some q) trivial h1 rfl
  obtain ⟨hltr, hmtr, -⟩ := hl
  have hinv := liveInvar_at pcall0 codec st d h5 h1
  obtain ⟨hA, -, -, hent, -⟩ := hinv
  have hq := query_parts wf pcall0 cparams crypto codec st d _ q h3 h1
  obtain ⟨-, hpin, -, -, -, -, hqv, -⟩ := hq
  obtain ⟨hqe, -⟩ := hqv
  have hcc1 := cCtx_shape wf crypto codec
    (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨hcu, hcce, hcm, -⟩ := hcc1
  have hcc2 := cCtx_shape2 wf crypto codec
    (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨-, -, hcen, -⟩ := hcc2
  have hcc3 := cCtx_shape3 wf crypto codec
    (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨-, -, -, -, hcnc, -, -, -, hcep⟩ := hcc3
  have htc := (h4.2.2.2.2.1.2.1 d h1).1
  refine ⟨hlen, by rw [hsome d h1.1]; exact h1.2, ?_⟩
  intro p hp
  rw [hln, hltr] at hp
  unfold AbstractLog.nextNode at hp
  simp only [↓reduceIte] at hp
  unfold AbstractLog.nextNodeLocal at hp
  simp only [Set.mem_ofPred_eq] at hp
  replace hp := hp.1
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hp
  leaf_norm at hmtr hnode
  merge_norm
  rw [hnode, hmtr]
  have hB := mc_node_bounds (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second
      (coreLabel codec l),
            (mergeT ab.first.second)⟩
    (CoreView.mergeNode st.nodes[d]!.get!.first.second) trivial
  rcases hp with hp | ⟨-, hp⟩
  · exact le_trans (hent p hp) hB.1
  rw [← hpar] at hA
  have key : ¬ (match (generalizing := false)
      l with | .timeout _ => True | _ => False) →
      (p.2 = stepEpoch codec (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l))
        q ∨
        (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second.entered =
          some p) →
      p.2 ≤ (AbstractCore.nextNodeLocal
        (mpc pcall0 codec) crypto
        (coreCodec codec) (mSt st)
        ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second
          (coreLabel codec l),
            (mergeT ab.first.second)⟩
        (CoreView.mergeNode st.nodes[d]!.get!.first.second)).top := by
    intro hnt hcase
    have hnt' : ¬ (match coreLabel codec l with | .timeout _ => True | _ => False) :=
      fun h => hnt ((coreLabel_timeout_iff codec l).mp h)
    generalize coreLabel codec l = ml at hnt' ⊢
    have hD := mc_decompose2 (mpc pcall0 codec) crypto
      (coreCodec codec) (mSt st)
      ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
          (mergeT ab.first.second)⟩
      (CoreView.mergeNode st.nodes[d]!.get!.first.second) hnt'
    obtain ⟨htop4, -⟩ := hD
    have h3' := mc_live3 (mSt st)
      ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
          (mergeT ab.first.second)⟩
      (CoreView.mergeNode st.nodes[d]!.get!.first.second) trivial hA
    obtain ⟨hA3, -, -, -, -, ht3, hnc3, -⟩ := h3'
    have h4' :=
      mc_live4 (mpc pcall0 codec) crypto (mSt st)
      ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
          (mergeT ab.first.second)⟩
      (CoreView.mergeNode st.nodes[d]!.get!.first.second) trivial hA3
    obtain ⟨-, -, -, -, -, -, ht4, hen4, -⟩ := h4'
    rw [htop4]
    rcases hcase with he | he
    · refine le_trans ?_ ht4
      rw [he]
      unfold stepEpoch
      dsimp only
      split_ifs with ha
      · have hg := live_adopting_gt codec _ q ha
        rw [hqe] at hg
        have hn := hnc3
        rw [hcnc] at hn
        exact hn ⟨ha, hg⟩
      · rw [hqe]; exact le_trans htc ht3
    · have hn := hen4
      rw [he] at hn
      exact hn rfl
  clear hB hnodes hln hltr hmtr hnode
  cases l with
  | timeout t =>
    rw [live_relabel_timeout] at hp
    rcases hp with ⟨hprop, -⟩ | hp
    · simp [AbstractLog.proposed] at hprop
    · simp [EnumeratedNetwork.transitionEvent] at hp
  | interrupt =>
    rw [live_relabel_interrupt] at hp
    rcases hp with ⟨-, hpe⟩ | hp
    · exact key id (Or.inl (hpe.trans hcep))
    · simp [EnumeratedNetwork.transitionEvent] at hp
  | message c sr msg ps =>
    by_cases hk : IsLogMsg codec msg
    · rw [live_relabel_keep _ _ _ _ _ hk] at hp
      rcases hp with ⟨-, hpe⟩ | hp
      · exact key id (Or.inl (hpe.trans hcep))
      · refine key id (Or.inr ?_)
        rw [hcen]
        rw [hcu, hcce, hcm] at hp
        simp only [stepEnt, hpin.2.2.2.2.1]
        simp only [EnumeratedNetwork.transitionEvent] at hp ⊢
        obtain ⟨hs, he⟩ := hp
        simp only [hs, ↓reduceIte, he]
    · rw [live_relabel_drop _ _ _ _ _ hk] at hp
      rcases hp with ⟨-, hpe⟩ | hp
      · exact key id (Or.inl (hpe.trans hcep))
      · simp [EnumeratedNetwork.transitionEvent] at hp

theorem live_fetched_checks {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (log : LogAPI.Query) (fv : SeqNum × Nat ×
      ValueCertificate × ViewValue)
    (h : ReplicatedLogServiceImplementation.fetched codec evt log = some fv) :
    log.checkCert fv.1 fv.2.1 1 fv.2.2.1 () = some fv.2.2.2 := by
  unfold ReplicatedLogServiceImplementation.fetched at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      next hv =>
        cases h
        exact hv
      · cases h
    · cases h
  · cases h

theorem live_dest_fetched {M P1 P2 P4 Nonce : Type}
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
    (h4 : LiveInvar pcall0 codec st)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    match tr.base with
    | .local_ id _ _ =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let lpcall := pcall0.first.first (logCodec codec)
      st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
      (∀ m, m ∈ st'.nodes[id]!.get!.first.second.first.fetched →
        (certX lpcall st.extra.first.first.priv m
          (st'.nodes[id]!.get!.first.second.first.fetched.get! m).1 1
          (st'.nodes[id]!.get!.first.second.first.fetched.get! m).2).isSome = true)
    | .global _ => True := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  have hM := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ (some q) h1 h2
  simp only [StepViewsM] at hM
  obtain ⟨hlen, hsome, hmb, hnode, hmlen, hpar, -⟩ := hM
  have hinv := liveInvar_at pcall0 codec st d h4 h1
  obtain ⟨hA, -, -, -, hF0⟩ := hinv
  have hq := query_parts wf pcall0 cparams crypto codec st d _ q h3 h1
  obtain ⟨-, hpin, -⟩ := hq
  have hq2 := query_parts2 wf pcall0 cparams crypto codec st d _ q h3 h1
  obtain ⟨-, hchk, -⟩ := hq2
  have hcc3 := cCtx_shape3 wf crypto codec
    (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨-, -, hcf, hdo, -⟩ := hcc3
  refine ⟨hlen, by rw [hsome d h1.1]; exact h1.2, ?_⟩
  rcases hmtr : mTr wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) with ⟨mb, mab⟩
  rw [hmtr] at hmb hnode
  cases mb with
  | global g => exact hmb.elim
  | local_ md mctx ml =>
  obtain ⟨hmd, -, hctx⟩ := hmb
  subst md
  subst hctx
  merge_norm
  rw [hnode]
  rw [← hpar] at hA
  exact fetched_core (mpc pcall0 codec) crypto
    (coreCodec codec) (mSt st)
    ⟨.local_ d (cCtx wf crypto codec ⟨.local_ d ctx l, ab⟩ q).first.second ml,
        mab⟩ (CoreView.mergeNode st.nodes[d]!.get!.first.second)
    (fun m v =>
        (certX (pcall0.first.first (logCodec codec)) st.extra.first.first.priv m
        v.1 1 v.2).isSome = true)
    trivial hA hF0
    (fun ⟨_, hs⟩ => by
      rw [hcf] at hs ⊢
      unfold ReplicatedLogServiceImplementation.fetchedCert at hs ⊢
      revert hs
      cases hfe : ReplicatedLogServiceImplementation.fetched codec
        (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d ctx l))
          q.first.first with
      | none => intro hs; simp at hs
      | some fv =>
        intro _
        simp only [Option.get!_some]
        have hv := live_fetched_checks codec _ q.first.first fv hfe
        unfold certX
        have e := hpin.2.2.1 fv.1 fv.2.1 1 fv.2.2.1
        change _ = (pcall0.first.first (logCodec codec)).certx
            st.extra.first.first.priv _ _ _ _ at e
        rw [← e, hv]
        rfl)
    (fun _ m hs => by
      rw [hdo] at hs ⊢
      exact (hchk m _ hs).2)

theorem log_others_kept {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    match tr.base with
    | .local_ dest _ _ =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧
      (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true ∧ i ≠ dest →
        st'.nodes[i]!.isSome = true ∧
        st'.nodes[i]!.get!.first.first.entered =
          st.nodes[i]!.get!.first.first.entered ∧
        st'.nodes[i]!.get!.first.first.done =
          st.nodes[i]!.get!.first.first.done ∧
        st'.nodes[i]!.get!.first.first = st.nodes[i]!.get!.first.first)
    | .global _ => True := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  have hc :=
      child_step_frame wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) trivial
  obtain ⟨-, -, -, -, -, -, hlen, hsome, hnodes⟩ := hc
  have hl :=
    child_labels_le wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
    (some q) trivial h1 rfl
  obtain ⟨hltr, -⟩ := hl
  have heq : ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome = true ∧ i ≠ d →
      (nextState wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
        (some q)).nodes[i]!.get!.first.first
        = st.nodes[i]!.get!.first.first := by
    intro i hi
    rw [(hnodes i ⟨hi.1, hi.2.1⟩).1]
    unfold AbstractLog.nextNode
    rw [hltr]
    simp only [hi.2.2, ↓reduceIte]
  refine ⟨hlen, fun i hi => ⟨by rw [hsome i hi.1]; exact hi.2.1, by rw [heq i hi], by rw [heq i hi],
    heq i hi⟩⟩

theorem liveInvar_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    LiveInvar pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hLI : LiveInvar pcall0 codec st := h4.2.2.2.2.2.2.2.2.2.2.1
  have hP :=
      pure_step_clauses wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  obtain ⟨hcx, -⟩ := hP
  have hMC :=
      live_dest_mc wf pcall0 cparams crypto codec st tr qy h1 h2 h3 hLI h4
  have hR :=
      live_dest_recorded wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4 hLI
  have hE :=
      live_destEntered wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4 hLI
  have hF :=
      live_dest_fetched (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1 h2 h3 hLI
  have hO := log_others_kept wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hM := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1 h2
  have hMCL := mc_local wf pcall0 cparams crypto codec st tr qy h1 h2
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  simp only [StepViewsM] at hM
  obtain ⟨hlen, hsome, -, -, -, -, hMo⟩ := hM
  obtain ⟨hpar', -⟩ := hMCL
  obtain ⟨-, -, hMA, hMH⟩ := hMC
  obtain ⟨-, -, hRR, -⟩ := hR
  obtain ⟨-, -, hEE⟩ := hE
  obtain ⟨-, -, hFF⟩ := hF
  obtain ⟨-, hOO⟩ := hO
  intro h hh
  rw [hlen] at hh
  have hhs : st.nodes[h]!.isSome = true := by rw [← hsome h hh.1]; exact hh.2
  unfold LiveNodeOk
  unfold issuers
  rw [hpar']
  by_cases hd : h = d
  · subst hd
    refine ⟨hMA, hMH, hRR, hEE, fun m hm => ?_⟩
    rw [hcx _ _ _ _ (hFF m hm)]
    exact hFF m hm
  · obtain ⟨hA, hH, hRc, hEn, hFe⟩ := hLI h ⟨hh.1, hhs⟩
    have e1 := hMo h ⟨hh.1, hd, hhs⟩
    obtain ⟨-, e3, e4, -⟩ := hOO h ⟨hh.1, hhs, hd⟩
    rw [e1, e3, e4]
    refine ⟨hA, hH, hRc, hEn, fun m hm => ?_⟩
    rw [hcx _ _ _ _ (hFe m hm)]
    exact hFe m hm

theorem liveInvar_congr {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st st' : State P1 P2 P4)
    (h1 : st'.nodes = st.nodes)
    (h2 : st'.extra.first.first = st.extra.first.first)
    (h3 : st'.extra.first.second = st.extra.first.second)
    (h : LiveInvar pcall0 codec st) : LiveInvar pcall0 codec st' := by
  unfold LiveInvar issuers at *
  rw [h1, h2, h3]
  exact h

theorem liveInvar_nonlocal {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : ¬ (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False))
    (h3 : LiveInvar pcall0 codec st) :
    LiveInvar pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g =>
    have hg := child_step_global wf pcall0 cparams crypto codec st
        ⟨.global g, ab⟩ qy trivial
    obtain ⟨hn, -, -, hc, -, hv, -⟩ := hg
    exact liveInvar_congr pcall0 codec st _ hn (hv) hc h3
  | local_ d ctx l =>
    have hb := byzantine_local wf pcall0 cparams crypto codec st
        ⟨.local_ d ctx l, ab⟩ qy h1
    obtain ⟨hv, hc, -, hn⟩ := hb
    exact liveInvar_congr pcall0 codec st _ hn hv hc h3

theorem offered_unseals {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (ctx : ReplicatedLogServiceAPI.Context) (hctx : CtxOk st ctx)
    (mpcall : AbstractCoreReq.PrivateCall) (cc : CoreReqAPI.Context)
    (hinc : ∀ x, cc.incoming () = some x → ctx.incoming () = some x)
    (hrr : cc.readRequest = ctx.readRequest)
    (cevt : Event) (c : CoreAPI.Candidate)
    (hoc : AbstractCoreReq.offered mpcall cc cevt = some c)
    (hok : c.ok () = true) :
    ctx.checkRequest c.proof () = some c.val ∧
      ClientValueCodec.keyOf (ClientValueCodec.decode c.val) = c.key := by
  obtain ⟨-, -, hrv, -, hing, -⟩ := hctx
  unfold AbstractCoreReq.offered at hoc
  cases cevt with
  | interrupt => exact hing c (hinc c hoc) hok
  | message msg sigs =>
    simp only at hoc
    cases hp : mpcall.relay msg with
    | none => rw [hp] at hoc; cases hoc
    | some p =>
      rw [hp, hrr] at hoc
      obtain ⟨hp1, hp2, hp3⟩ := hrv p c hoc
      rw [hp1]
      exact ⟨hp3.mp hok, hp2⟩
  | timeout _ => cases hoc

theorem offered_unseals_m {P1 P2 P4 P2' : Type} (st : State P1 P2 P4)
    (ctx : ReplicatedLogServiceAPI.Context) (hctx : CtxOk st ctx)
    (mpcall : AbstractCore.PrivateCall P2') (cc : CoreAPI.Context)
    (hinc : cc.incoming = ctx.incoming) (hrr : cc.readRequest = ctx.readRequest)
    (cevt : Event) (c : CoreAPI.Candidate)
    (hoc : AbstractCore.offered mpcall cc cevt = some c)
    (hok : c.ok () = true) :
    ctx.checkRequest c.proof () = some c.val ∧
      ClientValueCodec.keyOf (ClientValueCodec.decode c.val) = c.key := by
  obtain ⟨-, -, hrv, -, hing, -⟩ := hctx
  unfold AbstractCore.offered at hoc
  cases cevt with
  | interrupt => rw [hinc] at hoc; exact hing c hoc hok
  | message msg sigs =>
    simp only at hoc
    cases hp : mpcall.relay msg with
    | none => rw [hp] at hoc; cases hoc
    | some p =>
      rw [hp, hrr] at hoc
      obtain ⟨hp1, hp2, hp3⟩ := hrv p c hoc
      rw [hp1]
      exact ⟨hp3.mp hok, hp2⟩
  | timeout _ => cases hoc

theorem cr_incoming_sub {M Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M)) (d : NodeID)
    (ctx : ReplicatedLogServiceAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (q : Query) (x : CoreReqAPI.Candidate)
    (hx : (ReplicatedLogServiceImplementation.contextJ wf codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q ctx).first.second.second.incoming ()
        = some x) : ctx.incoming () = some x := by
  cases l with
  | interrupt => exact hx
  | timeout t => exact hx
  | message c sr msg ps =>
    simp only [ReplicatedLogServiceImplementation.contextJ, EnumeratedNetwork.transitionEvent] at hx
    generalize ReplicatedLogServiceImplementation.coreEvent codec _ = e at hx
    cases e with
    | message m s => rw [CoreView.ctxFn_cr_incoming] at hx; exact absurd hx (by simp)
    | interrupt => exact hx
    | timeout t => exact hx

theorem mc_held_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : LiveInvar pcall0 codec st) :
    match tr.base with
    | .local_ id ctx _ =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let mn := st.nodes[id]!.get!.first.second.second
      st'.nodes.length = st.nodes.length ∧
      (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
          st.nodes[i]!.isSome) ∧
      (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true ∧ i ≠ id →
        st'.nodes[i]!.get!.first.second.second.held =
          st.nodes[i]!.get!.first.second.second.held) ∧
      (∀ k, k ∈ st'.nodes[id]!.get!.first.second.second.held →
        (k ∈ mn.held ∧ st'.nodes[id]!.get!.first.second.second.held.get! k =
            mn.held.get! k) ∨
        (∃ (cc : CoreReqAPI.Context) (cevt : Event) (c : CoreAPI.Candidate),
          ((∀ x, cc.incoming () = some x → ctx.incoming () = some x) ∧
            cc.readRequest = ctx.readRequest) ∧
          AbstractCoreReq.offered (cpc pcall0 codec) cc cevt = some c ∧ c.ok () = true ∧
          k = c.key ∧
          st'.nodes[id]!.get!.first.second.second.held.get! k = (c.val, c.proof) ∧
          c.key.1 < issuers st ∧
          wf (ClientValueCodec.decode c.val).pay = true))
    | .global _ => True := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  obtain ⟨hlen, hsome, -, -, hMo⟩ := stepViewsL_at wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ (some q) h1 h2
  have hcr := stepViewsL_cr wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩ q h1
  simp only at hcr
  obtain ⟨hA, -⟩ := liveInvar_at pcall0 codec st d h3 h1
  have hwf := (cCtx_shape3 wf crypto codec
    (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce) q
    trivial).2.2.2.2.2.2.2.1
  set CC := (ReplicatedLogServiceImplementation.contextJ wf codec
    (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) q ctx).first.second.second
    with hCC
  obtain ⟨l2, hT⟩ : ∃ l2, crTr wf crypto codec
      (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce) q =
      ⟨.local_ d CC l2, ab.first.second.second⟩ := ⟨_, tr2Of_eq _ _ _ _ _⟩
  rw [hT] at hcr
  have hLH := LeafStep.cr_live_held (cpc pcall0 codec) crypto
    (AbstractProtocol2Sum.codec2 (coreCodec codec)) (crSt st) d CC l2 ab.first.second.second
    st.nodes[d]!.get!.first.second.second hA
  rw [← hcr] at hLH
  refine ⟨hlen, hsome, fun i hi => ?_, fun k hk => ?_⟩
  · rw [hMo i ⟨hi.1, hi.2.2, hi.2.1⟩]
  · rcases hLH k hk with h | ⟨c, hoc, hok, hkc, hg, hsz, hw⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, _, c, ⟨fun x hx => cr_incoming_sub wf crypto codec d ctx l q x hx,
        rfl⟩, hoc, hok, hkc, hg, hsz, hwf ▸ hw⟩

theorem held_wf_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : LiveInvar pcall0 codec st)
    (h4 : HeldWfInvar wf st)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    HeldWfInvar wf (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hS := mc_held_step wf pcall0 cparams crypto codec st tr qy h1 h2 h3
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  simp only at hS h1
  obtain ⟨hlen, hsome, hoth, hk⟩ := hS
  intro h hh
  rw [hlen] at hh
  have hh0 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true :=
    ⟨hh.1, by rw [← hsome h hh.1]; exact hh.2⟩
  have hw := h4 h hh0
  intro k hkm
  unfold HeldWfAt at hw
  rw [issuers_next' wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩ qy h1
    h2]
  by_cases hd : h = d
  · subst hd
    rcases hk k hkm with ⟨hm, he⟩ | ⟨_, _, c, -, -, -, rfl, he, hsz, hwf⟩
    · rw [he]; exact hw k hm
    · rw [he]; exact ⟨hsz, hwf⟩
  · have e := hoth h ⟨hh0.1, hh0.2, hd⟩
    rw [e] at hkm ⊢
    exact hw k hkm

theorem held_wf_nonlocal {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : ¬ (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False))
    (h3 : HeldWfInvar wf st) :
    HeldWfInvar wf (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hn :
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes = st.nodes ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).extra.first.second =
        st.extra.first.second := by
    obtain ⟨base, ab⟩ := tr
    cases base with
    | global g =>
      have h := child_step_global wf pcall0 cparams crypto codec st
          ⟨.global g, ab⟩ qy trivial
      exact ⟨h.1, h.2.2.2.1⟩
    | local_ d ctx l =>
      have h := byzantine_local wf pcall0 cparams crypto codec st
          ⟨.local_ d ctx l, ab⟩ qy h1
      exact ⟨h.2.2.2, h.2.1⟩
  unfold HeldWfInvar HeldWfAt issuers at *
  rw [hn.1, hn.2]
  exact h3

theorem heldSub_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    (h4 : LiveInvar pcall0 codec st)
    (h5 : HeldSubInvar st)
    (hctx : CtxOk st (stepCtx (M := M) tr))
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    HeldSubInvar (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hMH := mc_held_step wf pcall0 cparams crypto codec st tr qy h1 h2 h4
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  have hctx' : CtxOk st ctx := hctx
  obtain ⟨hlen, hsome, hheld, hdk⟩ := hMH
  intro h hh
  rw [hlen] at hh
  have hhs : st.nodes[h]!.isSome = true := by rw [← hsome h hh.1]; exact hh.2
  have hold := h5 h ⟨hh.1, hhs⟩
  intro k hk
  by_cases hd : h = d
  · subst hd
    rcases hdk k hk with ⟨hkm, he⟩ | hr
    · obtain ⟨hk1, hk3⟩ := hold k hkm
      exact ⟨by rw [he]; exact hk1, by rw [he]; exact hk3⟩
    · obtain ⟨cc, cevt, c, ⟨hinc, hrr⟩, hoc, hok, hke, hv, -, -⟩ := hr
      obtain ⟨hu1, hu2⟩ := offered_unseals st ctx hctx' _ cc hinc hrr cevt c
        hoc hok
      have hb := (hctx'.2.2.2.2.2 _ _ hu1).2
      exact ⟨by rw [hv, hke]; exact hu2, by rw [hv]; exact hb⟩
  · rw [hheld h ⟨hh.1, hhs, hd⟩] at hk ⊢
    exact hold k hk

theorem heldSub_nonlocal {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : ¬ (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False))
    (h3 : HeldSubInvar st) :
    HeldSubInvar (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hn :
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes = st.nodes := by
    obtain ⟨base, ab⟩ := tr
    cases base with
    | global g =>
      exact (child_step_global wf pcall0 cparams crypto codec st
          ⟨.global g, ab⟩ qy trivial).1
    | local_ d ctx l =>
      exact (byzantine_local wf pcall0 cparams crypto codec st
          ⟨.local_ d ctx l, ab⟩ qy h1).2.2.2
  unfold HeldSubInvar HeldSubAt at *
  rw [hn]
  exact h3

theorem execute_exec (wf : Runtime.Message → Bool) (size : Nat)
    (id : NodeID) (xn : ExecutionLedger.Ledger) (budget : Nat) (stop : SeqNum) :
    (ExecutionLedger.execute wf size xn budget stop).1.exec ≥ xn.exec ∧
    (budget > 0 ∧ xn.exec ∈ xn.log ∧ xn.exec < stop →
      (ExecutionLedger.execute wf size xn budget stop).1.exec > xn.exec) := by
  induction budget generalizing xn with
  | zero =>
    rw [ExecutionLedger.execute]
    simp
  | succ b ih =>
    rw [ExecutionLedger.execute]
    by_cases hx : xn.exec ∈ xn.log ∧ ¬ xn.exec ≥ stop
    · have hc :
          ¬ (b + 1 = 0 ∨ xn.exec ∉ xn.log ∨ xn.exec ≥ stop) := by simp [hx]
      rw [dite_eq_right_of_eq_false (eq_false hc)]
      have h1 := executeOne_shape wf size xn hx.1
      generalize ExecutionLedger.executeOne wf size xn = e at h1
      obtain ⟨xn1, cs1, ks1⟩ := e
      have h2 := (ih xn1).1
      simp only [Nat.add_sub_cancel] at h2 ⊢
      generalize ExecutionLedger.execute wf size xn1 b stop = e2 at h2
      obtain ⟨xn2, cs2, ks2⟩ := e2
      simp only at h1 h2 ⊢
      have : xn2.exec > xn.exec := by
        unfold SeqNum at *
        omega
      exact ⟨le_of_lt this, fun _ => this⟩
    · have hc : b + 1 = 0 ∨ xn.exec ∉ xn.log ∨ xn.exec ≥ stop := by
        by_cases h : xn.exec ∈ xn.log <;> simp_all
      rw [dite_eq_left_of_eq_true (eq_true hc)]
      simp only [ge_iff_le, le_refl, gt_iff_lt, true_and]
      intro h
      exact absurd ⟨h.2.1, Nat.not_le.mpr h.2.2⟩ hx

theorem execute_idle (wf : Runtime.Message → Bool) (size : Nat)
    (id : NodeID) (xn : ExecutionLedger.Ledger) (budget : Nat)
    (stop : SeqNum) (h : xn.exec ∉ xn.log) :
    ExecutionLedger.execute wf size xn budget stop = (xn, [], []) := by
  rw [ExecutionLedger.execute]
  exact dite_eq_left_of_eq_true (eq_true (Or.inr (Or.inl h)))

theorem live_query_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (hv : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    qy.isSome = true ∧
    (match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False) := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  have hs := hv.1.mp h1
  cases qy with
  | none => simp at hs
  | some q => exact ⟨rfl, hv.2 q rfl⟩

theorem live_nodes_frame {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g =>
    have hn := (child_step_global wf pcall0 cparams crypto codec st
        ⟨.global g, ab⟩ qy trivial).1
    intro st'
    exact ⟨by rw [hn], fun i _ => by rw [hn]⟩
  | local_ d ctx l =>
    have hc := child_step_frame wf pcall0 cparams crypto codec st
        ⟨.local_ d ctx l, ab⟩ qy trivial
    exact ⟨hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1⟩

theorem live_step_keeps (wf : Runtime.Message → Bool) (size : Nat)
    (period : SeqNum) (xn : ExecutionLedger.Ledger)
    (d : ExecutionLedger.Decision) (run : Bool) :
    let l0 := (ExecutionLedger.step wf size period xn d run).1
    (∀ m, m ∈ xn.log → m ∈ l0.log ∧ l0.log.get! m = xn.log.get! m) ∧
    l0.low = xn.low ∧ l0.exec ≥ xn.exec ∧
    (∀ m, HasSlot xn m → HasSlot l0 m) := by
  intro l0
  have hrec : (∀ m, m ∈ xn.log → m ∈ (ExecutionLedger.record xn d).log ∧
      (ExecutionLedger.record xn d).log.get! m = xn.log.get! m) ∧
      (ExecutionLedger.record xn d).low = xn.low ∧
      (ExecutionLedger.record xn d).exec = xn.exec := by
    unfold ExecutionLedger.record
    split
    next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
          Bool.not_true] at hc
      refine ⟨fun m hm => ⟨?_, ?_⟩, rfl, rfl⟩
      · simp [Dafny.Map.mem_insert, hm]
      · have hne : m ≠ d.get!.1 := by
          intro he; subst he
          rw [Dafny.Map.mem_iff_contains] at hm
          rw [hm] at hc; exact Bool.noConfusion hc.2
        simp [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hne]
    · exact ⟨fun m hm => ⟨hm, rfl⟩, rfl, rfl⟩
  have hl0 : (∀ m, m ∈ xn.log → m ∈ l0.log ∧ l0.log.get! m = xn.log.get! m) ∧
      l0.low = xn.low ∧ l0.exec ≥ xn.exec := by
    simp only [l0, ExecutionLedger.step]
    cases run with
    | false => exact ⟨hrec.1, hrec.2.1, le_of_eq hrec.2.2.symm⟩
    | true =>
      simp only [↓reduceIte, ExecutionLedger.run]
      obtain ⟨e1, -, e3⟩ :=
        execute_shape wf size 0 (ExecutionLedger.record xn d)
        (ExecutionLedger.record xn d).log.size
        (ExecutionLedger.boundary (ExecutionLedger.record xn d).exec period
          (ExecutionLedger.record xn d).log.size)
      have e4 := (execute_exec wf size 0 (ExecutionLedger.record xn d)
        (ExecutionLedger.record xn d).log.size
        (ExecutionLedger.boundary (ExecutionLedger.record xn d).exec period
          (ExecutionLedger.record xn d).log.size)).1
      refine ⟨fun m hm => ?_, by rw [e3, hrec.2.1], ?_⟩
      · rw [e1]; exact hrec.1 m hm
      · rw [← hrec.2.2]; exact e4
  refine ⟨hl0.1, hl0.2.1, hl0.2.2, fun m hm => ?_⟩
  rcases hm with hm | hm
  · exact Or.inl (hl0.1 m hm).1
  · right; rw [hl0.2.1]; exact hm

theorem x_logs_grow {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ h : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      (∀ m, m ∈ st.nodes[h]!.get!.first.second.first.ledger.log ∧
        m ≥ st'.nodes[h]!.get!.first.second.first.ledger.low →
        m ∈ st'.nodes[h]!.get!.first.second.first.ledger.log ∧
        st'.nodes[h]!.get!.first.second.first.ledger.log.get! m =
          st.nodes[h]!.get!.first.second.first.ledger.log.get! m) ∧
      (∀ m, HasSlot st.nodes[h]!.get!.first.second.first.ledger m →
          HasSlot st'.nodes[h]!.get!.first.second.first.ledger m) ∧
      st'.nodes[h]!.get!.first.second.first.ledger.exec ≥
        st.nodes[h]!.get!.first.second.first.ledger.exec ∧
      st'.nodes[h]!.get!.first.second.first.ledger.low ≥
        st.nodes[h]!.get!.first.second.first.ledger.low) := by
  have hF := live_nodes_frame wf pcall0 cparams crypto codec st tr qy
  refine ⟨hF.1, hF.2, ?_⟩
  have hsame : ∀ L : ExecutionLedger.Ledger,
      (∀ m, m ∈ L.log ∧ m ≥ L.low → m ∈ L.log ∧ L.log.get! m = L.log.get! m) ∧
      (∀ m, HasSlot L m → HasSlot L m) ∧ L.exec ≥ L.exec ∧ L.low ≥ L.low :=
    fun L => ⟨fun m hm => ⟨hm.1, rfl⟩, fun m hm => hm, le_refl _, le_refl _⟩
  by_cases hd : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
                             st.nodes[dest]!.isSome = true
      | .global _ => False)
  · obtain ⟨hqs, hq3⟩ :=
        live_query_at wf pcall0 cparams crypto codec st tr qy h2 hd
    have hx := xc_local (hcore := hcore) wf pcall0 cparams crypto codec st tr qy hd hqs
    obtain ⟨base, ab⟩ := tr
    cases base with
    | global g => exact hd.elim
    | local_ d ctx l =>
    cases qy with
    | none => simp at hqs
    | some q =>
    obtain ⟨-, hn⟩ := hx
    intro h hh
    obtain ⟨-, hl⟩ := hn h hh
    rw [hl]
    split_ifs
    · simp only [stepLedger]
      have hK := live_step_keeps wf (issuers st) (period st)
        st.nodes[d]!.get!.first.second.first.ledger
        (decision codec
            (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d ctx l))
            q ctx.checkRequest)
        (match EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ d ctx l) with
          | .message _ _ => true | _ => false)
      dsimp only at hK
      obtain ⟨k1, k2, k3, k4⟩ := hK
      have hG := ledgerAfter_grows (lpc pcall0 codec)
        st.extra.first.second.first.priv
        (stepLedger0 wf codec st d
            (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d ctx l))
            q ctx.checkRequest)
        (stepStable codec
            (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d ctx l))
            q ctx.checkRequest)
      obtain ⟨g1, g2, -, g4, -, g6, -⟩ := hG
      rename_i hc
      obtain ⟨rfl, -⟩ := hc
      refine ⟨fun m hm => ?_, fun m hm => g6 m (k4 m hm), le_trans k3 g1,
          (le_of_eq k2.symm).trans g2⟩
      obtain ⟨a, b⟩ := k1 m hm.1
      obtain ⟨c, e⟩ := g4 m ⟨a, hm.2⟩
      exact ⟨c, e.trans b⟩
    · exact hsame _
  · have hn : (nextState wf pcall0 cparams crypto codec st tr qy).nodes =
        st.nodes := by
      obtain ⟨base, ab⟩ := tr
      cases base with
      | global g =>
        exact (child_step_global wf pcall0 cparams crypto codec st
            ⟨.global g, ab⟩ qy trivial).1
      | local_ d ctx l =>
        exact (byzantine_local wf pcall0 cparams crypto codec st
            ⟨.local_ d ctx l, ab⟩ qy hd).2.2.2
    intro h _
    rw [hn]
    exact hsame _

theorem src_results_kept {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (h1 : at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true)
    (h2 : ¬ SrcMoves wf pcall0 cparams crypto codec st tr qy src at_) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧ st'.nodes[at_]!.isSome = true ∧
    ExecutionLedger.expected st'.nodes[at_]!.get!.first.second.first.ledger src =
      ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src := by
  have hF := live_nodes_frame wf pcall0 cparams crypto codec st tr qy
  have hs :
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[at_]!.isSome =
      true := by rw [hF.2 at_ h1.1]; exact h1.2
  refine ⟨hF.1, hs, ?_⟩
  by_contra hne
  exact h2 ⟨h1.1, h1.2, by rw [hF.1]; exact h1.1, hs, hne⟩

theorem exec_below_ready {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID) (n : SeqNum) (h1 : NodesOk wf st)
    (h2 : at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true)
    (h3 : ReadyAt wf st src at_ n) :
    st.nodes[at_]!.get!.first.second.first.ledger.exec ≤ n := by
  by_contra hc
  have hlt : n + 1 ≤ st.nodes[at_]!.get!.first.second.first.ledger.exec := by
    unfold SeqNum at *; omega
  obtain ⟨-, hmem, happ⟩ := h3
  obtain ⟨hok, -⟩ := h1 at_ h2
  obtain ⟨-, -, -, -, -, -, hexp⟩ := hok
  have hstep := fold_step wf st.extra.first.first.log (issuers st) n
  rw [live_if_pos hmem] at hstep
  obtain ⟨hs1, -, -, hgrow⟩ := appliesKey_grows _ _ _ _ _ _ happ
  rw [← hstep] at hgrow
  have hmono :=
      (fold_monotone wf st.extra.first.first.log (issuers st) (n + 1) _
      hlt).2.2 src hs1
  have he := hexp src hs1
  have hh := le_trans hgrow hmono.1
  rw [← he] at hh
  exact absurd hh (Nat.not_succ_le_self _)

theorem ready_kept_pure {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st st' : State P1 P2 P4) (src at_ : NodeID) (n : SeqNum) (h1 : NodesOk wf st)
    (h2 : at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true)
    (h3 : st'.nodes.length = st.nodes.length ∧
      ∀ i : Nat, i < st.nodes.length →
        st'.nodes[i]!.isSome = st.nodes[i]!.isSome)
    (h4 : ∀ h : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      ∀ m, HasSlot st.nodes[h]!.get!.first.second.first.ledger m →
        HasSlot st'.nodes[h]!.get!.first.second.first.ledger m)
    (h5 : LogExtends st.extra.first.first.log st'.extra.first.first.log)
    (h6 : ExecutionLedger.expected st'.nodes[at_]!.get!.first.second.first.ledger
      src =
      ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src)
    (h7 : ReadyAt wf st src at_ n) (h8 : issuers st' = issuers st) :
    ReadyAt wf st' src at_ n := by
  obtain ⟨hrec, hmem, happ⟩ := h7
  have hin : ∀ m : SeqNum, m ≤ n →
      RecordedSomewhere st' m ∧ Dafny.IMap.Mem st.extra.first.first.log m := by
    intro m hm
    obtain ⟨h, hh, hhs, hml⟩ := hrec m hm
    obtain ⟨hok, -⟩ := h1 h ⟨hh, hhs⟩
    refine
        ⟨⟨h, by rw [h3.1]; exact hh, by
                 rw [h3.2 h hh]; exact hhs, h4 h ⟨hh, hhs⟩ m hml⟩, ?_⟩
    rcases hml with hml | hml
    · exact (hok.2.1 m hml).1
    · exact hok.2.2.2.2.2.1 m (Nat.lt_of_lt_of_le hml hok.2.2.2.1)
  have hagree :
      LogsAgreeBelow st.extra.first.first.log st'.extra.first.first.log n := by
    intro m hm
    have hm0 := (hin m (le_of_lt hm)).2
    exact ⟨⟨fun _ => (h5 m hm0).1, fun _ => hm0⟩, fun _ => (h5 m hm0).2.symm⟩
  have hfold := fold_agree wf st.extra.first.first.log st'.extra.first.first.log
      (issuers st) n hagree
  have hv := (h5 n hmem).2
  refine ⟨fun m hm => (hin m hm).1, (h5 n hmem).1, ?_⟩
  rw [h8, ← hfold, hv, h6]
  exact happ

theorem fair_cr_m {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (t : AbstractCoreReq.Task)
    (h : FairV wf pcall0 cparams crypto codec (.extraF (.view (.client (.view t)))) st tr qy) :
    CoreView.CRFairM (mpc pcall0 codec) crypto t (mSt st)
      (mTr wf pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨hTJ, hT3a, -, -⟩ := trCore_eq wf crypto codec st tr qy hqv
  have h' := CoreView.crFairM_of pcall0.first.second crypto (coreCodec codec) (coreSt st)
    ⟨(mTrJ wf crypto codec st tr qy).base, (pairTr codec st (rtrJ wf crypto codec tr qy)).abs⟩
    (qy.map (·.first.second)) (qv_core wf pcall0 crypto codec st tr qy hqv) t
    (by simp only [pairTr] at hTJ ⊢; rw [← hTJ]; exact h)
  simp only [pairTr] at hT3a h'
  rw [← mTrJ_eq wf pcall0 cparams crypto codec st tr qy, ← astOf_coreSt (coreCodec codec) st]
  have e3 := hT3a
  generalize mTrJ (P1 := P1) (P2 := P2) (P4 := P4) wf crypto codec st tr qy = T3 at e3 h' ⊢
  obtain ⟨b3, a3⟩ := T3
  simp only at e3
  subst e3
  exact h'

theorem fair_lm_m {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy)
    (t : AbstractLogManager.Task)
    (h : FairV wf pcall0 cparams crypto codec (.extraF (.view (.client (.client t)))) st tr qy) :
    CoreView.LMFairM (mpc pcall0 codec) crypto (coreCodec codec) t (mSt st)
      (mTr wf pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨hinvC, hqv⟩ := hcore
  obtain ⟨hTJ, hT3a, -, -⟩ := trCore_eq wf crypto codec st tr qy hqv
  have h' := CoreView.lmFairM_of pcall0.first.second crypto (coreCodec codec) (coreSt st)
    ⟨(mTrJ wf crypto codec st tr qy).base, (pairTr codec st (rtrJ wf crypto codec tr qy)).abs⟩
    (qy.map (·.first.second)) hinvC (qv_core wf pcall0 crypto codec st tr qy hqv) t
    (by simp only [pairTr] at hTJ ⊢; rw [← hTJ]; exact h)
  simp only [pairTr] at hT3a h'
  rw [← mTrJ_eq wf pcall0 cparams crypto codec st tr qy, ← astOf_coreSt (coreCodec codec) st]
  have e3 := hT3a
  generalize mTrJ (P1 := P1) (P2 := P2) (P4 := P4) wf crypto codec st tr qy = T3 at e3 h' ⊢
  obtain ⟨b3, a3⟩ := T3
  simp only at e3
  subst e3
  exact h'

theorem mTr_shape {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    let mtr := mTr wf pcall0 cparams crypto codec st tr qy
    ((match mtr.base with | .local_ _ _ _ => True | .global _ => False) ↔
      (match tr.base with | .local_ _ _ _ => True | .global _ => False)) ∧
    (match tr.base, mtr.base with
     | .local_ dest _ _, .local_ mdest _ _ => mdest = dest
     | _, _ => True) ∧
    (match mtr.base with
     | .local_ _ _ (.message _ _ _ _) =>
       match tr.base with
       | .local_ _ _ (.message _ _ msg _) =>
         IsMCMsg codec msg ∧
         EnumeratedNetwork.transitionEvent crypto mtr.base =
             EnumeratedNetwork.transitionEvent crypto tr.base
       | _ => False
     | _ => True) := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact ⟨Iff.rfl, trivial, trivial⟩
  | local_ d ctx l =>
    intro mtr
    simp only [mtr, mTr]
    refine ⟨trivial, trivial, ?_⟩
    cases l with
    | message cr sr msg ps =>
      by_cases hmc : IsMCMsg codec msg
      · rw [coreLabel_keep codec cr sr msg ps hmc]; exact ⟨hmc, rfl⟩
      · rw [coreLabel_drop codec cr sr msg ps hmc]; trivial
    | interrupt => simp only [coreLabel_interrupt]
    | timeout t => simp only [coreLabel_timeout]

theorem mTr_timeout_is {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true) :
    let mtr := mTr wf pcall0 cparams crypto codec st tr qy
    (match mtr.base with | .local_ _ _ _ => True | .global _ => False) ∧
    ((match mtr.base with | .local_ _ _ (.timeout _) => True | _ => False) ↔
      (match tr.base with | .local_ _ _ (.timeout _) => True | _ => False)) :=
        by
  obtain ⟨hd, h2⟩ := h1
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact hd.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  have hl :=
    child_labels wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
    (some q) trivial hd rfl
  obtain ⟨-, hmtr, -⟩ := hl
  dsimp only
  rw [hmtr]
  refine ⟨trivial, ?_⟩
  cases l with
  | timeout t => simp [coreLabel_timeout]
  | interrupt => simp [coreLabel_interrupt]
  | message c s msg ps => rcases coreLabel_message codec c s msg ps with h | h <;> simp [h]

theorem coreCodec_is {M : Type} (codec : Codec.Bytes (Message M))
    (m : Runtime.Message) : (coreCodec codec).dec m =
      (if IsMCMsg codec m then
        (match codec.dec m with
         | some (.view (.client c)) => some c
         | _ => none)
      else none) := by
  rw [coreCodec_dec]
  unfold IsMCMsg
  cases codec.dec m with
  | none => simp
  | some u => rcases u with (y | y) | y <;> simp

theorem live_run_past (wf : Runtime.Message → Bool) (size : Nat)
    (period : SeqNum) (x0 : ExecutionLedger.Ledger) (h : x0.exec ∈ x0.log) :
    (ExecutionLedger.run wf size period x0).1.exec > x0.exec := by
  unfold ExecutionLedger.run
  have hb := LeafStep.boundary_above x0.exec period x0.log.size
  have hs : x0.log.size > 0 := by
    rw [Dafny.Map.size_eq_card_keys]
    exact Finset.card_pos.mpr ⟨_, (Dafny.Map.mem_keys _ _).mpr h⟩
  exact (execute_exec wf size 0 x0 x0.log.size _).2 ⟨hs, h, hb⟩

theorem step_frame_aux {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let cvx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    (st.stable = true → st'.stable = true) ∧
    st'.delay = st.delay ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (if (match tr.base with | .global .tick => True | _ => False) ∧
        cvx.Tickp st then
      st'.time = st.time + 1
    else st'.time = st.time) := by
  have hF := live_nodes_frame wf pcall0 cparams crypto codec st tr qy
  intro st' cvx
  obtain ⟨base, ab⟩ := tr
  cases base with
  | local_ d ctx l =>
    have hc := child_step_frame wf pcall0 cparams crypto codec st
        ⟨.local_ d ctx l, ab⟩ qy trivial
    obtain ⟨hs, ht, hd, -⟩ := hc
    refine ⟨fun h => by rw [hs]; exact h, hd, hF.1, hF.2, ?_⟩
    rw [live_if_neg (fun h => h.1)]
    exact ht
  | global g =>
    refine ⟨?_, ?_, hF.1, hF.2, ?_⟩ <;> clear hF <;> cases g <;>
      simp only [st', cvx, nextState, ProofBuilder.next, rTr,
        ProofBuilder.restrictTransition] <;>
      split_ifs <;> simp_all
theorem live_nextClocks_grow {P2 Nonce : Type}
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce) (id : NodeID)
    (h : id ∈ mst.extra.clocks) : id ∈ AbstractCore.nextClocks mst mtr ∧
    mst.extra.clocks.get! id ≤
      (AbstractCore.nextClocks mst mtr).get! id := by
  unfold AbstractCore.nextClocks
  split
  next dest _ ltime _ =>
    split_ifs with hc
    · by_cases he : id = dest
      · subst he
        refine ⟨by simp [Dafny.Map.mem_insert], ?_⟩
        rcases hc.2 with hn | ⟨hm, hlt⟩
        · exact absurd h hn
        · simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some]
          rw [Dafny.Map.get_eq_get? _ _ hm, Option.get!_some]
          exact le_of_lt hlt
      · refine ⟨by simp [Dafny.Map.mem_insert, h], ?_⟩
        simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _
            _ _ he, le_refl]
    · exact ⟨h, le_refl _⟩
  · exact ⟨h, le_refl _⟩

theorem cr_nextClocks_grow {Nonce : Type} (S : AbstractCoreReq.State)
    (T : AbstractCoreReq.Transition Nonce) (id : NodeID)
    (h : id ∈ S.extra.clocks) : id ∈ AbstractCoreReq.nextClocks S T ∧
    S.extra.clocks.get! id ≤ (AbstractCoreReq.nextClocks S T).get! id := by
  unfold AbstractCoreReq.nextClocks
  split
  next dest _ ltime _ =>
    split_ifs with hc
    · by_cases he : id = dest
      · subst he
        refine ⟨by simp [Dafny.Map.mem_insert], ?_⟩
        rcases hc.2 with hn | ⟨hm, hlt⟩
        · exact absurd h hn
        · simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some]
          rw [Dafny.Map.get_eq_get? _ _ hm, Option.get!_some]
          exact le_of_lt hlt
      · refine ⟨by simp [Dafny.Map.mem_insert, h], ?_⟩
        simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _
            _ _ he, le_refl]
    · exact ⟨h, le_refl _⟩
  · exact ⟨h, le_refl _⟩

theorem clocks_grow_aux {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    ∀ id, id ∈ st.extra.first.second.second.clocks →
      id ∈ st'.extra.first.second.second.clocks ∧
        st.extra.first.second.second.clocks.get! id ≤
        st'.extra.first.second.second.clocks.get! id
    := by
  intro st' id hid
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g =>
    have hc :=
      (child_step_global wf pcall0 cparams crypto codec st ⟨.global g, ab⟩ qy
      trivial).2.2.2.1
    have hc' : st'.extra.first.second = st.extra.first.second := hc
    rw [hc']
    exact ⟨hid, le_refl _⟩
  | local_ d ctx l =>
    obtain ⟨S1, T1, S2, T2, e1, e2, -, -, -, -, hx⟩ :=
      core_extra_step wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩ qy d ctx l rfl
    have hc' : st'.extra.first.second.second = AbstractCoreReq.nextBase
        (pcall0.first.second.second (AbstractProtocol2Sum.codec2 (coreCodec codec))) crypto
        (AbstractProtocol2Sum.codec2 (coreCodec codec)) S2 T2 := by
      show (nextState wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩ qy).extra.first.second.second = _
      rw [hx]
    rw [hc']
    rw [← e2] at hid ⊢
    rcases cr_nextBase_clocks _ crypto _ S2 T2 with h | h <;> rw [h]
    · exact ⟨hid, le_refl _⟩
    · exact cr_nextClocks_grow S2 T2 id hid
theorem clocksFresh_kept_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (h1 : st.stable = true)
    (h2 : ClocksFresh st ∨
        (match tr.base with | .global .tick => True | _ => False)) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let cvx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    (ClocksFresh st ∨ cvx.Tickp st) → ClocksFresh st' := by
  intro st' cvx hcase
  have hSF := step_frame_aux wf pcall0 cparams crypto codec st tr qy
  obtain ⟨-, hdl, hlen, hsome, htime⟩ := hSF
  have hCG := clocks_grow_aux wf pcall0 cparams crypto codec st tr qy
  intro id hid
  have hid0 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true :=
    ⟨by rw [← hlen]; exact hid.1, by
         rw [← hsome id (by rw [← hlen]; exact hid.1)]; exact hid.2⟩
  split_ifs at htime with ht
  ·
    have htp : AbstractCore.TickOk (mSt st) := tick_mSt (coreCodec codec) st ht.2.1.2
    obtain ⟨hl, hs, -⟩ := nodes_honest_m st
    have hc := (AbstractCore.clocksOk_iff _).1 (htp h1).1 id
      ⟨by rw [hl.2.1]; exact hid0.1, by rw [(hs id hid0.1).2.1]; exact hid0.2⟩
    obtain ⟨hm, hle⟩ := hc
    obtain ⟨hm', hg⟩ := hCG id hm
    refine ⟨hm', ?_⟩
    have e : (mSt st).extra.clocks.get id hm =
        st.extra.first.second.second.clocks.get! id := by
      have := Dafny.Map.get_eq_get? st.extra.first.second.second.clocks id hm
      unfold Dafny.Map.get!
      rw [this]
      rfl
    rw [e] at hle
    change st.time ≤ st.extra.first.second.second.clocks.get! id + st.delay at hle
    have hg' : st.extra.first.second.second.clocks.get! id ≤
        (nextState wf pcall0 cparams crypto codec st tr
            qy).extra.first.second.second.clocks.get! id := hg
    show (nextState wf pcall0 cparams crypto codec st tr qy).time ≤
      (nextState wf pcall0 cparams crypto codec st tr
        qy).extra.first.second.second.clocks.get! id +
        (nextState wf pcall0 cparams crypto codec st tr qy).delay + 1
    rw [htime, hdl]
    unfold Time at *
    omega
  · have hfr : ClocksFresh st := by
      rcases hcase with h | h
      · exact h
      · rcases h2 with h' | h'
        · exact h'
        · exact absurd ⟨h', h⟩ ht
    obtain ⟨hm, hle⟩ := hfr id hid0
    obtain ⟨hm', hg⟩ := hCG id hm
    refine ⟨hm', ?_⟩
    have hg' : st.extra.first.second.second.clocks.get! id ≤
        (nextState wf pcall0 cparams crypto codec st tr
            qy).extra.first.second.second.clocks.get! id := hg
    show (nextState wf pcall0 cparams crypto codec st tr qy).time ≤
      (nextState wf pcall0 cparams crypto codec st tr
        qy).extra.first.second.second.clocks.get! id +
        (nextState wf pcall0 cparams crypto codec st tr qy).delay + 1
    rw [htime, hdl]
    unfold Time at *
    omega

theorem step_frame_aux_bs {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let cvx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    (st.stable = true → st'.stable = true) ∧
    st'.delay = st.delay ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (if (match tr.base with | .global .tick => True | _ => False) ∧
        cvx.Tickp st then
      st'.time = st.time + 1
    else st'.time = st.time) := by
  intro st' cvx
  rcases hb : tr.base with g | ⟨dest, ctx, l⟩
  · have hst :
        st' = ProofBuilder.next cvx.Tickp (cvx.extra' crypto codec pcall0)
        (cvx.node' crypto codec pcall0) st
        (rTr wf pcall0 cparams crypto codec tr qy) := rfl
    have hr : (rTr wf pcall0 cparams crypto codec tr qy).base = .global g := by
      simp only [rTr, ProofBuilder.restrictTransition, hb]
    cases g <;> by_cases ht : cvx.Tickp st <;>
      simp [hst, ProofBuilder.next, hr, ht]
  · have hc := child_step_frame wf pcall0 cparams crypto codec st tr qy
        (by rw [hb]; trivial)
    obtain ⟨h1, h2, h3, -, -, -, h7, h8, -⟩ := hc
    refine ⟨fun h => h1.trans h, h3, h7, h8, ?_⟩
    simp only [false_and, ↓reduceIte]
    exact h2

theorem step_frame {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let cvx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    (st.stable = true → st'.stable = true) ∧
    st'.delay = st.delay ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (if (match tr.base with | .global .tick => True | _ => False) ∧
        cvx.Tickp st then
      st'.time = st.time + 1
    else st'.time = st.time) :=
  step_frame_aux_bs wf pcall0 cparams crypto codec st tr qy

theorem mc_step_is_aux {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let mtr := mTr wf pcall0 cparams crypto codec st tr qy
    let mst := mSt st
    let mpcall := mpc pcall0 codec
    (mst.extra = mergeX st.extra.first.second ∧ mst.time = st.time ∧
      mst.delay = st.delay ∧ mst.stable = st.stable) ∧
    mst.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length →
      mst.nodes[i]!.isSome = st.nodes[i]!.isSome ∧
      (st.nodes[i]!.isSome = true → mst.nodes[i]!.get! =
          CoreView.mergeNode st.nodes[i]!.get!.first.second)) ∧
    (match tr.base, mtr.base with
     | .local_ dest _ _, .local_ mdest _ _ =>
       mdest = dest ∧
       mergeX st'.extra.first.second = AbstractCore.nextBase
           (mpc pcall0 codec) crypto
           (coreCodec codec) mst mtr ∧
       st'.extra.first.second.first.ckreach = AbstractCore.nextCkreach mpcall
           crypto (coreCodec codec) mst mtr ∧
       st'.extra.first.second.first.fetchreach = AbstractCore.nextFetchreach
           mpcall crypto (coreCodec codec) mst mtr ∧
       st'.extra.first.second.first.decreach = AbstractCore.nextDecreach mpcall
           crypto (coreCodec codec) mst mtr ∧
       st'.extra.first.second.first.stablereach =
         AbstractCore.nextStablereach mpcall crypto
           (coreCodec codec) mst mtr ∧
       st'.extra.first.second.second.clocks = AbstractCore.nextClocks mst mtr ∧
       st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
       CoreView.mergeNode st'.nodes[dest]!.get!.first.second =
         AbstractCore.nextNodeLocal mpcall crypto (coreCodec codec) mst
           mtr (CoreView.mergeNode st.nodes[dest]!.get!.first.second) ∧
       st'.time = st.time ∧ st'.delay = st.delay
     | _, _ => False) := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h1
  | some q =>
  have hv :=
      stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) h1.1 h1.2
  have hc :=
      child_step_local (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) trivial
  have hn := nodes_honest_m st
  intro st' mtr mst mpcall
  obtain ⟨hlen, hsome, hm, hnode, -, -, -⟩ := hv
  obtain ⟨-, ht, hd, -, hext, -, -, -, -⟩ := hc
  have hmd : mst.nodes[d]!.isSome = true := by
    rw [(hn.2.1 d h1.1.1).2.1]; exact h1.1.2
  refine
      ⟨⟨rfl, rfl, rfl, rfl⟩, hn.1.2.1, fun i hi => ⟨(hn.2.1 i hi).2.1, fun hs =>
    (hn.2.2 i ⟨hi, hs⟩).2.1⟩, ?_⟩
  revert hm
  generalize hmb : mtr.base = mb
  intro hm
  cases mb with
  | global g => exact hm.elim
  | local_ md mctx ml =>
  obtain ⟨hdd, -, -⟩ := hm
  have hb :
      AbstractCore.nextBase (mpc pcall0 codec)
      crypto (coreCodec codec) mst mtr =
      { mst.extra with
          priv :=
              if AbstractCore.CheckpointMonotonic mpcall
                mst.extra.priv mtr.abs.priv
            then mtr.abs.priv else mst.extra.priv,
          clocks := AbstractCore.nextClocks mst mtr,
          learn := AbstractCore.nextLearn mpcall crypto
              (coreCodec codec) mst mtr,
          ckreach := AbstractCore.nextCkreach mpcall crypto
              (coreCodec codec) mst mtr,
          fetchreach := AbstractCore.nextFetchreach mpcall crypto
              (coreCodec codec) mst mtr,
          decreach := AbstractCore.nextDecreach mpcall crypto
              (coreCodec codec) mst mtr,
          stablereach := AbstractCore.nextStablereach mpcall crypto
              (coreCodec codec) mst mtr,
          ckcast :=
              AbstractCore.nextCkcast mpcall crypto (coreCodec codec)
              mst mtr } := by
    have hdl : d < (mSt st).nodes.length := by rw [hn.1.2.1]; exact h1.1.1
    simp only [AbstractCore.nextBase, honestNode_iff_guard, hmb, hdd,
      mst, hdl, hmd, and_self, not_true_eq_false, ↓reduceIte]
    rfl
  have hext' := hext.trans hb
  refine ⟨hdd, hext, ?_, ?_, ?_, ?_, ?_, hlen, ?_, hnode, ht, hd⟩
  all_goals try (merge_norm; rw [hext'])
  · rw [hsome d h1.1.1]; exact h1.1.2

theorem mc_others_kept {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h : NodeID)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        (match tr.base with | .local_ dest _ _ => h ≠ dest | .global _ => True))
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok)
        :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧ st'.nodes[h]!.isSome = true ∧
    st'.nodes[h]!.get!.first.second = st.nodes[h]!.get!.first.second ∧
    (h ∈ st'.extra.first.second.second.clocks ↔ h ∈ st.extra.first.second.second.clocks) ∧
    (h ∈ st.extra.first.second.second.clocks → st'.extra.first.second.second.clocks.get! h =
        st.extra.first.second.second.clocks.get! h) ∧
    dueBound st' h = dueBound st h := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h1
  | some q =>
  have hv :=
      stepViewsL_at wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) h1.1 h1.2
  have hs := mc_step_is_aux (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ (some q) h1
  obtain ⟨hlen, hsome, -, -, hoth⟩ := hv
  obtain ⟨⟨hme, -, hmd, -⟩, -, -, hs⟩ := hs
  have hhd : h ≠ d := h2.2.2
  revert hs
  generalize hmb : (mTr wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q)).base = mb
  intro hs
  cases mb with
  | global g => exact hs.elim
  | local_ md mctx ml =>
  obtain ⟨hdd, hext, -, -, -, -, hclk, -⟩ := hs
  intro st'
  have hck : (st'.extra.first.second.second.clocks).get? h =
      st.extra.first.second.second.clocks.get? h := by
    simp only [st', hclk, AbstractCore.nextClocks, hmb]
    cases ml with
    | timeout lt =>
      simp only
      split
      · exact Dafny.Map.get?_insert_of_ne _ _ _ _ (by rw [hdd]; exact hhd)
      · rfl
    | _ => rfl
  have hmem : h ∈ st'.extra.first.second.second.clocks ↔
      h ∈ st.extra.first.second.second.clocks := by
    simp only [Dafny.Map.mem_iff_get?_isSome, hck]
  have hget : st'.extra.first.second.second.clocks.get! h =
      st.extra.first.second.second.clocks.get! h := by simp only [Dafny.Map.get!, hck]
  have hnode : st'.nodes[h]!.get!.first.second =
      st.nodes[h]!.get!.first.second := hoth h ⟨h2.1, hhd, h2.2.1⟩
  have hpar : st'.extra.first.second.second.params = st.extra.first.second.second.params := by
    have h := mc_local wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩ (some q) h1.1 h1.2
    simp only at h
    exact h.1
  have hdel : st'.delay = st.delay :=
      (step_frame wf pcall0 cparams crypto codec st _ (some q)).2.1
  refine
      ⟨hlen, by rw [hsome h h2.1]; exact h2.2.1, hnode, hmem, fun _ => hget, ?_⟩
  simp only [dueBound, dueBoundOf, hnode, hpar, hdel]
  by_cases hm : h ∈ st.extra.first.second.second.clocks
  · simp only [hm, hmem, hget, ↓reduceIte]
  · simp only [hm, hmem, ↓reduceIte]

theorem mc_step_is {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let mtr := mTr wf pcall0 cparams crypto codec st tr qy
    let mst := mSt st
    let mpcall := mpc pcall0 codec
    (mst.extra = mergeX st.extra.first.second ∧ mst.time = st.time ∧
      mst.delay = st.delay ∧ mst.stable = st.stable) ∧
    mst.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length →
      mst.nodes[i]!.isSome = st.nodes[i]!.isSome ∧
      (st.nodes[i]!.isSome = true → mst.nodes[i]!.get! =
          CoreView.mergeNode st.nodes[i]!.get!.first.second)) ∧
    (match tr.base, mtr.base with
     | .local_ dest _ _, .local_ mdest _ _ =>
       mdest = dest ∧
       mergeX st'.extra.first.second = AbstractCore.nextBase
           (mpc pcall0 codec) crypto
           (coreCodec codec) mst mtr ∧
       st'.extra.first.second.first.ckreach = AbstractCore.nextCkreach mpcall
           crypto (coreCodec codec) mst mtr ∧
       st'.extra.first.second.first.fetchreach = AbstractCore.nextFetchreach
           mpcall crypto (coreCodec codec) mst mtr ∧
       st'.extra.first.second.first.decreach = AbstractCore.nextDecreach mpcall
           crypto (coreCodec codec) mst mtr ∧
       st'.extra.first.second.first.stablereach =
         AbstractCore.nextStablereach mpcall crypto
           (coreCodec codec) mst mtr ∧
       st'.extra.first.second.second.clocks = AbstractCore.nextClocks mst mtr ∧
       st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
       CoreView.mergeNode st'.nodes[dest]!.get!.first.second =
         AbstractCore.nextNodeLocal mpcall crypto (coreCodec codec) mst
           mtr (CoreView.mergeNode st.nodes[dest]!.get!.first.second) ∧
       st'.time = st.time ∧ st'.delay = st.delay
     | _, _ => False) :=
  mc_step_is_aux (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1

theorem step_low_grows {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ dest _ _ =>
      st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      st'.nodes[dest]!.get!.first.second.first.ledger.low ≥
          st.nodes[dest]!.get!.first.second.first.ledger.low
    | .global _ => True := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h1
  | some q =>
  have hdv : d < st.nodes.length ∧ st.nodes[d]!.isSome = true := h1.1
  obtain ⟨hlen, hsome, hled, -⟩ :=
    stepViewsX_at (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ d ctx l, ab⟩ (some q) hdv rfl
  refine ⟨hlen, by rw [hsome d hdv.1]; exact hdv.2, ?_⟩
  show (nextState wf pcall0 cparams crypto codec st _
      (some q)).nodes[d]!.get!.first.second.first.ledger.low ≥ _
  rw [hled]
  have h0 := (ledgerAfter_grows (lpc pcall0 codec)
    st.extra.first.second.first.priv
    (stepLedger0 wf codec st d
        (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d ctx l)) q ctx.checkRequest)
    (stepStable codec
        (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d ctx l))
        q ctx.checkRequest)).2.1
  rw [show (stepLedger0 wf codec st d _ q ctx.checkRequest).low = _ from LeafStep.step_low _ _ _ _ _ _]
      at h0
  split <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    stepLedger] <;> first | exact le_refl _ | exact h0

theorem honest_set_count {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    let H := ((Finset.range st.nodes.length).filter
        (fun h => st.nodes[h]!.isSome = true))
    Partition.count (honestPart st.nodes) = H.card := by
  intro H
  have hb : ∀ i, i ∈ H → i < st.nodes.length := by
    intro i hi; simp only [H, Finset.mem_filter, Finset.mem_range]
        at hi; exact hi.1
  rw [← count_set H st.nodes.length hb]
  congr 1
  unfold setPart honestPart Dafny.Seq.gen
  simp only [Dafny.Seq.map_isSome_eq_gen]
  congr 1
  funext i
  simp only [H, Finset.mem_filter, Finset.mem_range, i.isLt, true_and,
    getElem!_pos st.nodes i.val i.isLt]
  cases st.nodes[i.val] <;> simp

theorem honest_votes_quorum {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (voters : Finset NodeID) (h1 : HonestSuper st)
    (h2 : ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome =
        true → h ∈ voters) :
    Quorum.supermajority st.nodes.length voters.card = true ∧
    Quorum.superminority st.nodes.length ((Finset.range st.nodes.length).filter
        (fun h => st.nodes[h]!.isSome = true)).card = true := by
  have hc := honest_set_count st
  dsimp only at hc
  have hs : HonestSuper st := h1
  unfold HonestSuper at hs
  rw [hc] at hs
  have hsub : ((Finset.range st.nodes.length).filter
      (fun h => st.nodes[h]!.isSome = true)) ⊆ voters := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_range]
        at hx; exact h2 x hx
  have hle := Finset.card_le_card hsub
  unfold Quorum.supermajority at hs ⊢; unfold Quorum.superminority
  simp only [decide_eq_true_eq] at hs ⊢
  constructor <;> omega

theorem r11_votes_eq (n1 n2 : AbstractCore.Node) (c : Nat)
    (h : n1.ckvotes = n2.ckvotes) :
    AbstractCore.votes n1 c = AbstractCore.votes n2 c := by
  simp only [AbstractCore.votes, h]

theorem r11_countedVote_eq {P2 : Type}
    (pcall : AbstractCore.PrivateCall P2) (priv : P2)
    (params : AbstractCore.Parameters) (size : NodeID)
    (n1 n2 : AbstractCore.Node) (evt : Event)
    (h1 : n1.ckvotes = n2.ckvotes) (h2 : n1.ledger = n2.ledger) :
    AbstractCore.countedVote pcall priv params size n1 evt =
      AbstractCore.countedVote pcall priv params size n2 evt := by
  have hv : ∀ c, AbstractCore.votes n1 c =
      AbstractCore.votes n2 c := fun c => r11_votes_eq n1 n2 c h1
  simp only [AbstractCore.countedVote, hv, h2]

theorem r11_counted_msg {P2 : Type} (pcall : AbstractCore.PrivateCall P2)
    (priv : P2) (params : AbstractCore.Parameters) (size : NodeID)
    (n : AbstractCore.Node) (evt : Event)
    (h : (AbstractCore.countedVote pcall priv params size n evt).isSome =
        true) :
    match evt with | .message _ _ => True | _ => False := by
  cases evt <;> trivial

theorem r11_votes_insert (n : AbstractCore.Node) (k c : Nat)
    (x : Dafny.Map NodeID Runtime.Message) :
    AbstractCore.votes { n with ckvotes := (n.ckvotes.insert k x) } c =
      if c = k then x else AbstractCore.votes n c := by
  unfold AbstractCore.votes
  by_cases hc : c = k
  · subst hc
    simp [Dafny.Map.get]
  · simp only [hc, ↓reduceIte]
    by_cases hm : c ∈ n.ckvotes
    · have hm' : c ∈ n.ckvotes.insert k x := by simp [Dafny.Map.mem_insert, hm]
      simp only [hm', hm, ↓reduceDIte, Dafny.Map.get,
          Dafny.Map.get?_insert_of_ne _ _ _ _ hc]
    · have hm' :
          c ∉ n.ckvotes.insert k x := by simp [Dafny.Map.mem_insert, hm, hc]
      simp only [hm', hm, ↓reduceDIte]

theorem r11_count_votes {P2 : Type} (pcall : AbstractCore.PrivateCall P2)
    (priv : P2) (params : AbstractCore.Parameters) (size : NodeID)
    (n : AbstractCore.Node) (evt : Event) (c : Nat)
    (v : NodeID) (h : v ∈ AbstractCore.votes
        (AbstractCore.count pcall priv params size n evt) c) :
    v ∈ AbstractCore.votes n c ∨
    ((AbstractCore.countedVote pcall priv params size n evt).isSome =
      true ∧
      (AbstractCore.countedVote pcall priv params size n evt).get!.2.1 =
        c ∧
      v = (AbstractCore.countedVote pcall priv params size n
          evt).get!.1) := by
  simp only [AbstractCore.count] at h
  revert h
  cases hcv : AbstractCore.countedVote pcall priv params size n evt with
  | none => intro h; exact Or.inl h
  | some vv =>
    intro h
    rw [r11_votes_insert] at h
    by_cases hc : c = vv.2.1
    · subst hc
      simp only [↓reduceIte, Dafny.Map.mem_insert] at h
      rcases h with h | h
      · exact Or.inr ⟨rfl, rfl, h⟩
      · exact Or.inl h
    · simp only [hc, ↓reduceIte] at h
      exact Or.inl h

theorem r11_casts_same {P1 P2 P4 : Type} (st : State P1 P2 P4) (c : SeqNum)
    (h1 h2 : NodeID) (hc : CastsAgreeR st ∧ CastsCanon st)
    (hm : Dafny.IMap.Mem st.extra.first.second.first.ckcast c ∧
      h1 ∈ (st.extra.first.second.first.ckcast c).get! ∧
      h2 ∈ (st.extra.first.second.first.ckcast c).get!) :
    (st.extra.first.second.first.ckcast c).get!.get! h1 =
      (st.extra.first.second.first.ckcast c).get!.get! h2 := by
  obtain ⟨hagree, hcanon⟩ := hc
  obtain ⟨hmem, hh1, hh2⟩ := hm
  have m1 : (c, (CheckpointCodec.decodeState
      ((st.extra.first.second.first.ckcast c).get!.get! h1)).cnts,
      (CheckpointCodec.decodeState
          ((st.extra.first.second.first.ckcast c).get!.get! h1)).snapshot) ∈
      checkpointsOf st := ⟨c, h1, hmem, hh1, rfl⟩
  have m2 : (c, (CheckpointCodec.decodeState
      ((st.extra.first.second.first.ckcast c).get!.get! h2)).cnts,
      (CheckpointCodec.decodeState
          ((st.extra.first.second.first.ckcast c).get!.get! h2)).snapshot) ∈
      checkpointsOf st := ⟨c, h2, hmem, hh2, rfl⟩
  have he := hagree _ _ ⟨m1, m2, rfl⟩
  simp only [Prod.mk.injEq, true_and] at he
  rw [hcanon c h1 ⟨hmem, hh1⟩, hcanon c h2 ⟨hmem, hh2⟩]
  congr 1
  cases h : CheckpointCodec.decodeState
      ((st.extra.first.second.first.ckcast c).get!.get! h1)
  cases h' : CheckpointCodec.decodeState
      ((st.extra.first.second.first.ckcast c).get!.get! h2)
  rw [h, h'] at he
  simp only at he
  rw [he.1, he.2]

theorem held_cast_state {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (me : NodeID) (node : AbstractCore.Node)
    (num : SeqNum) (cert v : Runtime.Message)
    (h1 : CastsAgreeR st ∧ CastsCanon st)
    (h2 : AbstractCore.CkcheckSecure (mpc pcall0 codec) (mSt st))
    (h3 : AbstractCore.HeldCasts (mSt st) me node)
    (hsn : num ∈ node.snaps) (h0 : num ≠ 0)
    (hv : (mpc pcall0 codec).ckcheck (mSt st).extra.priv num cert = some v) :
    node.snaps.get num hsn = v := by
  have hs := h2 num cert v hv
  rw [if_neg h0] at hs
  obtain ⟨hm, h, -, hh, hval⟩ := hs
  obtain ⟨hm3, hh3, hv3⟩ := h3.2.2 num hsn
  have g : ∀ (hm' : Dafny.IMap.Mem st.extra.first.second.first.ckcast num),
      Dafny.IMap.get st.extra.first.second.first.ckcast num hm' =
        (st.extra.first.second.first.ckcast num).get! :=
    fun _ => Option.get_eq_get! _
  have e1 : (Dafny.IMap.get st.extra.first.second.first.ckcast num hm3).get
      me hh3 = (Dafny.IMap.get st.extra.first.second.first.ckcast num
        hm3).get! me := Dafny.Map.get_eq_get! _ _ _
  have e2 : (Dafny.IMap.get st.extra.first.second.first.ckcast num hm).get
      h hh = (Dafny.IMap.get st.extra.first.second.first.ckcast num
        hm).get! h := Dafny.Map.get_eq_get! _ _ _
  have hin1 : me ∈ (st.extra.first.second.first.ckcast num).get! := by
    rw [← g hm3]; exact hh3
  have hin2 : h ∈ (st.extra.first.second.first.ckcast num).get! := by
    rw [← g hm]; exact hh
  rw [← hv3, ← hval]
  show (Dafny.IMap.get st.extra.first.second.first.ckcast num hm3).get me hh3 =
    (Dafny.IMap.get st.extra.first.second.first.ckcast num hm).get h hh
  rw [e1, e2, g hm3]
  exact r11_casts_same st num me h h1 ⟨hm, hin1, hin2⟩

theorem stableUsable_of_delivered {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (me : NodeID) (node : AbstractCore.Node)
    (s : SeqNum × Runtime.Message × Runtime.Message)
    (h1 : CastsAgreeR st ∧ CastsCanon st)
    (h2 : AbstractCore.CkcheckSecure (mpc pcall0 codec) (mSt st))
    (h3 : AbstractCore.HeldCasts (mSt st) me node)
    (h4 : s.1 > node.ledger.low)
    (h5 : AbstractCore.StableDelivered (mpc pcall0 codec) (mSt st).extra.priv
      node s) :
    AbstractCore.StableUsable (mpc pcall0 codec) (mSt st).extra.priv node s := by
  obtain ⟨v, hv, hor⟩ := h5
  refine ⟨v, hv, ?_⟩
  rcases hor with h | ⟨he, hlo | hsn⟩
  · exact Or.inl h
  · exact absurd hlo (Nat.not_le.2 h4)
  · exact Or.inr ⟨he, Or.inr ⟨hsn, held_cast_state pcall0 codec st me node
      s.1 s.2.1 v h1 h2 h3 hsn
        (Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) h4)) hv⟩⟩

theorem r11_mc_votes_count3 {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (c : Nat)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let node3 := mcNode3 pcall crypto mst mtr node
    let evt := EnumeratedNetwork.transitionEvent crypto mtr.base
    let cv :=
      AbstractCore.countedVote pcall mst.extra.priv mst.extra.params
      mst.nodes.length node evt
    ∀ v, v ∈ AbstractCore.votes node3 c →
      v ∈ AbstractCore.votes node c ∨
      ((match mtr.base with
        | .local_ _ _ l =>
            (match l with | .message _ _ _ _ => True | _ => False)
        | .global _ => False) ∧
        cv.isSome = true ∧ cv.get!.2.1 = c ∧ v = cv.get!.1) := by
  intro node3 evt cv v hv
  rcases mtr with ⟨base, abs⟩
  cases base with
  | global _ => simp at h1
  | local_ dest ctx l =>
    have h2f := mcNode2_frame mst ⟨.local_ dest ctx l, abs⟩ node trivial
    have e2c : (mcNode2 mst ⟨.local_ dest ctx l, abs⟩ node).ckvotes =
        node.ckvotes := by
      have h := congrArg AbstractCore.Node.ckvotes h2f; exact h
    have e2l : (mcNode2 mst ⟨.local_ dest ctx l, abs⟩ node).ledger =
        node.ledger := by
      have h := congrArg AbstractCore.Node.ledger h2f; exact h
    by_cases hi : l = .interrupt
    · subst hi
      left
      have e3 : node3.ckvotes = node.ckvotes := by
        simp only [node3, mcNode3]
        rw [← e2c]
        unfold AbstractCore.admit_
        split <;> (try split) <;> rfl
      rwa [r11_votes_eq node3 node c e3] at hv
    · let ev :=
          EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l)
      let now := mcNow mst ⟨.local_ dest ctx l, abs⟩ node
      let nB := AbstractCore.admit_ mst.extra.params
        (mcNode2 mst ⟨.local_ dest ctx l, abs⟩ node) mst.extra.params.issuers
          ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx ev) now
      let nC :=
          AbstractCore.learn pcall nB ⟨.local_ dest ctx l, abs⟩ ev now
      let nK := AbstractCore.keepAnswer pcall nC mst.nodes.length
          ⟨.local_ dest ctx l, abs⟩ ev
      have heq : node3 =
          AbstractCore.count pcall mst.extra.priv mst.extra.params
            mst.nodes.length nK ev := by
        simp only [node3]; cases l <;> first | exact absurd rfl hi | rfl
      have hA := admit_frame mst.extra.params
        (mcNode2 mst ⟨.local_ dest ctx l, abs⟩ node) mst.extra.params.issuers
          ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx ev) now
      have hL := learn_frame pcall nB ⟨.local_ dest ctx l, abs⟩ ev now trivial
      have hK := keep_frame pcall nC mst.nodes.length
          ⟨.local_ dest ctx l, abs⟩ ev trivial
      have ekc : nK.ckvotes = node.ckvotes := by
        have a1 := congrArg AbstractCore.Node.ckvotes hA
        have a2 := congrArg AbstractCore.Node.ckvotes hL
        have a3 := congrArg AbstractCore.Node.ckvotes hK
        simp only at a1 a2 a3
        rw [← e2c, ← a1, ← a2, ← a3]
      have ekl : nK.ledger = node.ledger := by
        have a1 := congrArg AbstractCore.Node.ledger hA
        have a2 := congrArg AbstractCore.Node.ledger hL
        have a3 := congrArg AbstractCore.Node.ledger hK
        simp only at a1 a2 a3
        rw [← e2l, ← a1, ← a2, ← a3]
      rw [heq] at hv
      rcases r11_count_votes _ _ _ _ nK ev c v hv with h | ⟨hs, hc, hvv⟩
      · left; rwa [r11_votes_eq nK node c ekc] at h
      · rw [r11_countedVote_eq _ _ _ _ nK node ev ekc ekl] at hs hc hvv
        refine Or.inr ⟨?_, hs, hc, hvv⟩
        have hm := r11_counted_msg _ _ _ _ node ev hs
        revert hm
        cases l <;> simp [ev, EnumeratedNetwork.transitionEvent]

theorem r11_mc_votes_upper {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (c : Nat)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
        node).ledger.low < c) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    let evt := EnumeratedNetwork.transitionEvent crypto mtr.base
    let cv := AbstractCore.countedVote pcall mst.extra.priv
      mst.extra.params mst.nodes.length node evt
    ∀ v, v ∈ AbstractCore.votes n' c →
      v ∈ AbstractCore.votes node c ∨
      ((match mtr.base with
        | .local_ _ _ l =>
            (match l with | .message _ _ _ _ => True | _ => False)
        | .global _ => False) ∧
        cv.isSome = true ∧ cv.get!.2.1 = c ∧ v = cv.get!.1) := by
  intro n' evt cv v hv
  rcases mtr with ⟨base, abs⟩
  cases base with
  | global _ => simp at h1
  | local_ dest ctx l =>
    by_cases ht : ∃ t, l = .timeout t
    · obtain ⟨t, rfl⟩ := ht
      left
      have e : n'.ckvotes = node.ckvotes := by
        simp only [n', AbstractCore.nextNodeLocal]
        split
        · rfl
        · simp only [AbstractCore.suspect]; split_ifs <;> rfl
      rwa [r11_votes_eq n' node c e] at hv
    · have hnt :
          match (⟨.local_ dest ctx l, abs⟩ : AbstractCore.Transition P2
          Nonce).base with
          | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
          | .global _ => False := by
        cases l <;> simp_all
      have hp := mc_votes_post pcall crypto codec mst _ node c hnt h2
      rw [hp] at hv
      exact r11_mc_votes_count3 pcall crypto mst _ node c hnt v hv

theorem r11_cgVotes_core {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (node : AbstractCore.Node) (evt : Event) (c : Nat)
    (ns : Option (SeqNum × Runtime.Message × Runtime.Message))
    (h1 : (mSt st).nodes.length = st.nodes.length ∧
      ∀ i : Nat, i < st.nodes.length →
        (mSt st).nodes[i]!.isSome = st.nodes[i]!.isSome)
    (h2 : (mSt st).extra = mergeX st.extra.first.second)
    (h3 : AbstractCore.NowStableOk
        (mpc pcall0 codec) (mSt st) evt node ns)
    (h4 : AbstractCore.CkvoteAuthentic
        (mpc pcall0 codec) (mSt st) node)
    (h5 : HonestSuper st ∧ CastsAgreeR st ∧ CastsCanon st)
    (h6 : let cv := (AbstractCore.countedVote
           (mpc pcall0 codec)
        st.extra.first.second.first.priv st.extra.first.second.second.params
           st.nodes.length node evt)
      cv.isSome = true ∧ cv.get!.2.1 = c ∧ cv.get!.1 < st.nodes.length ∧
      st.nodes[cv.get!.1]!.isSome = true ∧
      ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
        h ∈ AbstractCore.votes node c ∨ h = cv.get!.1)
    (me : NodeID) (h7 : me < st.nodes.length ∧ st.nodes[me]!.isSome = true)
    (h8 : AbstractCore.HeldCasts (mSt st) me node) :
    ns.isSome = true ∧ ns.get!.1 ≥ c := by
  obtain ⟨hlen, hsome⟩ := h1
  obtain ⟨-, hhc2, hhc3⟩ := h8
  obtain ⟨hsup, hagree, hcanon⟩ := h5
  obtain ⟨hcs, hcc, hlt, hhs, hall⟩ := h6
  have hcv' :
      AbstractCore.countedVote (mpc pcall0 codec)
      (mSt st).extra.priv (mSt st).extra.params (mSt st).nodes.length node evt =
      AbstractCore.countedVote (mpc pcall0 codec)
        st.extra.first.second.first.priv
        st.extra.first.second.second.params st.nodes.length node evt := by
    rw [h2, hlen]; rfl
  have hns := h3.2.2
  simp only [Dafny.Map.get_eq_get!, exists_prop] at hns
  simp only [h2, hlen] at hns
  leaf_norm at hns
  have hmsg := r11_counted_msg _ _ _ _ node evt hcs
  cases evt with
  | interrupt => exact absurd hmsg id
  | timeout _ => exact absurd hmsg id
  | message msg sigs =>
    have hv : AbstractCore.countedVote
        (mpc pcall0 codec) st.extra.first.second.first.priv
        st.extra.first.second.second.params st.nodes.length node (.message msg sigs) =
        (mpc pcall0 codec).ckvote
          st.extra.first.second.first.priv msg sigs := by
      revert hcs
      simp only [AbstractCore.countedVote]
      split <;> simp
    have hclow : node.ledger.low < (AbstractCore.countedVote
        (mpc pcall0 codec) st.extra.first.second.first.priv
        st.extra.first.second.second.params st.nodes.length node
          (.message msg sigs)).get!.2.1 := by
      revert hcs
      simp only [AbstractCore.countedVote]
      split
      · rename_i hc; intros; exact hc.2.2.1
      · simp
    clear hcv' h3 hmsg
    revert hcs hcc hlt hhs hall hns hv hclow
    generalize AbstractCore.countedVote
      (mpc pcall0 codec)
      st.extra.first.second.first.priv st.extra.first.second.second.params st.nodes.length
        node (.message msg sigs) = cv
    intro hcs hcc hlt hhs hall hns hv hclow
    obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 hcs
    simp only [Option.get!_some] at hcc hlt hhs hall hns hclow
    subst hcc
    have hck1 : ∀ (msg : Runtime.Message) (sigs : List Signature),
        ((mpc pcall0 codec).ckvote
            st.extra.first.second.first.priv msg sigs).isSome = true →
        ((mpc pcall0 codec).ckvote
            st.extra.first.second.first.priv msg sigs).get!.1 <
            (mSt st).nodes.length ∧
          (mSt st).nodes[((mpc pcall0 codec).ckvote
            st.extra.first.second.first.priv msg sigs).get!.1]!.isSome = true →
        ∃ hm : Dafny.IMap.Mem st.extra.first.second.first.ckcast
            ((mpc pcall0 codec).ckvote
                st.extra.first.second.first.priv msg sigs).get!.2.1,
          ∃ hh : ((mpc pcall0 codec).ckvote
              st.extra.first.second.first.priv msg sigs).get!.1 ∈
              Dafny.IMap.get st.extra.first.second.first.ckcast
                ((mpc pcall0 codec).ckvote
                    st.extra.first.second.first.priv msg sigs).get!.2.1 hm,
            (Dafny.IMap.get st.extra.first.second.first.ckcast
              ((mpc pcall0 codec).ckvote
                  st.extra.first.second.first.priv msg sigs).get!.2.1 hm).get
              ((mpc pcall0 codec).ckvote
                  st.extra.first.second.first.priv msg sigs).get!.1 hh =
            ((mpc pcall0 codec).ckvote
                st.extra.first.second.first.priv msg sigs).get!.2.2 :=
        ((AbstractCore.ckvoteAuthentic_iff _ _ _).1 h4).1
    have hck2 : ∀ (num : SeqNum) (h : NodeID),
        ∀ hn : num ∈ node.ckvotes, ∀ hh : h ∈ node.ckvotes.get num hn,
        h < (mSt st).nodes.length ∧ (mSt st).nodes[h]!.isSome = true →
          ∃ hm : Dafny.IMap.Mem st.extra.first.second.first.ckcast num,
            ∃ hh' : h ∈ Dafny.IMap.get st.extra.first.second.first.ckcast num hm,
              (Dafny.IMap.get st.extra.first.second.first.ckcast num hm).get h hh' =
                (node.ckvotes.get num hn).get h hh :=
        ((AbstractCore.ckvoteAuthentic_iff _ _ _).1 h4).2
    have hva : ((mpc pcall0 codec).ckvote
        st.extra.first.second.first.priv msg sigs).get! = a := by rw [← hv]; rfl
    have hcast0 :=
        hck1 msg sigs (by rw [← hv]; rfl) ⟨by rw [hva, hlen]; exact hlt, by
      rw [hva, hsome _ hlt]; exact hhs⟩
    revert hcast0
    rw [hva]
    intro hcast0
    obtain ⟨hm, hh0, hval0⟩ := hcast0
    have hin0 : a.1 ∈ (st.extra.first.second.first.ckcast a.2.1).get! := by
      have : Dafny.IMap.get st.extra.first.second.first.ckcast a.2.1 hm =
          (st.extra.first.second.first.ckcast a.2.1).get! := Option.get_eq_get! _
      rw [← this]; exact hh0
    have hv0 : (st.extra.first.second.first.ckcast a.2.1).get!.get! a.1 = a.2.2 := by
      have : Dafny.IMap.get st.extra.first.second.first.ckcast a.2.1 hm =
          (st.extra.first.second.first.ckcast a.2.1).get! := Option.get_eq_get! _
      rw [← hval0, Dafny.Map.get_eq_get!]
      simp only [this]
    have hsame : ∀ h : NodeID, h < st.nodes.length ∧
        st.nodes[h]!.isSome = true →
        h ≠ a.1 → h ∈ AbstractCore.votes node a.2.1 ∧
          (AbstractCore.votes node a.2.1).get! h = a.2.2 := by
      intro h hh hne
      have hvn := (hall h hh).resolve_right hne
      refine ⟨hvn, ?_⟩
      have hn : a.2.1 ∈ node.ckvotes := by
        by_contra hn
        simp [AbstractCore.votes, hn, Dafny.Map.empty] at hvn
      have hvd : AbstractCore.votes node a.2.1 =
          node.ckvotes.get a.2.1 hn := by
        simp only [AbstractCore.votes, hn, ↓reduceDIte]
      rw [hvd] at hvn ⊢
      obtain ⟨hm', hh', hval⟩ :=
          hck2 a.2.1 h hn hvn ⟨by rw [hlen]; exact hh.1, by
        rw [hsome _ hh.1]; exact hh.2⟩
      have hg : Dafny.IMap.get st.extra.first.second.first.ckcast a.2.1 hm' =
          (st.extra.first.second.first.ckcast a.2.1).get! := Option.get_eq_get! _
      have hinh : h ∈ (st.extra.first.second.first.ckcast a.2.1).get! := by
        rw [← hg]; exact hh'
      have := r11_casts_same st a.2.1 h a.1 ⟨hagree, hcanon⟩ ⟨hm', hinh, hin0⟩
      rw [← Dafny.Map.get_eq_get! _ _ hvn, ← hval, Dafny.Map.get_eq_get!]
      simp only [hg]
      rw [this, hv0]
    have hkeys : ∀ h : NodeID, h < st.nodes.length ∧
        st.nodes[h]!.isSome = true →
        h ∈ ((AbstractCore.votes node a.2.1).insert a.1 a.2.2).keys := by
      intro h hh
      rw [Dafny.Map.mem_keys, Dafny.Map.mem_insert]
      by_cases hne : h = a.1
      · exact Or.inl hne
      · exact Or.inr (hsame h hh hne).1
    obtain ⟨hq1, hq2⟩ := honest_votes_quorum st _ hsup hkeys
    have hag : AbstractCore.agreeing (mSt st)
        ((AbstractCore.votes node a.2.1).insert a.1 a.2.2) a.1 =
        (Finset.range st.nodes.length).filter
          (fun h => st.nodes[h]!.isSome = true) := by
      ext x
      simp only [AbstractCore.agreeing, honestNode_iff_guard, and_assoc,
        Finset.mem_filter, Finset.mem_range, hlen, Dafny.Map.mem_keys]
      constructor
      · rintro ⟨-, hx, hxs, -⟩
        exact ⟨hx, by rw [← hsome x hx]; exact hxs⟩
      · rintro ⟨hx, hxs⟩
        refine ⟨(Dafny.Map.mem_keys _ _).1 (hkeys x ⟨hx, hxs⟩),
            hx, by rw [hsome x hx]; exact hxs, ?_⟩
        by_cases hne : x = a.1
        · rw [hne]
        · simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hne,
              Dafny.Map.get?_insert]
          have := (hsame x ⟨hx, hxs⟩ hne).2
          simp only [Dafny.Map.get!] at this
          rw [this]; rfl
    have hidin : me ∈ (st.extra.first.second.first.ckcast a.2.1).get! := by
      rcases hall me h7 with hv' | he
      · have hn : a.2.1 ∈ node.ckvotes := by
          by_contra hn
          simp [AbstractCore.votes, hn, Dafny.Map.empty] at hv'
        have hvd : AbstractCore.votes node a.2.1 =
            node.ckvotes.get a.2.1 hn := by
          simp only [AbstractCore.votes, hn, ↓reduceDIte]
        rw [hvd] at hv'
        obtain ⟨hm', hh', -⟩ := hck2 a.2.1 me hn hv' ⟨by rw [hlen]; exact h7.1, by
          rw [hsome _ h7.1]; exact h7.2⟩
        have hg : Dafny.IMap.get st.extra.first.second.first.ckcast a.2.1 hm' =
            (st.extra.first.second.first.ckcast a.2.1).get! := Option.get_eq_get! _
        rw [← hg]; exact hh'
      · rw [he]; exact hin0
    have hsn : a.2.1 ∈ node.snaps := hhc2 a.2.1 hclow ⟨hm, by
      have : Dafny.IMap.get st.extra.first.second.first.ckcast a.2.1 hm =
          (st.extra.first.second.first.ckcast a.2.1).get! := Option.get_eq_get! _
      show me ∈ Dafny.IMap.get st.extra.first.second.first.ckcast a.2.1 hm
      rw [this]; exact hidin⟩
    have hsnv : node.snaps.get a.2.1 hsn = a.2.2 := by
      obtain ⟨hm3, hh3, hv3⟩ := hhc3 a.2.1 hsn
      have hg : Dafny.IMap.get st.extra.first.second.first.ckcast a.2.1 hm3 =
          (st.extra.first.second.first.ckcast a.2.1).get! := Option.get_eq_get! _
      change (Dafny.IMap.get st.extra.first.second.first.ckcast a.2.1 hm3).get
        me hh3 = _ at hv3
      have e1 : (Dafny.IMap.get st.extra.first.second.first.ckcast a.2.1 hm3).get
          me hh3 = (Dafny.IMap.get st.extra.first.second.first.ckcast a.2.1
            hm3).get! me := Dafny.Map.get_eq_get! _ _ _
      rw [← hv3, e1, hg]
      rw [r11_casts_same st a.2.1 me a.1 ⟨hagree, hcanon⟩ ⟨hm, hidin, hin0⟩, hv0]
    have hheld : ∀ v, v ∈ ((AbstractCore.votes node a.2.1).insert a.1 a.2.2).keys →
        (∃ n, HonestNode (mSt st).nodes v n) →
        a.2.1 ∈ node.snaps ∧ node.snaps.get! a.2.1 =
          ((AbstractCore.votes node a.2.1).insert a.1 a.2.2).get! v := by
      intro v _ hvh
      refine ⟨hsn, ?_⟩
      rw [← Dafny.Map.get_eq_get! _ _ hsn, hsnv]
      by_cases hne : v = a.1
      · subst hne
        simp only [Dafny.Map.get!, Dafny.Map.get?_insert]; rfl
      · have hvg : v < st.nodes.length ∧ st.nodes[v]!.isSome = true := by
          obtain ⟨hv1, hv2⟩ := honestNode_iff_guard.1 hvh
          rw [hlen] at hv1
          exact ⟨hv1, by rw [← hsome _ hv1]; exact hv2⟩
        simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hne]
        have := (hsame v hvg hne).2
        simp only [Dafny.Map.get!] at this
        rw [this]
    exact hns rfl
        ⟨hq1, ⟨a.1, by simp [Dafny.Map.mem_insert], by rw [hag]; exact hq2⟩, hheld⟩

theorem r11_nowStable_low {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (x : Nat)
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
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h4 : match qy with
      | some q => ((q.first.second.first.nowStable ()) ()).isSome = true ∧
          ((q.first.second.first.nowStable ()) ()).get!.1 ≥ x
      | none => False)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ dest _ _ =>
      st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      st'.nodes[dest]!.get!.first.second.first.ledger.low ≥ x
    | .global _ => True := by
  obtain ⟨hl, hqs⟩ := h1
  have hsx := stepViewsX_at (hcore := hcore) wf pcall0 cparams crypto codec st tr qy hl hqs
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => simp at hl
  | local_ id ctx l =>
    cases qy with
    | none => simp at hqs
    | some q =>
      simp only [StepViewsX] at hsx
      simp only at hl h2 h3 h4 ⊢
      obtain ⟨hlen, hsome, hid, -⟩ := hsx
      have hsf := stepStable_from wf pcall0 cparams crypto codec st id _ q
        ctx.checkRequest h2 hl
      obtain ⟨hss, hge⟩ :=
          hsf.2 ⟨by revert h3; cases l <;> simp [EnumeratedNetwork.transitionEvent], h4.1⟩
      have hstab := hsf.1 hss
      refine ⟨hlen, (hsome id hl.1).trans hl.2, ?_⟩
      rw [hid]
      simp only [stepLedger]
      have hl0 : (stepLedger0 wf codec st id
          (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ id ctx l))
            q ctx.checkRequest).low =
          st.nodes[id]!.get!.first.second.first.ledger.low := LeafStep.step_low _ _ _ _ _ _
      have hstab' : LeafStep.Stabilizes (lpc pcall0 codec)
          st.extra.first.second.first.priv
          (stepLedger0 wf codec st id
            (EnumeratedNetwork.transitionEvent crypto
                (EnumeratedNetwork.Transition.local_ id ctx l)) q ctx.checkRequest).low
          (stepStable codec (EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ id ctx l)) q ctx.checkRequest) := by
        rw [hl0]; exact hstab
      have key : ∀ (b : Bool) (A B : ExecutionLedger.Ledger), b = true →
          A.low ≥ x → (if b = true then A else B).low ≥ x := by
        intro b A B hb hA; simp [hb, hA]
      apply key _ _ _ ?_ ?_
      · revert h3; cases l <;> simp [EnumeratedNetwork.transitionEvent]
      · rw [LeafStep.ledgerAfter_stab _ _ _ _ hstab']; exact le_trans h4.2 hge

theorem votes_inc_at_dest {M P1 P2 P4 Nonce : Type}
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
    (c : Nat)
    (h4 : InvarHelper wf pcall0 codec st)
    (h5 : CastsAgreeR st)
    (h6 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      match tr.base with
      | .local_ dest _ _ => st'.nodes.length = st.nodes.length ∧
        st'.nodes[dest]!.isSome = true ∧
        c > st'.nodes[dest]!.get!.first.second.first.ledger.low
      | .global _ => False) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ dest _ _ =>
      ∃ h : NodeID, h < st'.nodes.length ∧ st'.nodes[h]!.isSome = true ∧
        h ∉ AbstractCore.votes (CoreView.mergeNode st'.nodes[dest]!.get!.first.second) c
    | .global _ => True := by
  intro st'
  have hmc := mc_step_is (hcore := by core_step_ok) wf pcall0 cparams crypto codec st tr qy ⟨h1, h2⟩
  have hlow := step_low_grows (hcore := by core_step_ok) wf pcall0 cparams crypto codec st tr qy ⟨h1, h2⟩
  have hshape := mTr_shape wf pcall0 cparams crypto codec st tr qy
  have hvi : VotesIncomplete st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2
  have hcanon : CastsCanon st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  have hsup : HonestSuper st := h4.2.2.2.2.1.1
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => simp at h1
  | local_ id ctx l =>
    cases qy with
    | none => simp at h2
    | some q =>
      simp only at h1 h3 h6 hmc hlow hshape ⊢
      obtain ⟨⟨hext, -, -, -⟩, hmlen, hmnodes, hloc⟩ := hmc
      obtain ⟨hml, hmd, hmm⟩ := hshape
      obtain ⟨hlen', hsome', hn'low⟩ := h6
      revert hloc hml hmd hmm
      generalize hmt : mTr wf pcall0 cparams crypto codec st
          ⟨.local_ id ctx l, abs⟩ (some q) = mtr
      intro hloc hml hmd hmm
      rcases mtr with ⟨mbase, mabs⟩
      cases mbase with
      | global _ => simp at hml
      | local_ mdest mctx ml =>
        simp only at hloc hmd hmm
        subst hmd
        obtain ⟨-, -, -, -, -, -, -, -, -, hn', -⟩ := hloc
        obtain ⟨-, -, -, hsomeF, -⟩ :=
          step_frame wf pcall0 cparams crypto codec st
          ⟨.local_ mdest ctx l, abs⟩ (some q)
        have hcgt : c > st.nodes[mdest]!.get!.first.second.first.ledger.low :=
            lt_of_le_of_lt hlow.2.2 hn'low
        obtain ⟨h0, hh0, hh0s, hh0v⟩ := hvi h5 mdest c ⟨h1.1, h1.2, hcgt⟩
        by_contra hne
        have hn'lt : (AbstractCore.nextNodeLocal
            (mpc pcall0 codec) crypto
            (coreCodec codec) (mSt st) ⟨.local_ mdest mctx ml, mabs⟩
            (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)).ledger.low <
              c := by rw [← hn']; exact hn'low
        have hin : ∀ h : NodeID, h < st.nodes.length →
            st.nodes[h]!.isSome = true →
            h ∈ AbstractCore.votes (AbstractCore.nextNodeLocal
              (mpc pcall0 codec) crypto
                (coreCodec codec) (mSt st)
              ⟨.local_ mdest mctx ml, mabs⟩ (CoreView.mergeNode st.nodes[mdest]!.get!.first.second))
                c := by
          intro h hh hhs
          rw [← hn']
          by_contra hnot
          exact hne
              ⟨h, by rw [hlen']; exact hh, by rw [hsomeF h hh]; exact hhs, hnot⟩
        have hup :=
          r11_mc_votes_upper (mpc pcall0 codec) crypto
          (coreCodec codec) (mSt st) ⟨.local_ mdest mctx ml, mabs⟩
            (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) c trivial hn'lt
        simp only at hup
        rcases hup h0 (hin h0 hh0 hh0s) with h | ⟨hm, hcs, hcc, hh0eq⟩
        · exact hh0v h
        · cases ml with
          | message mcr msrc mmsg mpre =>
            cases l with
            | message cr sr msg pre =>
              simp only at hmm
              obtain ⟨-, hev⟩ := hmm
              have hcvst : AbstractCore.countedVote
                  (mpc pcall0 codec)
                  (mSt st).extra.priv (mSt st).extra.params
                    (mSt st).nodes.length
                  (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)
                  (EnumeratedNetwork.transitionEvent crypto
                    (EnumeratedNetwork.Transition.local_ mdest mctx
                    (.message mcr msrc mmsg mpre))) =
                  AbstractCore.countedVote
                    (mpc pcall0 codec)
                  st.extra.first.second.first.priv st.extra.first.second.second.params
                    st.nodes.length
                  (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)
                  (EnumeratedNetwork.transitionEvent crypto
                    (EnumeratedNetwork.Transition.local_ mdest ctx
                    (.message cr sr msg pre))) := by
                (rw [hev, hext, hmlen]); rfl
              rw [hcvst] at hcs hcc hh0eq
              have hall : ∀ h : NodeID, h < st.nodes.length ∧
                  st.nodes[h]!.isSome = true →
                  h ∈ AbstractCore.votes
                    (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) c ∨
                  h = (AbstractCore.countedVote
                    (mpc pcall0 codec)
                    st.extra.first.second.first.priv st.extra.first.second.second.params
                      st.nodes.length (CoreView.mergeNode st.nodes[mdest]!.get!.first.second)
                    (EnumeratedNetwork.transitionEvent crypto
                      (EnumeratedNetwork.Transition.local_ mdest ctx
                      (.message cr sr msg pre)))).get!.1 := by
                intro h ⟨hh, hhs⟩
                rcases
                  (r11_mc_votes_upper (mpc pcall0 codec)
                  crypto (coreCodec codec) (mSt st)
                    ⟨.local_ mdest mctx (.message mcr msrc mmsg mpre), mabs⟩
                  (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) c trivial hn'lt) h
                    (hin h hh hhs) with h' | ⟨-, -, -, he⟩
                · exact Or.inl h'
                · rw [hcvst] at he; exact Or.inr he
              have hqp := (query_parts_m wf pcall0 cparams crypto codec st
                  mdest _ q h3 h1).2
              obtain ⟨-, -, -, -, -, hqv, -⟩ := hqp
              obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hck, -⟩ :=
                  hqv
              have hnso := hck.2.2.2.2.2.2.2.1
              have hcka := hck.2.2.2.2.2.2.2.2.2.1
              have hcv0 := r11_cgVotes_core pcall0 codec st
                (CoreView.mergeNode st.nodes[mdest]!.get!.first.second) _ c _
                ⟨hmlen, fun i hi => (hmnodes i hi).1⟩ hext hnso hcka
                  ⟨hsup, h5, hcanon⟩
                ⟨hcs,
                    hcc, by rw [← hh0eq]; exact hh0, by
                             rw [← hh0eq]; exact hh0s, hall⟩
                mdest h1 hck.2.2.2.2.2.2.2.2.2.2.2.1
              have hnsl := r11_nowStable_low (hcore := by core_step_ok) wf pcall0 cparams crypto codec st
                ⟨.local_ mdest ctx (.message cr sr msg pre), abs⟩
                  (some q) c ⟨h1, rfl⟩ h3
                (by simp) hcv0
              simp only at hnsl
              exact absurd hnsl.2.2 (Nat.not_le.2 hn'low)
            | _ => simp at hmm
          | _ => simp at hm

theorem votes_inc_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    VotesIncomplete (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  intro hagree' h c ⟨hh, hhs, hc⟩
  have hcb : CastsBelow st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hvi : VotesIncomplete st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2
  have hcn := checkpoints_next wf pcall0 cparams crypto codec st tr qy h1 h2 hcb
  obtain ⟨-, -, hlen, hsome, -⟩ :=
      step_frame wf pcall0 cparams crypto codec st tr qy
  have hagree : CastsAgreeR st := by
    have hsub : checkpointsOf st ⊆ checkpointsOf
        (nextState wf pcall0 cparams crypto codec st tr qy) := by
      revert hcn
      rcases tr with ⟨base, abs⟩
      cases base with
      | global _ => simp at h1
      | local_ dest ctx l =>
        cases qy with
        | none => simp at h2
        | some q =>
          intro hcn
          simp only at hcn
          rw [hcn.2.1]
          exact Set.subset_union_left
    intro c1 c2 ⟨m1, m2, he⟩
    exact hagree' c1 c2 ⟨hsub m1, hsub m2, he⟩
  have hh' : h < st.nodes.length := hlen ▸ hh
  have hhs' : st.nodes[h]!.isSome = true := (hsome h hh').symm.trans hhs
  by_cases hd :
      (match tr.base with | .local_ dest _ _ => h = dest | .global _ => False)
  · have hv := votes_inc_at_dest wf pcall0 cparams crypto codec st tr qy h1
        h2 h3 c h4 hagree
    revert hv hd hh hhs hc
    rcases tr with ⟨base, abs⟩
    cases base with
    | global _ => simp at h1
    | local_ dest ctx l =>
      intro hh hhs hc hd hv
      simp only at hd hv
      subst hd
      exact hv ⟨hlen, hhs, hc⟩
  · have hok :=
      mc_others_kept (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h ⟨h1, h2⟩
      ⟨hh', hhs', by revert hd; cases tr.base <;> simp⟩
    simp only at hok
    rw [hok.2.2.1] at hc ⊢
    obtain ⟨h0, hh0, hh0s, hv0⟩ := hvi hagree h c ⟨hh', hhs', hc⟩
    exact ⟨h0, hlen ▸ hh0, (hsome h0 hh0).trans hh0s, hv0⟩

theorem counts_grow {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧ st'.nodes[h]!.isSome = true ∧
    ∀ s : NodeID, s < issuers st →
      ExecutionLedger.expected st'.nodes[h]!.get!.first.second.first.ledger s ≥
        ExecutionLedger.expected st.nodes[h]!.get!.first.second.first.ledger s := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hF := live_nodes_frame wf pcall0 cparams crypto codec st tr qy
  have hs' :
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[h]!.isSome =
      true := by rw [hF.2 h h3.1]; exact h3.2
  refine ⟨hF.1, hs', ?_⟩
  have hX := (x_logs_grow (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h2).2.2 h h3
  by_cases hd : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
                             st.nodes[dest]!.isSome = true
      | .global _ => False)
  · obtain ⟨hqs, hq3⟩ :=
        live_query_at wf pcall0 cparams crypto codec st tr qy h2 hd
    obtain ⟨base, ab⟩ := tr
    cases base with
    | global g => exact hd.elim
    | local_ d ctx l =>
    cases qy with
    | none => simp at hqs
    | some q =>
    have hx := xc_local (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
        (some q) hd hqs
    have hnok := stepNode_ok wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ (some q) hd hqs hq3 h1
    have hlog :=
      log_local wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩ (some q)
      hd hqs hq3 h1
    obtain ⟨-, hn⟩ := hx
    obtain ⟨-, hl⟩ := hn h h3
    by_cases hc : h = d ∧ ∀ t, l ≠ .timeout t
    · obtain ⟨rfl, hnt⟩ := hc
      have hok' :=
          (hnok (by cases l <;> simp_all)) ⟨by rw [hF.1]; exact h3.1, hs'⟩
      obtain ⟨hok, -⟩ := h1.2.2.2.1 h h3
      obtain ⟨hlext, -⟩ := hlog
      obtain ⟨-, -, -, -, -, -, hexp'⟩ := hok'.1
      obtain ⟨-, -, -, -, -, hlg, hexp⟩ := hok
      have hagree : LogsAgreeBelow st.extra.first.first.log
          (nextState wf pcall0 cparams crypto codec st ⟨.local_ h ctx l, ab⟩
              (some q)).extra.first.first.log
          st.nodes[h]!.get!.first.second.first.ledger.exec := by
        intro n hn
        have hm := hlg n hn
        exact ⟨⟨fun _ => (hlext n hm).1, fun _ => hm⟩, fun hm' =>
            (hlext n hm').2.symm⟩
      have hf := fold_agree wf _ _ (issuers st) _ hagree
      have hmono := fold_monotone wf
        (nextState wf pcall0 cparams crypto codec st ⟨.local_ h ctx l, ab⟩
            (some q)).extra.first.first.log
        (issuers st) _ _ hX.2.2.1
      rw [issuers_next wf pcall0 cparams crypto codec st _ ctx l ab q hd] at hexp'
      intro s hs
      rw [hexp s hs, hexp' s hs, hf]
      exact (hmono.2.2 s hs).1
    · rw [hl]
      split_ifs with hc'
      · exfalso
        obtain ⟨e, ht⟩ := hc'
        apply hc ⟨e, ?_⟩
        rintro t rfl
        simp [EnumeratedNetwork.transitionEvent] at ht
      · intro s _; exact le_refl _
  · have hn : (nextState wf pcall0 cparams crypto codec st tr qy).nodes =
        st.nodes := by
      obtain ⟨base, ab⟩ := tr
      cases base with
      | global g =>
        exact (child_step_global wf pcall0 cparams crypto codec st
            ⟨.global g, ab⟩ qy trivial).1
      | local_ d ctx l =>
        exact (byzantine_local wf pcall0 cparams crypto codec st
            ⟨.local_ d ctx l, ab⟩ qy hd).2.2.2
    intro s _
    rw [hn]

theorem castAt_canon {P2 Nonce : Type} (params : AbstractCore.Parameters)
    (size : NodeID) (node : AbstractCore.Node)
    (tr : AbstractCore.Transition P2 Nonce)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let c := AbstractCore.castAt params size node tr
    c.isSome = true → c.get!.2 = CheckpointCodec.encodeState
        (CheckpointCodec.decodeState c.get!.2) := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  intro c hc
  simp only [c, AbstractCore.castAt] at hc ⊢
  cases l with
  | timeout t => simp at hc
  | interrupt =>
    simp only at hc ⊢
    split_ifs at hc ⊢
    · simp only [Option.get!_some, ck_state_invertible]
    · simp at hc
  | message a b m d =>
    simp only at hc ⊢
    split_ifs at hc ⊢
    · simp only [Option.get!_some, ck_state_invertible]
    · simp at hc

theorem castsCanon_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    CastsCanon (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hcb : CastsBelow st := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hcc : CastsCanon st := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  simp only at h1
  set tr : Transition P1 P2 P4 Nonce := ⟨.local_ dest ctx l, abs⟩ with htr
  have hb : tr.base = .local_ dest ctx l := rfl
  obtain ⟨-, hEx2, -⟩ := childStepLocalAux wf pcall0 cparams crypto codec st tr
      (some q) dest ctx l hb
  have hmb := mtrBase wf pcall0 cparams crypto codec st tr q dest ctx l hb h1
  obtain ⟨⟨-, hlm, -⟩, hs, -⟩ := nodes_honest_m st
  have hcm : dest < (mSt st).nodes.length ∧
      (mSt st).nodes[dest]!.isSome = true :=
    ⟨by rw [hlm]; exact h1.1, by rw [(hs dest h1.1).2.1]; exact h1.2⟩
  have hck' : (nextState wf pcall0 cparams crypto codec st tr
      (some q)).extra.first.second.first.ckcast =
      AbstractCore.nextCkcast (mpc pcall0 codec)
        crypto (coreCodec codec)
        (mSt st) (mTr wf pcall0 cparams crypto codec st tr (some q)) := by
    merge_norm
    rw [hEx2]; unfold AbstractCore.nextBase
    simp only [hmb, honestNode_iff_guard, hcm, and_self,
        not_true_eq_false, ↓reduceIte]
  have hck2 : ∀ n, (nextState wf pcall0 cparams crypto codec st tr
      (some q)).extra.first.second.first.ckcast n = some (if
            (AbstractCore.castAt (mSt st).extra.params
            (mSt st).extra.params.issuers (mSt st).nodes[dest]!.get!
              (mTr wf pcall0 cparams crypto codec st tr (some q))).isSome
            = true ∧
          (AbstractCore.castAt (mSt st).extra.params
            (mSt st).extra.params.issuers (mSt st).nodes[dest]!.get!
              (mTr wf pcall0 cparams crypto codec st tr (some q))).get!.1
            = n then
        (st.extra.first.second.first.ckcast n).get!.insert dest
          (AbstractCore.castAt (mSt st).extra.params
            (mSt st).extra.params.issuers (mSt st).nodes[dest]!.get!
              (mTr wf pcall0 cparams crypto codec st tr (some q))).get!.2
        else (st.extra.first.second.first.ckcast n).get!) := by
    intro n
    rw [hck']
    unfold AbstractCore.nextCkcast
    simp only [hmb, Dafny.IMap.ofPred, ↓reduceIte]
    have hm : Dafny.IMap.Mem (mSt st).extra.ckcast n := hcb.1 n
    have e : Dafny.IMap.get (mSt st).extra.ckcast n hm =
        (st.extra.first.second.first.ckcast n).get! :=
      Option.get_eq_get!' ((mSt st).extra.ckcast n) hm
    simp only [hm, ↓reduceDIte, e]
    rcases AbstractCore.castAt (mSt st).extra.params
        (mSt st).extra.params.issuers (mSt st).nodes[dest]!.get!
          (mTr wf pcall0 cparams crypto codec st tr (some q)) with _ | cv
    · simp
    · simp
  have hcan := castAt_canon (mSt st).extra.params (mSt st).extra.params.issuers
    (mSt st).nodes[dest]!.get!
    (mTr wf pcall0 cparams crypto codec st tr (some q)) (by rw [hmb]; trivial)
  simp only at hcan
  rintro n h ⟨-, hh⟩
  rw [hck2 n] at hh ⊢
  simp only [Option.get!_some] at hh ⊢
  split_ifs at hh ⊢ with hc
  · by_cases hd : h = dest
    · subst hd
      simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some]
      exact hcan hc.1
    · have hh' : h ∈ (st.extra.first.second.first.ckcast n).get! := by
        rw [Dafny.Map.mem_insert] at hh
        exact hh.resolve_left hd
      simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hd]
      exact hcc n h ⟨hcb.1 n, hh'⟩
  · exact hcc n h ⟨hcb.1 n, hh⟩

theorem castsBelow_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    CastsBelow (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hcb : CastsBelow st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hcn := checkpoints_next wf pcall0 cparams crypto codec st tr qy h1 h2 hcb
  have hx := xc_local (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1 h2
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  simp only at hcn hx h1
  obtain ⟨hmem', -, hnew⟩ := hcn
  obtain ⟨hlen', hn⟩ := hx
  have hl0 : (stepLedger0 wf codec st dest
      (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l))
        q ctx.checkRequest).exec ≥
      st.nodes[dest]!.get!.first.second.first.ledger.exec :=
    x_step_exec_grows wf _ _ dest _ _ _
  have hl1 := (ledgerAfter_grows (lpc pcall0 codec)
    st.extra.first.second.first.priv
    (stepLedger0 wf codec st dest
      (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l)) q ctx.checkRequest)
    (stepStable codec
        (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l))
        q ctx.checkRequest)).1
  refine ⟨hmem', ?_⟩
  rintro n h ⟨hh, hhs, hin⟩
  rw [hlen'] at hh
  have hhs0 : st.nodes[h]!.isSome = true := by
    have :=
      (step_frame wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q)).2.2.2.1 h hh
    rw [← this]; exact hhs
  obtain ⟨-, hled⟩ := hn h ⟨hh, hhs0⟩
  rw [hled]
  rcases hnew n h hin with hold | ⟨hc, rfl, rfl⟩
  · have hb := hcb.2 n h ⟨hh, hhs0, hold⟩
    split_ifs with hd
    · obtain ⟨rfl, -⟩ := hd
      exact le_trans hb (le_trans hl0 hl1)
    · exact hb
  ·
    have hc' := hc
    dsimp only [stepCast] at hc'
    split_ifs at hc' with hs
    · have hnt : ¬ (match EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ h ctx l) with
          | .timeout _ => True | _ => False) := by
        revert hs; cases l <;> simp [EnumeratedNetwork.transitionEvent]
      rw [LeafStep.ite_true_c ⟨rfl, hnt⟩]
      dsimp only [stepCast]
      rw [LeafStep.ite_true_c hs]
      exact hl1
    · simp at hc'

theorem ckInvar_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    CkInvar wf (nextState wf pcall0 cparams crypto codec st tr qy) :=
  ⟨castsFold_step wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4,
    castsBelow_step wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4,
    log_retired_step wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4,
    castsCanon_step wf pcall0 cparams crypto codec st tr qy h1 h2 h4,
    votes_inc_step wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4⟩

private theorem win_logNode {P1 Message Nonce : Type}
    (pcall : AbstractLog.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (lst : AbstractLog.State P1) (dest : NodeID) (lctx : LogAPI.Context)
    (ll : EnumeratedNetwork.LocalTransition Nonce) (labs : AbstractLog.ExtraTransition P1)
    (node : AbstractLog.Node) :
    let n' := AbstractLog.nextNodeLocal pcall crypto codec lst
      ⟨.local_ dest lctx ll, labs⟩ node
    let ent := match EnumeratedNetwork.transitionEvent crypto (.local_ dest lctx ll) with
      | .message msg sigs =>
        pcall.entered lctx.unseal_ lctx.checkEpoch lctx.merge
            lst.extra.priv dest msg sigs
      | _ => none
    node.retired ⊆ n'.retired ∧
    (∀ n, n ∈ n'.active → n ∈ node.active ∨ n ∈ AbstractLog.slotsOf
      (lctx.proposals ()) ∨ (ent.isSome = true ∧ n = ent.get!.1)) ∧
    (∀ p, p ∈ n'.entered → p ∈ node.entered ∨ p.1 ∈ AbstractLog.slotsOf
      (lctx.proposals ()) ∨ (ent.isSome = true ∧ p.1 = ent.get!.1)) := by
  intro n' ent
  have hP : ∀ n, n ∈ AbstractLog.proposed pcall ⟨.local_ dest lctx ll, labs⟩ →
      n ∈ AbstractLog.slotsOf (lctx.proposals ()) := by
    intro n hn
    simp only [AbstractLog.proposed] at hn
    split_ifs at hn
    · exact absurd hn (Set.notMem_empty n)
    · exact hn.1
  simp only [n', AbstractLog.nextNodeLocal]
  refine ⟨Set.subset_union_left, ?_, ?_⟩
  · rintro n ⟨hn, -⟩
    rcases hn with (hn | hn) | hn
    · exact Or.inl hn
    · exact Or.inr (Or.inl (hP n hn))
    · right; right
      split_ifs at hn with hc
      · rw [Set.mem_singleton_iff] at hn
        subst hn
        exact ⟨hc.2.1, hc.2.2.symm⟩
      · exact absurd hn (Set.notMem_empty n)
  · rintro p ⟨hp, -⟩
    rcases hp with hp | ⟨-, hp⟩
    · exact Or.inl hp
    · rcases hp with ⟨hp, -⟩ | ⟨hs, he⟩
      · exact Or.inr (Or.inl (hP _ hp))
      · right; right
        exact ⟨hs, by rw [← he]; rfl⟩

theorem winInvar_local {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    WinInvar (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hctx := context_ok wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hXC := xc_local (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1 h2
  have hWL := wm_local (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1 h2
  have hLR :=
      (log_rule_clauses wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4).2
  have hMC := mc_local wf pcall0 cparams crypto codec st tr qy h1 h2
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only at h1 h3 hXC hMC hLR hWL
  have hCS := child_step_frame wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial
  have hCL := child_labels_le wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial h1 rfl
  obtain ⟨-, -, hgetN⟩ := nodes_honest st
  simp only at hCS hCL
  obtain ⟨_, _, _, _, _, _, hlen, hsome, hnode⟩ := hCS
  obtain ⟨hltr, _⟩ := hCL
  obtain ⟨K, hltr'⟩ : ∃ K, lTr wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ (some q) = ⟨.local_ dest
          (cCtx wf crypto codec ⟨.local_ dest ctx l, abs⟩ q).first.first
          (relabel l K), abs.first.first⟩ :=
    ⟨_, hltr⟩
  obtain ⟨_, hxc⟩ := hXC
  obtain ⟨hpar, _⟩ := hMC
  obtain ⟨_, _, _, _, _, _, q1, _, _⟩ :=
      query_parts_m wf pcall0 cparams crypto codec st dest _ q h3 h1
  have hCQ := q1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqlow :
      q.first.second.first.low () = st.nodes[dest]!.get!.first.second.first.ledger.low :=
      hCQ.1
  have hwin : q.first.second.first.window () = st.extra.first.second.second.params.window :=
      hCQ.2.2.2.2.1
  have hWI : WinInvar st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hltr'] at hctx hLR
  have hwm :
      (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q)).nodes[dest]!.get!.first.second.second.wm ≥
        st.nodes[dest]!.get!.first.second.second.wm := by
    rw [(hWL dest h1).1]
    split_ifs
    · have := AbstractCore.raise_wm_ge
        (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
        (stepCertified codec (EnumeratedNetwork.transitionEvent crypto
          (.local_ dest ctx l)) q ctx.checkRequest)
      simpa only [CoreView.mergeNode_wm] using this
    · exact Nat.le_refl _
  have hPB := proposals_below_limit wf crypto codec
    (⟨.local_ dest ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  simp only at hPB
  have hprop : ∀ n, n ∈ AbstractLog.slotsOf
      ((cCtx wf crypto codec ⟨.local_ dest ctx l, abs⟩ q).first.first.proposals
          ()) →
      n < (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        (some q)).nodes[dest]!.get!.first.second.second.wm +
        st.extra.first.second.second.params.window := by
    rintro n ⟨i, hi, rfl⟩
    have := hPB i hi
    unfold stepLimit at this
    rw [hwin] at this
    have hlead := proposals_leads wf crypto codec
      (⟨.local_ dest ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
      (by unfold SeqNum at *; omega)
    have hnt : ¬ (match EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) with
        | .timeout _ => True | _ => False) := by
      cases l <;> simp_all [stepLeads, EnumeratedNetwork.transitionEvent]
    have hk := klead_le_raise codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx.checkRequest
      (CoreView.mergeNode st.nodes[dest]!.get!.first.second)
      (by rw [hqlow]; exact (hWI dest h1).2.2)
      (query_ck_wm wf pcall0 cparams crypto codec st dest _ q h3 h1).2.1
    rw [(hWL dest h1).1, if_pos ⟨rfl, hnt⟩]
    unfold SeqNum at *
    omega
  have hent : ∀ x, (match EnumeratedNetwork.transitionEvent crypto (.local_ dest
        (cCtx wf crypto codec ⟨.local_ dest ctx l, abs⟩ q).first.first
          (relabel l K)) with
      | .message msg sigs =>
        (pcall0.first.first (logCodec codec)).entered
          (cCtx wf crypto codec ⟨.local_ dest ctx l, abs⟩ q).first.first.unseal_
          (cCtx wf crypto codec ⟨.local_ dest ctx l, abs⟩
              q).first.first.checkEpoch
          (cCtx wf crypto codec ⟨.local_ dest ctx l, abs⟩ q).first.first.merge
          (lSt st).extra.priv dest msg sigs
      | _ => none) = some x →
      x.1 <
        (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        (some q)).nodes[dest]!.get!.first.second.second.wm +
          st.extra.first.second.second.params.window := by
    intro x hx
    cases l with
    | timeout t =>
      rw [relabel_timeout] at hx
      simp [EnumeratedNetwork.transitionEvent] at hx
    | interrupt =>
      rw [relabel_interrupt] at hx
      simp [EnumeratedNetwork.transitionEvent] at hx
    | message a b m d =>
      by_cases hK : K
      · rw [relabel_keep _ _ hK] at hx hLR
        simp only [EnumeratedNetwork.transitionEvent] at hx hLR
        have hse : stepEnt q ctx.checkRequest = some x := by
          unfold stepEnt; rw [← hLR]; exact hx
        have hEW := ent_within wf pcall0 cparams crypto codec st dest
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx (.message a b m d)))
            q ctx.checkRequest h3 h1
          (by rw [hse]; rfl)
        rw [hse] at hEW
        rw [(hWL dest h1).1,
            LeafStep.ite_true_c ⟨rfl, by simp [EnumeratedNetwork.transitionEvent]⟩]
        exact hEW
      · rw [relabel_drop _ _ _ _ _ hK] at hx
        simp [EnumeratedNetwork.transitionEvent] at hx
  have hlw' :
      (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      (some q)).nodes[dest]!.get!.first.second.first.ledger.low ≤
        (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        (some q)).nodes[dest]!.get!.first.second.second.wm := by
    have hlw := (hWI dest h1).2.2
    rw [(hxc dest h1).2]
    split_ifs with hc
    · rcases stepLedger_low_cases wf pcall0 codec st dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q
        ctx.checkRequest with he | ⟨hs, he⟩
      · rw [he]; exact le_trans hlw hwm
      · rw [he, (hWL dest h1).1, if_pos hc]
        obtain ⟨hc1, hc2⟩ := (certifiedOf_ge (mqy q) _ _ _).1 hs
        obtain ⟨⟨c1, c2⟩, hcs⟩ := Option.isSome_iff_exists.mp hc1
        have hcs' : stepCertified codec (EnumeratedNetwork.transitionEvent crypto
            (.local_ dest ctx l)) q ctx.checkRequest = some (c1, c2) := hcs
        rw [hcs, Option.get!_some] at hc2
        rw [hcs']
        have := AbstractCore.raise_wm_some_ge
          (CoreView.mergeNode st.nodes[dest]!.get!.first.second) c1 c2
        exact le_trans hc2 this
    · exact le_trans hlw hwm
  unfold WinInvar
  rw [hpar]
  intro w h ⟨hh, hsh⟩
  rw [hlen] at hh
  have hh0 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true :=
    ⟨hh, by rw [← hsome h hh]; exact hsh⟩
  have hv := (hnode h hh0).1
  rw [hltr'] at hv
  unfold AbstractLog.nextNode at hv
  simp only at hv
  by_cases hid : h = dest
  · subst hid
    simp only [↓reduceIte] at hv
    obtain ⟨hret, hact, hentd⟩ :=
      win_logNode (pcall0.first.first (logCodec codec)) crypto (logCodec codec)
      (lSt st) h (cCtx wf crypto codec ⟨.local_ h ctx l, abs⟩ q).first.first
        (relabel l K) abs.first.first
      st.nodes[h]!.get!.first.first
    rw [← hv] at hret hact hentd
    refine ⟨fun n ⟨hn, hnr⟩ => ?_, fun p ⟨hp, hpr⟩ => ?_, hlw'⟩
    · rcases hact n hn with ha | hs | ⟨hs, he⟩
      · exact lt_of_lt_of_le ((hWI h hh0).1 n ⟨ha, fun hr => hnr (hret hr)⟩)
          (Nat.add_le_add_right hwm _)
      · exact hprop n hs
      · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
        rw [he, hx]
        exact hent x hx
    · rcases hentd p hp with ha | hs | ⟨hs, he⟩
      · exact lt_of_lt_of_le ((hWI h hh0).2.1 p ⟨ha, fun hr => hpr (hret hr)⟩)
          (Nat.add_le_add_right hwm _)
      · exact hprop _ hs
      · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
        rw [he, hx]
        exact hent x hx
  · simp only [hid, ↓reduceIte] at hv
    have hl :
        (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        (some q)).nodes[h]!.get!.first.second.first.ledger =
          st.nodes[h]!.get!.first.second.first.ledger := by
      rw [(hxc h hh0).2]
      split_ifs with hc
      · exact absurd hc.1 hid
      · rfl
    have hw :
        (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        (some q)).nodes[h]!.get!.first.second.second.wm =
          st.nodes[h]!.get!.first.second.second.wm := by
      rw [(hWL h hh0).1]
      split_ifs with hc
      · exact absurd hc.1 hid
      · rfl
    rw [hv, hl, hw]
    exact hWI h hh0

theorem invar_local_node {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    NodesOk wf (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hNO : NodesOk wf st := h4.2.2.2.1
  have hll := log_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hdf := decision_facts wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hx := xc_local (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1 h2
  have hsn := stepNode_ok wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hF := step_frame wf pcall0 cparams crypto codec st tr qy
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  simp only at hll hdf hx hsn
  obtain ⟨hext, -, -, -, -, hlen', hdone⟩ := hll
  obtain ⟨hres, -⟩ := hdf
  obtain ⟨-, hled⟩ := hx
  obtain ⟨-, -, -, hsome, -⟩ := hF
  intro i ⟨hi, his⟩
  rw [hlen'] at hi
  have his0 : st.nodes[i]!.isSome = true := by rw [← hsome i hi]; exact his
  by_cases hc : i = dest ∧ ∀ t, l ≠ .timeout t
  ·
    obtain ⟨rfl, hnt⟩ := hc
    exact hsn (by cases l <;> simp_all) ⟨by rw [hlen']; exact hi, his⟩
  ·
    obtain ⟨hok, hdn⟩ := hNO i ⟨hi, his0⟩
    have hl' :
        (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        (some q)).nodes[i]!.get!.first.second.first.ledger =
          st.nodes[i]!.get!.first.second.first.ledger := by
      rw [(hled i ⟨hi, his0⟩).2]
      split_ifs with hc'
      · exfalso; obtain ⟨e, ht⟩ := hc'
        apply hc ⟨e, ?_⟩
        rintro t rfl
        simp [EnumeratedNetwork.transitionEvent] at ht
      · rfl
    refine ⟨?_, ?_⟩
    · show ExecOk wf _ _ _
      rw [issuers_next wf pcall0 cparams crypto codec st dest ctx l abs q h1, hl']
      exact execOk_extend wf _ _ _ _ hok hext
    · intro n hn
      have hn' := (hdone i ⟨hi, his0⟩).2.1 hn
      rw [hl']
      split_ifs at hn' with hc2
      · exfalso
        obtain ⟨rfl, hrs⟩ := hc2
        have hm := hres hrs
        apply hc ⟨rfl, ?_⟩
        rintro t rfl
        simp [EnumeratedNetwork.transitionEvent] at hm
      · exact hdn n hn'

end ReplicatedLogServiceRestriction
