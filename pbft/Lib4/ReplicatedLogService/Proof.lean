import Lib4.ReplicatedLogService.ChildStep
import Framework.Link.ParamsProof
import Framework.Link.AbstractProof

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum ViewProof)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

theorem log_query_eq_aux (q q' : LogAPI.Query)
    (h : AbstractLog.QueryEquivalence q q') : q = q' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases q; cases q'
  congr
  · funext u c m; exact h1 u c m u c m
        ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · funext a b c; exact h2 a b c
  · funext a b; exact h3 a b
  · funext a b c d; ext u : 2; exact h4 a b c d
  · funext u c m; exact h5 u c m u c m
        ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem ep_query_eq_aux (q q' : EpochMultiviewAPI.Query)
    (h : AbstractEpochs.QueryEquivalence q q') : q = q' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases q; cases q'
  congr
  · funext cp; exact h1 cp cp (fun _ _ => rfl)
  · funext cp e pf; ext u; exact h2 cp cp e pf (fun _ _ => rfl)
  · funext e pf; exact h3 e pf
  · funext cp; exact h4 cp cp (fun _ _ => rfl)
  · funext e; exact h5 e
  · funext e; exact h6 e

theorem query_eq_of_eqv {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (q q' : Query)
    (h : (cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Eqvqy q q') :
    q = q' := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  have e1 := log_query_eq_aux _ _ h1
  have e2 : q.first.second.first = q'.first.second.first := h2
  have e3 : q.first.second.second = q'.first.second.second := h3
  have e4 := ep_query_eq_aux _ _ h4
  obtain ⟨⟨a, ⟨b, c⟩⟩, d⟩ := q
  obtain ⟨⟨a', ⟨b', c'⟩⟩, d'⟩ := q'
  simp only at e1 e2 e3 e4
  subst e1 e2 e3 e4
  rfl

theorem side_conditions {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (aparams : List
        (Option ReplicatedLogServiceImplementation.ImplParameters)) :
    let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let avx := aVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf
    Equivalence_.Relation avx.Eqvqy ∧
    ProofBuilder.QueryContextCompatible codec
      (ReplicatedLogServiceImplementation.contextJ wf) vx.Eqvqy vx.Eqvctx ∧
    ProofBuilder.QueryEquivalencePreserved codec vx.Eqvqy avx.Eqvqy
      (ReplicatedLogServiceImplementation.interfaceJ wf) ∧
    ProofBuilder.ContextEquivalencePreserved codec
      (ReplicatedLogServiceImplementation.contextJ wf)
      vx.Eqvqy vx.Eqvctx avx.Eqvctx ∧
    ProofBuilder.QueryValidCompatible avx.Eqvqy
      (avx.Qyp crypto codec (interpretPrivateCall wf pcall0)) := by
  intro vx avx
  refine ⟨ProofBuilder.relation_eq, ?_, ?_, ?_,
      ProofBuilder.queryValidCompatible_eq _⟩
  · intro evt ctx q q' h
    have hq := query_eq_of_eqv wf q q' h
    subst hq
    exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  · intro evt q q' h
    have hq := query_eq_of_eqv wf q q' h
    subst hq
    rfl
  · intro evt q ctx ctx' h
    obtain ⟨-, h⟩ := h
    have h : ctx = ctx' := h
    subst h
    exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

theorem init_parts_aux {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4)
    (h : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce)
        wf).Init pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)) st) :
    AbstractLog.Init (lSt st) ∧
    AbstractLogManager.Init (lmSt st) ∧ AbstractCoreReq.Init (crSt st) ∧
    AbstractEpochs.Init (eSt st) :=
  ⟨h.1.2.1.2, h.1.2.2.2.1.2, h.1.2.2.2.2.2, h.2.2⟩

theorem keys_empty_aux {K V : Type} [DecidableEq K] :
    (∅ : Dafny.Map K V).keys = ∅ := by
  ext k
  simp [Dafny.Map.mem_keys]

theorem stepStable_eq_core {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) (chk : ReplicatedLogServiceAPI.CheckQ) :
    stepStable codec evt qy chk =
      ReplicatedLogServiceImplementation.stableCore evt
        (ReplicatedLogServiceImplementation.stepParts codec evt (qv qy) chk) := by
  unfold stepStable ReplicatedLogServiceImplementation.stableCore
  rw [ReplicatedLogServiceImplementation.stableOf_eq_P]
  have hA : (ReplicatedLogServiceImplementation.stepParts codec evt (qv qy)
      chk).adopting () = stepAdopting codec evt qy := rfl
  have hE : (ReplicatedLogServiceImplementation.stepParts codec evt (qv qy)
      chk).ent () = stepEnt qy chk := rfl
  simp only [hA, hE]
  cases ha : stepAdopting codec evt qy with
  | none =>
    unfold ReplicatedLogServiceImplementation.stableOfP
    simp
    rfl
  | some a =>
    have hom : stepOm codec evt qy = qy.second.merge a.1 a.2 := by
      simp [stepOm, stepEpoch, stepEcert, ha]
    simp only [hom, Option.isSome_some, ↓reduceIte, Option.get!_some]
    rfl

theorem parts_is_state {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query) (chk : ReplicatedLogServiceAPI.CheckQ)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    ReplicatedLogServiceImplementation.stepParts codec evt (qv qy) chk =
      stateParts pcall0 codec (interpretPrivate st) id evt chk := by
  obtain ⟨hpin, -, -, -, -⟩ := query_parts_log wf pcall0 crypto codec st id evt qy h1 h2
  obtain ⟨⟨-, ⟨qlow, -, -, qck, -, qnow, -⟩, -⟩, ⟨hcr, -⟩⟩ :=
    query_leaf_parts wf pcall0 crypto codec st id evt qy h1 h2
  obtain ⟨-, -, hce, hm, -, -, -, hnc⟩ :=
      ep_qv_aux wf pcall0 cparams crypto codec st id evt qy h1 h2
  have hcs := checkSummary_is_state wf pcall0 cparams crypto codec st id evt qy
    h1 h2
  obtain ⟨-, -, hp3, hp4⟩ :=
      step_checks_pointwise_aux wf pcall0 cparams crypto codec st id evt qy h1 h2
  have hcp : ReplicatedLogServiceImplementation.checkSummary qy.first.first
      (mqy qy) = stateCP (pcall0.first.first (logCodec codec))
        st.extra.first.first.priv (mpc pcall0 codec)
        st.extra.first.second.first.priv st.extra.first.second.second.params.window := by
    funext e0 pay; ext u
    exact hcs e0 pay
  have hcw : edgeCheckW qy = stateCEW (pcall0.second (epochCodec codec))
      st.extra.second.priv (pcall0.first.first (logCodec codec))
      st.extra.first.first.priv (mpc pcall0 codec)
      st.extra.first.second.first.priv st.extra.first.second.second.params.window := by
    funext e0 p; ext u
    exact hp3 e0 p
  have hmw : edgeMergeW qy = stateMergeW (pcall0.second (epochCodec codec))
      st.extra.second.priv st.extra.first.second.second.params.window := by
    funext e0 p
    exact hp4 e0 p
  have hu : edgeUnseal chk = stateU chk := by
    funext p; ext u : 2
    show (ReplicatedLogServiceImplementation.unseal_ chk p).get () = _
    rw [unseal_is]
    rfl
  have hep : qy.second.checkEpoch (stateCP (pcall0.first.first (logCodec codec))
        st.extra.first.first.priv (mpc pcall0 codec)
        st.extra.first.second.first.priv st.extra.first.second.second.params.window) = fun e pf => { force := (fun () =>
      decide ((pcall0.second (epochCodec codec)).Check st.extra.second.priv
        (stateCP (pcall0.first.first (logCodec codec))
          st.extra.first.first.priv (mpc pcall0 codec)
          st.extra.first.second.first.priv st.extra.first.second.second.params.window) e pf)) } := by
    funext e pf; ext u
    rw [Bool.eq_iff_iff, hce, decide_eq_true_iff]
  have hent := hpin.2.2.2.2.1
  simp only [ReplicatedLogServiceImplementation.stepParts, stateParts,
    interpretPrivate, qv_log, qv_ep]
  congr 1
  · ext u : 2; exact qnow
  · funext n c; ext u : 2; exact qck n c
  · funext u
    unfold ReplicatedLogServiceImplementation.adopting stateAdopting
    rw [hcp, (hnc _).1, hep, mqy_epoch, hcr.1]
    rfl
  · funext e pf; exact hm e pf
  · funext u
    have hw : ReplicatedLogServiceImplementation.checkWithin
        (qy.second.checkEpoch (ReplicatedLogServiceImplementation.checkSummary
          qy.first.first (mqy qy))) (mqy qy).checkCheckpoint =
        edgeCheckW qy := rfl
    have hmw' : ReplicatedLogServiceImplementation.mergeWithin qy.second.merge
        ((mqy qy).window ()) = edgeMergeW qy := rfl
    have hu' : ReplicatedLogServiceImplementation.unseal_ chk =
        edgeUnseal chk := rfl
    rw [hw, hmw', hu', hent, hu, hcw, hmw]
    rfl

theorem stable_is_state {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query) (chk : ReplicatedLogServiceAPI.CheckQ)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    stateStable pcall0 codec (interpretPrivate st) id evt chk =
      (stepStable codec evt qy chk).map (fun s =>
        let cs := CheckpointCodec.decodeState s.2.2
        (s.1, cs.cnts, cs.snapshot)) := by
  unfold stateStable
  rw [← parts_is_state wf pcall0 cparams crypto codec st id evt qy chk h1 h2,
    ← stepStable_eq_core]

theorem query_condition_at {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query) :
    let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let avx := aVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf
    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec
      (Invar wf pcall0) (vx.Qyp crypto codec pcall0)
        (avx.Qyp crypto codec (interpretPrivateCall wf pcall0))
        (interpretExtra wf) (interpretNode wf)
        (ReplicatedLogServiceImplementation.interfaceJ wf)
      st id evt qy := by
  intro vx avx
  rintro ⟨hinv, hq⟩
  obtain ⟨halen, hasome, haget⟩ := a_nodes wf codec st
  show LedgerLogService.QueryValid wf
    (interpretPrivateCall wf pcall0 codec) (aState wf codec st) id evt
      (ReplicatedLogServiceImplementation.interfaceJ wf codec evt qy)
  unfold LedgerLogService.QueryValid
  rw [ifHonest_eq_dite]
  split
  next hc =>
    have hc' : id < st.nodes.length ∧ st.nodes[id]!.isSome = true := by
      rw [halen] at hc; exact ⟨hc.1, by rw [← hasome id hc.1]; exact hc.2⟩
    have hlq := query_lm_ledger wf pcall0 crypto codec st id evt qy hq hc'
      (invarHelper_core hinv)
    have hg : (aState wf codec st).nodes[id]!.get hc.2 =
        ({ ledger := st.nodes[id]!.get!.first.second.first.ledger,
           held := st.nodes[id]!.get!.first.second.second.held.keys } :
             LedgerLogService.Node) := by
      rw [← haget id hc']; obtain ⟨v, hv⟩ :=
                            Option.isSome_iff_exists.mp hc.2; simp [hv]
    rw [hg]
    have hSt : ∀ chk, (interpretPrivateCall wf pcall0 codec).stable
        (aState wf codec st).extra.priv id evt chk =
        (stepStable codec evt qy chk).map (fun s =>
          let cs := CheckpointCodec.decodeState s.2.2
          (s.1, cs.cnts, cs.snapshot)) := fun chk =>
      stable_is_state wf pcall0
        (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
        crypto codec st id evt qy chk hq hc'
    refine ⟨fun chk => ?_, fun chk => ?_, fun chk sv hsv hgt => ?_⟩
    · have hds := (decision_is_state wf pcall0
          (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
            crypto codec st id evt qy chk hq hc' hinv).1
      have hsd : ReplicatedLogServiceImplementation.stepDecision codec evt (qv qy)
          chk = decision codec evt qy chk := rfl
      show ReplicatedLogServiceImplementation.delivered wf (mqy qy) _
        (ReplicatedLogServiceImplementation.stepDecision codec evt (qv qy) chk) () = _
      rw [hsd]
      unfold ReplicatedLogServiceImplementation.delivered
          LedgerLogService.run
      cases evt with
      | message msg sigs =>
        simp only [↓reduceIte]
        rw [mqy_delivered, hlq.1]
        unfold ExecutionLedger.step
        dsimp only
        rw [hds]
        rfl
      | _ => rfl
    ·
      have hds := (decision_is_state wf pcall0
          (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
            crypto codec st id evt qy chk hq hc' hinv).1
      have hsd : ReplicatedLogServiceImplementation.stepDecision codec evt (qv qy)
          chk = decision codec evt qy chk := rfl
      show ReplicatedLogServiceImplementation.installNowD wf codec evt (qv qy)
        (ReplicatedLogServiceImplementation.stepDecision codec evt (qv qy) chk) chk
          = _
      unfold ReplicatedLogServiceImplementation.installNowD
        LedgerLogService.installOf
      rw [hSt, ← stepStable_eq_core]
      cases evt with
      | message msg sigs =>
        dsimp only
        have hsf := (stepStable_from wf pcall0
          (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
          crypto codec st id
          (.message msg sigs) qy chk hq hc').1
        cases hs : stepStable codec (.message msg sigs) qy chk with
        | none => rfl
        | some s =>
          obtain ⟨num, cert, state⟩ := s
          have hgt : num > st.nodes[id]!.get!.first.second.first.ledger.low := by
            have := (hsf (by rw [hs]; rfl)).2.1
            rw [hs] at this; exact this
          simp only [Option.map_some]
          have hpa := hlq.2.2.2.2.1 wf
            (ReplicatedLogServiceImplementation.stepDecision codec
              (.message msg sigs) (qv qy) chk)
          rw [mqy_progressAfter, hpa]
          have hrun : (LedgerLogService.run wf
              (aState wf codec st).extra.params.issuers
              (aState wf codec st).extra.params.period
              st.nodes[id]!.get!.first.second.first.ledger
              (LedgerLogService.recorded
                (interpretPrivateCall wf pcall0 codec) (aState wf codec st) id
                (.message msg sigs) chk)).1 =
              (ExecutionLedger.step wf (issuers st) (period st)
                st.nodes[id]!.get!.first.second.first.ledger
                (ReplicatedLogServiceImplementation.stepDecision codec
                  (.message msg sigs) (qv qy) chk) true).1 := by
            unfold LedgerLogService.run ExecutionLedger.step
            dsimp only
            rw [hsd, hds]
            rfl
          rw [hrun, LeafStep.step_low]
          by_cases hc2 : num > (ExecutionLedger.step wf (issuers st) (period st)
              st.nodes[id]!.get!.first.second.first.ledger
              (ReplicatedLogServiceImplementation.stepDecision codec
                (.message msg sigs) (qv qy) chk) true).1.exec
          · rw [ite_eq_left hc2, ite_eq_left ⟨hgt, hc2⟩]
          · rw [ite_eq_right hc2, ite_eq_right (fun h => hc2 h.2)]
      | _ => rfl
    ·
      rw [hSt] at hsv
      cases hs : stepStable codec evt qy chk with
      | none => rw [hs] at hsv; cases hsv
      | some s =>
        rw [hs] at hsv
        simp only [Option.map_some, Option.some.injEq] at hsv
        subst hsv
        have hsf := (stepStable_from wf pcall0
          (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
          crypto codec st id evt qy chk
          hq hc').1 (by rw [hs]; rfl)
        have := stable_is_cast wf pcall0
          (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
          crypto codec st id evt qy chk hq hc'
          hsf
        rw [hs] at this
        exact this
  · trivial

end ReplicatedLogServiceRestriction
