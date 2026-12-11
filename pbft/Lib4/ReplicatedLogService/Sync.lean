import Lib4.ReplicatedLogService.Bad

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep
open CoreWindow

namespace ReplicatedLogServiceRestriction

theorem sync_enabled_m {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (x : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : st.stable = true)
    (hx : x < st.nodes.length ∧ st.nodes[x]!.isSome = true)
    (hheld : CanFetch st x)
    (hrec : RecordedSomewhere st st.nodes[x]!.get!.first.second.first.ledger.exec)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    CoreView.SyncEnabledM (mpc pcall0 codec) (mSt st) (mTr wf pcall0 cparams crypto codec st tr qy)
      x st.nodes[x]!.get!.first.second.first.ledger.exec := by
  have hLI := h1.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hNlen, hNsome, hNH⟩ := nodes_honest_m st
  obtain ⟨hshape1, hshape2, hshape3⟩ := mTr_shape wf pcall0 cparams crypto codec st tr qy
  obtain ⟨hx1, hx2⟩ := hx
  have han := (hNH x ⟨hx1, hx2⟩).2.1
  have hon : ∀ h hn, HonestNode (mSt st).nodes h hn →
      (h < st.nodes.length ∧ st.nodes[h]!.isSome = true) ∧
        hn = CoreView.mergeNode st.nodes[h]!.get!.first.second := by
    intro h hn hhn
    obtain ⟨hh1', hh2', rfl⟩ := honestNode_iff_get!.1 hhn
    have hh1 : h < st.nodes.length := by rw [hNlen.2.1] at hh1'; exact hh1'
    have hh2 : st.nodes[h]!.isSome = true := by rw [(hNsome h hh1).2.1] at hh2'; exact hh2'
    exact ⟨⟨hh1, hh2⟩, (hNH h ⟨hh1, hh2⟩).2.1⟩
  have hhon : ∀ h, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      HonestNode (mSt st).nodes h (CoreView.mergeNode st.nodes[h]!.get!.first.second) := by
    intro h hh
    rw [← (hNH h hh).2.1]
    exact honestNode_iff_get!.2 ⟨by rw [hNlen.2.1]; exact hh.1,
      by rw [(hNsome h hh.1).2.1]; exact hh.2, rfl⟩
  refine ⟨_, hhon x ⟨hx1, hx2⟩, hheld, rfl, ?_, h3, ?_, ?_⟩
  ·
    obtain ⟨h, hh1, hh2, hs⟩ := hrec
    exact ⟨h, _, hhon h ⟨hh1, hh2⟩, hs⟩
  ·
    intro h hn hhn hnum
    obtain ⟨⟨hh1, hh2⟩, rfl⟩ := hon h hn hhn
    have hliveH := liveInvar_at pcall0 codec st h hLI ⟨hh1, hh2⟩
    by_cases hf : st.nodes[x]!.get!.first.second.first.ledger.exec ∈
        st.nodes[h]!.get!.first.second.first.fetched
    · exact Or.inl hf
    right
    cases hmt : (mTr wf pcall0 cparams crypto codec st tr qy).base with
    | global g => trivial
    | local_ d mctx ml =>
      intro hdh
      subst hdh
      cases hb : tr.base with
      | global g => rw [hb, hmt] at hshape1; simp at hshape1
      | local_ dest ctx l =>
        rw [hb, hmt] at hshape2
        subst hshape2
        obtain ⟨q, rfl, hqp⟩ :=
          bad_query_at wf pcall0 cparams crypto codec st tr qy _ ctx l h2 hb ⟨hh1, hh2⟩
        have hM :=
          stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st tr (some q)
          (by rw [hb]; exact ⟨hh1, hh2⟩) rfl
        unfold StepViewsM at hM
        simp only [hb, hmt] at hM
        obtain ⟨-, -, ⟨-, -, hmctx⟩, -⟩ := hM
        rw [hmctx, (cCtx_shape3 wf crypto codec tr q (by rw [hb]; trivial)).2.2.2.1]
        unfold ReplicatedLogServiceImplementation.decisionOf
        have hdone := (hliveH.2.2.1 _ hnum).resolve_right hf
        have hQ2 := query_parts2 wf pcall0 cparams crypto codec st _ _ q hqp ⟨hh1, hh2⟩
        obtain ⟨w, hw1, hw2⟩ := (hQ2.2.2.2.1).1 _ hdone
        have hwtop := hliveH.2.2.2.1 _ hw1
        have htop :=
          (query_parts wf pcall0 cparams crypto codec st _ _ q hqp
          ⟨hh1, hh2⟩).2.2.2.2.2.2.1.2.2.2.1
        have hst :
            stepTop codec (EnumeratedNetwork.transitionEvent crypto tr.base) q ≥
            q.first.second.second.top () := by
          unfold stepTop; dsimp only; split <;> omega
        exact hQ2.1 _ w _ ⟨by rw [htop] at hst; dsimp only at hwtop; omega, hw2⟩
  ·
    cases hmt : (mTr wf pcall0 cparams crypto codec st tr qy).base with
    | global g => trivial
    | local_ d mctx ml =>
      intro hda
      subst hda
      cases hb : tr.base with
      | global g => rw [hb, hmt] at hshape1; simp at hshape1
      | local_ dest ctx l =>
        rw [hb, hmt] at hshape2
        subst hshape2
        obtain ⟨q, rfl, hqp⟩ :=
          bad_query_at wf pcall0 cparams crypto codec st tr qy _ ctx l h2 hb ⟨hx1, hx2⟩
        have hM := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st tr (some q)
          (by rw [hb]; exact ⟨hx1, hx2⟩) rfl
        unfold StepViewsM at hM
        simp only [hb, hmt] at hM
        obtain ⟨-, -, ⟨-, -, hmctx⟩, -⟩ := hM
        have hlq := (query_parts wf pcall0 cparams crypto codec st _ _ q hqp
          ⟨hx1, hx2⟩).2.2.2.2.2.2.2.1
        have hsh := cCtx_shape wf crypto codec tr q (by rw [hb]; trivial)
        refine ⟨?_, ?_⟩
        · rw [hmctx, (cCtx_shape3 wf crypto codec tr q
            (by rw [hb]; trivial)).2.2.2.2.2.1, hlq.2.2.2.2.2.1]
        cases ml with
        | message a b m e =>
          rw [hmt] at hshape3
          rw [hb] at hshape3
          cases l with
          | message a' b' msg e' =>
            obtain ⟨hmc, hev⟩ := hshape3
            have hev' : m = msg := by
              simp [EnumeratedNetwork.transitionEvent] at hev; exact hev.1
            subst hev'
            obtain ⟨-, -, -, hrec', hrun, -, -, hstab, -⟩ := hsh
            rw [hb] at hrec' hrun hstab
            refine ⟨?_, ?_, ?_⟩
            ·
              rw [hmctx, hrun]
              rfl
            ·
              intro h hn hhn hfet hdec
              obtain ⟨⟨hh1, hh2⟩, rfl⟩ := hon h hn hhn
              have hliveH := liveInvar_at pcall0 codec st h hLI ⟨hh1, hh2⟩
              have hcx := hliveH.2.2.2.2 _ hfet
              obtain ⟨v, hv⟩ :=
                bad_fetch_decision wf pcall0 cparams crypto codec st tr q _ ctx a' b' m e'
                  _ _ _ hb ⟨hx1, hx2⟩ hqp hmc hdec hcx
              rw [hmctx, hrec']
              simp only [stepCheck, hb] at hv ⊢
              rw [hv]
              rfl
            ·
              intro sv hsv hlow hU
              obtain ⟨base, ab⟩ := tr
              simp only at hb
              subst hb
              have hQ := query_parts_m wf pcall0 cparams crypto codec st _ _ q hqp
                ⟨hx1, hx2⟩
              have hqvh := hQ.2.2.2.2.2.2.1
              have hcqv := hqvh.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have hnso := hcqv.2.2.2.2.2.2.2.1.2.1
              simp only [EnumeratedNetwork.transitionEvent] at hnso

              have hs1 : ((mpc pcall0 codec).stablemsg m).isSome = true := by rw [hsv]; rfl
              have hsg : ((mpc pcall0 codec).stablemsg m).get! = sv := by rw [hsv]; rfl
              obtain ⟨hn1, hn2⟩ := hnso hs1 (by rw [hsg]; exact ⟨hlow, hU⟩)
              have hSF := stepStable_from wf pcall0 cparams crypto codec st _ _ q
                ctx.checkRequest hqp ⟨hx1, hx2⟩
              obtain ⟨hS1, hS2⟩ := hSF.2 ⟨by simp [EnumeratedNetwork.transitionEvent], hn1⟩
              obtain ⟨-, -, hck⟩ := hSF.1 hS1
              obtain ⟨sv', hsv'⟩ := Option.isSome_iff_exists.1 hS1
              refine ⟨sv', ?_, ?_, ?_⟩
              · rw [hmctx, hstab]
                simp only [stepCheck, EnumeratedNetwork.transitionEvent] at hsv' ⊢
                exact hsv'
              · rw [hsg] at hn2
                rw [hsv'] at hS2
                exact le_trans hn2 hS2
              · rw [hsv'] at hck
                exact hck
          | _ => exact hshape3.elim
        | _ => trivial

theorem sync_unfair {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (x : NodeID) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : st.stable = true)
    (hx : x < st.nodes.length ∧ st.nodes[x]!.isSome = true)
    (hheld : CanFetch st x)
    (hrec : RecordedSomewhere st st.nodes[x]!.get!.first.second.first.ledger.exec)
    (hex : (nextState wf pcall0 cparams crypto codec st tr
        qy).nodes[x]!.get!.first.second.first.ledger.exec ≤
      st.nodes[x]!.get!.first.second.first.ledger.exec)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    ¬ FairV wf pcall0 cparams crypto codec
      (.extraF (.view (.client (.client
        (.syncF x st.nodes[x]!.get!.first.second.first.ledger.exec))))) st tr qy := by
  intro hF
  have hM := fair_lm_m wf pcall0 cparams crypto codec st tr qy hcore _ hF
  have hlt := hM (sync_enabled_m wf pcall0 cparams crypto codec st tr qy x h1 h2 h3 hx hheld
    hrec)
  rw [mSt_get! st x hx.2] at hlt
  obtain ⟨hshape1, hshape2, -⟩ := mTr_shape wf pcall0 cparams crypto codec st tr qy
  cases hmt : (mTr wf pcall0 cparams crypto codec st tr qy).base with
  | global g =>
    simp only [AbstractCore.nextNode, hmt] at hlt
    exact lt_irrefl _ hlt
  | local_ d mctx ml =>
    by_cases hd : x = d
    · cases hb : tr.base with
      | global g => rw [hb, hmt] at hshape1; simp at hshape1
      | local_ dest ctx l =>
        rw [hb, hmt] at hshape2
        have hxd : x = dest := hd.trans hshape2
        subst hxd
        obtain ⟨q, rfl, -⟩ :=
          bad_query_at wf pcall0 cparams crypto codec st tr qy _ ctx l h2 hb hx
        have hV := stepViewsM_at (hcore := hcore) wf pcall0 cparams crypto codec st tr (some q)
          (by rw [hb]; exact hx) rfl
        unfold StepViewsM at hV
        simp only [hb] at hV
        obtain ⟨-, -, -, hnode, -⟩ := hV
        simp only [AbstractCore.nextNode, hmt, ← hd, ↓reduceIte] at hlt
        rw [← hnode] at hlt
        exact absurd hex (Nat.not_le.mpr hlt)
    · simp only [AbstractCore.nextNode, hmt, hd, ↓reduceIte] at hlt
      exact lt_irrefl _ hlt

end ReplicatedLogServiceRestriction
