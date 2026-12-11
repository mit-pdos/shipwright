import Lib4.LogMultiview.Ladder
import Framework.Linkaux.OkFrom

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogMultiviewRestriction

theorem viewAboutToCommit_stable {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ViewCertsConsistent pcall0 codec st)
    (h3 : AbstractLogView.InitCheckMonotonic pcall0)
    (h4 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    let _ast := ProofBuilder.semiInterpretStateExtra codec
      (interpretExtra pcall0) interpretNode st
    let _atr : AbstractNetwork.Transition LogMultiviewAPI.Context Nonce
        (AbstractLogMultiview.ExtraTransition (Private P)) :=
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto
          codec st tr qy }
    (MultiviewContextStep pcall0 codec st tr →
      (AllProofsCertified pcall0 codec st →
        (st.stable = true → ∀ view : View, ExtraAboutToCommitAt st.extra view →
              ExtraAboutToCommitAt st'.extra view) ∧
        (st.stable = true ∧ SomeViewAboutToCommit st.extra →
            SomeViewAboutToCommit st'.extra)) ∧
      (AllCertsPinned st → AllCertsPinned st') ∧
      (AllCertsLinked st → AllCertsLinked st') ∧
      (AllProofsCertified pcall0 codec st →
        AllProofsCertified pcall0 codec st') ∧
      (AllProofsCertified pcall0 codec st ∧
        st.stable = true → commitViewOf st'.extra ≤ commitViewOf st.extra ∨
          ¬ SomeViewAboutToCommit st.extra)) := by
  intro st' _ast _atr
  have hmem' : ∀ v, Dafny.IMap.Mem st'.extra v :=
    fun v => (stepState_extra_mem pcall0 cparams crypto codec st tr qy v).2
      (h1.1 v)
  have hsendfz := fun v (h : Dafny.IMap.Mem st.extra v) =>
    viewZeroSend_frozen pcall0 cparams crypto codec st tr qy v h1 h (hmem' v)
  refine fun hmv => ⟨fun hAP => ?_, fun hCP => ?_,
    fun hCL => ?_, fun hAP => ?_, fun ⟨hAP, hs⟩ => ?_⟩
  ·
    have hat : st.stable = true → ∀ view, ExtraAboutToCommitAt st.extra view →
        ExtraAboutToCommitAt st'.extra view := by
      rintro hs view ⟨h, hsd, hsp, hse, hcm⟩
      have hf := view_flags_monotone pcall0 cparams crypto codec st tr qy view
          h1 h (hmem' view)
      have e := hsendfz view h hsd
      refine ⟨hmem' view, by rw [e]; exact hsd, by rw [e]; exact hsp, ?_,
        hf ⟨hs, hcm⟩⟩
      exact view_sentry_frozen pcall0 cparams crypto codec st tr qy view h1 h
          (hmem' view) ⟨hsd, hse⟩
    exact ⟨hat, fun ⟨hs, ⟨w, hw⟩⟩ => ⟨w, hat hs w hw⟩⟩
  · intro id view
    exact certs_pinned_step pcall0 cparams crypto codec st tr qy id view h1 hCP
  · intro id view
    exact certs_linked_step pcall0 cparams crypto codec st tr qy
        id view h1 h4 hCL
  · exact proofs_certified_step pcall0 cparams crypto codec st tr qy h1
        h2 h3 hAP hmv h4
  · by_cases hsv : SomeViewAboutToCommit st.extra
    · left
      have hw := (commitViewOf_spec st.extra).1 hsv
      obtain ⟨h, hsd, hsp, hse, hcm⟩ := hw
      have hf := view_flags_monotone pcall0 cparams crypto codec st tr qy
        (commitViewOf st.extra) h1 h (hmem' _)
      have e := hsendfz _ h hsd
      have hw' : ExtraAboutToCommitAt st'.extra (commitViewOf st.extra) :=
        ⟨hmem' _, by rw [e]; exact hsd, by rw [e]; exact hsp,
          view_sentry_frozen pcall0 cparams crypto codec st tr qy _ h1 h
                                            (hmem' _) ⟨hsd, hse⟩,
          hf ⟨hs, hcm⟩⟩
      have hsv' : SomeViewAboutToCommit st'.extra := ⟨_, hw'⟩
      by_contra hlt
      exact (commitViewOf_spec st'.extra).2 hsv' _ (Nat.lt_of_not_le hlt) hw'
    · exact .inr hsv
theorem voteProofNext_of_send {Private Nonce : Type}
    (node : AbstractLogView.Node)
    (tr : AbstractLogView.Transition Private Nonce) (d : Nat)
    (c : LogViewAPI.Context) (hb : tr.base = .local_ d c .interrupt)
    (hs : match c.interrupt () with | .send _ _ _ _ => True | _ => False) :
    (AbstractLogView.voteProofNext node tr).isSome = true := by
  unfold AbstractLogView.voteProofNext AbstractLogView.voteProofWake
  rw [hb]
  dsimp only
  by_cases hn : node.vcproof.isSome = true
  · simp [hn]
  · rw [iteF hn]
    revert hs
    cases c.interrupt () <;> simp

theorem nextExtra_vstable_pristine {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (hv : stk.extra.vstable = true)
    (hnp : ¬ AbstractLogView.PerturbViewProtocolStable stk trk) :
    (AbstractLogView.nextExtra (pcall codec) crypto codec stk trk).vstable =
        true := by
  show decide _ = true
  rw [decide_eq_true_eq]
  exact Or.inl ⟨hv, Or.inr hnp⟩

theorem nextExtra_leader_pristine {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (hcs : stk.extra.cstable = true) (hsn : stk.extra.send.isNone = true)
    (hnv : match trk.base with
      | .local_ d _ _ => d < stk.nodes.length ∧ stk.nodes[d]!.isSome = true →
        ¬ stk.nodes[d]!.get!.vcsent = true
      | .global _ => True)
    (hnpc : ¬ AbstractLogView.PerturbCommitProtocolStable stk trk)
    (hnh : ¬ AbstractLogView.HonestSendTransitionOk stk trk)
    (hnm : ¬ AbstractLogView.MaliciousSendTransitionOk stk trk) :
    (AbstractLogView.nextExtra (pcall codec) crypto codec stk trk).cstable =
        true ∧
    (AbstractLogView.nextExtra (pcall codec) crypto codec stk trk).send.isNone =
        true := by
  refine ⟨?_, ?_⟩
  · unfold AbstractLogView.nextExtra
    revert hnv hnpc
    rcases hk : trk.base with g | ⟨d, c, l⟩
    · intro _ _; exact hcs
    · intro hnv hnpc
      simp only at hnv
      have hpc : ¬ AbstractLogView.PerturbCommitProtocolStable stk trk := hnpc
      dsimp only
      rw [iteT ⟨hcs,
        (forall_honestNode_iff_get! stk.nodes d (fun n => ¬ n.vcsent = true)).2
          hnv⟩]
      simp only [decide_eq_true_eq]
      exact Or.inr (Or.inl hpc)
  · rw [(nextExtra_send _ _ _ _ _).1]
    unfold AbstractLogView.nextSend
    have hs' : ¬ stk.extra.send.isSome = true := by simpa using hsn
    rw [iteF hs', iteF hnh, iteF hnm]
    exact hsn

theorem dormantViewsPristine_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : TimingInvar st)
    (h7 : CertInvar pcall0 codec st) (h8 : DormantViewsPristine st) :
    DormantViewsPristine (stepState pcall0 cparams crypto codec st tr qy) := by
  intro view h' hd'
  have hm := h1.1 view
  have hd :=
      dormantView_monotone pcall0 cparams crypto codec st tr qy view h1 hd'
  obtain ⟨hpv, hpl⟩ := h8 view hm hd
  obtain ⟨hnodes, hnex⟩ := dormantView_no_votes st view h1 h2 hd
  obtain ⟨hpar, _, _⟩ :=
      view_step_frozen pcall0 cparams crypto codec st tr qy view hm h'
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hlead :
      ViewLeaderOkAt (stepState pcall0 cparams crypto codec st tr qy) view h' →
      ViewLeaderOkAt st view hm := by
    intro hl
    simp only [ViewLeaderOkAt, hpar, hlen] at hl ⊢
    exact ⟨hl.1, by rw [← hsome _ hl.1]; exact hl.2⟩
  rcases view_step_honest_cases pcall0 cparams crypto codec st tr qy view h1 hm
      h' with e | ⟨e, hdh⟩
  · rw [e]; exact ⟨hpv, fun hl => hpl (hlead hl)⟩
  rw [e]
  have hnodeget : ∀ d, d < st.nodes.length ∧ st.nodes[d]!.isSome = true →
      (viewSt st view hm).nodes[d]!.get! = (st.nodes[d]!.get! view).get! := by
    intro d hdd
    show (ProofBuilder.nodesOverNat st.nodes view)[d]!.get! = _
    rw [region_nodesOverNat_get st.nodes d view hdd.2 (h1.2.1 d view hdd)]; rfl
  have hnp : ¬ AbstractLogView.PerturbViewProtocolStable (viewSt st view hm)
      (viewTr pcall0 cparams crypto codec st tr qy view) := by
    rintro (hf | ⟨_, he⟩)
    · rw [AbstractLogView.nodeFirstSendOk_old] at hf
      revert hf
      rcases hk : (viewTr pcall0 cparams crypto codec st tr qy
          view).base with g | ⟨d, c, l⟩
      · exact id
      cases l with
      | timeout t =>
        rintro ⟨hdl, hds, hx⟩
        have hdd := (viewSt_honest_iff st h1 view hm d).1 ⟨hdl, hds⟩
        rw [hnodeget d hdd] at hx
        have hvp : (st.nodes[d]!.get! view).get!.vcproof.isSome = true := hx.2.1
        have := (hnodes d hdd).2.2.1
        rw [Option.isNone_iff_eq_none] at this
        rw [this] at hvp; simp at hvp
      | _ => exact id
    · rw [AbstractLogView.nodeEarlySendOk_old] at he
      revert he
      rcases (viewTr pcall0 cparams crypto codec st tr qy
          view).base with g | ⟨d, c, l⟩
      · exact id
      cases l with
      | message _ _ _ _ => exact fun ⟨_, _, _, hex, _⟩ => hnex hex
      | _ => exact id
  refine ⟨nextExtra_vstable_pristine _ _ _ _ _ hpv hnp, fun hl => ?_⟩
  have hl0 := hlead hl
  obtain ⟨hcs, hsn⟩ := hpl hl0
  have hLO : AbstractLogView.LeaderOk (viewSt st view hm) :=
    (leaderOk_projection st h1.2.1 view hm (viewSt st view hm) rfl rfl).2 hl0
  have hnosend :
      ∀ d c, (viewTr pcall0 cparams crypto codec st tr qy view).base =
      .local_ d c .interrupt →
        ¬ (match c.interrupt () with | .send _ _ _ _ => True | _ => False) := by
    intro d c hk hs
    rw [hk] at hdh
    obtain ⟨_, hid', hs', _, hm', _, hst⟩ :=
      view_node_step pcall0 cparams crypto codec st tr qy d view h1 hdh
    have e2 := hst (by rw [hk])
    have hvc :
        (AbstractLogView.nextNodeLocal (pcall0 (JoinProgram.codecAt codec view))
        crypto (JoinProgram.codecAt codec view)
        (viewSt st view hm) (viewTr pcall0 cparams crypto codec st tr qy view) d
        (st.nodes[d]!.get! view).get!).vcproof =
        AbstractLogView.voteProofNext (st.nodes[d]!.get! view).get!
          (viewTr pcall0 cparams crypto codec st tr qy view) := by
      unfold AbstractLogView.nextNodeLocal; rw [hk]
    have hsome' := voteProofNext_of_send (st.nodes[d]!.get! view).get!
      (viewTr pcall0 cparams crypto codec st tr qy view) d c hk hs
    have hdorm := hd' view (le_refl _) d ⟨hid', hs', hm'⟩
    rw [e2, hvc] at hdorm
    rw [Option.isNone_iff_eq_none] at hdorm
    rw [hdorm] at hsome'; simp at hsome'
  have hnvc : match (viewTr pcall0 cparams crypto codec st tr qy view).base with
      | .local_ d _ _ => d < (viewSt st view hm).nodes.length ∧
          (viewSt st view hm).nodes[d]!.isSome = true →
        ¬ (viewSt st view hm).nodes[d]!.get!.vcsent = true
      | .global _ => True := by
    rcases (viewTr pcall0 cparams crypto codec st tr qy
        view).base with g | ⟨d, c, l⟩
    · trivial
    intro hdk
    have hdd := (viewSt_honest_iff st h1 view hm d).1 hdk
    rw [hnodeget d hdd]
    exact (hnodes d hdd).2.1
  have hnpc : ¬ AbstractLogView.PerturbCommitProtocolStable (viewSt st view hm)
      (viewTr pcall0 cparams crypto codec st tr qy view) := by
    unfold AbstractLogView.PerturbCommitProtocolStable
    rcases hk : (viewTr pcall0 cparams crypto codec st tr qy
        view).base with g | ⟨d, c, l⟩
    · exact id
    rintro (h | h | ⟨hi, hs⟩)
    · exact h hLO
    · have : (viewSt st view hm).extra.send.isNone = true := hsn
      rw [Option.isNone_iff_eq_none] at this
      rw [this] at h; simp at h
    · cases l with
      | interrupt => exact hnosend d c hk hs
      | _ => exact hi
  have hnh : ¬ AbstractLogView.HonestSendTransitionOk (viewSt st view hm)
      (viewTr pcall0 cparams crypto codec st tr qy view) := by
    rw [AbstractLogView.honestSendTransitionOk_old]
    rcases hk : (viewTr pcall0 cparams crypto codec st tr qy
        view).base with g | ⟨d, c, l⟩
    · exact id
    rintro ⟨hi, _, _, _, _, _, hs, _⟩
    cases l with
    | interrupt => exact hnosend d c hk hs
    | _ => exact hi
  have hnm : ¬ AbstractLogView.MaliciousSendTransitionOk (viewSt st view hm)
      (viewTr pcall0 cparams crypto codec st tr qy view) := by
    rw [AbstractLogView.maliciousSendTransitionOk_old]
    rcases (viewTr pcall0 cparams crypto codec st tr qy
        view).base with g | ⟨d, c, l⟩
    · exact id
    rintro ⟨_, hn, _⟩
    exact hn hLO
  exact nextExtra_leader_pristine _ _ _ _ _ hcs hsn hnvc hnpc hnh hnm

theorem nextExtra_vdeadline_tighten {Pr Msg Nonce : Type}
    (pcall : Codec.Bytes Msg → AbstractLogView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Msg)
    (stk : AbstractLogView.State Pr) (trk : AbstractLogView.Transition Pr Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : trk.base = .local_ dest ctx l)
    (hd : dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome = true)
    (hstab : stk.stable = true) (hv : stk.extra.vstable = true)
    (hm : AbstractLogView.MajorityViewChangeSent stk.nodes)
    (hvd : stk.extra.vdeadline.isSome = true)
    (hnv : ¬ AbstractLogView.AllNewViewDelivered (stk.nodes.set dest (some
        (AbstractLogView.nextNodeLocal (pcall codec) crypto codec stk trk dest
        stk.nodes[dest]!.get!)))) :
    (AbstractLogView.nextExtra (pcall codec) crypto codec stk
        trk).vdeadline.isSome = true ∧
    (AbstractLogView.nextExtra (pcall codec) crypto codec stk
      trk).vdeadline.get! ≤ stk.extra.vdeadline.get! := by
  unfold AbstractLogView.nextExtra
  simp only [hloc]
  unfold AbstractLogView.nextViewDeadline
  simp only [ifHonest_eq_ite_get!, hloc, hd, hstab, and_self, ↓reduceIte, hnv]
  simp only [hv, true_or, true_and, decide_true, hm, hvd, ↓reduceIte,
    Option.isSome_some, Option.get!_some]
  split_ifs with h
  · exact h.2.2
  · exact le_refl _

theorem pending_step_keeps {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (cview : View) (h1 : InvarAt st) (h2 : TimingInvar st)
    (h7 : AllCertsPinned st) (h10 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h11 : st.stable = true)
    (h12 : Pending st cview)
    (h13 : match tr.base with
           | .local_ dest ctx _ =>
             dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
                 (ctx.request ()).isSome = true
           | .global _ => True)
    (h14 : let st' := stepState pcall0 cparams crypto codec st tr qy
           ∃ h : Dafny.IMap.Mem st'.extra cview,
             (Dafny.IMap.get st'.extra cview h).send.isNone = true) :
    Pending (stepState pcall0 cparams crypto codec st tr qy) cview := by
  obtain ⟨hcv, hc, hp, hlh, hls, hlm, hnr, hsn, hcs, hvs, hvd, hdel, hsb⟩ := h12
  have hmem' :
      ∀ v, Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
      v :=
    fun v => (stepState_extra_mem pcall0 cparams crypto codec st tr qy v).2
      (h1.1 v)
  have hc' := hmem' cview
  have hp' := hmem' (cview - 1)
  obtain ⟨hI', _⟩ := stepState_facts pcall0 cparams crypto codec st tr qy h1
  obtain ⟨_, hdl, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hparc :=
      (view_step_frozen pcall0 cparams crypto codec st tr qy cview hc hc').1
  have hlead :
      viewLeader (stepState pcall0 cparams crypto codec st tr qy) cview hc' =
      viewLeader st cview hc := by
    simp only [viewLeader, hparc, hlen]
  have hdur :
      viewDuration (stepState pcall0 cparams crypto codec st tr qy) cview hc' =
      viewDuration st cview hc := by
    simp only [viewDuration, hparc, hlen]
  have hlh' : viewLeader st cview hc <
      (stepState pcall0 cparams crypto codec st tr qy).nodes.length :=
    by rw [hlen]; exact hlh
  have hls' :
      (stepState pcall0 cparams crypto codec st tr qy).nodes[viewLeader st
      cview hc]!.isSome = true := by rw [hsome _ hlh]; exact hls
  have hlm' := hI'.2.1 _ (cview - 1) ⟨hlh', hls'⟩
  have hsn' := h14
  obtain ⟨hc0, hsn0⟩ := hsn'
  have hnr' : ¬
      ((stepState pcall0 cparams crypto codec st tr qy).nodes[viewLeader st
      cview hc]!.get! (cview - 1)).get!.nvrecv = true := by
    intro hr
    obtain ⟨h', hs'⟩ :=
      leader_receive_proposes pcall0 cparams crypto codec st tr qy
      cview h1 h7 hcv hc
      ⟨hlh, hls, hlm, hsn, hnr⟩ ⟨hlh', hls', hlm', hr⟩ h13 h10
    have :
        (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
        cview h').send.isNone = true := hsn0
    rw [Option.isNone_iff_eq_none] at this
    rw [this] at hs'; simp at hs'
  obtain ⟨⟨hcT, hts⟩, _⟩ := pending_timersSafe st cview h1 h2
    ⟨hcv, hc, hp, hlh, hls, hlm, hnr, hsn, hcs, hvs, hvd, hdel, hsb⟩
  have hnov := timersSafe_no_votes st cview h1 h2 hcT hts
  have hcs' :=
    view_cstable_keep pcall0 cparams crypto codec st tr qy cview h1 h11 hc hcs
      (fun id hid => (hnov id hid).2) hc'
  obtain ⟨hp'', hvsk⟩ :=
    view_vstable_monotone pcall0 cparams crypto codec st tr qy
    (cview - 1) h1 h11 hp
  have hvs' := hvsk hvs
  have hdead :
      (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
      (cview - 1) hp').vdeadline.isSome = true ∧
      (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
        (cview - 1) hp').vdeadline.get! ≤
          (Dafny.IMap.get st.extra (cview - 1) hp).vdeadline.get! := by
    by_cases hloc : ∃ d c l,
        (viewTr pcall0 cparams crypto codec st tr qy (cview - 1)).base =
        .local_ d c l ∧ d < st.nodes.length ∧ st.nodes[d]!.isSome = true
    · obtain ⟨d, c, l, hk, hdh⟩ := hloc
      rcases view_step_honest_cases pcall0 cparams crypto codec st tr qy
          (cview - 1) h1 hp hp' with
        e | ⟨e, _⟩
      · rw [e]; exact ⟨hvd, le_refl _⟩
      rw [e]
      have htl := viewTr_local_at pcall0 cparams crypto codec st tr qy
          (cview - 1) d (by rw [hk])
      have h8' : match tr.base with
          | .local_ dest _ _ => dest < st.nodes.length ∧
                                 st.nodes[dest]!.isSome = true
          | .global _ => False := by
        revert htl
        rcases tr.base with _ | ⟨dest, _, _⟩
        · exact False.elim
        · intro hx; have hx' : d = dest := hx; subst hx'; exact hdh
      have hdk := (viewSt_honest_iff st h1 (cview - 1) hp d).2 hdh
      have hmaj := (h2.2.2.2.2 (cview - 1) hp hvd).2.2
      have hna :=
        view_nodes_after pcall0 cparams crypto codec st tr qy (cview - 1) h1 h8'
        (by dsimp only; rw [hk]; trivial)
      have hnd : ¬ AbstractLogView.AllNewViewDelivered
          ((viewSt st (cview - 1) hp).nodes.set d
          (some (AbstractLogView.nextNodeLocal
            (pcall0 (JoinProgram.codecAt codec (cview - 1))) crypto
            (JoinProgram.codecAt codec (cview - 1)) (viewSt st (cview - 1) hp)
              (viewTr pcall0 cparams crypto codec st tr qy (cview - 1)) d
            (viewSt st (cview - 1) hp).nodes[d]!.get!))) := by
        revert hna
        rcases hb : tr.base with _ | ⟨dest, c0, l0⟩
        · intro hna; exact hna.elim
        rintro ⟨_, _, hdd, hnodes'⟩
        rw [hk] at hdd
        have hdd' : d = dest := hdd
        subst hdd'
        have hg : (viewSt st (cview - 1) hp).nodes[d]!.get! =
            (st.nodes[d]!.get! (cview - 1)).get! := by
          show (ProofBuilder.nodesOverNat st.nodes (cview - 1))[d]!.get! = _
          rw [region_nodesOverNat_get st.nodes d (cview - 1) hdh.2
              (h1.2.1 d (cview - 1) hdh)]; rfl
        rw [hg, ← hnodes']
        intro hall
        apply hnr'
        have hl1 : viewLeader st cview hc <
            (ProofBuilder.nodesOverNat
              (stepState pcall0 cparams crypto codec st tr qy).nodes
              (cview - 1)).length := by
          rw [(nodesOverNat_honest _ hI'.2.1 (cview - 1)
              (viewLeader st cview hc)).1]; exact hlh'
        have hl2 : (ProofBuilder.nodesOverNat
            (stepState pcall0 cparams crypto codec st tr qy).nodes
            (cview - 1))[viewLeader st cview hc]!.isSome = true := by
          rw [(nodesOverNat_honest _ hI'.2.1 (cview - 1)
              (viewLeader st cview hc)).2 hlh']; exact hls'
        have := (AbstractLogView.allNewViewDelivered_iff _).1 hall _ ⟨hl1, hl2⟩
        rw [region_nodesOverNat_get _ _ (cview - 1) hls' hlm'] at this
        exact this
      have hnd' : ¬ AbstractLogView.AllNewViewDelivered
          ((viewSt st (cview - 1) hp).nodes.set d
          (some (AbstractLogView.nextNodeLocal
            (pcall0 (JoinProgram.codecAt codec (cview - 1))) crypto
            (JoinProgram.codecAt codec (cview - 1)) (viewSt st (cview - 1) hp)
              (viewTr pcall0 cparams crypto codec st tr qy (cview - 1)) d
            (viewSt st (cview - 1) hp).nodes[d]!.get!))) := hnd
      exact nextExtra_vdeadline_tighten _ _ _ _ _ d c l hk hdk h11 hvs hmaj
        hvd hnd'
    · have hg :
          match
          (viewTr pcall0 cparams crypto codec st tr qy (cview - 1)).base with
          | .local_ d _ _ =>
             ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome = true)
          | .global _ => True := by
        rcases hk :
            (viewTr pcall0 cparams crypto codec st tr qy (cview - 1)).base with
          g | ⟨d, c, l⟩
        · trivial
        · exact fun hdh => hloc ⟨d, c, l, hk, hdh⟩
      rw [view_vdeadline_frozen pcall0 cparams crypto codec st tr qy
          (cview - 1) h1 hg hp hp']
      exact ⟨hvd, le_refl _⟩
  refine ⟨hcv, hc', hp', ?_⟩
  rw [hlead, hdur, hdl]
  refine ⟨hlh', hls', hlm', hnr', hsn0, hcs', hvs', hdead.1, hdel, ?_⟩
  intro id ⟨hid', hs', hm'⟩
  have hid : id < st.nodes.length := by rw [← hlen]; exact hid'
  have hs : st.nodes[id]!.isSome = true := by rw [← hsome id hid]; exact hs'
  obtain ⟨_, _, _, hmc, _, hfz, _, _, htime, hfresh⟩ :=
    timing_node_step_facts pcall0 cparams crypto codec st tr qy id cview
      h1 h2 ⟨hid, hs⟩
  have hpre := hsb id ⟨hid, hs, hmc⟩
  have hle := hdead.2
  unfold startSlack at hpre ⊢
  by_cases hv0 : (st.nodes[id]!.get! cview).get!.vcproof.isSome = true
  · obtain ⟨e1, e2⟩ := hfz hv0
    rw [iteT hv0] at hpre
    rw [iteT (by rw [e1]; exact hv0), e2]
    unfold Time at *; omega
  · rw [iteF hv0] at hpre
    by_cases hv1 :
        ((stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.get!
        cview).get!.vcproof.isSome = true
    · rw [iteT hv1, hfresh ⟨by simpa using hv0, hv1⟩]
      unfold Time at *; omega
    · rw [iteF hv1]
      unfold Time at *; omega

theorem ast_honest_iff {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P) (d : Nat) :
    (d < (ProofBuilder.semiInterpretStateExtra codec
        (interpretExtra pcall0) interpretNode st).nodes.length ∧
      (ProofBuilder.semiInterpretStateExtra codec
        (interpretExtra pcall0) interpretNode st).nodes[d]!.isSome = true) ↔
    (d < st.nodes.length ∧ st.nodes[d]!.isSome = true) := by
  simp only [ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes_spec]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, by rwa [semiInterpretNodes_is_some _ _ _ _ a] at b⟩
  · rintro ⟨a, b⟩; exact
        ⟨a, by rw [semiInterpretNodes_is_some _ _ _ _ a]; exact b⟩

theorem multiview_extraState_eq {Pr : Type}
    (a b : AbstractLogMultiview.ExtraState Pr)
    (e1 : a.params = b.params) (e2 : a.priv = b.priv)
    (e9 : a.reqs = b.reqs) (e10 : a.proofs = b.proofs) : a = b := by
  cases a; cases b
  simp only at e1 e2 e9 e10
  subst e1 e2 e9 e10
  rfl

theorem transition_extra_eq {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ViewCertsConsistent pcall0 codec st)
    (h5 : AbstractLogView.InitCheckMonotonic pcall0)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (hmc : MultiviewContextStep pcall0 codec st tr) :
    interpretExtra pcall0 codec
      (stepState pcall0 cparams crypto codec st tr qy) =
      AbstractLogMultiview.nextExtra ((interpretPrivateCall pcall0) codec)
        crypto codec
        (ProofBuilder.semiInterpretStateExtra codec (interpretExtra pcall0)
            interpretNode st)
        { base := tr.base, abs := interpretTransition pcall0 cparams crypto
            codec st tr qy } := by
  have hmem' :
      ∀ v, Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
      v :=
    fun v => (stepState_extra_mem pcall0 cparams crypto codec st tr qy v).2
      (h1.1 v)
  apply multiview_extraState_eq
  ·
    have h0 := h1.1 0
    have hp :=
        (view_step_frozen pcall0 cparams crypto codec st tr qy 0 h0 (hmem' 0)).1
    show (interpretExtra pcall0 codec
      (stepState pcall0 cparams crypto codec st tr qy)).params =
      (interpretExtra pcall0 codec st).params
    simp only [interpretExtra, h0, hmem' 0, dite_true, hp]
  · rfl
  ·
    have hr : (interpretTransition pcall0 cparams crypto codec st tr qy).reqs =
        (interpretExtra pcall0 codec
            (stepState pcall0 cparams crypto codec st tr qy)).reqs := rfl
    unfold AbstractLogMultiview.nextExtra
    dsimp only
    rw [hr]
    have hrs :=
        fun r => reqs_step pcall0 cparams crypto codec st tr qy r h1 h2 h5 hqv
    rcases hb : tr.base with g | ⟨dest, c, l⟩
    · ext r
      exact ⟨fun h => (hrs r).2.1 (by rw [hb]; trivial) h, fun h => (hrs r).1 h⟩
    · dsimp only
      ext r
      constructor
      · intro h
        by_cases hold : HeldRequestAt (M1 := M1) (M2 := M2) st r
        · exact .inl hold
        · have h3c := (hrs r).2.2
          rw [hb] at h3c
          exact .inr ⟨h, h3c ⟨hmc, h, hold⟩⟩
      · rintro (h | ⟨h, _⟩)
        · exact (hrs r).1 h
        · exact h
  ·
    have hr :
        (interpretTransition pcall0 cparams crypto codec st tr qy).proofs =
        (interpretExtra pcall0 codec
            (stepState pcall0 cparams crypto codec st tr qy)).proofs := rfl
    unfold AbstractLogMultiview.nextExtra
    dsimp only
    rw [hr]
    have hrs :=
        fun q => proofs_step pcall0 cparams crypto codec st tr qy q h1 h2 h5 hqv
    rcases hb : tr.base with g | ⟨dest, c, l⟩
    · ext q
      exact ⟨fun h => (hrs q).2.1 (by rw [hb]; trivial) h, fun h => (hrs q).1 h⟩
    · dsimp only
      ext q
      constructor
      · intro h
        by_cases hold : HeldProofAt st q
        · exact .inl hold
        · have h3c := (hrs q).2.2
          rw [hb] at h3c
          exact .inr ⟨h, h3c ⟨hmc, h, hold⟩⟩
      · rintro (h | ⟨h, _⟩)
        · exact (hrs q).1 h
        · exact h

theorem transition_invar_step {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (aparams : List (Option LogMultiviewAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query)
    (h1 : Invar pcall0 crypto codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy)
    (hmc : MultiviewContextStep pcall0 codec st tr) :
    Invar pcall0 crypto codec
      (stepState pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨h1, h2', h3, h5, h6, h7, h8, h9, hAP, hCP, hCL, hDV⟩ := h1
  have hq5 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
                             st.nodes[dest]!.isSome = true
      | .global _ => False) → qy.isSome = true := by
    intro h; apply h2.1.mp; revert h
    rcases tr.base with _ | ⟨_, _, _⟩ <;> exact id
  have hI' := (stepState_facts pcall0 cparams crypto codec st tr qy h1).1
  have hch' :=
      changeInvar_step pcall0 cparams crypto codec st tr qy h1 h2' h7 h2
  refine ⟨hI', fun view => certs_consistent_step pcall0 cparams crypto codec st
    tr qy view h1 h2' h2,
    send_invars_step pcall0 cparams crypto codec st tr qy h1 h3 hq5, h5,
    timingInvar_step pcall0 cparams crypto codec st tr qy h1 h6, hch',
    certInvar_step pcall0 cparams crypto codec st tr qy h1 h2' h5 h8 h2,
    (next_firstDormantView pcall0 cparams crypto codec st tr qy h1 h6 h9
      hch').1,
    proofs_certified_step pcall0 cparams crypto codec st tr qy h1 h2' h5 hAP hmc
      h2,
    fun id view => certs_pinned_step pcall0 cparams crypto codec
      st tr qy id view h1 hCP,
    fun id view => certs_linked_step pcall0 cparams crypto codec
      st tr qy id view h1 h2 hCL,
    dormantViewsPristine_step pcall0 cparams crypto codec st tr qy h1 h6 h8 hDV⟩

theorem transitionOk_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (aparams : List (Option LogMultiviewAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) :
    let spec :=
      @AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2) Nonce
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let vx1 := ProofBuilder.treeOverNatVertex LogMultiviewImplementation.pp spec
    let vx2 := AbstractLogMultiview.spec
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt
      crypto codec vx1.ctx0 LogMultiviewImplementation.context (Invar pcall0)
      (interpretExtra pcall0) interpretNode (interpretTransition pcall0 cparams)
      (vx1.extra' crypto codec pcall0)
        (vx2.extra' crypto codec (interpretPrivateCall pcall0))
        (vx1.node' crypto codec pcall0) vx1.Tickp
        (vx1.Qyp crypto codec pcall0) AbstractLogMultiview.HonestContextStep
      st tr qy := by
  intro spec cparams vx1 vx2
  rintro ⟨hinv, hqv, hcs⟩
  intro brtr rtr ast atr st'
  have hmc := multiviewContextStep_of_honest pcall0 codec st tr _ hcs
  have hinv' : Invar pcall0 crypto codec st' :=
    transition_invar_step pcall0 cparams crypto codec aparams st tr qy hinv hqv
      hmc
  obtain ⟨h1, h2, -, h5, -⟩ := hinv
  refine ⟨hinv', ?_⟩
  show interpretExtra pcall0 codec st' =
    AbstractLogMultiview.nextBase ((interpretPrivateCall pcall0) codec)
      crypto codec ast atr
  rw [AbstractLogMultiview.nextBase_old]
  have hab : atr.base = tr.base := rfl
  rw [hab]
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · exact transition_extra_eq pcall0 cparams crypto codec st tr qy h1 h2 h5 hqv
      hmc
  · dsimp only
    by_cases hd : dest < ast.nodes.length ∧ ast.nodes[dest]!.isSome = true
    · rw [iteF (not_not.mpr hd)]
      exact transition_extra_eq pcall0 cparams crypto codec st tr qy h1 h2 h5
        hqv hmc
    ·
      rw [iteT hd]
      have hd' : ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :=
        fun h => hd ((ast_honest_iff pcall0 codec st dest).2 h)
      exact (byzantine_destination_extra_stable pcall0 cparams crypto
        codec st tr qy h1 (by rw [hb]; trivial) (by rw [hb]; exact hd')).2

theorem stepped_viewProof_unseals {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (h1 : InvarAt st)
    (h2 : match tr.base with | .local_ dest _ _ => id =
                              dest | .global _ => False)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : qy.isSome = true)
    (h5 : match tr.base with
          | .local_ _ ctx .interrupt =>
            (match ctx.interrupt () with
             | .send val pay => val.isSome = true →
                 ctx.unseal_ pay () = some val
             | .noop => True)
          | _ => True) :
    let vx1 := childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)
    let brtr :=
      ProofBuilder.restrictTransition LogMultiviewImplementation.context crypto
      codec vx1.ctx0 qy tr.base
    let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
      { base := brtr, abs := tr.abs }
    let node := st.nodes[id]!.get!
    let node' := (vx1.node' crypto codec pcall0) st rtr id node
    let pf := (interpretNodeAt node').vproof
    (interpretNodeAt node).vproof.isNone = true ∧ pf.isSome = true
    →
    match tr.base with
    | .local_ _ ctx _ =>
      (ctx.unseal_ pf.get! ()).isSome = true ∧
          (ctx.unseal_ pf.get! ()).get!.isSome = true
    | .global _ => False := by
  intro vx1 brtr rtr node node' pf ⟨hpre, hpf⟩
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · rw [hb] at h2; exact h2.elim
  rw [hb] at h2 h5
  have h2' : id = dest := h2
  subst h2'
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h4
  have h0 := h1.1 0
  have hnm : Dafny.IMap.Mem node 0 := h1.2.1 id 0 h3
  obtain ⟨hm', hk⟩ :=
      view_node_key_get pcall0 cparams crypto codec st tr (some q)
      id node 0 h0 hnm
  have hiv : ∀ n : Node, (interpretNodeAt n).vproof =
      if Dafny.IMap.Mem n 0 ∧ (n 0).get!.vproof.isSome = true then some (n
                                                                    0).get!.vproof.get!.1
      else none := fun n => rfl
  have hpre' : (node 0).get!.vproof.isSome = false := by
    rw [hiv] at hpre
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    rw [iteT ⟨hnm, hc⟩] at hpre; simp at hpre
  have hpost : (node' 0).get!.vproof.isSome = true ∧
      pf = some (node' 0).get!.vproof.get!.1 := by
    have hpf' := hpf
    simp only [pf, hiv] at hpf' ⊢
    by_cases hc : Dafny.IMap.Mem node' 0 ∧ (node' 0).get!.vproof.isSome = true
    · exact ⟨hc.2, by rw [iteT hc]⟩
    · rw [iteF hc] at hpf'; simp at hpf'
  obtain ⟨hps, hpe⟩ := hpost
  rw [hpe, Option.get!_some]
  rcases hk0 : (viewTr pcall0 cparams crypto codec st tr (some q) 0).base with
    g' | ⟨d', c', l'⟩
  · exfalso
    have e : (node' 0).get! = (node 0).get! := by
      rw [hk, hk0]
      cases g' <;> simp [AbstractLogView.nextNode, hk0]
    rw [e, hpre'] at hps; cases hps
  have hd' := (viewTr_shape pcall0 cparams crypto codec st tr (some q) 0).2.1
  rw [hb, hk0] at hd'
  have hd'' : d' = id := hd'
  subst hd''
  obtain ⟨_, hck⟩ :=
      viewTr_ctx pcall0 cparams crypto codec st tr q 0 d' c l hb h3 d' c' l' hk0
  subst hck
  have e : (node' 0).get! =
      AbstractLogView.nextNodeLocal (pcall0 (JoinProgram.codecAt codec 0))
      crypto (JoinProgram.codecAt codec 0)
      (viewSt st 0 h0) (viewTr pcall0 cparams crypto codec st tr (some q) 0) d'
        (node 0).get! := by
    rw [hk, hk0]
    simp only [AbstractLogView.nextNode, hk0, ↓reduceIte]
  rw [e] at hps ⊢
  obtain ⟨hs, _, _⟩ :=
    nextNodeLocal_vproof_new pcall0 crypto (JoinProgram.codecAt codec 0)
    (viewSt st 0 h0) (viewTr pcall0 cparams crypto codec st tr (some q) 0) d'
      (node 0).get! d'
    (viewCtx codec q c 0) l' hk0 hpre' hps
  simp only [viewCtx, LogMultiviewImplementation.unsealImpl, ↓reduceIte] at hs
  obtain ⟨v, ev, hv, _⟩ := unsealImplZero_inv _ _ hs
  show (c.unseal_ _ ()).isSome = true ∧ (c.unseal_ _ ()).get!.isSome = true
  rw [ev]
  exact ⟨rfl, hv⟩

theorem stepped_start_computed {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (h1 : InvarAt st)
    (h2 : match tr.base with | .local_ dest _ _ => id =
                              dest | .global _ => False)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : qy.isSome = true)
    (h5 : match tr.base with | .local_ _ _ .interrupt => True | _ => False)
    (h6 : match tr.base with
          | .local_ _ ctx _ =>
            (match ctx.interrupt () with
             | .send val _ => val.isSome = true
             | .noop => False)
          | .global _ => False)
    (h7 : Dafny.IMap.Mem st.nodes[id]!.get! 0 ∧
      (st.nodes[id]!.get! 0).get!.vcproof.isNone = true) :
    let vx1 := childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)
    let brtr :=
      ProofBuilder.restrictTransition LogMultiviewImplementation.context crypto
      codec vx1.ctx0 qy tr.base
    let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
      { base := brtr, abs := tr.abs }
    let node := st.nodes[id]!.get!
    let node' := (vx1.node' crypto codec pcall0) st rtr id node
    match tr.base with
    | .local_ _ ctx _ =>
      (match ctx.interrupt () with
       | .send val pay =>
         Dafny.IMap.Mem node' 0 ∧ (node' 0).get!.vcproof = some (pay, val, none)
       | .noop => False)
    | .global _ => False := by
  intro vx1 brtr rtr node node'
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · rw [hb] at h2; exact h2.elim
  rw [hb] at h2 h5 h6
  have h2' : id = dest := h2
  subst h2'
  cases l with
  | interrupt =>
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h4
  have h0 := h1.1 0
  have hnm : Dafny.IMap.Mem node 0 := h1.2.1 id 0 h3
  obtain ⟨hm', hk⟩ :=
      view_node_key_get pcall0 cparams crypto codec st tr (some q)
      id node 0 h0 hnm
  have hsh := (viewTr_shape pcall0 cparams crypto codec st tr (some q) 0).2.2
  rw [hb] at hsh
  have hk0 : (viewTr pcall0 cparams crypto codec st tr (some q) 0).base =
      .local_ id (viewCtx codec q c 0) .interrupt := (hsh h3 q rfl).1 rfl
  have e : (node' 0).get! =
      AbstractLogView.nextNodeLocal (pcall0 (JoinProgram.codecAt codec 0))
      crypto (JoinProgram.codecAt codec 0)
      (viewSt st 0 h0) (viewTr pcall0 cparams crypto codec st tr (some q) 0) id
        (node 0).get! := by
    rw [hk, hk0]
    simp only [AbstractLogView.nextNode, hk0, ↓reduceIte]
  have hvc :
      (AbstractLogView.nextNodeLocal (pcall0 (JoinProgram.codecAt codec 0))
      crypto (JoinProgram.codecAt codec 0)
      (viewSt st 0 h0) (viewTr pcall0 cparams crypto codec st tr (some q) 0) id
        (node 0).get!).vcproof =
      AbstractLogView.voteProofNext (node 0).get!
        (viewTr pcall0 cparams crypto codec st tr (some q) 0) := by
    unfold AbstractLogView.nextNodeLocal; rw [hk0]
  simp only
  revert h6
  rcases hi : c.interrupt () with ⟨val, pay⟩ | _
  · intro hv0
    have hv : val.isSome = true := by simp only [hi] at hv0; exact hv0
    refine ⟨hm', ?_⟩
    rw [e, hvc]
    have hint : (viewCtx codec q c 0).interrupt () =
        .send ((q.fn 0).nextUnused ()) val pay none := by
      simp only [viewCtx, LogMultiviewImplementation.interruptImpl,
          ↓reduceIte, hi, hv]
    have hn : (node 0).get!.vcproof.isSome = false := by
      have h72 : (node 0).get!.vcproof.isNone = true := h7.2
      cases hx : (node 0).get!.vcproof with
      | none => rfl
      | some _ => rw [hx] at h72; cases h72
    unfold AbstractLogView.voteProofNext AbstractLogView.voteProofWake
    rw [hk0]
    simp only [hn, Bool.false_eq_true, ↓reduceIte, hint, true_or, and_self,
        Option.isSome_some]
  · intro h; simp only [hi] at h
  | _ => exact h5.elim

theorem multiview_node_eq (a b : AbstractLogMultiview.Node)
    (e2 : a.time = b.time) (e3 : a.vproof = b.vproof)
    (e4 : a.vcproof = b.vcproof) (e5 : a.committed = b.committed) : a = b := by
  cases a; cases b
  simp only at e2 e3 e4 e5
  subst e2 e3 e4 e5
  rfl

theorem transition_nodeOk_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (aparams : List (Option LogMultiviewAPI.Parameters)) (st : State P)
    (tr : Transition P Nonce) (qy : Option Query) (id : NodeID) :
    let spec :=
      @AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2) Nonce
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let vx1 := ProofBuilder.treeOverNatVertex LogMultiviewImplementation.pp spec
    let vx2 := AbstractLogMultiview.spec
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
      crypto codec vx1.ctx0 LogMultiviewImplementation.context (Invar pcall0)
      (interpretExtra pcall0) interpretNode (interpretTransition pcall0 cparams)
      (vx1.extra' crypto codec pcall0)
        (vx2.extra' crypto codec (interpretPrivateCall pcall0))
        (vx1.node' crypto codec pcall0)
        (vx2.node' crypto codec (interpretPrivateCall pcall0)) vx1.Tickp
        (vx1.Qyp crypto codec pcall0) AbstractLogMultiview.HonestContextStep
      st tr qy id := by
  intro spec cparams vx1 vx2
  unfold ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
  intro brtr rtr ast atr st' evt h n
  obtain ⟨hinv, hqv, hid, hs, hcs⟩ := h
  have hmc := multiviewContextStep_of_honest pcall0 codec st tr _ hcs
  obtain ⟨h1, h2, h3, h5, h6, h7, h8, h9, hAP, -⟩ := hinv
  have hn : n = st.nodes[id]!.get! := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    simp only [n, hx, Option.get_some, Option.get!_some]
  rcases hb : tr.base with g | ⟨dest, c, l⟩
  · rfl
  show interpretNodeAt ((vx1.node' crypto codec pcall0) st rtr id n) =
    AbstractLogMultiview.nextNode ((interpretPrivateCall pcall0) codec) crypto
      codec ast atr id (interpretNodeAt n)
  rw [hn]
  have hab : atr.base = .local_ dest c l := hb
  unfold AbstractLogMultiview.nextNode
  rw [hab]
  dsimp only
  have hmv : ∀ v, Dafny.IMap.Mem st.nodes[id]!.get! v :=
      fun v => h1.2.1 id v ⟨hid, hs⟩
  have hsameview : ∀ v,
      ((vx1.node' crypto codec pcall0) st rtr id st.nodes[id]!.get! v).get! =
      (st.nodes[id]!.get! v).get! →
        (vx1.node' crypto codec pcall0) st rtr id st.nodes[id]!.get! v =
        st.nodes[id]!.get! v := by
    intro v e
    obtain ⟨hm', _⟩ := view_node_key_get pcall0 cparams crypto codec st tr qy id
      st.nodes[id]!.get! v (h1.1 v) (hmv v)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hm'
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmv v)
    have hx' : (vx1.node' crypto codec pcall0) st rtr id st.nodes[id]!.get! v =
        some x := hx
    rw [hx', hy] at e ⊢
    simp only [Option.get!_some] at e
    rw [e]
  by_cases hd : id = dest
  swap
  ·
    rw [iteF hd]
    have hnn : (vx1.node' crypto codec pcall0) st rtr id st.nodes[id]!.get! =
        st.nodes[id]!.get! := by
      funext v
      apply hsameview v
      show (((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).node'
        crypto codec pcall0) st
        { base := ProofBuilder.restrictTransition
            LogMultiviewImplementation.context crypto codec
            (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0
              qy tr.base,
          abs := tr.abs } id st.nodes[id]!.get! v).get! = _
      obtain ⟨_, hk⟩ :=
        view_node_key_get pcall0 cparams crypto codec st tr qy id
        st.nodes[id]!.get! v (h1.1 v) (hmv v)
      rw [hk]
      rcases hk0 : (viewTr pcall0 cparams crypto codec st tr qy v).base with
        g' | ⟨d', c', l'⟩
      · cases g' <;> simp [AbstractLogView.nextNode, hk0]
      · have hd' := (viewTr_shape pcall0 cparams crypto codec st tr qy v).2.1
        rw [hb, hk0] at hd'
        have hd'' : d' = dest := hd'
        have hne : ¬ id = d' := by rw [hd'']; exact hd
        simp [AbstractLogView.nextNode, hk0, hne]
    rw [hnn]
  subst hd
  rw [iteT rfl]
  have hqs : qy.isSome = true := hqv.1.mp (by rw [hb]; exact ⟨hid, hs⟩)
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hqs
  have h0 := h1.1 0
  have hview0 : ((viewTr pcall0 cparams crypto codec st tr (some q) 0).base =
      .global .noop ∧
        ((vx1.node' crypto codec pcall0) st rtr id st.nodes[id]!.get! 0).get! =
        (st.nodes[id]!.get! 0).get!) ∨
      (∃ l', (viewTr pcall0 cparams crypto codec st tr (some q) 0).base =
        .local_ id (viewCtx codec q c 0) l' ∧
        ((vx1.node' crypto codec pcall0) st rtr id st.nodes[id]!.get! 0).get! =
          AbstractLogView.nextNodeLocal (pcall0 (JoinProgram.codecAt codec 0))
            crypto (JoinProgram.codecAt codec 0) (viewSt st 0 h0)
            (viewTr pcall0 cparams crypto codec st tr (some q) 0) id
              (st.nodes[id]!.get! 0).get!) := by
    show ((viewTr pcall0 cparams crypto codec st tr (some q) 0).base =
      .global .noop ∧
      (((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).node'
        crypto codec pcall0) st
        { base := ProofBuilder.restrictTransition
            LogMultiviewImplementation.context crypto codec
            (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0
              (some q) tr.base,
          abs := tr.abs } id st.nodes[id]!.get! 0).get! =
            (st.nodes[id]!.get! 0).get!) ∨
      (∃ l', (viewTr pcall0 cparams crypto codec st tr (some q) 0).base =
        .local_ id (viewCtx codec q c 0) l' ∧
        (((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).node'
          crypto codec pcall0) st
          { base := ProofBuilder.restrictTransition
              LogMultiviewImplementation.context crypto codec
              (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0
                (some q) tr.base,
            abs := tr.abs } id st.nodes[id]!.get! 0).get! =
          AbstractLogView.nextNodeLocal (pcall0 (JoinProgram.codecAt codec 0))
            crypto (JoinProgram.codecAt codec 0) (viewSt st 0 h0)
            (viewTr pcall0 cparams crypto codec st tr (some q) 0) id
              (st.nodes[id]!.get! 0).get!)
    obtain ⟨_, hk⟩ :=
      view_node_key_get pcall0 cparams crypto codec st tr (some q) id
      st.nodes[id]!.get! 0 h0 (hmv 0)
    rw [hk]
    rcases viewTr_local_or_noop pcall0 cparams crypto codec st tr (some q)
        0 id c l hb with
      ⟨d', c', l', hk0⟩ | hk0
    · obtain ⟨hd', hc'⟩ :=
        viewTr_ctx pcall0 cparams crypto codec st tr q 0 id c l hb ⟨hid, hs⟩
        d' c' l' hk0
      subst hd' hc'
      refine .inr ⟨l', hk0, ?_⟩
      rw [hk0]
      simp only [AbstractLogView.nextNode, hk0, ↓reduceIte]
    · exact .inl ⟨hk0, by rw [hk0]⟩
  have hm0' : Dafny.IMap.Mem
      ((vx1.node' crypto codec pcall0) st rtr id st.nodes[id]!.get!) 0 :=
    (view_node_key_get pcall0 cparams crypto codec st tr (some q) id
        st.nodes[id]!.get! 0 h0 (hmv 0)).1
  have hst' :
      (stepState pcall0 cparams crypto codec st tr (some q)).nodes[id]!.get! =
      (vx1.node' crypto codec pcall0) st rtr id st.nodes[id]!.get! :=
    stepNode_is_vertex_node pcall0 cparams crypto codec st tr (some q) id
      (by rw [hb]; trivial) ⟨hid, hs⟩
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr (some q)
  have hh' :
      id < (stepState pcall0 cparams crypto codec st tr (some q)).nodes.length ∧
      (stepState pcall0 cparams crypto codec st tr (some q)).nodes[id]!.isSome =
        true :=
    ⟨by rw [hlen]; exact hid, by rw [hsome id hid]; exact hs⟩
  have hwv : atr.abs.vproof =
      (interpretNodeAt ((vx1.node' crypto codec pcall0) st rtr id
          st.nodes[id]!.get!)).vproof := by
    show (interpretTransition pcall0 cparams crypto codec st tr
        (some q)).vproof = _
    simp only [interpretTransition, hb]
    rw [iteT hh', hst']
  have hwvc : atr.abs.vcproof =
      (interpretNodeAt ((vx1.node' crypto codec pcall0) st rtr id
          st.nodes[id]!.get!)).vcproof := by
    show (interpretTransition pcall0 cparams crypto codec st tr
        (some q)).vcproof = _
    simp only [interpretTransition, hb]
    rw [iteT hh', hst']
  have hiv : ∀ n : Node, (interpretNodeAt n).vproof =
      if Dafny.IMap.Mem n 0 ∧ (n 0).get!.vproof.isSome = true then some (n
                                                                    0).get!.vproof.get!.1
      else none := fun n => rfl
  have hivc : ∀ n : Node, (interpretNodeAt n).vcproof =
      if Dafny.IMap.Mem n 0 ∧ (n 0).get!.vcproof.isSome = true then some (n
                                                                     0).get!.vcproof.get!.1
      else none := fun n => rfl
  have hit : ∀ n : Node, (interpretNodeAt n).time =
      if Dafny.IMap.Mem n 0 then (n 0).get!.time else 0 := fun n => rfl
  have hsh := (viewTr_shape pcall0 cparams crypto codec st tr (some q) 0).2.2
  rw [hb] at hsh
  have hsh' := hsh ⟨hid, hs⟩ q rfl
  apply multiview_node_eq
  ·
    rw [hit, hit, iteT hm0', iteT (hmv 0)]
    rcases hview0 with ⟨hk0, e⟩ | ⟨l', hk0, e⟩
    · rw [e]
      cases l with
      | timeout t => rw [hsh'] at hk0; cases hk0
      | _ => rfl
    · rw [e]
      cases l with
      | timeout t =>
        rw [hsh'] at hk0; cases hk0
        unfold AbstractLogView.nextNodeLocal
        rw [hsh']
        rfl
      | interrupt =>
        have hl' : l' = .interrupt := by
          by_cases hz : (0 : Nat) = 0
          · rw [hsh'.1 hz] at hk0; cases hk0; rfl
          · exact absurd rfl hz
        subst hl'
        unfold AbstractLogView.nextNodeLocal
        rw [hk0]
      | message cr src msg ps =>
        unfold AbstractLogView.nextNodeLocal
        rw [hk0]
        dsimp only
        cases l' with
        | timeout t =>
          exfalso
          obtain ⟨hA, hB, hC⟩ := hsh'
          by_cases hx : ∃ ov, codec.dec msg = some ov ∧
              (ov.1 = 0 ∨ ov.1 + 1 = 0)
          · obtain ⟨ov, he, ho⟩ := hx
            rcases ho with ho | ho
            · rw [hA ov he ho] at hk0; cases hk0
            · exact absurd ho (Nat.succ_ne_zero _)
          · rw [hC hx] at hk0; cases hk0
        | _ => rfl
  ·
    have hpre0 : (interpretNodeAt st.nodes[id]!.get!).vproof.isSome = true →
        (st.nodes[id]!.get! 0).get!.vproof.isSome = true := by
      intro hp; rw [hiv] at hp
      by_contra hc; rw [iteF (fun h => hc h.2)] at hp; simp at hp
    dsimp only
    split_ifs with hA hC
    · have hp0 := hpre0 hA
      have e0 : ((vx1.node' crypto codec pcall0) st rtr id st.nodes[id]!.get!
          0).get!.vproof = (st.nodes[id]!.get! 0).get!.vproof := by
        rcases hview0 with ⟨_, e⟩ | ⟨_, _, e⟩
        · rw [e]
        · rw [e]; exact nextNodeLocal_vproof_keep _ _ _ _ _ _ _ hp0
      rw [hiv, hiv, e0, iteT ⟨hm0', hp0⟩, iteT ⟨hmv 0, hp0⟩]
    · exact hwv.symm
    · have hn : (interpretNodeAt st.nodes[id]!.get!).vproof =
          none := by simpa using hA
      rw [hn]
      by_contra hl
      apply hC
      have hl' : (interpretNodeAt
          ((vx1.node' crypto codec pcall0) st rtr id
              st.nodes[id]!.get!)).vproof.isSome = true := by
        cases hx :
            (interpretNodeAt ((vx1.node' crypto codec pcall0) st rtr id
                st.nodes[id]!.get!)).vproof
        · exact absurd hx hl
        · rfl
      have h5' : match tr.base with
          | .local_ _ ctx .interrupt =>
            (match ctx.interrupt () with
             | .send val pay => val.isSome = true →
                                 ctx.unseal_ pay () = some val
             | .noop => True)
          | _ => True := by
        have hB := (multiviewContextStep_local pcall0 codec st tr id c l hb
            ⟨hid, hs⟩ hmc).2.2.1
        revert hB
        unfold AbstractLogMultiview.ValidContextInterrupt
        rw [hb]
        cases l with
        | interrupt =>
          dsimp only
          generalize c.interrupt () = x
          cases x <;> exact fun h => h
        | _ => intro _; trivial
      have hsv := stepped_viewProof_unseals pcall0 cparams crypto codec st
        tr (some q) id h1
        (by rw [hb]) ⟨hid, hs⟩ rfl h5' ⟨by simpa using hA, hl'⟩
      split at hsv
      next d' ctx' l'' heq =>
        rw [hb] at heq
        injection heq with _ hc _
        subst hc
        rw [hwv]
        exact ⟨hl', fun _ => hsv⟩
      · exact hsv.elim
  ·
    dsimp only
    split_ifs with hA hB hC
    · have hp0 : (st.nodes[id]!.get! 0).get!.vcproof.isSome = true := by
        rw [hivc] at hA
        by_contra hc; rw [iteF (fun h => hc h.2)] at hA; simp at hA
      have e0 : ((vx1.node' crypto codec pcall0) st rtr id st.nodes[id]!.get!
          0).get!.vcproof = (st.nodes[id]!.get! 0).get!.vcproof := by
        rcases hview0 with ⟨_, e⟩ | ⟨l', hk0, e⟩
        · rw [e]
        · rw [e]
          have hv : (AbstractLogView.nextNodeLocal
              (pcall0 (JoinProgram.codecAt codec 0)) crypto
              (JoinProgram.codecAt codec 0) (viewSt st 0 h0)
                (viewTr pcall0 cparams crypto codec st tr (some q) 0) id
              (st.nodes[id]!.get! 0).get!).vcproof =
              AbstractLogView.voteProofNext (st.nodes[id]!.get! 0).get!
                (viewTr pcall0 cparams crypto codec st tr (some q) 0) := by
            unfold AbstractLogView.nextNodeLocal; rw [hk0]
          rw [hv]
          exact voteProofNext_keep _ _ hp0
      rw [hivc, hivc, e0, iteT ⟨hm0', hp0⟩, iteT ⟨hmv 0, hp0⟩]
    ·
      have hn0 : (st.nodes[id]!.get! 0).get!.vcproof.isNone = true := by
        cases hx : (st.nodes[id]!.get! 0).get!.vcproof with
        | none => rfl
        | some _ =>
          exfalso; apply hA; rw [hivc, iteT ⟨hmv 0, by rw [hx]; rfl⟩]; rfl
      obtain ⟨hi, hsv⟩ := hB
      cases l with
      | interrupt =>
        have hsc :=
          stepped_start_computed pcall0 cparams crypto codec st tr (some q) id
          h1 (by rw [hb]) ⟨hid, hs⟩ rfl (by rw [hb]; trivial)
            (by rw [hb]; exact hsv) ⟨hmv 0, hn0⟩
        split at hsc
        next d' ctx' l'' heq =>
          rw [hb] at heq
          injection heq with _ hc _
          subst hc
          revert hsv hsc
          generalize c.interrupt () = x
          cases x with
          | send val pay =>
            intro _ ⟨hm', e⟩
            have e' :
                ((vx1.node' crypto codec pcall0) st rtr id st.nodes[id]!.get!
                0).get!.vcproof = some (pay, val, none) := e
            have hm'' : Dafny.IMap.Mem
                  ((vx1.node' crypto codec pcall0) st rtr id st.nodes[id]!.get!)
                  0 := hm'
            rw [hivc, iteT ⟨hm'', by rw [e']; rfl⟩, e']
            rfl
          | noop => intro h; exact h.elim
        · exact hsc.elim
      | _ => exact hi.elim
    · exact hwvc.symm
    · have hn : (interpretNodeAt st.nodes[id]!.get!).vcproof =
          none := by simpa using hA
      rw [hn]
      rw [hwvc] at hC
      simpa using hC
  ·
    dsimp only
    have hev : EnumeratedNetwork.transitionEvent crypto tr.base =
        EnumeratedNetwork.transitionEvent crypto (.local_ id c l) := by rw [hb]
    have hncs :=
      node_certificate_stable pcall0 cparams crypto codec st tr (some q)
      id h1 hqv (by rw [hb]) ⟨hid, hs⟩ hAP
    split at hncs
    next d' ctx' l'' heq =>
      rw [hb] at heq
      injection heq with _ hc hl
      subst hc hl
      rw [hev] at hncs
      exact hncs
    next g heq =>
      rw [hb] at heq; cases heq

theorem no_null_certificateAt_committing_view {P : Type} (st : State P)
    (view : View) (id : NodeID) (h1 : InvarAt st) (h3 : AllCertsPinned st)
    (h4 : AllCertsLinked st) (h5 : HonestSendsNonNull st)
    (h6 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h7 : ExtraAboutToCommitAt st.extra view)
    (h8 : ¬ NodeCommitted st.nodes[id]!.get!) :
    Dafny.IMap.Mem st.nodes[id]!.get! view ∧
    (st.nodes[id]!.get! view).get!.ccert.isNone = true := by
  have hm := h1.2.1 id view h6
  refine ⟨hm, ?_⟩
  cases hc : (st.nodes[id]!.get! view).get!.ccert with
  | none => rfl
  | some x =>
    exfalso
    obtain ⟨h, hs, hp, _, _⟩ := h7
    have hcs : (st.nodes[id]!.get! view).get!.ccert.isSome =
        true := by rw [hc]; rfl
    obtain ⟨_, hpin⟩ := h3 id view h ⟨h6.1, h6.2, hm, hcs⟩
    have hnn := h5 view h ⟨hs, hp⟩
    have hx : (st.nodes[id]!.get! view).get!.ccert.get!.isSome =
        true := by rw [hpin]; exact hnn
    obtain ⟨hv1, hv2⟩ := h4 id view ⟨h6.1, h6.2, hm, hcs, hx⟩
    exact h8 ⟨view, hm, hv1, hv2⟩

theorem region_stable_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (view : View) (dest : NodeID) (h1 : InvarAt st)
    (h2 : TimingInvar st) (h3 : ViewCertsConsistent pcall0 codec st)
    (h4 : AbstractLogView.InitCheckMonotonic pcall0)
    (h5 : AllProofsCertified pcall0 codec st)
    (h7 : AllCertsPinned st) (h8 : AllCertsLinked st)
    (h9 : HonestSendsNonNull st) (h10 : MultiviewContextStep pcall0 codec st tr)
    (h11 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h12 : st.stable = true)
    (h13 : RegionAt st view)
    (h14 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
      ¬ NodeCommitted st.nodes[dest]!.get!) :
    RegionAt (stepState pcall0 cparams crypto codec st tr qy) view := by
  obtain ⟨h, hat, hcs, hdel, hts⟩ := h13
  have hmem' :
      ∀ v, Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
      v :=
    fun v => (stepState_extra_mem pcall0 cparams crypto codec st tr qy v).2
      (h1.1 v)
  have h' := hmem' view
  obtain ⟨_, hdl, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  have hpar :=
      (view_step_frozen pcall0 cparams crypto codec st tr qy view h h').1
  have hdur :
      viewDuration (stepState pcall0 cparams crypto codec st tr qy) view h' =
      viewDuration st view h := by
    simp only [viewDuration, hpar, hlen]
  have hat' :=
    ((viewAboutToCommit_stable pcall0 cparams crypto codec st tr qy h1 h3
    h4 h11) h10).1 h5
  have hnov := timersSafe_no_votes st view h1 h2 h hts
  obtain ⟨hdm, hdc⟩ :=
    no_null_certificateAt_committing_view st view dest h1 h7 h8 h9
    ⟨h14.1, h14.2.1⟩ hat h14.2.2
  refine ⟨h', hat'.1 h12 view hat, ?_, by rw [hdl, hdur]; exact hdel, ?_⟩
  ·
    rcases view_step_honest_cases pcall0 cparams crypto codec st tr qy view h1 h
      h' with e | ⟨e, hdh⟩
    · rw [e]; exact hcs
    rw [e]
    have hcs' : (viewSt st view h).extra.cstable = true := hcs
    rcases hk : (viewTr pcall0 cparams crypto codec st tr qy
        view).base with g | ⟨d, c, l⟩
    · unfold AbstractLogView.nextExtra
      simp only [hk]
      exact hcs'
    rw [hk] at hdh
    refine nextExtra_cstable_keep _ _ _ _ _ d c l hk h12 hcs' (fun hdk => ?_)
    show ¬ (ProofBuilder.nodesOverNat st.nodes view)[d]!.get!.vcsent = true
    rw [region_nodesOverNat_get st.nodes d view hdh.2 (h1.2.1 d view hdh)]
    exact (hnov d hdh).2
  ·
    intro id ⟨hid', hs', hm'⟩
    have hid : id < st.nodes.length := by rw [← hlen]; exact hid'
    have hs : st.nodes[id]!.isSome = true := by rw [← hsome id hid]; exact hs'
    have hpre := hts id ⟨hid, hs, h1.2.1 id view ⟨hid, hs⟩⟩
    obtain ⟨_, _, _, hm0, _, hfz, _, _, htime, hfresh⟩ :=
      timing_node_step_facts pcall0 cparams crypto codec st tr qy id view
        h1 h2 ⟨hid, hs⟩
    rw [hdur]
    unfold AbstractLogView.DelayOk AbstractLogView.delayLowerBound
      AbstractLogView.synchronizationTolerance at hdel
    rcases stepState_time pcall0 cparams crypto codec st tr
        qy with et | ⟨hb, htp, et⟩
    · rw [et]
      by_cases hv0 : (st.nodes[id]!.get! view).get!.vcproof.isSome = true
      · obtain ⟨e1, e2⟩ := hfz hv0
        rw [iteT hv0] at hpre
        rw [iteT (by rw [e1]; exact hv0), e2]
        exact hpre
      · rw [iteF hv0] at hpre
        by_cases hv1 :
            ((stepState pcall0 cparams crypto codec st tr qy).nodes[id]!.get!
            view).get!.vcproof.isSome = true
        · rw [iteT hv1, hfresh ⟨by simpa using hv0, hv1⟩]
          unfold Time at *; omega
        · rw [iteF hv1]
          unfold Time at *; omega
    ·
      have hn :
          (stepState pcall0 cparams crypto codec st tr qy).nodes = st.nodes :=
        (stepState_nodes_cases pcall0 cparams crypto codec st tr qy).1
          (by rw [hb]; trivial)
      rw [et]
      simp only [hn]
      have hmv := h1.2.1 id view ⟨hid, hs⟩
      have ht :=
          (tickp_nodeTickOk pcall0 cparams crypto codec st view h htp).2.2 h12
          id
      dsimp only [viewSt] at ht
      rw [AbstractLogView.nodeTickOk_iff] at ht
      dsimp only at ht
      have hg := region_nodesOverNat_get st.nodes id view hs hmv
      have hlen0 : id < (ProofBuilder.nodesOverNat st.nodes view).length := by
        rw [(nodesOverNat_honest st h1.2.1 view id).1]; exact hid
      obtain ⟨ht1, ht2⟩ := ht ⟨hlen0, by rw [hg]; rfl⟩
      rw [hg, Option.get!_some] at ht1 ht2
      have hlen1 : (ProofBuilder.nodesOverNat st.nodes view).length =
          st.nodes.length := (nodesOverNat_honest st h1.2.1 view id).1
      by_cases hv0 : (st.nodes[id]!.get! view).get!.vcproof.isSome = true
      · rw [iteT hv0] at hpre ⊢
        rcases Nat.lt_or_ge st.time
          ((st.nodes[id]!.get! view).get!.start + viewDuration st view h)
          with hlt | hge
        · exact hlt
        · exfalso
          have heq :
              (st.nodes[id]!.get! view).get!.start + viewDuration st view h =
              st.time := le_antisymm hge hpre
          obtain ⟨_, _, _, _, hcm⟩ := hat
          have hall := ht2 ⟨hcm, hcs, hv0, by rw [hlen1]; exact heq⟩
          have hd := (AbstractLogView.nodeCommittedAt_iff _ _).1 (hall dest)
          have hdl0 :
              dest < (ProofBuilder.nodesOverNat st.nodes view).length := by
            rw [hlen1]; exact h14.1
          have hdg := region_nodesOverNat_get st.nodes dest view h14.2.1 hdm
          have := hd ⟨hdl0, by rw [hdg]; rfl⟩
          rw [hdg, Option.get!_some] at this
          rw [Option.isNone_iff_eq_none] at hdc
          rw [hdc] at this; cases this
      · rw [iteF hv0] at hpre ⊢
        unfold viewDuration at *
        unfold Time at *
        omega

theorem commit_delivers_the_proposal {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (xview : View) (dest : NodeID) (h1 : InvarAt st) (h2 : TimingInvar st)
    (h5 : AllProofsCertified pcall0 codec st)
    (h7 : AllCertsPinned st) (h8 : AllCertsLinked st)
    (h9 : HonestSendsNonNull st) (h12 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
        codec pcall0) st tr.base qy)
    (h13 : st.stable = true)
    (h14 : RegionAt st xview)
    (h15 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
      ¬ NodeCommitted st.nodes[dest]!.get!)
    (h16 : ∃ hx : Dafny.IMap.Mem st.extra xview,
      let trk := viewTr pcall0 cparams crypto codec st tr qy xview
      let codeck := JoinProgram.codecAt codec xview
      AbstractLogView.FairHelper (pcall0 codeck) crypto codeck (.commitF dest)
        (viewSt st xview hx) trk) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    match tr.base with
    | .local_ d ctx (.message _ _ _ _) =>
      d = dest ∧
      (match evt with | .message _ _ => True | _ => False) ∧
      AbstractLogMultiview.CommitReceiveTransitionOk codec
        (interpretPrivateCall pcall0 codec)
        (interpretExtra pcall0 codec st) dest evt ctx.unseal_
    | _ => False := by
  intro evt
  obtain ⟨hx, hfair⟩ := h16
  obtain ⟨hr, hat, hcs, _, hts⟩ := h14
  obtain ⟨hdl, hds, hnc⟩ := h15
  have hdk := (viewSt_honest_iff st h1 xview hx dest).2 ⟨hdl, hds⟩
  have hnov := timersSafe_no_votes st xview h1 h2 hr hts
  obtain ⟨hdm, hdc⟩ :=
      no_null_certificateAt_committing_view st xview dest h1 h7 h8 h9
      ⟨hdl, hds⟩ hat hnc
  have hget : ∀ d, d < st.nodes.length ∧ st.nodes[d]!.isSome = true →
      (viewSt st xview hx).nodes[d]!.get! = (st.nodes[d]!.get! xview).get! := by
    intro d hd
    show (ProofBuilder.nodesOverNat st.nodes xview)[d]!.get! = _
    rw [region_nodesOverNat_get st.nodes d xview hd.2 (h1.2.1 d xview hd)]; rfl
  obtain ⟨_, hsd, hsp, hse, hcm⟩ := hat
  rw [AbstractLogView.fairHelper_old] at hfair
  have hconc := hfair ⟨?_, hdk.1, hdk.2, by rw [hget dest ⟨hdl, hds⟩]; exact
                                                 hdc, hsd, hsp, hse,
    hcm, hcs, h13⟩
  rotate_left
  · rcases (viewTr pcall0 cparams crypto codec st tr qy
        xview).base with g | ⟨d, c, l⟩
    · trivial
    · intro hd
      have hd' := (viewSt_honest_iff st h1 xview hx d).1 hd
      rw [hget d hd']
      exact (hnov d hd').2
  have hsh := viewTr_shape pcall0 cparams crypto codec st tr qy xview
  rcases hk : (viewTr pcall0 cparams crypto codec st tr qy xview).base with
    g | ⟨d, ck, lk⟩
  · rw [hk] at hconc; exact hconc.elim
  rw [hk] at hconc
  obtain ⟨hlm, hdd, hcr⟩ := hconc
  subst hdd
  rcases hb : tr.base with g | ⟨d0, c, l⟩
  · have h1' := hsh.1
    rw [hb] at h1'
    have h1'' : (viewTr pcall0 cparams crypto codec st tr qy xview).base =
        .global g := h1'
    rw [hk] at h1''; cases h1''
  have h2' := hsh.2.1
  rw [hb, hk] at h2'
  have hd0 : d = d0 := h2'
  subst hd0
  have hqs : qy.isSome = true := h12.1.mp (by rw [hb]; exact ⟨hdl, hds⟩)
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hqs
  have hqv := h12.2 q rfl
  rw [hb] at hqv
  obtain ⟨cr, src, msg, ps, ov, hl, hd, hov, hk'⟩ :=
    viewTr_message pcall0 cparams crypto codec st tr q
    xview d c l hb ⟨hdl, hds⟩ (by rw [hk]; cases lk <;> trivial)
  subst hl hov
  rw [hk] at hk'
  injection hk' with _ hck hlk
  subst hck hlk
  have hqv' :
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp crypto
          codec pcall0) st d
      (.message msg (EnumeratedNetwork.signMessages crypto ps src)) q := hqv
  obtain ⟨_, hac2, hac3⟩ :=
    multiview_commit_dispatch pcall0 cparams crypto codec st d
    (.message msg (EnumeratedNetwork.signMessages crypto ps src)) q c.unseal_ h1 h5
      ⟨hdl, hds⟩ hqv' trivial
  obtain ⟨hk'', hac⟩ := hac2 ov hd
  have hcr' : ((pcall0 (JoinProgram.codecAt codec ov.1)).commit
      (LogMultiviewImplementation.unsealImpl q ov.1 c.unseal_)
      (Dafny.IMap.get st.extra ov.1 hk'').priv d msg
        (EnumeratedNetwork.signMessages crypto ps src)).isSome = true ∧
      ((pcall0 (JoinProgram.codecAt codec ov.1)).commit
      (LogMultiviewImplementation.unsealImpl q ov.1 c.unseal_)
      (Dafny.IMap.get st.extra ov.1 hk'').priv d msg
        (EnumeratedNetwork.signMessages crypto ps src)).get!.2.2 =
        (Dafny.IMap.get st.extra ov.1 hk'').send.get!.1 := by
    unfold AbstractLogView.CommitReceiveTransitionOk at hcr
    exact ⟨hcr.1, hcr.2.2.2.2⟩
  have hnn := h9 ov.1 hk'' ⟨hsd, hsp⟩
  dsimp only at hac
  rw [iteT hcr'.1, hcr'.2] at hac
  obtain ⟨r, hr, hr1⟩ := hac3 ⟨by rw [hac]; rfl, by rw [hac]; exact hnn⟩
  refine ⟨rfl, ?_, ?_⟩
  · show (match EnumeratedNetwork.transitionEvent crypto
        tr.base with | .message _ _ => True | _ => False)
    rw [hb]; trivial
  · show AbstractLogMultiview.CommitReceiveTransitionOk codec
      (interpretPrivateCall pcall0 codec) (interpretExtra pcall0 codec st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) c.unseal_
    rw [hb]
    have hcm : (interpretPrivateCall pcall0 codec).commit c.unseal_
        (interpretExtra pcall0 codec st).priv
        d msg (EnumeratedNetwork.signMessages crypto ps src) =
        some (Dafny.IMap.get st.extra ov.1 hk'').send.get!.1 := hac
    show ((interpretPrivateCall pcall0 codec).commit c.unseal_
        (interpretExtra pcall0 codec st).priv
        d msg (EnumeratedNetwork.signMessages crypto ps src)).isSome = true ∧
      ((interpretPrivateCall pcall0 codec).commit c.unseal_
        (interpretExtra pcall0 codec st).priv
        d msg (EnumeratedNetwork.signMessages crypto ps src)).get!.isSome = true ∧
      ∃ r, r ∈ (interpretExtra pcall0 codec st).reqs ∧ r.1 =
          ((interpretPrivateCall pcall0 codec).commit c.unseal_
          (interpretExtra pcall0 codec st).priv
          d msg (EnumeratedNetwork.signMessages crypto ps src)).get!
    rw [hcm]
    refine ⟨rfl, hnn, r, hr, ?_⟩
    rw [hr1, hac]

def ChildNowCommitOkAt {M1 M2 P : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P) (id : NodeID)
    (evt : Event) (qy : Query) (unseal_ : LogMultiviewAPI.UnsealQ) : Prop :=
  match evt with
  | .message msg sigs =>
    ∀ ov, codec.dec msg = some ov →
      ∀ h : Dafny.IMap.Mem st.extra ov.1,
        id < st.nodes.length ∧ st.nodes[id]!.isSome = true
        →
        let view := ov.1
        let res := (qy.fn view).nowCommit
          (LogMultiviewImplementation.unsealImpl qy view unseal_)
        let ccall := (pcall0 (JoinProgram.codecAt codec view)).commit
          (stateUnseal pcall0 codec st.extra view unseal_)
          (Dafny.IMap.get st.extra view h).priv id msg sigs
        (res.isSome = true → ccall.isSome = true ∧
            ccall.get!.2.2 = res.get!.2) ∧
        (res.isSome = true ∧ res.get!.2.isSome = true →
          ∃ r, r ∈ interpretReqs (M1 := M1) (M2 := M2) st ∧ r.1 = res.get!.2) ∧
        (ccall.isSome = true → res.isSome = true ∧ res.get!.2 = ccall.get!.2.2)
  | _ => True

theorem child_query_nowCommit {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query) (h1 : InvarAt st)
    (h3 : AllProofsCertified pcall0 codec st)
    (h4 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h5 : ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st id evt qy) :
    ∀ unseal_ : LogMultiviewAPI.UnsealQ,
      ChildNowCommitOkAt pcall0 codec st id evt qy unseal_ := by
  intro unseal_
  have hval := child_nowCommit_value pcall0 cparams crypto codec st id evt qy
      unseal_ h1 h4 h5
  have hsu : ∀ v, stateUnseal pcall0 codec st.extra v unseal_ =
      LogMultiviewImplementation.unsealImpl qy v unseal_ := fun v =>
    funext fun pf => RuntimeLibrary.FutureOption.ext <| funext fun u => by
      cases u; exact stateUnseal_is_impl pcall0 cparams crypto codec st id evt
          qy v unseal_ pf h1 h4 h5
  unfold ChildNowCommitOkAt
  revert hval h5
  cases evt with
  | message msg sigs =>
    intro h5 hval ov hd h _
    have hv := hval ov hd h
    simp only at hv ⊢
    refine
        ⟨fun hr => ⟨(hv hr).1, (hv hr).2.1⟩, fun ⟨hr, hr2⟩ => ?_, fun hc => ?_⟩
    · obtain ⟨_, _, pf, hpf⟩ := hv hr
      obtain ⟨rpf, hrq⟩ :=
        viewValue_is_request_q pcall0 cparams crypto codec st id _ qy ov.1
        (_, pf) h1 h3 h4 h5 h hpf hr2
      exact ⟨_, hrq, rfl⟩
    ·
      rw [hsu] at hc ⊢
      have hq :=
          queryValid_at_view pcall0 cparams crypto codec st id _ qy h5 ov.1 h
      have hd' := viewSt_honest st h1 ov.1 h id h4
      have hnc := hq.1 (honestNode_iff_guard.2 hd')
          (LogMultiviewImplementation.unsealImpl qy ov.1 unseal_)
      have hev : JoinProgram.eventFor ov.1 codec.dec (.message msg sigs) =
          .message msg sigs := by simp [JoinProgram.eventFor, hd]
      rw [hev] at hnc
      exact hnc.2 hc
  | _ => intros; trivial

theorem query_nowCommitOk {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (id : NodeID) (evt : Event) (qy : Query)
    (h1 : InvarAt st) (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
 (h4 : AllProofsCertified pcall0 codec st)
    (h5 : ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st id evt qy) :
    let apcall := interpretPrivateCall pcall0 codec
    let ast := ProofBuilder.semiInterpretStateExtra codec
      (interpretExtra pcall0) interpretNode st
    let iqy := LogMultiviewImplementation.interface codec evt qy
    ∀ unseal_ : LogMultiviewAPI.UnsealQ,
      AbstractLogMultiview.NowCommitOkAt codec apcall ast id evt
        (iqy.nowCommit unseal_) unseal_ := by
  intro apcall ast iqy unseal_
  have hc := child_query_nowCommit pcall0 cparams crypto codec st id evt qy h1
      h4 h2 h5 unseal_
  have hnc : iqy.nowCommit unseal_ =
      LogMultiviewImplementation.nowCommitHelper codec evt qy unseal_ := rfl
  rw [hnc]
  unfold ChildNowCommitOkAt at hc
  rw [AbstractLogMultiview.nowCommitOkAt_old]
  cases evt with
  | message msg sigs =>
    cases hd : codec.dec msg with
    | none =>
      have hn : LogMultiviewImplementation.nowCommitHelper codec
          (.message msg sigs) qy unseal_ =
          none := by simp [LogMultiviewImplementation.nowCommitHelper, hd]
      rw [hn]
      refine ⟨fun h => by
          simp at h, fun h => by simp at h, fun ⟨_, _, _, hcr⟩ => ?_⟩
      exfalso
      have : (apcall.commit unseal_ ast.extra.priv id msg sigs).isSome = true :=
          hcr.1
      simp [apcall, interpretPrivateCall, interpretCommit, hd] at this
    | some ov =>
      have hm := h1.1 ov.1
      obtain ⟨c1, c2, c3⟩ := hc ov hd hm h2
      have hn : LogMultiviewImplementation.nowCommitHelper codec
          (.message msg sigs) qy unseal_ = (qy.fn ov.1).nowCommit
            (LogMultiviewImplementation.unsealImpl qy ov.1 unseal_) := by
        simp [LogMultiviewImplementation.nowCommitHelper, hd]
      rw [hn]
      have hac : apcall.commit unseal_ ast.extra.priv id msg sigs =
          (if ((pcall0 (JoinProgram.codecAt codec ov.1)).commit
              (stateUnseal pcall0 codec st.extra ov.1 unseal_)
              (Dafny.IMap.get st.extra ov.1 hm).priv id msg sigs).isSome = true
           then some ((pcall0 (JoinProgram.codecAt codec ov.1)).commit
              (stateUnseal pcall0 codec st.extra ov.1 unseal_)
              (Dafny.IMap.get st.extra ov.1 hm).priv id msg sigs).get!.2.2
           else none) := by
        simp only [apcall, ast, interpretPrivateCall, interpretCommit, hd,
                   ProofBuilder.semiInterpretStateExtra,
          interpretExtra, interpretPrivate, hm, not_true_eq_false, ↓reduceDIte]
      refine ⟨fun hr => ?_, fun hr => c2 hr, fun ⟨_, _, _, hcr⟩ => ?_⟩
      · show apcall.commit unseal_ ast.extra.priv id msg sigs = _
        rw [hac, iteT (c1 hr).1, (c1 hr).2]
      · have hcs :
            (apcall.commit unseal_ ast.extra.priv id msg sigs).isSome = true :=
            hcr.1
        have hcv :
            (apcall.commit unseal_ ast.extra.priv id msg sigs).get!.isSome =
            true := hcr.2.1
        rw [hac] at hcs hcv
        by_cases hcc : ((pcall0 (JoinProgram.codecAt codec ov.1)).commit
            (stateUnseal pcall0 codec st.extra ov.1 unseal_)
            (Dafny.IMap.get st.extra ov.1 hm).priv id msg sigs).isSome = true
        · rw [iteT hcc] at hcv
          obtain ⟨r1, r2⟩ := c3 hcc
          refine ⟨r1, ?_⟩
          rw [r2]; simpa using hcv
        · rw [iteF hcc] at hcs; simp at hcs
  | _ =>
    have hn : ∀ e : Event, (∀ msg sigs, e ≠ .message msg sigs) →
        LogMultiviewImplementation.nowCommitHelper codec e qy unseal_ =
          none := by
      intro e he
      cases e with
      | message msg sigs => exact absurd rfl (he msg sigs)
      | _ => rfl
    refine ⟨fun h => by rw [hn _ (fun _ _ h => by cases h)] at h; simp at h,
      fun h => by rw [hn _ (fun _ _ h => by cases h)] at h; simp at h,
      fun ⟨_, _, _, hcr⟩ => hcr.elim⟩

theorem queryOk_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (aparams : List (Option LogMultiviewAPI.Parameters)) (st : State P)
    (id : NodeID) (evt : Event) (qy : Query) :
    let spec :=
      @AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2) Nonce
    let vx1 := ProofBuilder.treeOverNatVertex LogMultiviewImplementation.pp spec
    let vx2 := AbstractLogMultiview.spec
    ProofBuilder.TransparentSemiReducedConditionsQueryAt
      crypto codec (Invar pcall0) (vx1.Qyp crypto codec pcall0)
        (vx2.Qyp crypto codec (interpretPrivateCall pcall0))
        (interpretExtra pcall0) interpretNode
      LogMultiviewImplementation.interface st id evt qy := by
  intro spec vx1 vx2
  rintro ⟨hinv, hq⟩
  show AbstractLogMultiview.QueryValid ((interpretPrivateCall pcall0) codec)
    codec
    (ProofBuilder.semiInterpretStateExtra codec (interpretExtra pcall0)
        interpretNode st) id evt
    (LogMultiviewImplementation.interface codec evt qy)
  rw [AbstractLogMultiview.queryValid_old]
  split_ifs with hc
  · obtain ⟨hid, hs⟩ := hc
    obtain ⟨hI, -, -, -, -, -, -, -, hAP, -⟩ := hinv
    exact query_nowCommitOk pcall0
      (ProofBuilder.mapParams Function_.identity aparams) crypto codec st
      id evt qy hI
      ((ast_honest_iff pcall0 codec st id).1 ⟨hid, hs⟩) hAP hq

def CountdownHyp {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (dest : NodeID) : Prop :=
  InvarAt st ∧
  TimingInvar st ∧
  ChangeInvar st ∧
  CertInvar pcall0 codec st ∧
  DormantInvar st ∧
  ViewCertsConsistent pcall0 codec st ∧
  HonestSendsNonNull st ∧
  AbstractLogView.InitCheckMonotonic pcall0 ∧
  AllCertsPinned st ∧
  AllCertsLinked st ∧
  AllProofsCertified pcall0 codec st ∧
  DormantViewsPristine st ∧
  MultiviewContextStep pcall0 codec st tr ∧
  ProofBuilder.QueryValidity crypto codec
    ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
      crypto codec pcall0) st tr.base qy ∧
  (match tr.base with
   | .local_ d ctx _ =>
     d < st.nodes.length ∧ st.nodes[d]!.isSome = true →
         (ctx.request ()).isSome = true
   | .global _ => True) ∧
  st.stable = true ∧
  dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
  ¬ NodeCommitted st.nodes[dest]!.get! ∧
  Dafny.IMap.Mem st.nodes[dest]!.get! 0 ∧
      (st.nodes[dest]!.get! 0).get!.vcproof.isSome = true

def CountdownGoal {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (atask : AbstractLogMultiview.Task) : Prop :=
  let vx := childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)
  let brtr :=
    ProofBuilder.restrictTransition LogMultiviewImplementation.context crypto
    codec vx.ctx0 qy tr.base
  let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
    { base := brtr, abs := tr.abs }
  let st' := stepState pcall0 cparams crypto codec st tr qy
  let m := measure_ codec atask st
  let m' := measure_ codec atask st'
  Orders.NatNat m'.1 m.1 ∨
  (¬ ProofBuilder.Fair vx.Tickp (vx.Fair crypto codec pcall0) m.2 st rtr ∧
      m.1 = m'.1 ∧ m.2 = m'.2)

theorem measure_tiers {M1 M2 P : Type} (codec : Codec.Bytes (Message M1 M2))
    (atask : AbstractLogMultiview.Task) (st : State P) (h1 : InvarAt st)
    (h2 : st.stable = true) (h3 : ¬ SomeRegion st)
    (h4 : ExistsDormantView st.nodes) (h5 : firstDormantView st ≥ 1) :
    let dview := firstDormantView st
    let cview : View := dview - 1
    let first := SeqUtil.find (AbstractLogView.seqHonest st.nodes)
    let m := measure_ codec atask st
    ∃ h : Dafny.IMap.Mem st.extra cview, m.1.1 ≥ 2 ∧
      (¬ SyncOk st → m.1 = (8, 0) ∧ m.2 = .tickF) ∧
      (SyncOk st ∧ ¬ (Dafny.IMap.get st.extra cview h).vstable = true →
        m.1 = (6, 0) ∧ m.2 = .extraF (cview, .terminateF first)) ∧
      (SyncOk st ∧ (Dafny.IMap.get st.extra cview h).vstable = true ∧
       ¬ AbstractLogView.DelayOk st.delay (viewDuration st cview h) →
        m.1 = (5, delayOkMeasure st cview) ∧
          m.2 = .extraF (cview, .terminateF first)) ∧
      (SyncOk st ∧ (Dafny.IMap.get st.extra cview h).vstable = true ∧
       AbstractLogView.DelayOk st.delay (viewDuration st cview h) ∧
        Pending st cview →
        let pview : View := cview - 1
        m.1 = (2, 0) ∧
          m.2 = .extraF (pview, .terminateF (viewLeader st cview h))) ∧
      (SyncOk st ∧ (Dafny.IMap.get st.extra cview h).vstable = true ∧
       AbstractLogView.DelayOk st.delay (viewDuration st cview h) ∧
        ¬ Pending st cview → m.1 = (3, countdownMeasure st cview h) ∧
          m.2 = .extraF (cview, .terminateF first)) := by
  intro dview cview first m
  have hc := h1.1 cview
  have hdv : ¬ firstDormantView st = 0 := by unfold View at *; omega
  have hm : m = (if ¬ SyncOk st then ((8, 0), .tickF)
      else if ¬ (Dafny.IMap.get st.extra cview hc).vstable = true then
        ((6, 0), .extraF (cview, .terminateF first))
      else if ¬ AbstractLogView.DelayOk st.delay (viewDuration st cview hc) then
        ((5, delayOkMeasure st cview), .extraF (cview, .terminateF first))
      else if Pending st cview then
        ((2, 0), .extraF (cview - 1, .terminateF (viewLeader st cview hc)))
      else ((3, countdownMeasure st cview hc),
             .extraF (cview, .terminateF first))) := by
    show measure_ codec atask st = _
    unfold measure_
    rw [iteF h3, iteF (not_not.mpr h2), iteF (not_not.mpr h4)]
    dsimp only
    rw [iteF hdv]
    by_cases hs : SyncOk st
    · rw [iteF (not_not.mpr hs), iteF (not_not.mpr hs), diteF (not_not.mpr hc)]
    · rw [iteT hs, iteT hs]
  refine ⟨hc, ?_, fun hs => ?_, fun ⟨hs, hv⟩ => ?_, fun ⟨hs, hv, hd⟩ => ?_,
    fun ⟨hs, hv, hd, hp⟩ => ?_, fun ⟨hs, hv, hd, hp⟩ => ?_⟩
  · rw [hm]; split_ifs <;> simp
  · rw [hm, iteT hs]; exact ⟨rfl, rfl⟩
  · rw [hm, iteF (not_not.mpr hs), iteT hv]; exact ⟨rfl, rfl⟩
  · rw [hm, iteF (not_not.mpr hs), iteF (not_not.mpr hv), iteT hd];
        exact ⟨rfl, rfl⟩
  · rw [hm, iteF (not_not.mpr hs), iteF (not_not.mpr hv),
        iteF (not_not.mpr hd), iteT hp]
    exact ⟨rfl, rfl⟩
  · rw [hm, iteF (not_not.mpr hs), iteF (not_not.mpr hv),
        iteF (not_not.mpr hd), iteF hp]
    exact ⟨rfl, rfl⟩

theorem countdown_step_facts {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (dest : NodeID)
    (h1 : CountdownHyp pcall0 cparams crypto codec st tr qy dest) :
    let st' := stepState pcall0 cparams crypto codec st tr qy
    InvarAt st' ∧ TimingInvar st' ∧ ChangeInvar st' ∧
    st'.stable = true ∧
    ExistsDormantView st.nodes ∧ ExistsDormantView st'.nodes ∧
    firstDormantView st ≥ 1 ∧
    (firstDormantView st' = firstDormantView st ∨ firstDormantView st' =
        firstDormantView st + 1) ∧
    (firstDormantView st' = firstDormantView st + 1 ↔ ¬ DormantView st'.nodes
        (firstDormantView st)) ∧
    DormantView st'.nodes (firstDormantView st + 1) ∧
    (SyncOk st → SyncOk st') ∧
    dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
    SeqUtil.find (AbstractLogView.seqHonest st.nodes) < st.nodes.length ∧
    st.nodes[SeqUtil.find (AbstractLogView.seqHonest st.nodes)]!.isSome = true ∧
    SeqUtil.find (AbstractLogView.seqHonest st'.nodes) =
      SeqUtil.find (AbstractLogView.seqHonest st.nodes) ∧
    st'.nodes.length = st.nodes.length ∧
    st'.delay = st.delay ∧
    (∀ view : View,
      ∃ (h : Dafny.IMap.Mem st.extra view) (h' : Dafny.IMap.Mem st'.extra view),
        (Dafny.IMap.get st'.extra view h').params =
          (Dafny.IMap.get st.extra view h).params) ∧
    (∀ (view : View) (h : Dafny.IMap.Mem st.extra view)
        (h' : Dafny.IMap.Mem st'.extra view),
      viewDuration st' view h' = viewDuration st view h) ∧
    (∀ (view : View) (h : Dafny.IMap.Mem st.extra view)
        (h' : Dafny.IMap.Mem st'.extra view),
      viewLeader st' view h' = viewLeader st view h) ∧
    (∀ (view : View) (h : Dafny.IMap.Mem st.extra view)
        (h' : Dafny.IMap.Mem st'.extra view),
      ViewLeaderOkAt st' view h' ↔ ViewLeaderOkAt st view h) ∧
    (∀ view : View, delayOkMeasure st' view = delayOkMeasure st view) ∧
    (∀ view : View,
      honestLeaderMeasure st' view = honestLeaderMeasure st view) := by
  intro st'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h10, h11, h12, h13, h14, h15,
    h16, h17, hdl, hds, hnc, hm0, hvc⟩ := h1
  have hfacts := stepState_facts pcall0 cparams crypto codec st tr qy h1
  have hti := timingInvar_step pcall0 cparams crypto codec st tr qy h1 h2
  have hch := changeInvar_step pcall0 cparams crypto codec st tr qy h1 h6 h3 h15
  obtain ⟨hex', hd1, hfd, hiff⟩ :=
      next_firstDormantView pcall0 cparams crypto codec st tr qy h1 h2 h5 hch
  obtain ⟨hdd, _⟩ := firstDormantView_spec st h5
  have hge : firstDormantView st ≥ 1 := by
    by_contra hlt
    have h0 : firstDormantView st = 0 := by unfold View at *; omega
    rw [h0] at hdd
    have := hdd 0 (le_refl _) dest ⟨hdl, hds, hm0⟩
    rw [Option.isNone_iff_eq_none] at this
    rw [this] at hvc; cases hvc
  obtain ⟨_, _, hlen, hsome⟩ :=
      stepState_nodes pcall0 cparams crypto codec st tr qy
  obtain ⟨hsk1, _, hsk3, hsk4, hsk5, hsk6, hsk7, hsk8, hsk9, hsk10⟩ :=
    step_keeps_shape pcall0 cparams crypto codec st tr qy h1
  obtain ⟨_, hf2, hf3⟩ := first_honest st dest ⟨hdl, hds⟩
  refine ⟨hfacts.1, hti, hch, hfacts.2.1 h17, h5, hex', hge, hfd, hiff, hd1,
    (syncOk_step pcall0 cparams crypto codec st tr qy h1 h2 h17).1,
    by rw [hlen]; exact hdl, by rw [hsome dest hdl]; exact hds, hf2, hf3, hsk3,
                                 hsk1, hsk4, hsk5,
    hsk6, hsk7, hsk8, hsk9, hsk10⟩

theorem measure_sync_bound {M1 M2 P : Type}
    (codec : Codec.Bytes (Message M1 M2))
    (atask : AbstractLogMultiview.Task) (st : State P)
    (h1 : InvarAt st) (h2 : st.stable = true) (h3 : ¬ SomeRegion st)
    (h4 : ExistsDormantView st.nodes) (h5 : firstDormantView st ≥ 1)
    (hs : SyncOk st) : (measure_ codec atask st).1.1 ≤ 6 := by
  obtain ⟨hc, _, _, h6, h5', h2', h3'⟩ :=
      measure_tiers codec atask st h1 h2 h3 h4 h5
  by_cases hv : (Dafny.IMap.get st.extra (firstDormantView st - 1) hc).vstable =
      true
  · by_cases hd : AbstractLogView.DelayOk st.delay
        (viewDuration st (firstDormantView st - 1) hc)
    · by_cases hp : Pending st (firstDormantView st - 1)
      · rw [(h2' ⟨hs, hv, hd, hp⟩).1]; simp
      · rw [(h3' ⟨hs, hv, hd, hp⟩).1]; simp
    · rw [(h5' ⟨hs, hv, hd⟩).1]; simp
  · rw [(h6 ⟨hs, hv⟩).1]

theorem restrictTransition_global {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (tr : Transition P Nonce) (qy : Option Query) (g : EnumeratedNetwork.GlobalTransition)
    (h : ProofBuilder.restrictTransition LogMultiviewImplementation.context
      crypto codec
      (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0 qy
        tr.base = .global g) :
    tr.base = .global g := by
  revert h
  rcases tr.base with g' | ⟨d, c, l⟩
  · intro h; simp only [ProofBuilder.restrictTransition] at h; cases h; rfl
  · intro h; simp only [ProofBuilder.restrictTransition] at h; cases h

theorem tier8_ok {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (atask : AbstractLogMultiview.Task)
    (h1 : CountdownHyp pcall0 cparams crypto codec st tr qy atask.dest)
    (h2 : ¬ SomeRegion st)
    (h3 : ¬ SomeRegion (stepState pcall0 cparams crypto codec st tr qy))
    (h4 : ¬ SyncOk st) :
    CountdownGoal pcall0 cparams crypto codec st tr qy atask := by
  obtain ⟨hI', _, _, hst', hex, hex', hge, hfd, _, _, _⟩ :=
    countdown_step_facts pcall0 cparams crypto codec st tr qy atask.dest h1
  obtain ⟨hI, hT, _, _, _, _, _, _, _, _, _, _, _, _, _, hst, _⟩ := h1
  have hge' :
      firstDormantView (stepState pcall0 cparams crypto codec st tr qy) ≥
      1 := by
    rcases
        hfd with e
                  | e <;> rw [e] <;> unfold View at * <;> omega
  obtain ⟨_, _, h8c, _⟩ := measure_tiers codec atask st hI hst h2 hex hge
  obtain ⟨_, _, h8c', _⟩ := measure_tiers codec atask _ hI' hst' h3 hex' hge'
  obtain ⟨hm1, hm2⟩ := h8c h4
  have hbound := measure_sync_bound codec atask _ hI' hst' h3 hex' hge'
  have hdec : SyncOk (stepState pcall0 cparams crypto codec st tr qy) →
      Orders.NatNat (measure_ codec atask
        (stepState pcall0 cparams crypto codec st tr qy)).1
        (measure_ codec atask st).1 := by
    intro hs'
    have := hbound hs'
    left
    rw [hm1]
    show _ < 8
    omega
  unfold CountdownGoal
  dsimp only
  by_cases hfair : ProofBuilder.Fair
      (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Tickp
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Fair
        crypto codec pcall0) (measure_ codec atask st).2 st
      { base := ProofBuilder.restrictTransition
          LogMultiviewImplementation.context crypto codec
          (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0 qy
            tr.base, abs := tr.abs }
  · left
    rw [hm2] at hfair
    obtain ⟨hg, htp⟩ := hfair
    apply hdec
    apply (syncOk_step pcall0 cparams crypto codec st tr qy hI hT hst).2
    refine ⟨?_, htp⟩
    revert hg
    rcases hrb :
      ProofBuilder.restrictTransition LogMultiviewImplementation.context crypto
      codec (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0
        qy tr.base with g | ⟨d, c, l⟩
    · intro hg
      rw [restrictTransition_global pcall0 cparams crypto codec tr qy g hrb]
      cases g <;> first | exact hg.elim | trivial
    · intro hg; exact hg.elim
  · by_cases hs' : SyncOk (stepState pcall0 cparams crypto codec st tr qy)
    · exact .inl (hdec hs')
    · obtain ⟨e1, e2⟩ := h8c' hs'
      exact .inr ⟨hfair, by rw [hm1, e1], by rw [hm2, e2]⟩

theorem measure_vstable_bound {M1 M2 P : Type}
    (codec : Codec.Bytes (Message M1 M2))
    (atask : AbstractLogMultiview.Task) (st : State P)
    (h1 : InvarAt st) (h2 : st.stable = true) (h3 : ¬ SomeRegion st)
    (h4 : ExistsDormantView st.nodes) (h5 : firstDormantView st ≥ 1)
    (hs : SyncOk st)
    (hv : ∀ h : Dafny.IMap.Mem st.extra (firstDormantView st - 1),
      (Dafny.IMap.get st.extra (firstDormantView st - 1) h).vstable = true) :
    (measure_ codec atask st).1.1 ≤ 5 := by
  obtain ⟨hc, _, _, _, h5', h2', h3'⟩ :=
      measure_tiers codec atask st h1 h2 h3 h4 h5
  have hv' := hv hc
  by_cases hd : AbstractLogView.DelayOk st.delay
      (viewDuration st (firstDormantView st - 1) hc)
  · by_cases hp : Pending st (firstDormantView st - 1)
    · rw [(h2' ⟨hs, hv', hd, hp⟩).1]; simp
    · rw [(h3' ⟨hs, hv', hd, hp⟩).1]; simp
  · rw [(h5' ⟨hs, hv', hd⟩).1]

theorem tier6_ok {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (atask : AbstractLogMultiview.Task)
    (h1 : CountdownHyp pcall0 cparams crypto codec st tr qy atask.dest)
    (h2 : ¬ SomeRegion st)
    (h3 : ¬ SomeRegion (stepState pcall0 cparams crypto codec st tr qy))
    (h4 : SyncOk st) (h5 : firstDormantView st ≥ 1)
    (h6 : let cview : View := firstDormantView st - 1
          ∃ h : Dafny.IMap.Mem st.extra cview,
            ¬ (Dafny.IMap.get st.extra cview h).vstable = true) :
    CountdownGoal pcall0 cparams crypto codec st tr qy atask := by
  obtain ⟨hI', hT', hC', hst', hex, hex', hge, hfd, hiff, hd1, hsync, _, _, hf2,
      hf3, hfirst, _⟩ :=
    countdown_step_facts pcall0 cparams crypto codec st tr qy atask.dest h1
  obtain ⟨hI, hT, hC, hCI, _, hVCC, _, hICM, _, _, hAP, hDV,
      hMV, hQV, _, hst, _⟩ := h1
  have hge' :
      firstDormantView (stepState pcall0 cparams crypto codec st tr qy) ≥
      1 := by
    rcases
        hfd with e
                  | e <;> rw [e] <;> unfold View at * <;> omega
  obtain ⟨hc, _, _, h6c, _⟩ := measure_tiers codec atask st hI hst h2 hex hge
  obtain ⟨hc', _, _, h6c', _⟩ :=
      measure_tiers codec atask _ hI' hst' h3 hex' hge'
  obtain ⟨_, hnv⟩ := h6
  obtain ⟨hm1, hm2⟩ := h6c ⟨h4, hnv⟩
  have hs' := hsync h4
  have hbound := measure_vstable_bound codec atask _ hI' hst' h3 hex' hge' hs'
  have hdec : (∀ h : Dafny.IMap.Mem
        (stepState pcall0 cparams crypto codec st tr qy).extra
        (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1),
        (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
          (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) -
              1) h).vstable = true) →
      Orders.NatNat (measure_ codec atask
        (stepState pcall0 cparams crypto codec st tr qy)).1
        (measure_ codec atask st).1 := by
    intro hv
    have := hbound hv
    left
    rw [hm1]
    show _ < 6
    omega
  obtain ⟨hdd, _⟩ := firstDormantView_spec st hex
  have hpr := (hDV (firstDormantView st) (hI.1 _) hdd).1
  obtain ⟨hdm', hvm⟩ :=
    view_vstable_monotone pcall0 cparams crypto codec st tr qy
    (firstDormantView st) hI hst (hI.1 _)
  have hvd' := hvm hpr
  unfold CountdownGoal
  dsimp only
  rcases hfd with e | e
  swap
  ·
    left
    apply hdec
    intro h
    have key : ∀ (a : View) (ea : a = firstDormantView st)
        (ha : Dafny.IMap.Mem
            (stepState pcall0 cparams crypto codec st tr qy).extra a),
        (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra a
            ha).vstable = true := by
      intro a ea ha; subst ea; exact hvd'
    exact key _ (by rw [e]; simp) h
  by_cases hvc :
      (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
      (firstDormantView st - 1) (hI'.1 _)).vstable = true
  · left
    apply hdec
    intro h
    have key : ∀ (a : View) (ea : a = firstDormantView st - 1)
        (ha : Dafny.IMap.Mem
            (stepState pcall0 cparams crypto codec st tr qy).extra a),
        (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra a
            ha).vstable = true := by
      intro a ea ha; subst ea; exact hvc
    exact key _ (by rw [e]) h
  · right
    have hnv' :
        ¬ (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
        (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
          hc').vstable = true := by
      have key : ∀ (a : View) (ea : a = firstDormantView st - 1)
          (ha : Dafny.IMap.Mem
              (stepState pcall0 cparams crypto codec st tr qy).extra a),
          ¬ (Dafny.IMap.get
            (stepState pcall0 cparams crypto codec st tr qy).extra
            a ha).vstable = true := by
        intro a ea ha; subst ea; exact hvc
      exact key _ (by rw [e]) hc'
    obtain ⟨e1, e2⟩ := h6c' ⟨hs', hnv'⟩
    refine ⟨?_, by rw [hm1, e1], by rw [hm2, e2, e, hfirst]⟩
    intro hfair
    rw [hm2] at hfair
    have hf := (child_fair_unfold pcall0 cparams crypto codec st tr qy
      (firstDormantView st - 1)
      (.terminateF (SeqUtil.find (AbstractLogView.seqHonest st.nodes))) hc).1
        hfair
    obtain ⟨_, hfd2, _⟩ :=
      terminate_fair_advances pcall0 cparams crypto codec st tr qy
      (firstDormantView st - 1) _ hI hQV hT hC hst hex
      (by unfold View at *; omega) hC' ⟨hf2, hf3⟩ hc hf
    rw [e] at hfd2
    unfold View at *
    omega

theorem extra_get_congr {P : Type} (e : ExtraState P) (a b : View) (hab : a = b)
    (ha : Dafny.IMap.Mem e a) (hb : Dafny.IMap.Mem e b) :
    Dafny.IMap.get e a ha = Dafny.IMap.get e b hb := by
  subst hab; rfl

theorem viewDuration_congr {P : Type} (st : State P) (a b : View) (hab : a = b)
    (ha : Dafny.IMap.Mem st.extra a) (hb : Dafny.IMap.Mem st.extra b) :
    viewDuration st a ha = viewDuration st b hb := by
  subst hab; rfl

theorem tier5_ok {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (atask : AbstractLogMultiview.Task)
    (h1 : CountdownHyp pcall0 cparams crypto codec st tr qy atask.dest)
    (h2 : ¬ SomeRegion st)
    (h3 : ¬ SomeRegion (stepState pcall0 cparams crypto codec st tr qy))
    (h4 : SyncOk st) (h5 : firstDormantView st ≥ 1)
    (h6 : let cview : View := firstDormantView st - 1
          ∃ h : Dafny.IMap.Mem st.extra cview,
            (Dafny.IMap.get st.extra cview h).vstable = true ∧
            ¬ AbstractLogView.DelayOk st.delay (viewDuration st cview h)) :
    CountdownGoal pcall0 cparams crypto codec st tr qy atask := by
  obtain ⟨hI', hT', hC', hst', hex, hex', hge, hfd, hiff, hd1, hsync, _, _, hf2,
    hf3, hfirst, _, hdel, _, hdur, _, _, hdom, _⟩ :=
    countdown_step_facts pcall0 cparams crypto codec st tr qy atask.dest h1
  obtain ⟨hI, hT, hC, hCI, _, hVCC, _, hICM, _, _, hAP, hDV,
      hMV, hQV, _, hst, _⟩ := h1
  have hge' :
      firstDormantView (stepState pcall0 cparams crypto codec st tr qy) ≥
      1 := by
    rcases
        hfd with e
                  | e <;> rw [e] <;> unfold View at * <;> omega
  obtain ⟨hc, _, _, _, h5c, _⟩ := measure_tiers codec atask st hI hst h2 hex hge
  obtain ⟨hc', _, _, _, h5c', h2c', h3c'⟩ :=
      measure_tiers codec atask _ hI' hst' h3 hex' hge'
  obtain ⟨_, hv, hnd⟩ := h6
  obtain ⟨hm1, hm2⟩ := h5c ⟨h4, hv, hnd⟩
  have hs' := hsync h4
  have hlow :
        (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
        (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
          hc').vstable = true →
      AbstractLogView.DelayOk
        (stepState pcall0 cparams crypto codec st tr qy).delay
        (viewDuration (stepState pcall0 cparams crypto codec st tr qy)
          (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) -
              1) hc') →
      Orders.NatNat (measure_ codec atask
        (stepState pcall0 cparams crypto codec st tr qy)).1
        (measure_ codec atask st).1 := by
    intro hv' hd'
    left
    rw [hm1]
    by_cases hp : Pending (stepState pcall0 cparams crypto codec st tr qy)
        (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
    · rw [(h2c' ⟨hs', hv', hd', hp⟩).1]; show 2 < 5; omega
    · rw [(h3c' ⟨hs', hv', hd', hp⟩).1]; show 3 < 5; omega
  obtain ⟨hdd, _⟩ := firstDormantView_spec st hex
  have hpr := (hDV (firstDormantView st) (hI.1 _) hdd).1
  have hvm :=
    fun v => view_vstable_monotone pcall0 cparams crypto codec st tr qy v
      hI hst (hI.1 v)
  obtain ⟨_, hvd⟩ := hvm (firstDormantView st)
  obtain ⟨_, hvc⟩ := hvm (firstDormantView st - 1)
  have hdn := delayOk_next st (firstDormantView st - 1) hI hc
    (by have : firstDormantView st - 1 + 1 = firstDormantView st := by
          unfold View at *; omega
        rw [this]; exact hI.1 _)
  unfold CountdownGoal
  dsimp only
  rcases hfd with e | e
  swap
  ·
    have hv' :
        (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
        (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
          hc').vstable = true := by
      rw [extra_get_congr _ _ (firstDormantView st)
          (by rw [e]; simp) hc' (hI'.1 _)]
      exact hvd hpr
    have hdu : viewDuration (stepState pcall0 cparams crypto codec st tr qy)
        (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
          hc' =
        viewDuration st (firstDormantView st - 1 + 1) (by
          have : firstDormantView st - 1 + 1 = firstDormantView st := by
            unfold View at *; omega
          rw [this]; exact hI.1 _) := by
      rw [viewDuration_congr _ _ (firstDormantView st - 1 + 1) (by
        rw [e]; unfold View at *; omega) hc' (hI'.1 _)]
      exact hdur _ _ _
    rcases (hdn.2 hnd) with hok | hlt
    · exact .inl (hlow hv' (by rw [hdu, hdel]; exact hok))
    · by_cases hd' : AbstractLogView.DelayOk
          (stepState pcall0 cparams crypto codec st tr qy).delay
          (viewDuration (stepState pcall0 cparams crypto codec st tr qy)
            (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) -
                1) hc')
      · exact .inl (hlow hv' hd')
      · left
        rw [hm1, (h5c' ⟨hs', hv', hd'⟩).1]
        right
        refine ⟨rfl, ?_⟩
        show delayOkMeasure _ _ < delayOkMeasure _ _
        rw [hdom]
        have :
            firstDormantView (stepState pcall0 cparams crypto codec st tr qy) -
            1 = firstDormantView st - 1 +
              1 := by rw [e]; unfold View at *; omega
        rw [this]
        exact hlt
  have hv' :
      (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
      (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
        hc').vstable = true := by
    rw [extra_get_congr _ _ (firstDormantView st - 1) (by rw [e]) hc' (hI'.1 _)]
    exact hvc hv
  have hnd' : ¬ AbstractLogView.DelayOk
      (stepState pcall0 cparams crypto codec st tr qy).delay
      (viewDuration (stepState pcall0 cparams crypto codec st tr qy)
        (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
          hc') := by
    rw [viewDuration_congr _ _ (firstDormantView st - 1) (by rw [e]) hc'
        (hI'.1 _), hdur _ hc, hdel]
    exact hnd
  obtain ⟨e1, e2⟩ := h5c' ⟨hs', hv', hnd'⟩
  right
  refine ⟨?_, by rw [hm1, e1, e, hdom], by rw [hm2, e2, e, hfirst]⟩
  intro hfair
  rw [hm2] at hfair
  have hf := (child_fair_unfold pcall0 cparams crypto codec st tr qy
    (firstDormantView st - 1)
    (.terminateF (SeqUtil.find (AbstractLogView.seqHonest st.nodes))) hc).1
      hfair
  obtain ⟨_, hfd2, _⟩ :=
    terminate_fair_advances pcall0 cparams crypto codec st tr qy
    (firstDormantView st - 1) _ hI hQV hT hC hst hex
    (by unfold View at *; omega) hC' ⟨hf2, hf3⟩ hc hf
  rw [e] at hfd2
  unfold View at *
  omega

theorem tier2_ok {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (atask : AbstractLogMultiview.Task)
    (h1 : CountdownHyp pcall0 cparams crypto codec st tr qy atask.dest)
    (h2 : ¬ SomeRegion st)
    (h3 : ¬ SomeRegion (stepState pcall0 cparams crypto codec st tr qy))
    (h4 : SyncOk st) (h5 : firstDormantView st ≥ 1)
    (h6 : let cview : View := firstDormantView st - 1
          ∃ h : Dafny.IMap.Mem st.extra cview,
            (Dafny.IMap.get st.extra cview h).vstable = true ∧
            AbstractLogView.DelayOk st.delay (viewDuration st cview h) ∧
            Pending st cview) :
    CountdownGoal pcall0 cparams crypto codec st tr qy atask := by
  obtain ⟨hI', hT', hC', hst', hex, hex', hge, hfd, hiff, hd1, hsync, _, _, hf2,
    hf3, hfirst, _, hdel, _, hdur, hlead, _, hdom, _⟩ :=
    countdown_step_facts pcall0 cparams crypto codec st tr qy atask.dest h1
  obtain ⟨hI, hT, hC, hCI, _, hVCC, _, hICM, hCP, _, hAP, hDV,
      hMV, hQV, hreq, hst, _⟩ := h1
  obtain ⟨hc, hv, hd, hp⟩ := h6
  have hdv : firstDormantView st = (firstDormantView st - 1) + 1 := by
    unfold View at *; omega
  obtain ⟨⟨hcT, hts⟩, hsy⟩ :=
      pending_timersSafe st (firstDormantView st - 1) hI hT hp
  obtain ⟨hex'', hfd', _⟩ :=
    timersSafe_dormant_stable pcall0 cparams crypto codec st tr qy
    (firstDormantView st - 1) hI hT hex hC' hcT hts hdv
  have hge' :
      firstDormantView (stepState pcall0 cparams crypto codec st tr qy) ≥
      1 := by
    rw [hfd']; unfold View at *; omega
  have hcv :
      firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1 =
      firstDormantView st - 1 := by rw [hfd']; rfl
  obtain ⟨_, _, _, _, _, h2c, _⟩ :=
      measure_tiers codec atask st hI hst h2 hex hge
  obtain ⟨hc', _, _, _, _, h2c', _⟩ :=
      measure_tiers codec atask _ hI' hst' h3 hex' hge'
  obtain ⟨hm1, hm2⟩ := h2c ⟨h4, hv, hd, hp⟩
  have hpp := hp
  obtain ⟨_, _, hpv, hl, hls, _, _, hsn, hcs, _⟩ := hpp
  have hnosend : ∀ h' :
      Dafny.IMap.Mem (stepState pcall0 cparams crypto codec st tr qy).extra
      (firstDormantView st - 1),
      (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
        (firstDormantView st - 1) h').send.isNone = true := by
    intro h'
    by_contra hs
    apply h3
    exact ⟨firstDormantView st - 1, proposal_enters_region pcall0 cparams
      crypto codec st tr qy
      (firstDormantView st - 1) hI hT hst hc ⟨hl, hls⟩ hsn hcs hd hts
      hsy ⟨h', by
        cases hx :
          (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
          (firstDormantView st - 1) h').send with
        | none => rw [hx] at hs; exact absurd rfl hs
        | some _ => rfl⟩⟩
  have hp' := pending_step_keeps pcall0 cparams crypto codec st tr qy
    (firstDormantView st - 1) hI hT hCP hQV hst hp hreq ⟨hI'.1 _, hnosend _⟩
  obtain ⟨_, hvm⟩ := view_vstable_monotone pcall0 cparams crypto codec st tr qy
    (firstDormantView st - 1) hI hst hc
  have hv' :
      (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
      (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
        hc').vstable = true := by
    rw [extra_get_congr _ _ (firstDormantView st - 1) hcv hc' (hI'.1 _)]
    exact hvm hv
  have hd' : AbstractLogView.DelayOk
      (stepState pcall0 cparams crypto codec st tr qy).delay
      (viewDuration (stepState pcall0 cparams crypto codec st tr qy)
        (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
          hc') := by
    rw [viewDuration_congr _ _ (firstDormantView st - 1) hcv hc' (hI'.1 _),
        hdur _ hc, hdel]
    exact hd
  have hpe : Pending (stepState pcall0 cparams crypto codec st tr qy)
      (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) -
          1) := by
    rw [hcv]; exact hp'
  obtain ⟨e1, e2⟩ := h2c' ⟨hsync h4, hv', hd', hpe⟩
  unfold CountdownGoal
  dsimp only
  right
  refine ⟨?_, by rw [hm1, e1], ?_⟩
  · intro hfair
    rw [hm2] at hfair
    have hf := (child_fair_unfold pcall0 cparams crypto codec st tr qy
      (firstDormantView st - 1 - 1)
      (.terminateF (viewLeader st (firstDormantView st - 1) hc)) hpv).1 hfair
    obtain ⟨h', hs'⟩ :=
      pending_fair_proposes pcall0 cparams crypto codec st tr qy
      (firstDormantView st - 1) hI hQV hT hCP hst hp hreq hc hpv hf
    have := hnosend h'
    rw [Option.isNone_iff_eq_none] at this
    rw [this] at hs'; cases hs'
  · rw [hm2, e2]
    have hl' : viewLeader (stepState pcall0 cparams crypto codec st tr qy)
        (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
          hc' =
        viewLeader st (firstDormantView st - 1) hc := by
      have key : ∀ (a : View) (ea : a = firstDormantView st - 1)
          (ha : Dafny.IMap.Mem
              (stepState pcall0 cparams crypto codec st tr qy).extra a),
          viewLeader (stepState pcall0 cparams crypto codec st tr qy) a ha =
            viewLeader st (firstDormantView st - 1) hc := by
        intro a ea ha; subst ea; exact hlead _ _ _
      exact key _ hcv hc'
    rw [hl', hcv]

theorem tier3_ok {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (atask : AbstractLogMultiview.Task)
    (h1 : CountdownHyp pcall0 cparams crypto codec st tr qy atask.dest)
    (h2 : ¬ SomeRegion st)
    (h3 : ¬ SomeRegion (stepState pcall0 cparams crypto codec st tr qy))
    (h4 : SyncOk st) (h5 : firstDormantView st ≥ 1)
    (h6 : let cview : View := firstDormantView st - 1
          ∃ h : Dafny.IMap.Mem st.extra cview,
            (Dafny.IMap.get st.extra cview h).vstable = true ∧
            AbstractLogView.DelayOk st.delay (viewDuration st cview h) ∧
            ¬ Pending st cview) :
    CountdownGoal pcall0 cparams crypto codec st tr qy atask := by
  obtain ⟨hI', hT', hC', hst', hex, hex', hge, hfd, hiff, hd1, hsync, _, _, hf2,
    hf3, hfirst, _, hdel, _, hdur, hlead, hlok, hdom, hhlm⟩ :=
    countdown_step_facts pcall0 cparams crypto codec st tr qy atask.dest h1
  obtain ⟨hI, hT, hC, hCI, _, hVCC, _, hICM, hCP, _, hAP, hDV,
    hMV, hQV, hreq, hst, hdl, hds, _⟩ := h1
  obtain ⟨hc, hv, hd, hnp⟩ := h6
  obtain ⟨c, hcd⟩ : ∃ c, firstDormantView st = c + 1 :=
    ⟨firstDormantView st - 1, (Nat.sub_add_cancel h5).symm⟩
  have hcc : firstDormantView st - 1 = c := by rw [hcd]; rfl
  have hc0 : Dafny.IMap.Mem st.extra c := hI.1 c
  have hc1 : Dafny.IMap.Mem st.extra (c + 1) := hI.1 (c + 1)
  have hge' :
      firstDormantView (stepState pcall0 cparams crypto codec st tr qy) ≥
      1 := by
    rcases
        hfd with e
                  | e <;> rw [e] <;> unfold View at * <;> omega
  obtain ⟨_, _, _, _, _, _, h3c⟩ :=
      measure_tiers codec atask st hI hst h2 hex hge
  obtain ⟨hc', _, _, _, _, h2c', h3c'⟩ :=
      measure_tiers codec atask _ hI' hst' h3 hex' hge'
  obtain ⟨hm1, hm2⟩ := h3c ⟨h4, hv, hd, hnp⟩
  have hs' := hsync h4
  have hn := st.nodes.length
  have hfl := first_honest st atask.dest ⟨hdl, hds⟩
  have hv0 : (Dafny.IMap.get st.extra c hc0).vstable = true := by
    rw [extra_get_congr _ c (firstDormantView st - 1) hcc.symm hc0 hc]; exact hv
  have hd0 : AbstractLogView.DelayOk st.delay (viewDuration st c hc0) := by
    rw [viewDuration_congr _ c (firstDormantView st - 1) hcc.symm hc0 hc]; exact
        hd
  obtain ⟨hdd, _⟩ := firstDormantView_spec st hex
  rw [hcd] at hdd
  obtain ⟨hpv, hpl⟩ := hDV (c + 1) hc1 hdd
  have hvm :=
    fun v => view_vstable_monotone pcall0 cparams crypto codec st tr qy v
    hI hst (hI.1 v)
  obtain ⟨_, hvm1⟩ := hvm (c + 1)
  obtain ⟨_, hvm0⟩ := hvm c
  have hd1' := (delayOk_next st c hI hc0 hc1).1 hd0
  have h00 := hI.1 0
  obtain ⟨hl0, hlm0⟩ := viewLeader_is_proto st c hI hc0 h00
  obtain ⟨hl1, hlm1⟩ := viewLeader_is_proto st (c + 1) hI hc1 h00
  obtain ⟨hld1, hld2, hld3, hld4⟩ := leaderDistance_next
    (Dafny.IMap.get st.extra 0 h00).params.leader0 st.nodes.length
    (SeqUtil.find (AbstractLogView.seqHonest st.nodes)) c hfl.2.1
  rw [← hl0] at hld1 hld3 hld4
  rw [← hl1] at hld2 hld3 hld4
  rw [← hlm0] at hld1 hld3 hld4
  rw [← hlm1] at hld2 hld3
  have hcm : ∀ (s : State P) (v : View) (h : Dafny.IMap.Mem s.extra v),
      countdownMeasure s v h = if honestLeaderMeasure s v = 1 ∧
        ¬ ViewSynchronized s v h then
        s.nodes.length + s.nodes.length + 4 else honestLeaderMeasure s v :=
                                                  fun _ _ _ => rfl
  have hmu : (measure_ codec atask st).1 = (3, countdownMeasure st c hc0) := by
    rw [hm1]; congr 1
    have key : ∀ (a : View) (ea : a = c) (ha : Dafny.IMap.Mem st.extra a),
        countdownMeasure st a ha = countdownMeasure st c hc0 := by
      intro a ea ha; subst ea; rfl
    exact key _ hcc hc
  have hmu_ge : countdownMeasure st c hc0 ≥ honestLeaderMeasure st c := by
    rw [hcm]; split_ifs with hx
    · rw [hx.1]; omega
    · exact le_refl _
  unfold CountdownGoal
  dsimp only
  rcases hfd with e | e
  swap
  ·
    rw [hcd] at e
    have hc1' :
        firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1 =
        c + 1 := by rw [e]; rfl
    obtain ⟨h1', _, _, hsy1⟩ :=
      viewSynchronized_fresh pcall0 cparams crypto codec st tr qy (c + 1) hI hT
      hdd
    have hv1' :
        (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
        (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
          hc').vstable = true := by
      rw [extra_get_congr _ _ (c + 1) hc1' hc' (hI'.1 _)]; exact hvm1 hpv
    have hd1'' : AbstractLogView.DelayOk
        (stepState pcall0 cparams crypto codec st tr qy).delay
        (viewDuration (stepState pcall0 cparams crypto codec st tr qy)
          (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) -
              1) hc') := by
      rw [viewDuration_congr _ _ (c + 1) hc1' hc' (hI'.1 _), hdur _ hc1, hdel];
          exact hd1'
    by_cases hpe : Pending (stepState pcall0 cparams crypto codec st tr qy)
        (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
    · left; rw [hmu, (h2c' ⟨hs', hv1', hd1'', hpe⟩).1]; left; show 2 < 3; omega
    obtain ⟨e1, _⟩ := h3c' ⟨hs', hv1', hd1'', hpe⟩
    have hcm' :
        countdownMeasure (stepState pcall0 cparams crypto codec st tr qy)
        (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
          hc' =
        honestLeaderMeasure st (c + 1) := by
      have key : ∀ (a : View) (ea : a = c + 1)
          (ha : Dafny.IMap.Mem
              (stepState pcall0 cparams crypto codec st tr qy).extra a),
          countdownMeasure (stepState pcall0 cparams crypto codec st tr qy) a
            ha = honestLeaderMeasure st (c + 1) := by
        intro a ea ha; subst ea
        rw [hcm, hhlm]
        have : ViewSynchronized (stepState pcall0 cparams crypto codec st tr qy)
            (c + 1) ha := hsy1
        simp [this]
      exact key _ hc1' hc'
    by_cases hgt : honestLeaderMeasure st c > 1
    · left; rw [hmu, e1, hcm', hld3 hgt]; right; refine ⟨rfl, ?_⟩;
          show _ < _; omega
    have h1eq : honestLeaderMeasure st c = 1 := by omega
    have hlf := hld4 h1eq
    by_cases hsc : ViewSynchronized st c hc0
    swap
    · left; rw [hmu, e1, hcm', hcm, iteT ⟨h1eq, hsc⟩]; right; refine ⟨rfl, ?_⟩;
          show _ < _; omega
    exfalso
    have hlok1 : ViewLeaderOkAt st (c + 1) hc1 := by
      show viewLeader st (c + 1) hc1 < st.nodes.length ∧
          st.nodes[viewLeader st (c + 1) hc1]!.isSome = true
      rw [hlf]; exact ⟨hfl.2.1, hfl.2.2⟩
    obtain ⟨hcs1, hsn1⟩ := hpl hlok1
    by_cases hsd : ∃ h',
        (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
        (c + 1) h').send.isSome = true
    · obtain ⟨hts1, hsy1'⟩ :=
          dormant_sync_timersSafe st (c + 1) hI hT hst h4 hc1 hdd hd1'
      exact h3 ⟨c + 1, proposal_enters_region pcall0 cparams crypto codec st tr
        qy (c + 1) hI hT hst hc1 hlok1 hsn1 hcs1 hd1' hts1 hsy1' hsd⟩
    · have hnd :
          ¬ DormantView (stepState pcall0 cparams crypto codec st tr qy).nodes
          (c + 1) := by
        rw [hcd] at hiff; exact hiff.1 e
      have hpe' :=
        fresh_view_pending pcall0 cparams crypto codec st tr qy c hI hVCC
        hQV hT hC hCP hDV hst h4 hex hcd hc1 hlok1 hc0 hv0 hsc hd0 hreq
        ⟨hT', hC', hnd, hI'.1 _, by
          cases hx : (Dafny.IMap.get
            (stepState pcall0 cparams crypto codec st tr qy).extra
            (c + 1) (hI'.1 _)).send with
          | none => rfl
          | some _ => exact absurd ⟨hI'.1 _, by rw [hx]; rfl⟩ hsd⟩
      apply hpe
      rw [hc1']; exact hpe'
  have hc0' :
      firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1 =
      c := by rw [e, hcd]; rfl
  have hv0' :
      (Dafny.IMap.get (stepState pcall0 cparams crypto codec st tr qy).extra
      (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
        hc').vstable = true := by
    rw [extra_get_congr _ _ c hc0' hc' (hI'.1 _)]; exact hvm0 hv0
  have hd0'' : AbstractLogView.DelayOk
      (stepState pcall0 cparams crypto codec st tr qy).delay
      (viewDuration (stepState pcall0 cparams crypto codec st tr qy)
        (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
          hc') := by
    rw [viewDuration_congr _ _ c hc0' hc' (hI'.1 _), hdur _ hc0, hdel]; exact
        hd0
  by_cases hpe : Pending (stepState pcall0 cparams crypto codec st tr qy)
      (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
  · left; rw [hmu, (h2c' ⟨hs', hv0', hd0'', hpe⟩).1]; left; show 2 < 3; omega
  obtain ⟨e1, e2⟩ := h3c' ⟨hs', hv0', hd0'', hpe⟩
  have hcm' : ∀ (h' : Dafny.IMap.Mem
      (stepState pcall0 cparams crypto codec st tr qy).extra c),
      countdownMeasure (stepState pcall0 cparams crypto codec st tr qy)
        (firstDormantView (stepState pcall0 cparams crypto codec st tr qy) - 1)
          hc' =
      countdownMeasure (stepState pcall0 cparams crypto codec st tr qy) c
        h' := by
    intro h'
    have key : ∀ (a : View) (ea : a = c)
        (ha : Dafny.IMap.Mem
            (stepState pcall0 cparams crypto codec st tr qy).extra a),
        countdownMeasure (stepState pcall0 cparams crypto codec st tr qy) a ha =
          countdownMeasure (stepState pcall0 cparams crypto codec st tr qy) c
            h' := by
      intro a ea ha; subst ea; rfl
    exact key _ hc0' hc'
  have hnofair : ¬ ProofBuilder.Fair
      (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Tickp
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Fair
        crypto codec pcall0) (measure_ codec atask st).2 st
      { base := ProofBuilder.restrictTransition
          LogMultiviewImplementation.context crypto codec
          (childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).ctx0 qy
            tr.base, abs := tr.abs } := by
    intro hfair
    rw [hm2] at hfair
    have hf := (child_fair_unfold pcall0 cparams crypto codec st tr qy
      (firstDormantView st - 1)
      (.terminateF (SeqUtil.find (AbstractLogView.seqHonest st.nodes))) hc).1
        hfair
    obtain ⟨_, hfd2, _⟩ :=
      terminate_fair_advances pcall0 cparams crypto codec st tr qy
      (firstDormantView st - 1) _ hI hQV hT hC hst hex
      (by unfold View at *; omega) hC' ⟨hf2, hf3⟩ hc hf
    rw [e] at hfd2
    unfold View at *
    omega
  have htask : (measure_ codec atask st).2 =
      (measure_ codec atask
          (stepState pcall0 cparams crypto codec st tr qy)).2 := by
    rw [hm2, e2, e, hfirst]
  rw [e1, hmu, hcm' (hI'.1 c), hcm, hcm, hhlm]
  by_cases h1eq : honestLeaderMeasure st c = 1
  swap
  · right; refine ⟨hnofair, ?_, htask⟩; simp only [h1eq, false_and, ↓reduceIte]
  by_cases hsc : ViewSynchronized st c hc0
  · obtain ⟨_, hsc'⟩ :=
      viewSynchronized_stable pcall0 cparams crypto codec st tr qy c
      hI hst hC' hc0 hv0 hsc
      (by have := (firstDormantView_spec _ hex').1; rw [e, hcd]
           at this; exact this)
    have hsc'' :
        ViewSynchronized (stepState pcall0 cparams crypto codec st tr qy) c
        (hI'.1 c) := hsc'
    right
    refine ⟨hnofair, ?_, htask⟩
    simp only [h1eq, hsc, hsc'', not_true_eq_false, and_false, ↓reduceIte]
  · by_cases hsc' :
        ViewSynchronized (stepState pcall0 cparams crypto codec st tr qy) c
        (hI'.1 c)
    · left
      simp only [h1eq, hsc, hsc', not_true_eq_false, not_false_eq_true,
        and_true, and_false, ↓reduceIte]
      right; refine ⟨rfl, ?_⟩; show _ < _; omega
    · right
      refine ⟨hnofair, ?_, htask⟩
      have hlen := stepState_nodes pcall0 cparams crypto codec st tr qy
      simp only [h1eq, hsc, hsc', not_false_eq_true, and_self,
          ↓reduceIte, hlen.2.2.1]

theorem countdown_ok_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (atask : AbstractLogMultiview.Task)
    (h1 : CountdownHyp pcall0 cparams crypto codec st tr qy atask.dest)
    (h2 : ¬ SomeRegion st) :
    CountdownGoal pcall0 cparams crypto codec st tr qy atask := by
  have h1c := h1
  obtain ⟨_, _, _, _, hex, _, hge, _⟩ :=
    countdown_step_facts pcall0 cparams crypto codec st tr qy atask.dest h1
  obtain ⟨hI, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hst, _⟩ := h1c
  obtain ⟨hc, hge2, _⟩ := measure_tiers codec atask st hI hst h2 hex hge
  by_cases hr' : SomeRegion (stepState pcall0 cparams crypto codec st tr qy)
  · unfold CountdownGoal
    dsimp only
    left
    left
    have : (measure_ codec atask
        (stepState pcall0 cparams crypto codec st tr qy)).1.1 = 1 := by
      unfold measure_; rw [iteT hr']
    rw [this]
    omega
  by_cases hs : SyncOk st
  swap
  · exact tier8_ok pcall0 cparams crypto codec st tr qy atask h1 h2 hr' hs
  by_cases hv : (Dafny.IMap.get st.extra (firstDormantView st - 1) hc).vstable =
      true
  swap
  · exact tier6_ok pcall0 cparams crypto codec st tr qy atask h1 h2 hr'
        hs hge ⟨hc, hv⟩
  by_cases hd : AbstractLogView.DelayOk st.delay
      (viewDuration st (firstDormantView st - 1) hc)
  swap
  · exact tier5_ok pcall0 cparams crypto codec st tr qy atask h1 h2 hr' hs
        hge ⟨hc, hv, hd⟩
  by_cases hp : Pending st (firstDormantView st - 1)
  · exact tier2_ok pcall0 cparams crypto codec st tr qy atask h1 h2 hr' hs hge
        ⟨hc, hv, hd, hp⟩
  · exact tier3_ok pcall0 cparams crypto codec st tr qy atask h1 h2 hr' hs hge
        ⟨hc, hv, hd, hp⟩

theorem task_ok_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (aparams : List (Option LogMultiviewAPI.Parameters))
    (atask : AbstractLogMultiview.Task) (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) :
    let spec :=
      @AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2) Nonce
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let vx1 := ProofBuilder.treeOverNatVertex LogMultiviewImplementation.pp spec
    let vx2 := AbstractLogMultiview.spec
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      crypto codec vx1.ctx0 LogMultiviewImplementation.context
        (Invar pcall0) Orders.NatNat
      (interpretExtra pcall0) interpretNode (interpretTransition pcall0 cparams)
        measure_
      (vx1.extra' crypto codec pcall0) (vx1.node' crypto codec pcall0) vx1.Tickp
        (vx1.Qyp crypto codec pcall0) (vx1.Fair crypto codec pcall0)
        (vx2.Fair crypto codec (interpretPrivateCall pcall0))
        AbstractLogMultiview.HonestContextStep atask st tr qy := by
  intro spec cparams vx1 vx2
  rintro ⟨hinv, hqv, hcs⟩
  intro brtr rtr ast atr st'
  have hmv := multiviewContextStep_of_honest pcall0 codec st tr _ hcs
  show (vx2.Fair crypto codec (interpretPrivateCall pcall0)) atask ast atr ∨
    Orders.NatNat (measure_ codec atask st').1 (measure_ codec atask st).1 ∨
    (¬ ProofBuilder.Fair vx1.Tickp (vx1.Fair crypto codec pcall0)
      (measure_ codec atask st).2 st rtr ∧
      (measure_ codec atask st).1 = (measure_ codec atask st').1 ∧
      (measure_ codec atask st).2 = (measure_ codec atask st').2)
  by_cases hf2 :
      (vx2.Fair crypto codec (interpretPrivateCall pcall0)) atask ast atr
  · exact .inl hf2
  right
  have hf2' := hf2
  simp only [vx2, AbstractLogMultiview.spec, AbstractLogMultiview.Fair,
    AbstractLogMultiview.fairHelper_old, not_imp] at hf2'
  obtain ⟨⟨hte, hvl⟩, hnx⟩ := hf2'
  have hab : atr.base = tr.base := rfl
  obtain ⟨h1, h2, h3, h5, h6, h7, h8, h9, hAP, hCP, hCL, hDV⟩ := hinv
  have hreq : (match tr.base with
       | .local_ d ctx _ =>
         d < st.nodes.length ∧ st.nodes[d]!.isSome = true →
             (ctx.request ()).isSome = true
       | .global _ => True) := by
    rw [hab] at hvl
    revert hvl
    rcases tr.base with g | ⟨d, c, l⟩
    · intro _; trivial
    · intro hvl hh
      exact hvl ((ast_honest_iff pcall0 codec st d).2 hh)
  obtain ⟨hdl', hds', hncc, hstarted, hst⟩ :=
    (AbstractLogMultiview.terminationEnabled_old _ _).1 hte
  have hdh := (ast_honest_iff pcall0 codec st atask.dest).1 ⟨hdl', hds'⟩
  have hnode : ast.nodes[atask.dest]! =
      some (interpretNodeAt st.nodes[atask.dest]!.get!) := by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hdh.2
    show (ProofBuilder.semiInterpretNodes interpretNode codec st)[atask.dest]! =
        _
    rw [semiInterpretNodes_some _ _ _ _ n hn, hn]; rfl
  have hnc : ¬ NodeCommitted st.nodes[atask.dest]!.get! := by
    intro hcm
    apply hncc
    rw [hnode, Option.get!_some]
    exact decide_eq_true hcm
  have hs0 : Dafny.IMap.Mem st.nodes[atask.dest]!.get! 0 ∧
      (st.nodes[atask.dest]!.get! 0).get!.vcproof.isSome = true := by
    have := (AbstractLogMultiview.allNodesStarted_iff _).1 hstarted
        atask.dest ⟨hdl', hds'⟩
    rw [hnode, Option.get!_some] at this
    have hivc : (interpretNodeAt st.nodes[atask.dest]!.get!).vcproof =
        if Dafny.IMap.Mem st.nodes[atask.dest]!.get! 0 ∧
          (st.nodes[atask.dest]!.get! 0).get!.vcproof.isSome = true
        then some (st.nodes[atask.dest]!.get! 0).get!.vcproof.get!.1 else
              none := rfl
    rw [hivc] at this
    by_contra hx
    rw [iteF hx] at this; simp at this
  have hhyp : CountdownHyp pcall0 cparams crypto codec st tr qy atask.dest :=
    ⟨h1, h6, h7, h8, h9, h2, h3, h5, hCP, hCL, hAP, hDV, hmv, hqv, hreq,
      hst, hdh.1, hdh.2, hnc, hs0.1, hs0.2⟩
  by_cases hreg : SomeRegion st
  ·
    obtain ⟨hrv, _⟩ := regionViewOf_spec st
    have hR := hrv hreg
    have hR' :=
      region_stable_at pcall0 cparams crypto codec st tr qy (regionViewOf st)
      atask.dest h1 h6
      h2 h5 hAP hCP hCL h3 hmv hqv hst hR ⟨hdh.1, hdh.2, hnc⟩
    have hreg' : SomeRegion st' := ⟨regionViewOf st, hR'⟩
    have hle : regionViewOf st' ≤ regionViewOf st := by
      by_contra hlt
      exact (regionViewOf_spec st').2 hreg' _ (Nat.lt_of_not_le hlt) hR'
    have hm : measure_ codec atask st =
        ((1, regionViewOf st),
            .extraF (regionViewOf st, .commitF atask.dest)) := by
      unfold measure_; rw [iteT hreg]
    have hm' : measure_ codec atask st' =
        ((1, regionViewOf st'),
            .extraF (regionViewOf st', .commitF atask.dest)) := by
      unfold measure_; rw [iteT hreg']
    rw [hm, hm']
    rcases Nat.lt_or_ge (regionViewOf st') (regionViewOf st) with hlt | hge
    · left; right; exact ⟨rfl, hlt⟩
    have heq : regionViewOf st' = regionViewOf st := le_antisymm hle hge
    right
    refine ⟨?_, by rw [heq], by rw [heq]⟩
    intro hfair
    have hf :=
      (child_fair_unfold pcall0 cparams crypto codec st tr qy (regionViewOf st)
      (.commitF atask.dest) (h1.1 _)).1 hfair
    have hcd :=
      commit_delivers_the_proposal pcall0 cparams crypto codec st tr qy
      (regionViewOf st)
      atask.dest h1 h6 hAP hCP hCL h3 hqv hst hR
        ⟨hdh.1, hdh.2, hnc⟩ ⟨h1.1 _, hf⟩
    apply hnx
    rw [hab]
    revert hcd
    rcases hb : tr.base with g | ⟨d, c, l⟩
    · exact fun h => h.elim
    · cases l with
      | message cr src msg ps =>
        intro h
        obtain ⟨a, _, c'⟩ := h
        subst a
        exact ⟨rfl, trivial, c'⟩
      | _ => exact fun h => h.elim
  · have hcg :=
        countdown_ok_at pcall0 cparams crypto codec st tr qy atask hhyp hreg
    unfold CountdownGoal at hcg
    exact hcg

theorem view_queryEquivalenceAt {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (qy qy' : Query) (view : View) (h1 : ProofBuilder.TreeOverNatQueryEquiv
      (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
      Nonce)
      qy qy') : AbstractLogView.QueryEquivalence (qy.fn view) (qy'.fn view) :=
  h1 view

theorem query_checkPrepareCertificateEquivalence {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (qy qy' : Query) (view : View) (h1 : ProofBuilder.TreeOverNatQueryEquiv
      (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
      Nonce) qy qy') : AbstractLogView.CheckPrepareCertificateEquivalence
      (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl qy view)
      (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl
          qy' view) := by
  intro pcert
  show LogMultiviewImplementation.checkEarlierPrepareCertificateHelper qy
    view pcert () =
    LogMultiviewImplementation.checkEarlierPrepareCertificateHelper
      qy' view pcert ()
  unfold LogMultiviewImplementation.checkEarlierPrepareCertificateHelper
  split_ifs with hv
  · rfl
  · exact (view_queryEquivalenceAt pcall0 cparams crypto codec qy qy' pcert.view
        h1).2.2.2.1 pcert

theorem unsealImpl_equivalence {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (qy qy' : Query) (view : View) (unseal_ unseal' : LogMultiviewAPI.UnsealQ)
    (h1 : ProofBuilder.TreeOverNatQueryEquiv
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
        Nonce) qy qy') (h2 : ∀ pf : ViewProof, unseal_ pf () = unseal' pf ()) :
    ∀ pf : ViewProof,
      LogMultiviewImplementation.unsealImpl qy view unseal_ pf () =
        LogMultiviewImplementation.unsealImpl qy' view unseal' pf () := by
  intro pf
  cases view with
  | zero =>
    simp only [LogMultiviewImplementation.unsealImpl, ↓reduceIte,
      LogMultiviewImplementation.unsealImplZero, h2 pf]
  | succ w =>
    have hcc :=
        query_checkPrepareCertificateEquivalence pcall0 cparams crypto codec
        qy qy' (w + 1) h1
    have hrv := (view_queryEquivalenceAt pcall0 cparams crypto codec qy qy' w
        h1).2.2.2.2.2 _ _ hcc
    have e1 : ∀ x, (qy.fn w).checkReceivedNewViewMessage
        (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl qy
            (w + 1)) x () =
        (qy'.fn w).checkReceivedNewViewMessage
          (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl qy'
              (w + 1)) x () :=
      fun x => hrv x
    simp only [LogMultiviewImplementation.unsealImpl,
      Nat.succ_ne_zero, ↓reduceIte,
      LogMultiviewImplementation.unsealImplNonzero, Nat.succ_sub_one,
        Nat.succ_eq_add_one,
      LogMultiviewImplementation.unsealImplHelper, e1, h2]

theorem checkViewProofImpl_equivalence {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (qy qy' : Query) (view : View) (unseal_ unseal' : LogMultiviewAPI.UnsealQ)
    (h1 : ProofBuilder.TreeOverNatQueryEquiv
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
        Nonce) qy qy') (h2 : ∀ pf : ViewProof, unseal_ pf () = unseal' pf ()) :
    AbstractLogView.CheckViewProofEquivalence
      (LogMultiviewImplementation.checkViewProofImpl qy view unseal_)
      (LogMultiviewImplementation.checkViewProofImpl qy' view unseal') := by
  have hu := unsealImpl_equivalence pcall0 cparams crypto codec qy qy' view
      unseal_ unseal' h1 h2
  intro pf
  show RuntimeLibrary.futureOptionBool
    (LogMultiviewImplementation.unsealImpl qy view unseal_ pf) () =
    RuntimeLibrary.futureOptionBool
      (LogMultiviewImplementation.unsealImpl qy' view unseal' pf) ()
  simp only [RuntimeLibrary.futureOptionBool, hu pf]

theorem viewContext_equivalence_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (qy qy' : Query) (ctx ctx' : LogMultiviewAPI.Context)
    (view : View) (h1 : ProofBuilder.TreeOverNatQueryEquiv
      (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
      Nonce) qy qy') (h2 : ctx.interrupt () = ctx'.interrupt ())
    (h3 : ctx.request () = ctx'.request ())
    (h4 : ∀ pay : ViewProof, ctx.unseal_ pay () = ctx'.unseal_ pay ()) :
    ({ interrupt := LogMultiviewImplementation.interruptImpl codec qy view ctx,
        unseal_ := LogMultiviewImplementation.unsealImpl qy view ctx.unseal_,
        checkEarlierPrepareCertificate :=
          LogMultiviewImplementation.checkEarlierPrepareCertificateImpl qy
            view } :
        LogViewAPI.Context) =
      { interrupt := LogMultiviewImplementation.interruptImpl
          codec qy' view ctx',
        unseal_ := LogMultiviewImplementation.unsealImpl qy' view ctx'.unseal_,
        checkEarlierPrepareCertificate :=
          LogMultiviewImplementation.checkEarlierPrepareCertificateImpl
            qy' view } := by
  have hu :=
      unsealImpl_equivalence pcall0 cparams crypto codec qy qy' view _ _ h1 h4
  have hcp := query_checkPrepareCertificateEquivalence pcall0 cparams crypto
      codec qy qy' view h1
  have e2 : LogMultiviewImplementation.unsealImpl qy view ctx.unseal_ =
      LogMultiviewImplementation.unsealImpl qy' view ctx'.unseal_ :=
    funext fun pf => RuntimeLibrary.FutureOption.ext <| funext fun u => by cases u; exact hu pf
  have e3 :
      LogMultiviewImplementation.checkEarlierPrepareCertificateImpl qy view =
      LogMultiviewImplementation.checkEarlierPrepareCertificateImpl qy' view :=
    funext fun pc => RuntimeLibrary.FutureOption.ext <| funext fun u => by cases u; exact hcp pc
  rw [e2, e3]
  have e1 : LogMultiviewImplementation.interruptImpl codec qy view ctx =
      LogMultiviewImplementation.interruptImpl codec qy' view ctx' := by
    funext u
    cases u
    have hnu :=
        (view_queryEquivalenceAt pcall0 cparams crypto codec qy qy' view h1).2.1
    unfold LogMultiviewImplementation.interruptImpl
    cases view with
    | zero => simp only [↓reduceIte, h2, hnu]
    | succ w =>
      have hcc := query_checkPrepareCertificateEquivalence pcall0 cparams crypto
          codec qy qy' w h1
      have hvc :=
          checkViewProofImpl_equivalence pcall0 cparams crypto codec qy qy' w
          ctx.unseal_ ctx'.unseal_ h1 h4
      have hsn := (view_queryEquivalenceAt pcall0 cparams crypto codec qy qy' w
          h1).2.2.2.2.1 _ _ _ _ ⟨hcc, hvc⟩
      have hsn' : (qy.fn w).checkSendableNewViewMessage
          (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl qy w)
          (LogMultiviewImplementation.checkViewProofImpl qy w ctx.unseal_) () =
          (qy'.fn w).checkSendableNewViewMessage
          (LogMultiviewImplementation.checkEarlierPrepareCertificateImpl qy' w)
          (LogMultiviewImplementation.checkViewProofImpl qy' w ctx'.unseal_)
            () := hsn
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one,
        Nat.succ_eq_add_one, hsn', hnu, h3]
  rw [e1]

theorem view_context_condition_at {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (cparams : List (Option LogMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : Invar pcall0 crypto codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((childVertex (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)).Qyp
        crypto codec pcall0) st tr.base qy)
    (hmc : MultiviewContextStep pcall0 codec st tr)
    (view : View) (hm : Dafny.IMap.Mem st.extra view) :
    AbstractLogView.HonestContextStep (pcall0 (JoinProgram.codecAt codec view))
      (viewSt st view hm)
        (viewTr pcall0 cparams crypto codec st tr qy view) := by
  obtain ⟨hI, hVCC, _, hICM, _, _, hCI, _, hAP, -⟩ := h1
  unfold AbstractLogView.HonestContextStep AbstractLogView.ContextStep
  rcases hk : (viewTr pcall0 cparams crypto codec st tr qy view).base with
    g | ⟨d, c, l⟩
  · trivial
  intro hnode
  have hd : d < st.nodes.length ∧ st.nodes[d]!.isSome = true :=
    (viewSt_honest_iff st hI view hm d).1 (honestNode_iff_guard.1 hnode)
  have hloc :=
      viewTr_local_at pcall0 cparams crypto codec st tr qy view d (by rw [hk])
  rcases hb : tr.base with g' | ⟨dest, c0, l0⟩
  · rw [hb] at hloc; exact hloc.elim
  rw [hb] at hloc
  have hx : d = dest := hloc
  subst hx
  have h8 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False := by rw [hb]; exact hd
  obtain ⟨_, hv⟩ := view_valid_local_at pcall0 cparams crypto codec st tr qy
    view hI hAP hCI hmc h8 h2
  rw [hk] at hv
  have hqs : qy.isSome = true := h2.1.mp (by rw [hb]; exact hd)
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hqs
  have hvi := view_valid_interrupt pcall0 cparams crypto codec st tr q view hI
    hVCC d c0 l0 hb hd h2 hmc
  exact ⟨hv.2, hv.1, hvi⟩

def Traverses {M1 M2 P Nonce : Type}
    (pcall : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (aparams : List (Option LogMultiviewAPI.Parameters)) : Prop :=
  let spec :=
    @AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2) Nonce
  let cparams := ProofBuilder.mapParams Function_.identity aparams
  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall aparams crypto)
    LogMultiviewImplementation.context
    LogMultiviewImplementation.interface
    cparams
    aparams
    (ProofBuilder.treeOverNatVertex LogMultiviewImplementation.pp spec) pcall
    AbstractLogMultiview.spec (interpretPrivateCall pcall)
    (ProofBuilder.treeOverNatContextStep spec AbstractLogView.contextStep)
    AbstractLogMultiview.contextStep

theorem traversal {M1 M2 P Nonce : Type}
    (pcall0 : PrePrivateCall (LogMultiviewImplementation.Message2 M1 M2) P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2))
    (aparams : List (Option LogMultiviewAPI.Parameters)) :
    Traverses pcall0 crypto codec aparams := by
  have hctx : ∀ (evt : Event) (qy qy' : Query)
      (ctx ctx' : LogMultiviewAPI.Context),
      ProofBuilder.TreeOverNatQueryEquiv
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
          Nonce) qy qy' →
      ctx.interrupt () = ctx'.interrupt () → ctx.request () = ctx'.request () →
      (∀ pay, ctx.unseal_ pay () = ctx'.unseal_ pay ()) →
      ProofBuilder.TreeOverNatContextEquiv
        (@AbstractLogView.spec P (LogMultiviewImplementation.Message2 M1 M2)
        Nonce) (LogMultiviewImplementation.context codec evt qy ctx)
        (LogMultiviewImplementation.context codec evt qy' ctx') := by
    intro evt qy qy' ctx ctx' hq hi hr hu
    refine ⟨?_, fun view => ?_⟩
    · unfold LogMultiviewImplementation.context
      cases evt with
      | message m s => dsimp only; cases codec.dec m <;> rfl
      | _ => rfl
    · have hv := viewContext_equivalence_at pcall0
        (ProofBuilder.mapParams Function_.identity aparams)
        crypto codec qy qy' ctx ctx' view hq hi hr hu
      have hk : ∀ (q : Query) (c : LogMultiviewAPI.Context),
          (LogMultiviewImplementation.context codec evt q c).kctx view =
            { interrupt := LogMultiviewImplementation.interruptImpl
                codec q view c,
              unseal_ := LogMultiviewImplementation.unsealImpl q view c.unseal_,
              checkEarlierPrepareCertificate :=
                LogMultiviewImplementation.checkEarlierPrepareCertificateImpl q
                  view } := by
        intro q c
        unfold LogMultiviewImplementation.context
        cases evt with
        | message m s => dsimp only; cases codec.dec m <;> rfl
        | _ => rfl
      rw [hk, hk]
      exact hv
  refine ⟨Orders.natNat_spec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun st tr qy ⟨hinv, hqv, hcs⟩ view hm =>
      view_context_condition_at pcall0
        (ProofBuilder.mapParams Function_.identity aparams)
          crypto codec st tr qy
        hinv hqv (multiviewContextStep_of_honest pcall0 codec st tr _ hcs) view
        hm⟩
  ·
    refine ⟨fun x y => ⟨fun h c c' hc => ?_, fun h c c' hc => ?_⟩,
        fun x y z ⟨h1, h2⟩ c c' hc => ?_⟩
    · have hc' : AbstractLogMultiview.UnsealEquivalent c' c :=
          fun pf => (hc pf).symm
      obtain ⟨a, b⟩ := h c' c hc'
      exact ⟨a.symm, fun v => (b v).symm⟩
    · have hc' : AbstractLogMultiview.UnsealEquivalent c' c :=
          fun pf => (hc pf).symm
      obtain ⟨a, b⟩ := h c' c hc'
      exact ⟨a.symm, fun v => (b v).symm⟩
    · have hr : AbstractLogMultiview.UnsealEquivalent c' c' := fun _ => rfl
      obtain ⟨a1, b1⟩ := h1 c c' hc
      obtain ⟨a2, b2⟩ := h2 c' c' hr
      exact ⟨a1.trans a2, fun v => (b1 v).trans (b2 v)⟩
  ·
    intro evt ctx qy qy' hq
    exact hctx evt qy qy' ctx ctx hq rfl rfl (fun _ => rfl)
  ·
    intro evt qy qy' hq c c' hc
    have hc' : ∀ pf, c pf () = c' pf () := hc
    have hv : ∀ view, (qy.fn view).nowCommit
        (LogMultiviewImplementation.unsealImpl qy view c) =
        (qy'.fn view).nowCommit
          (LogMultiviewImplementation.unsealImpl qy' view c') := by
      intro view
      exact (view_queryEquivalenceAt pcall0
        (ProofBuilder.mapParams Function_.identity aparams) crypto codec qy
          qy' view hq).1 _ _
        (unsealImpl_equivalence pcall0
          (ProofBuilder.mapParams Function_.identity aparams) crypto codec qy
            qy' view c c' hq hc')
    refine ⟨?_, fun view => ?_⟩
    · show LogMultiviewImplementation.nowCommitHelper codec evt qy c =
        LogMultiviewImplementation.nowCommitHelper codec evt qy' c'
      unfold LogMultiviewImplementation.nowCommitHelper
      cases evt with
      | message m s => cases codec.dec m <;> simp only [hv]
      | _ => rfl
    · show ((qy.fn view).nowCommit
        (LogMultiviewImplementation.unsealImpl qy view c)).isSome =
        ((qy'.fn view).nowCommit
            (LogMultiviewImplementation.unsealImpl qy' view c')).isSome
      rw [hv]
  ·
    intro evt qy ctx ctx' h
    obtain ⟨hq, h⟩ := h
    subst h
    exact hctx evt qy qy ctx ctx hq rfl rfl (fun _ => rfl)
  ·
    intro st id evt qy qy' hq
    have hr : ∀ u : LogMultiviewAPI.UnsealQ, qy.nowCommit u = qy'.nowCommit u :=
      fun u => (hq u u (fun _ => rfl)).1
    have he : qy.nowCommit = qy'.nowCommit := funext hr
    unfold AbstractLogMultiview.spec
    simp only [AbstractLogMultiview.queryValid_old, he]
  ·
    intro st
    refine ⟨fun hinit => ?_, fun ⟨hinv, htick⟩ => tickOk_at pcall0 crypto codec
        aparams st hinv.1 htick⟩
    obtain ⟨hI, hH, hV, hA, hM, hT, hC, hCI, hD, hCP, hCL, hDV, hInit⟩ :=
      init_ok pcall0 crypto codec aparams st
        (hinit.1.trans (ProofBuilder.honestNodes_mapParams _ _)) hinit.2.2
    exact ⟨⟨hI, hV, hH, hM, hT, hC, hCI, hD, hA, hCP, hCL, hDV⟩, hInit.1,
      hInit.2⟩
  · intro st id evt qy
    exact queryOk_at pcall0 crypto codec aparams st id evt qy
  · intro st tr qy
    exact transitionOk_at pcall0 crypto codec aparams st tr qy
  · intro st tr qy id
    exact transition_nodeOk_at pcall0 crypto codec aparams st tr qy id
  · intro atask st tr qy
    exact task_ok_at pcall0 crypto codec aparams atask st tr qy

theorem proof_ok {M1 M2 P Nonce : Type} : ProofBuilder.EdgeOk
      (proof (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)) := by
  intro pcall crypto addr codec params _
  exact ⟨param_refinement params, traversal pcall crypto codec params⟩

theorem proof_from {M1 M2 P Nonce : Type} :
    ProofBuilderImplementation.EdgeFrom ProofBuilder.Params.UI
      (fun dir => ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.UI dir)
          LogMultiviewImplementation.pp)
      (proof (M1 := M1) (M2 := M2) (P := P) (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ _ => trivial, fun _ _ h =>
      LogMultiviewImplementation.pp_ui h⟩

end LogMultiviewRestriction
