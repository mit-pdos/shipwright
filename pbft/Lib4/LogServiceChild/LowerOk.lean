import Lib4.LogServiceChild.Lower
import Lib4.ReplicatedLogService.Sync
import Lib4.LogServiceChild.Rules
import Lib4.LogServiceChild.Identity

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogServiceChildIdentity

variable {PC PP M' NN : Type} {S : ProofBuilder.Sig PP PC M'}

theorem restrict_id_cases (vx : ProofBuilder.Vertex S NN) (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M') (pcall : PC) (st : S.State)
    (b : EnumeratedNetwork.Transition S.Context NN) (qy : Option S.Query)
    (hqv : ProofBuilder.QueryValidity crypto codec (vx.Qyp crypto codec pcall) st b qy) :
    ProofBuilder.restrictTransition (fun _ _ _ c => c) crypto codec vx.ctx0 qy b = b ∨
    ∃ dest ctx l, b = .local_ dest ctx l ∧
      ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) ∧
      ProofBuilder.restrictTransition (fun _ _ _ c => c) crypto codec vx.ctx0 qy b =
        .local_ dest vx.ctx0 l := by
  cases b with
  | global g => exact Or.inl rfl
  | local_ dest ctx l =>
    cases qy with
    | some q => exact Or.inl rfl
    | none =>
      right
      refine ⟨dest, ctx, l, rfl, ?_, rfl⟩
      have := hqv.1
      simpa using this

theorem next_restrict_id (vx : ProofBuilder.Vertex S NN) (hid : ProofBuilderIdentity.IdentityOk vx)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M') (pcall : PC) (st : S.State)
    (tr : S.Transition NN) (qy : Option S.Query)
    (hqv : ProofBuilder.QueryValidity crypto codec (vx.Qyp crypto codec pcall) st tr.base qy) :
    let rtr : S.Transition NN :=
      { base := ProofBuilder.restrictTransition (fun _ _ _ c => c) crypto codec vx.ctx0 qy tr.base,
        abs := tr.abs }
    ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall) (vx.node' crypto codec pcall) st rtr =
      ProofBuilder.next vx.Tickp (vx.extra' crypto codec pcall) (vx.node' crypto codec pcall) st tr ∧
    vx.extra' crypto codec pcall st rtr = vx.extra' crypto codec pcall st tr ∧
    (∀ id n, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
      vx.node' crypto codec pcall st rtr id n = vx.node' crypto codec pcall st tr id n) ∧
    (∀ t, vx.Fair crypto codec pcall t st rtr ↔ vx.Fair crypto codec pcall t st tr) := by
  intro rtr
  obtain ⟨-, -, -, -, hoff⟩ := hid crypto codec pcall
  rcases restrict_id_cases vx crypto codec pcall st tr.base qy hqv with h | ⟨dest, ctx, l, hb, hnl, h⟩
  · have e : rtr = tr := by
      obtain ⟨b, a⟩ := tr
      simp only [rtr, h]
    rw [e]
    exact ⟨rfl, rfl, fun _ _ _ => rfl, fun _ => Iff.rfl⟩
  · obtain ⟨b, a⟩ := tr
    subst hb
    have e : rtr = { base := .local_ dest vx.ctx0 l, abs := a } := by simp only [rtr, h]
    rw [e]
    obtain ⟨he, hn, hf⟩ := hoff st a dest ctx l hnl
    refine ⟨?_, he, hn, hf⟩
    have hnx : ProofBuilder.nextNodes (vx.node' crypto codec pcall) st
        { base := .local_ dest vx.ctx0 l, abs := a } =
        ProofBuilder.nextNodes (vx.node' crypto codec pcall) st
        { base := .local_ dest ctx l, abs := a } := by
      unfold ProofBuilder.nextNodes
      congr 1
      funext i
      split
      · rename_i n hi
        have hl : i.val < st.nodes.length ∧ st.nodes[i.val]!.isSome = true := by
          refine ⟨i.isLt, ?_⟩
          rw [getElem!_pos st.nodes i.val i.isLt]
          rw [Fin.getElem_fin] at hi
          rw [hi]; rfl
        rw [hn i.val n hl]
      · rfl
    simp only [ProofBuilder.next, Bool.false_eq_true, false_and, ↓reduceIte, he, hnx]

end LogServiceChildIdentity

namespace AbstractLogServiceChild

open ReplicatedLogServiceRestriction

variable {M P1 P2 P4 Nonce : Type}

theorem semi_istL (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4) :
    ProofBuilder.semiInterpretStateExtra codec (refstL wf pcJ) (fun _ _ _ n => n) st =
      istL wf pcJ codec st := by
  have h := congrArg ProofBuilder.AbstractState.nodes
    (ProofBuilderIdentity.semiInterpret_id codec st)
  simp only [ProofBuilder.semiInterpretStateExtra] at h ⊢
  rw [h]
  rfl

theorem childPost_eq (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (pcJ : PrePrivateCallJ M P1 P2 P4) (wf : Runtime.Message → Bool) (st : StateJ P1 P2 P4)
    (tr : TransitionC P1 P2 P4 Nonce) (w : Set (NodeID × NodeID))
    (qy : Option ReplicatedLogServiceAPI.QueryJ)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ) st tr.base qy) :
    postJ crypto codec pcJ (istL wf pcJ codec st)
        { base := tr.base, abs := { first := keepT tr.abs, second := w } } =
      resetJ { childPost crypto codec pcJ st tr qy with
        time := (postJ crypto codec pcJ (istL wf pcJ codec st)
          { base := tr.base, abs := { first := keepT tr.abs, second := w } }).time } := by
  obtain ⟨-, -, -, hframe, -⟩ := LogServiceChildIdentity.identityOk
    (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) crypto codec pcJ
  have h0 := (LogServiceChildIdentity.next_restrict_id (J M P1 P2 P4 Nonce)
    LogServiceChildIdentity.identityOk crypto codec pcJ st tr qy hqv).1
  have hk := keep_next crypto codec pcJ st tr (fun ht => hframe st _ (Or.inr ⟨rfl, ht⟩))
  show resetJ (ProofBuilder.next (J M P1 P2 P4 Nonce).Tickp
      ((J M P1 P2 P4 Nonce).extra' crypto codec pcJ) ((J M P1 P2 P4 Nonce).node' crypto codec pcJ)
      (resetJ st) (fillTr tr)) = _
  rw [hk]
  unfold childPost
  rw [h0]
  rfl

theorem extra_eq (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (pcJ : PrePrivateCallJ M P1 P2 P4) (st : StateJ P1 P2 P4)
    (tr : TransitionC P1 P2 P4 Nonce) (qy : Option ReplicatedLogServiceAPI.QueryJ)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ) st tr.base qy) :
    (J M P1 P2 P4 Nonce).extra' crypto codec pcJ st tr =
      (childPost crypto codec pcJ st tr qy).extra := by
  obtain ⟨-, -, -, hframe, -⟩ := LogServiceChildIdentity.identityOk
    (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) crypto codec pcJ
  rw [childPost, ProofBuilderIdentity.next_extra _ _ _ hframe]
  exact ((LogServiceChildIdentity.next_restrict_id (J M P1 P2 P4 Nonce)
    LogServiceChildIdentity.identityOk crypto codec pcJ st tr qy hqv).2.1).symm

theorem moves_iff (wf : Runtime.Message → Bool) (pc : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (s s' : StateJ P1 P2 P4)
    (tr : ReplicatedLogServiceRestriction.Transition P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceRestriction.Query) (p : NodeID × NodeID)
    (h : s' = nextState wf pc cparams crypto codec s tr qy) :
    Moves s s' p ↔ SrcMoves wf pc cparams crypto codec s tr qy p.1 p.2 := by
  unfold Moves
  rw [h]
  exact Iff.rfl

theorem p2ctx_of (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4) (trL : TransitionJ P1 P2 P4 Nonce)
    (qyL : Option ReplicatedLogServiceAPI.QueryJ) (p : NodeID × NodeID)
    (hinv : Invar wf pcJ crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
        ((cVx (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Qyp crypto codec
          pcJ) st trL.base (qyL))
    (hcs : ∀ a, AbstractReplicatedLogService.ContextStep (aState wf codec st)
        { base := trL.base, abs := a })
    (hg : GoodCtx wf st p)
    (hm : ¬ SrcMoves wf pcJ cparams crypto codec st trL (qyL)
      p.1 p.2) :
    P2Ctx wf pcJ cparams crypto codec st trL (qyL) p.1
      (ExecutionLedger.expected st.nodes[p.2]!.get!.first.second.first.ledger p.1) p.2 := by
  obtain ⟨hst, hcf, hl, hs, hcu, ha, hc, hp0, hpw, hca, hnr, hnf⟩ := hg
  exact ⟨⟨hinv, hqv, hst, hl, hs, rfl, hcu, ha, hc, hp0, hpw, hca, hnr, hm, hcs _⟩, hcf, hnf⟩

section rules

variable (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M)) (st : StateJ P1 P2 P4)
  (tr : TransitionC P1 P2 P4 Nonce) (w : Set (NodeID × NodeID))
  (qy : Option ReplicatedLogServiceAPI.QueryJ)

theorem lower_rule (hinv : Invar wf pcJ crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ) st tr.base qy)
    (hcs : ProofBuilder.ContextStepAt (contextStep (M := M) (Nonce := Nonce) wf) crypto codec
      pcJ (istL wf pcJ codec st) { base := tr.base, abs := { first := keepT tr.abs, second := w } }) :
    Required wf (CGset wf pcJ codec st) (GEset st) st (childPost crypto codec pcJ st tr qy) ⊆
      CGset wf pcJ codec (childPost crypto codec pcJ st tr qy) := by
  obtain ⟨trL, qyL, -, -, hcsL, hsv, hqvV⟩ :=
    lower_step_view wf pcJ [] crypto codec st tr w qy hqv hcs
  have hp2 := fun p hg hm => p2ctx_of wf pcJ [] crypto codec st trL qyL p hinv hqvV hcsL hg
    ((moves_iff wf pcJ [] crypto codec st _ trL _ p hsv).not.1 hm)
  intro p hp
  show CurrentGoodAt wf pcJ codec (childPost crypto codec pcJ st tr qy) p.1 p.2
  rw [hsv]
  rcases hp with ⟨hcg, hg, hD, hM⟩ | ⟨hg, he, hge, hD, hM⟩
  · unfold Decided at hD
    rw [hsv, not_or] at hD
    exact (g_ent_good_task_step_g wf pcJ [] crypto codec st trL
      (qyL) p.1 p.2 _ (hp2 p hg hM) hcg hD.1 hD.2).1
  · unfold Decided at hD
    rw [hsv, not_or] at hD
    unfold epochOf at he hge
    rw [hsv] at he hge
    have hge' : GoodStatic st (maxEpoch st + 1) := by rw [← he]; exact hge
    exact good_entry wf pcJ [] crypto codec st trL (qyL) p.1
      p.2 _ (hp2 p hg hM) hge' he hD.1 hD.2

theorem lower_epochs (hinv : Invar wf pcJ crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ) st tr.base qy)
    (hcs : ProofBuilder.ContextStepAt (contextStep (M := M) (Nonce := Nonce) wf) crypto codec
      pcJ (istL wf pcJ codec st) { base := tr.base, abs := { first := keepT tr.abs, second := w } }) :
    GEset (childPost crypto codec pcJ st tr qy) = GEset st := by
  obtain ⟨trL, qyL, -, -, -, hsv, -⟩ :=
    lower_step_view wf pcJ [] crypto codec st tr w qy hqv hcs
  obtain ⟨-, hdel, hlen, hsome, -⟩ :=
    step_frame wf pcJ [] crypto codec st trL (qyL)
  have hpar := params_kept_aux_bs wf pcJ [] crypto codec st trL
    (qyL)
  ext e
  show GoodStatic (childPost crypto codec pcJ st tr qy) e ↔ GoodStatic st e
  rw [hsv]
  exact (good_same _ _ e ⟨hlen, hsome⟩ ⟨hpar, hdel⟩).1 e

theorem extraI_eq (hinv : Invar wf pcJ crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ) st tr.base qy)
    (hcs : ProofBuilder.ContextStepAt (contextStep (M := M) (Nonce := Nonce) wf) crypto codec
      pcJ (istL wf pcJ codec st)
      { base := tr.base,
        abs := { first := keepT tr.abs, second := CGset wf pcJ codec (childPost crypto codec pcJ st tr qy) } }) :
    extraI wf crypto codec pcJ (istL wf pcJ codec st)
        { base := tr.base,
          abs := { first := keepT tr.abs,
                   second := CGset wf pcJ codec (childPost crypto codec pcJ st tr qy) } } =
      refstL wf pcJ codec (childPost crypto codec pcJ st tr qy) := by
  have h1 := extra_eq crypto codec pcJ st tr qy hqv
  have h2 := lower_rule wf pcJ crypto codec st tr _ qy hinv hqv hcs
  have h3 := lower_epochs wf pcJ crypto codec st tr _ qy hinv hqv hcs
  have h4 := childPost_eq crypto codec pcJ wf st tr
    (CGset wf pcJ codec (childPost crypto codec pcJ st tr qy)) qy hqv
  have h2' : Required wf (istL wf pcJ codec st).extra.second.good
      (istL wf pcJ codec st).extra.second.goodEpochs (jSt (istL wf pcJ codec st))
      (postJ crypto codec pcJ (istL wf pcJ codec st)
        { base := tr.base,
          abs := { first := keepT tr.abs,
                   second := CGset wf pcJ codec (childPost crypto codec pcJ st tr qy) } }) ⊆
      CGset wf pcJ codec (childPost crypto codec pcJ st tr qy) := by
    rw [h4]
    exact (required_reset wf _ _ st _ _).symm ▸ h2
  have e1 : keepX ((J M P1 P2 P4 Nonce).extra' crypto codec pcJ (jSt (istL wf pcJ codec st))
      (jTr { base := tr.base,
             abs := { first := keepT tr.abs,
                      second := CGset wf pcJ codec (childPost crypto codec pcJ st tr qy) } })) =
      keepX (childPost crypto codec pcJ st tr qy).extra :=
    (keepX_extra crypto codec pcJ st tr).trans (congrArg keepX h1)
  simp only [extraI, refstL]
  rw [Set.union_eq_left.2 h2', e1, h3]
  rfl

theorem postI_extra
    (hx : extraI wf crypto codec pcJ (istL wf pcJ codec st)
        { base := tr.base, abs := { first := keepT tr.abs, second := w } } =
      refstL wf pcJ codec (childPost crypto codec pcJ st tr qy))
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ) st tr.base qy) :
    let st' := postI wf crypto codec pcJ (istL wf pcJ codec st)
        { base := tr.base, abs := { first := keepT tr.abs, second := w } }
    jSt st' = resetJ { childPost crypto codec pcJ st tr qy with time := (jSt st').time } ∧
      st'.extra.second.good = CGset wf pcJ codec (childPost crypto codec pcJ st tr qy) := by
  intro st'
  have hJ : jSt st' = resetJ { childPost crypto codec pcJ st tr qy with time := (jSt st').time } := by
    rw [jSt_postI]; exact childPost_eq crypto codec pcJ wf st tr w qy hqv
  refine ⟨hJ, ?_⟩
  obtain ⟨b, a⟩ := tr
  dsimp only at hx ⊢
  cases b with
  | local_ d c l => simp only [st', postI, ProofBuilder.next, hx]; rfl
  | global g =>
    cases g with
    | stabilize => simp only [st', postI, ProofBuilder.next, hx]; rfl
    | noop => rfl
    | tick =>
      by_cases ht : tickI (M := M) (Nonce := Nonce) (istL wf pcJ codec st)
      · simp only [st', postI, ProofBuilder.next, ht, hx, not_true_eq_false, and_false,
          ↓reduceIte]
        rfl
      · have ht0 : ¬ (J M P1 P2 P4 Nonce).Tickp st := fun h => ht (tick_reset st h)
        simp only [st', postI, ProofBuilder.next, ht, not_false_eq_true, and_true, ↓reduceIte]
        simp only [childPost, ProofBuilder.next, ProofBuilder.restrictTransition, ht0,
          not_false_eq_true, and_true, ↓reduceIte]
        rfl

end rules

section conds

variable (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
  (params : List (Option ReplicatedLogServiceAPI.ParametersJ))

theorem lower_transition (st : StateJ P1 P2 P4) (tr : TransitionC P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt crypto codec
      (J M P1 P2 P4 Nonce).ctx0 (fun _ _ _ c => c) (Invar wf pcJ) (refstL wf pcJ)
      (fun _ _ _ n => n) (lowerRef wf pcJ params crypto).reftr
      ((J M P1 P2 P4 Nonce).extra' crypto codec pcJ) (extraI wf crypto codec pcJ)
      ((J M P1 P2 P4 Nonce).node' crypto codec pcJ) (J M P1 P2 P4 Nonce).Tickp
      ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ)
      (ProofBuilder.ContextStepAt (contextStep (M := M) (Nonce := Nonce) wf) crypto codec pcJ)
      st tr qy := by
  rintro ⟨hinv, hqv, hcs⟩
  rw [semi_istL] at hcs
  obtain ⟨trL, qyL, hrtr, hqvJ, hcsL, -, -⟩ :=
    lower_step_view wf pcJ [] crypto codec st tr _ qy hqv hcs
  have ht := transition_condition_atP wf pcJ crypto codec [] st trL qyL
    ⟨hinv, hqvJ, by
      dsimp only
      exact (contextStepP_iff wf codec st _).2 (hcsL _)⟩
  have hc : childPost crypto codec pcJ st tr qy =
      ProofBuilder.next (vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).Tickp
        ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).extra' crypto codec pcJ)
        ((vxJ (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)).node' crypto codec pcJ)
        st (rtrJ wf crypto codec trL qyL) := by
    rw [hrtr]; rfl
  refine ⟨?_, ?_⟩
  · show Invar wf pcJ crypto codec (childPost crypto codec pcJ st tr qy)
    rw [hc]; exact ht.1
  · rw [semi_istL]
    exact (extraI_eq wf pcJ crypto codec st tr qy hinv hqv hcs).symm

theorem lower_node (st : StateJ P1 P2 P4) (tr : TransitionC P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ) (id : NodeID) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt crypto codec
      (J M P1 P2 P4 Nonce).ctx0 (fun _ _ _ c => c) (Invar wf pcJ) (refstL wf pcJ)
      (fun _ _ _ n => n) (lowerRef wf pcJ params crypto).reftr
      ((J M P1 P2 P4 Nonce).extra' crypto codec pcJ) (extraI wf crypto codec pcJ)
      ((J M P1 P2 P4 Nonce).node' crypto codec pcJ) (nodeI crypto codec pcJ)
      (J M P1 P2 P4 Nonce).Tickp ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ)
      (ProofBuilder.ContextStepAt (contextStep (M := M) (Nonce := Nonce) wf) crypto codec pcJ)
      st tr qy id := by
  obtain ⟨b, a⟩ := tr
  cases b with
  | global g => intro _; rfl
  | local_ d c l =>
    intro h
    have hn := (LogServiceChildIdentity.next_restrict_id (J M P1 P2 P4 Nonce)
      LogServiceChildIdentity.identityOk crypto codec pcJ st ⟨.local_ d c l, a⟩ qy h.2.1).2.2.1
      id (st.nodes[id]!.get h.2.2.2.1) ⟨h.2.2.1, h.2.2.2.1⟩
    dsimp only
    rw [semi_istL]
    exact hn

theorem lower_context (st : StateJ P1 P2 P4) (tr : TransitionC P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ) :
    ProofBuilder.TransparentSemiReducedConditionsContextAt crypto codec
      (J M P1 P2 P4 Nonce).ctx0 (fun _ _ _ c => c) (Invar wf pcJ) (refstL wf pcJ)
      (fun _ _ _ n => n) (lowerRef wf pcJ params crypto).reftr
      ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ)
      (ProofBuilder.ContextStepAt (LogServiceJoin.contextStep (M := M) (P1 := P1) (P2 := P2)
        (P4 := P4) (Nonce := Nonce)) crypto codec pcJ)
      (ProofBuilder.ContextStepAt (contextStep (M := M) (Nonce := Nonce) wf) crypto codec pcJ)
      st tr qy := by
  rintro ⟨hinv, hqv, hcs⟩
  rw [semi_istL] at hcs
  obtain ⟨trL, qyL, hrtr, hqvJ, hcsL, -, -⟩ :=
    lower_step_view wf pcJ [] crypto codec st tr _ qy hqv hcs
  have h : ProofBuilder.ContextStepAt (LogServiceJoin.contextStep (M := M) (P1 := P1) (P2 := P2)
      (P4 := P4) (Nonce := Nonce)) crypto codec pcJ st (rtrJ wf crypto codec trL qyL) :=
    context_condition_atP wf pcJ crypto codec [] st trL qyL
      ⟨hinv, hqvJ, by
        exact (contextStepP_iff wf codec st _).2 (hcsL _)⟩
  rw [hrtr] at h
  exact h

theorem lower_state (hI : ImplParamsOkL params) (st : StateJ P1 P2 P4) :
    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto codec (refstL wf pcJ)
      (fun _ _ _ n => n) (Invar wf pcJ)
      (ProofBuilder.InitAt params ((J M P1 P2 P4 Nonce).Init pcJ params))
      (ProofBuilder.PublicInit (S := SigI M P1 P2 P4) params
        ((spec (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Init pcJ params))
      (J M P1 P2 P4 Nonce).Tickp
      (spec (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf).Tickp st := by
  obtain ⟨aparams, rfl, hq⟩ := hI
  have h := state_condition_atP wf pcJ crypto codec aparams st hq
  refine ⟨fun hi => ⟨(h.1 hi).1, ?_⟩, fun hi => ?_⟩
  · rw [semi_istL]
    exact ⟨fun _ _ _ => rfl, init_reset pcJ _ st hi.2.2, lower_init st wf pcJ codec⟩
  · rw [semi_istL]
    exact tick_reset st hi.2

end conds

section tasks

variable (wf : Runtime.Message → Bool) (pcJ : PrePrivateCallJ M P1 P2 P4)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
  (params : List (Option ReplicatedLogServiceAPI.ParametersJ))

theorem through_fall (a a' : Nat × ProofBuilder.AbstractTask ReplicatedLogServiceRestriction.Task)
    (h : a'.1 < a.1) :
    LessL (through a').1 (through a).1 := h

theorem through_stay (st : StateJ P1 P2 P4) (tr : TransitionC P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ) (trL : TransitionJ P1 P2 P4 Nonce)
    (qyL : Option ReplicatedLogServiceAPI.QueryJ)
    (hrtr : rtrJ wf crypto codec trL qyL =
      { base := ProofBuilder.restrictTransition (fun _ _ _ c => c) crypto codec
          (J M P1 P2 P4 Nonce).ctx0 qy tr.base, abs := tr.abs })
    (a : Nat × ProofBuilder.AbstractTask ReplicatedLogServiceRestriction.Task)
    (hnf : ¬ FairV wf pcJ [] crypto codec a.2 st trL qyL) :
    LessL (through a).1 (through a).1 ∨
      (¬ ProofBuilder.Fair (J M P1 P2 P4 Nonce).Tickp ((J M P1 P2 P4 Nonce).Fair crypto codec pcJ)
          (through a).2 st
          { base := ProofBuilder.restrictTransition (fun _ _ _ c => c) crypto codec
              (J M P1 P2 P4 Nonce).ctx0 qy tr.base, abs := tr.abs } ∧
        (through a).1 = (through a).1 ∧ (through a).2 = (through a).2) :=
  Or.inr ⟨fun hF => hnf (fair_other wf pcJ _ crypto codec st trL qyL _ (by rw [hrtr]; exact hF)),
    rfl, rfl⟩

theorem lower_task_intro (atask : Task) (st : StateJ P1 P2 P4) (tr : TransitionC P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ)
    (h : Invar wf pcJ crypto codec st →
      ProofBuilder.QueryValidity crypto codec ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ) st
        tr.base qy →
      ProofBuilder.ContextStepAt (contextStep (M := M) (Nonce := Nonce) wf) crypto codec pcJ
        (istL wf pcJ codec st)
        { base := tr.base, abs := (lowerRef wf pcJ params crypto).reftr crypto codec st tr qy } →
      fairI wf crypto codec pcJ atask (istL wf pcJ codec st)
        { base := tr.base, abs := (lowerRef wf pcJ params crypto).reftr crypto codec st tr qy } ∨
      LessL
        (measureL wf pcJ codec atask (childPost crypto codec pcJ st tr qy)).1
        (measureL wf pcJ codec atask st).1 ∨
      (¬ ProofBuilder.Fair (J M P1 P2 P4 Nonce).Tickp ((J M P1 P2 P4 Nonce).Fair crypto codec pcJ)
          (measureL wf pcJ codec atask st).2 st
          { base := ProofBuilder.restrictTransition (fun _ _ _ c => c) crypto codec
              (J M P1 P2 P4 Nonce).ctx0 qy tr.base, abs := tr.abs } ∧
        (measureL wf pcJ codec atask st).1 =
          (measureL wf pcJ codec atask (childPost crypto codec pcJ st tr qy)).1 ∧
        (measureL wf pcJ codec atask st).2 =
          (measureL wf pcJ codec atask (childPost crypto codec pcJ st tr qy)).2)) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto codec
      (J M P1 P2 P4 Nonce).ctx0 (fun _ _ _ c => c) (Invar wf pcJ)
      (LessL) (refstL wf pcJ) (fun _ _ _ n => n)
      (lowerRef wf pcJ params crypto).reftr (measureL wf pcJ)
      ((J M P1 P2 P4 Nonce).extra' crypto codec pcJ) ((J M P1 P2 P4 Nonce).node' crypto codec pcJ)
      (J M P1 P2 P4 Nonce).Tickp ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ)
      ((J M P1 P2 P4 Nonce).Fair crypto codec pcJ) (fairI wf crypto codec pcJ)
      (ProofBuilder.ContextStepAt (contextStep (M := M) (Nonce := Nonce) wf) crypto codec pcJ)
      atask st tr qy := by
  rintro ⟨hinv, hqv, hcs⟩
  rw [semi_istL] at hcs
  have h' := h hinv hqv hcs
  dsimp only
  rw [semi_istL]
  exact h'

theorem lower_task_good (src at_ : NodeID) (st : StateJ P1 P2 P4)
    (tr : TransitionC P1 P2 P4 Nonce) (qy : Option ReplicatedLogServiceAPI.QueryJ) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto codec
      (J M P1 P2 P4 Nonce).ctx0 (fun _ _ _ c => c) (Invar wf pcJ)
      (LessL) (refstL wf pcJ) (fun _ _ _ n => n)
      (lowerRef wf pcJ params crypto).reftr (measureL wf pcJ)
      ((J M P1 P2 P4 Nonce).extra' crypto codec pcJ) ((J M P1 P2 P4 Nonce).node' crypto codec pcJ)
      (J M P1 P2 P4 Nonce).Tickp ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ)
      ((J M P1 P2 P4 Nonce).Fair crypto codec pcJ) (fairI wf crypto codec pcJ)
      (ProofBuilder.ContextStepAt (contextStep (M := M) (Nonce := Nonce) wf) crypto codec pcJ)
      (.goodF src at_) st tr qy := by
  apply lower_task_intro
  intro hinv hqv hcs
  have hx := extraI_eq wf pcJ crypto codec st tr qy hinv hqv hcs
  obtain ⟨hJ, -⟩ := postI_extra wf pcJ crypto codec st tr _ qy hx hqv
  obtain ⟨trL, qyL, hrtr, hqvJ, hcsL, hsv, hqvV⟩ :=
    lower_step_view wf pcJ [] crypto codec st tr _ qy hqv hcs
  by_cases hf : fairI wf crypto codec pcJ (.goodF src at_) (istL wf pcJ codec st)
      { base := tr.base, abs := (lowerRef wf pcJ params crypto).reftr crypto codec st tr qy }
  · exact Or.inl hf
  right
  simp only [fairI, lowerRef] at hf
  rw [hJ] at hf
  simp only [not_imp, not_or] at hf
  obtain ⟨hcg, hg, hD, hM⟩ := hf
  have hD : ¬ Decided wf (childPost crypto codec pcJ st tr qy) (src, at_) := hD
  have hM : ¬ Moves st (childPost crypto codec pcJ st tr qy) (src, at_) := hM
  have hg : GoodCtx wf st (src, at_) := hg
  have hcg' : CurrentGoodAt wf pcJ codec st src at_ := hcg
  have hp2 := p2ctx_of wf pcJ [] crypto codec st trL qyL (src, at_) hinv hqvV hcsL hg
    ((moves_iff wf pcJ [] crypto codec st _ trL _ _ hsv).not.1 hM)
  unfold Decided at hD
  rw [hsv, not_or] at hD
  obtain ⟨hcgN, hstep⟩ := g_ent_good_task_step_g wf pcJ [] crypto codec st
    trL (qyL) src at_ _ hp2 hcg' hD.1 hD.2
  rw [← hsv] at hcgN hstep
  have hm : measureL wf pcJ codec (.goodF src at_) st =
      through (sat ((gdTotal wf pcJ codec st src at_ : Int) + 1 - st.time), .tickF) := by
    simp only [measureL, armL, ite_eq_left hcg']
  have hm' : measureL wf pcJ codec (.goodF src at_) (childPost crypto codec pcJ st tr qy) =
      through
        (sat ((gdTotal wf pcJ codec (childPost crypto codec pcJ st tr qy) src at_ :
          Int) + 1 - (childPost crypto codec pcJ st tr qy).time), .tickF) := by
    simp only [measureL, armL, ite_eq_left hcgN]
  rw [hm, hm']
  unfold Time at *
  rcases hstep with ⟨ht, hle, hnfair⟩ | ⟨ht, heq, hle⟩
  · rw [ht]
    by_cases hsl : sat ((gdTotal wf pcJ codec (childPost crypto codec pcJ st tr qy)
          src at_ : Int) + 1 - st.time) <
        sat ((gdTotal wf pcJ codec st src at_ : Int) + 1 - st.time)
    · left
      apply through_fall
      exact hsl
    · have heq : sat ((gdTotal wf pcJ codec (childPost crypto codec pcJ st tr qy)
            src at_ : Int) + 1 - st.time) =
          sat ((gdTotal wf pcJ codec st src at_ : Int) + 1 - st.time) := by
        unfold sat at hsl ⊢; split_ifs at hsl ⊢ <;> omega
      rw [heq]
      exact through_stay wf pcJ crypto codec st tr qy trL qyL hrtr _ hnfair
  · left
    apply through_fall
    dsimp only
    rw [ht, heq]
    unfold sat; split_ifs <;> omega

theorem lower_task_bad (src at_ : NodeID) (st : StateJ P1 P2 P4)
    (tr : TransitionC P1 P2 P4 Nonce) (qy : Option ReplicatedLogServiceAPI.QueryJ) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto codec
      (J M P1 P2 P4 Nonce).ctx0 (fun _ _ _ c => c) (Invar wf pcJ)
      (LessL) (refstL wf pcJ) (fun _ _ _ n => n)
      (lowerRef wf pcJ params crypto).reftr (measureL wf pcJ)
      ((J M P1 P2 P4 Nonce).extra' crypto codec pcJ) ((J M P1 P2 P4 Nonce).node' crypto codec pcJ)
      (J M P1 P2 P4 Nonce).Tickp ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ)
      ((J M P1 P2 P4 Nonce).Fair crypto codec pcJ) (fairI wf crypto codec pcJ)
      (ProofBuilder.ContextStepAt (contextStep (M := M) (Nonce := Nonce) wf) crypto codec pcJ)
      (.badF src at_) st tr qy := by
  apply lower_task_intro
  intro hinv hqv hcs
  have hx := extraI_eq wf pcJ crypto codec st tr qy hinv hqv hcs
  obtain ⟨hJ, hgood⟩ := postI_extra wf pcJ crypto codec st tr _ qy hx hqv
  obtain ⟨trL, qyL, hrtr, hqvJ, hcsL, hsv, hqvV⟩ :=
    lower_step_view wf pcJ [] crypto codec st tr _ qy hqv hcs
  by_cases hf : fairI wf crypto codec pcJ (.badF src at_) (istL wf pcJ codec st)
      { base := tr.base, abs := (lowerRef wf pcJ params crypto).reftr crypto codec st tr qy }
  · exact Or.inl hf
  right
  simp only [fairI, lowerRef] at hf
  rw [hJ, hgood] at hf
  simp only [not_imp, not_or] at hf
  obtain ⟨-, hg, hE, hD, -, hM⟩ := hf
  have e0 : epochOf (jSt (istL wf pcJ codec st)) = epochOf st := maxEpoch_reset st
  rw [epochOf_resetT, e0] at hE
  have hD : ¬ Decided wf (childPost crypto codec pcJ st tr qy) (src, at_) := hD
  have hM : ¬ Moves st (childPost crypto codec pcJ st tr qy) (src, at_) := hM
  have hg : GoodCtx wf st (src, at_) := hg
  have hp2 := p2ctx_of wf pcJ [] crypto codec st trL qyL (src, at_) hinv hqvV hcsL hg
    ((moves_iff wf pcJ [] crypto codec st _ trL _ _ hsv).not.1 hM)
  unfold Decided at hD
  rw [hsv, not_or] at hD
  unfold epochOf at hE
  rw [hsv] at hE
  obtain ⟨-, -, -, -, -, -, -, -, -, hmax, -⟩ :=
    p2_pre wf pcJ [] crypto codec st trL (qyL) src _ at_ hp2
  have hE' : ¬ maxEpoch (nextState wf pcJ [] crypto codec st trL
      (qyL)) > maxEpoch st := hE
  have heq : maxEpoch (nextState wf pcJ [] crypto codec st trL
      (qyL)) = maxEpoch st := by omega
  have hbe := bad_epoch_step wf pcJ [] crypto codec st trL
    (qyL) src at_ _ hp2 heq hD.1 hD.2
  dsimp only at hbe
  rw [← hsv] at hbe
  show _ ∨ _
  simp only [measureL, armL]
  rcases hbe with hd | ⟨hnf, hbm⟩
  · exact Or.inl (through_fall _ _ hd)
  · rw [hbm]
    exact through_stay wf pcJ crypto codec st tr qy trL qyL hrtr _ hnf

theorem lower_task_slot (x : NodeID) (num : SeqNum) (st : StateJ P1 P2 P4)
    (tr : TransitionC P1 P2 P4 Nonce) (qy : Option ReplicatedLogServiceAPI.QueryJ) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto codec
      (J M P1 P2 P4 Nonce).ctx0 (fun _ _ _ c => c) (Invar wf pcJ)
      (LessL) (refstL wf pcJ) (fun _ _ _ n => n)
      (lowerRef wf pcJ params crypto).reftr (measureL wf pcJ)
      ((J M P1 P2 P4 Nonce).extra' crypto codec pcJ) ((J M P1 P2 P4 Nonce).node' crypto codec pcJ)
      (J M P1 P2 P4 Nonce).Tickp ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ)
      ((J M P1 P2 P4 Nonce).Fair crypto codec pcJ) (fairI wf crypto codec pcJ)
      (ProofBuilder.ContextStepAt (contextStep (M := M) (Nonce := Nonce) wf) crypto codec pcJ)
      (.slotF x num) st tr qy := by
  apply lower_task_intro
  intro hinv hqv hcs
  have hx := extraI_eq wf pcJ crypto codec st tr qy hinv hqv hcs
  obtain ⟨hJ, -⟩ := postI_extra wf pcJ crypto codec st tr _ qy hx hqv
  obtain ⟨trL, qyL, hrtr, hqvJ, hcsL, hsv, hqvV⟩ :=
    lower_step_view wf pcJ [] crypto codec st tr _ qy hqv hcs
  by_cases hfi : fairI wf crypto codec pcJ (.slotF x num) (istL wf pcJ codec st)
      { base := tr.base, abs := (lowerRef wf pcJ params crypto).reftr crypto codec st tr qy }
  · exact Or.inl hfi
  right
  simp only [fairI, lowerRef] at hfi
  rw [hJ] at hfi
  simp only [FairSlotI, not_imp] at hfi
  obtain ⟨⟨hx1, hx2, hheld, hstab, hexe, hrec⟩, hnlt⟩ := hfi
  change x < st.nodes.length at hx1
  change st.nodes[x]!.isSome = true at hx2
  change st.nodes[x]!.get!.first.second.second.held.size > 0 at hheld
  change st.stable = true at hstab
  change st.nodes[x]!.get!.first.second.first.ledger.exec = num at hexe
  change RecordedSomewhere st num at hrec
  change ¬ num < (childPost crypto codec pcJ st tr qy).nodes[x]!.get!.first.second.first.ledger.exec
    at hnlt
  rw [hsv] at hnlt
  subst hexe
  have hcore : CoreStepOk wf pcJ crypto codec st trL qyL := ⟨invarHelper_core hinv, hqvV⟩
  exact through_stay wf pcJ crypto codec st tr qy trL qyL hrtr
    (0, .extraF (.view (.client (.client
      (.syncF x st.nodes[x]!.get!.first.second.first.ledger.exec)))))
    (sync_unfair (hcore := hcore) wf pcJ [] crypto codec st trL qyL x hinv hqvV hstab
      ⟨hx1, hx2⟩ hheld hrec (Nat.le_of_not_lt hnlt))

theorem lower_task (atask : Task) (st : StateJ P1 P2 P4) (tr : TransitionC P1 P2 P4 Nonce)
    (qy : Option ReplicatedLogServiceAPI.QueryJ) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto codec
      (J M P1 P2 P4 Nonce).ctx0 (fun _ _ _ c => c) (Invar wf pcJ)
      (LessL) (refstL wf pcJ) (fun _ _ _ n => n)
      (lowerRef wf pcJ params crypto).reftr (measureL wf pcJ)
      ((J M P1 P2 P4 Nonce).extra' crypto codec pcJ) ((J M P1 P2 P4 Nonce).node' crypto codec pcJ)
      (J M P1 P2 P4 Nonce).Tickp ((J M P1 P2 P4 Nonce).Qyp crypto codec pcJ)
      ((J M P1 P2 P4 Nonce).Fair crypto codec pcJ) (fairI wf crypto codec pcJ)
      (ProofBuilder.ContextStepAt (contextStep (M := M) (Nonce := Nonce) wf) crypto codec pcJ)
      atask st tr qy := by
  cases atask with
  | goodF src at_ => exact lower_task_good wf pcJ crypto codec params src at_ st tr qy
  | badF src at_ => exact lower_task_bad wf pcJ crypto codec params src at_ st tr qy
  | slotF x num => exact lower_task_slot wf pcJ crypto codec params x num st tr qy

end tasks

theorem lower_ok [DecidableEq (Message M)] (wf : Runtime.Message → Bool)
    (pp0 : ReplicatedLogServiceAPI.ParametersJ) :
    ProofBuilder.EdgeOk (lowerEdge (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)
      wf pp0) := by
  intro pcall crypto addr codec params hI
  simp only [lowerEdge, ProofBuilderIdentity.mapParams_id] at hI ⊢
  refine ⟨fun hp => hp, ?_⟩
  obtain ⟨heq, hrefl, hqvc, -, -⟩ := LogServiceChildIdentity.identityOk
    (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) crypto codec pcall
  unfold ProofBuilder.TransparentSemiReducedConditions
  refine ⟨lessL_wf, heq, ?_, ?_, ?_, ?_,
    fun st => lower_state wf pcall crypto codec params hI st, ?_,
    fun st tr qy => lower_transition wf pcall crypto codec params st tr qy,
    fun st tr qy id => lower_node wf pcall crypto codec params st tr qy id,
    fun atask st tr qy => lower_task wf pcall crypto codec params atask st tr qy,
    fun st tr qy => lower_context wf pcall crypto codec params st tr qy⟩
  · intro evt ctx qy qy' _
    exact hrefl ctx
  · intro evt qy qy' hq
    exact hq
  · intro evt qy ctx ctx' hc
    exact hc.2
  · intro st id evt q q' h
    exact hqvc (jSt st) id evt q q' h
  · rintro st id evt qy ⟨-, hq⟩
    show (proofSpec wf).vx.Qyp crypto codec pcall
      (ProofBuilder.semiInterpretStateExtra codec (refstL wf pcall) (fun _ _ _ n => n) st) id evt qy
    rw [semi_istL]
    exact hq

theorem lower_from [DecidableEq (Message M)]
    {U : Runtime.Directory → List (Option ReplicatedLogServiceAPI.ParametersJ) → Prop}
    (wf : Runtime.Message → Bool) (pp0 : ReplicatedLogServiceAPI.ParametersJ) :
    ProofBuilderImplementation.EdgeFrom (fun dir p => U dir p ∧ ImplParamsOkL p) U
      (lowerEdge (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce) wf pp0) :=
  ⟨lower_ok wf pp0, fun _ _ h => h.2, fun _ _ h => by
    show U _ (ProofBuilder.mapParams (fun p => p) _)
    rw [ProofBuilderIdentity.mapParams_id]; exact h.1⟩

end AbstractLogServiceChild
