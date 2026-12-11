import Lib4H.Chain.Bridge
import Lib4H.Chain.InvarCtx
import Lib4H.Chain.VotedStep
import Lib4H.Chain.PhaseAgree
import Lib4H.Chain.KeptExtra
import Lib4H.Chain.RefNodeJoin
import Lib4H.Chain.JoinCerts
import Lib4H.Chain.Stability
import Lib4H.Chain.KeptSend
import Lib4H.Chain.LiveInvar
import Lib4H.Chain.PcertSend

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace KeptInvar

open RefAssemble

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))

theorem chainEdgeInvar_of (st : State P)
    (hc : EdgeStepAll.CoreInvar pcall0 codec st)
    (hclocks : ClocksAgree st) (hparams : ViewParams st)
    (hpcerts : PcertsConsistent pcall0 codec st)
    (hentry : CtxEntryChecked pcall0 codec st)
    (hpay : CtxPayloadChecked pcall0 codec st)
    (hcv : VotedInvar.NodeCertsVoted st) (hjv : CtxJustifyVoted pcall0 codec st)
    (hpc : RefExtraFull.VcertxPayloadChecked pcall0 codec st)
    (hheld : InvarCtx.HeldOk pcall0 codec st) (hso : InvarCtx.SendOk pcall0 codec st)
    (hpo : InvarCtx.PayloadOk pcall0 codec st) (hlead : ViewLeaders st)
    (hlaws : ViewStaticLaws pcall0) (hdur : DurationsAgree st)
    (hent : EntriesBounded st) (hcb : ClocksBehind st) (hdm : DeadlineMsent st)
    (hsb : SendNoneByzInvar st) (hls : LockSent st) (hps : PcertSend st)
    (huv : UnenteredVStableF st)
    (huc : UnenteredCleanF st) (hco : ConsecutiveHonestN st.nodes)
    (hcov : PcommitCoversF st) :
    ChainEdgeInvar pcall0 codec st := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  exact ⟨h1, h2, h3, h4,
    { decodes := fun id n hn u => (h5 id n hn).2.2.2.2.1 u,
      clauses := h5, clocks := hclocks, params := hparams, pcerts := hpcerts,
      entry := hentry, payload := hpay, certsVoted := hcv, justify := hjv,
      payChecked := hpc, held := hheld, sendOk := hso,
      payloadOk := hpo, leaders := hlead, laws := hlaws,
      durations := hdur, entriesBounded := hent, clocksBehind := hcb, deadlineMsent := hdm,
      sendNoneByz := hsb, lockSent := hls, pcertSend := hps, unenteredVStable := huv,
      unenteredClean := huc, consecutive := hco, covers := hcov }⟩

theorem checkStable (hagree : PhaseAgree.PhasesAgree pcall0 codec) (st : State P)
    (rt : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce) :
    ∀ c v, privateCheckAny pcall0 codec (interpretPrivate st) c = some v →
      privateCheckAny pcall0 codec
        (interpretPrivate (EdgeStepAll.st1 pcall0 crypto codec st rt)) c = some v :=
  fun c v h => PhaseAgree.checkAny_stable' pcall0 crypto codec st
    (EdgeStepAll.st1 pcall0 crypto codec st rt) rt rfl hagree c v h

theorem core_local (hagree : PhaseAgree.PhasesAgree pcall0 codec) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Query) (d : NodeID) (ctx : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d ctx l)
    (hP : StepPremise pcall0 params crypto codec st tr (some q)) :
    EdgeStepAll.CoreInvar pcall0 codec (nextState pcall0 crypto codec st tr (some q)) ∧
      VotedInvar.NodeCertsVoted (nextState pcall0 crypto codec st tr (some q)) ∧
      CtxJustifyVoted pcall0 codec (nextState pcall0 crypto codec st tr (some q)) := by
  obtain ⟨hI, hQ, hA⟩ := hP
  have hqv : ChildQueryValid pcall0 crypto codec st d
      (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
    have := hQ.2 q rfl
    rw [hb] at this ⊢
    exact this
  exact VotedStep.coreInvar_next'' pcall0 crypto codec _ st (rTr crypto codec tr (some q))
    (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.ctx0 q tr.base rfl _ (istate_nodes codec st) (istate_extra codec st)
    _ rfl hA d hqv (fun d' c' l' h => by rw [hb] at h; cases h; rfl)
    ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.clauses⟩ hI.2.2.2.2.params
    (checkStable pcall0 crypto codec hagree st _)

theorem viewLeaders_joinStep (st : State P)
    (rt : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (hlive : LiveViews st) (h : ViewLeaders st) (st' : State P)
    (hx : st'.extra = joinExtra pcall0 crypto codec st rt) :
    ViewLeaders st' := by
  intro w e' he'
  have he'' : joinExtra pcall0 crypto codec st rt w = some e' := by rw [← hx]; exact he'
  have hm : Dafny.IMap.Mem st.extra w := by
    have h2 := he''
    simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra] at h2
    split at h2
    · assumption
    · cases h2
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hm
  have hpw := joinExtra_params pcall0 crypto codec st rt w e e' he he''
  obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp (hlive 0).1
  have hm0 : Dafny.IMap.Mem st.extra 0 := by simp [Dafny.IMap.Mem, he0]
  obtain ⟨e0', hj0⟩ : ∃ e0', joinExtra pcall0 crypto codec st rt 0 = some e0' := by
    simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hm0, dite_true]
    exact ⟨_, rfl⟩
  have hp0 := joinExtra_params pcall0 crypto codec st rt 0 e0 e0' he0 hj0
  have hw := h w e he
  simp only [interpretExtra, he0] at hw
  simp only [interpretExtra, hx, hj0, hp0, hpw]
  exact hw

theorem durationsAgree_joinStep (st : State P)
    (rt : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (h : DurationsAgree st) (st' : State P)
    (hx : st'.extra = joinExtra pcall0 crypto codec st rt) :
    DurationsAgree st' := by
  have hmem : ∀ w e', joinExtra pcall0 crypto codec st rt w = some e' →
      ∃ e, st.extra w = some e := by
    intro w e' h2
    simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra] at h2
    split at h2
    · exact Option.isSome_iff_exists.mp (by assumption)
    · cases h2
  intro w e' e0' he' he0'
  rw [hx] at he' he0'
  obtain ⟨e, he⟩ := hmem w e' he'
  obtain ⟨e0, he0⟩ := hmem 0 e0' he0'
  rw [joinExtra_params pcall0 crypto codec st rt w e e' he he',
    joinExtra_params pcall0 crypto codec st rt 0 e0 e0' he0 he0']
  exact h w e e0 he he0

def stepBound {C NN : Type} (codec : Codec.Bytes (View × M)) :
    EnumeratedNetwork.Transition (JoinProgram.MapContext View C) NN → View
  | .local_ _ ctx l => ctx.iter.foldr max 0 + (match l with
      | .message _ _ msg _ => (match codec.dec msg with | some km => km.1 | none => 0)
      | _ => 0)
  | .global _ => 0

theorem le_foldr_max (xs : List View) (w : View) (h : w ∈ xs) :
    w ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem le_stepBound {C NN : Type} (codec : Codec.Bytes (View × M))
    (b : EnumeratedNetwork.Transition (JoinProgram.MapContext View C) NN) (w : View)
    (d : NodeID) (c : C) (l' : EnumeratedNetwork.LocalTransition NN)
    (h : JoinNetwork.baseTransitionAt codec b w = .local_ d c l')
    (hl : ∀ t, l' ≠ .timeout t) : w ≤ stepBound codec b := by
  cases b with
  | global g => simp [JoinNetwork.baseTransitionAt] at h
  | local_ dest ctx l =>
    cases l with
    | timeout t =>
      simp only [JoinNetwork.baseTransitionAt, EnumeratedNetwork.Transition.local_.injEq] at h
      exact absurd h.2.2.symm (hl t)
    | interrupt =>
      simp only [JoinNetwork.baseTransitionAt] at h
      split_ifs at h <;> first | (cases h; done) | (cases ‹w ∈ ([] : List View)›; done) |
        (have := le_foldr_max _ w ‹w ∈ _›; exact le_trans this (Nat.le_add_right _ _))
    | message cr src msg ps =>
      simp only [JoinNetwork.baseTransitionAt] at h
      cases hd : codec.dec msg with
      | none =>
        simp only [hd] at h
        split_ifs at h <;> first | (cases h; done) | (cases ‹w ∈ ([] : List View)›; done) |
          (have := le_foldr_max _ w ‹w ∈ _›; exact le_trans this (Nat.le_add_right _ _))
      | some km =>
        simp only [hd] at h
        by_cases hk : km.1 = w
        · subst hk; simp only [stepBound, hd]; exact Nat.le_add_left _ _
        · simp only [hk, ite_false] at h
          split_ifs at h <;> first | (cases h; done) | (cases ‹w ∈ ([] : List View)›; done) |
            (have := le_foldr_max _ w ‹w ∈ _›; exact le_trans this (Nat.le_add_right _ _))

theorem entriesBounded_joinStep (st : State P)
    (rt : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (hb : EntriesBounded st) (st' : State P)
    (hx : st'.nodes = joinNodes pcall0 crypto codec st rt) :
    EntriesBounded st' := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨B + stepBound codec rt.base, ?_⟩
  intro id n' u hn' he
  rw [hx] at hn'
  obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st rt id n' hn'
  simp only [viewNode] at he
  cases hj : joinNode pcall0 crypto codec st rt id n u with
  | none => rw [hj] at he; simp [AbstractHotStuffView.initNode] at he
  | some x' =>
    rw [hj] at he
    simp only [Option.getD_some] at he
    obtain ⟨x, e, hx, -, hc⟩ :=
      RefNodeJoin.joinNode_cases_at' pcall0 crypto codec st rt id n hn u x' hj
    have hold : x.eproof.isSome = true → u ≤ B + stepBound codec rt.base := fun h => by
      exact le_trans (hB id n u hn (by simp [viewNode, hx, h])) (Nat.le_add_right _ _)
    rcases hc with ⟨rfl, -⟩ | ⟨-, ⟨c, l, hbl⟩, rfl⟩
    · exact hold he
    · have hbl' : (JoinNetwork.transitionAt codec rt u).base = .local_ id c l := hbl
      rw [InvarCtx.nextNodeLocal_eproof, hbl'] at he
      simp only at he
      cases l with
      | timeout t =>
        unfold AbstractHotStuffView.nextNodeEntryProof at he
        rw [hbl'] at he
        simp only at he
        split_ifs at he with h0
        · exact hold (by simpa [AbstractHotStuffView.proxy] using h0)
        · exact hold (by simpa [AbstractHotStuffView.proxy] using he)
      | interrupt =>
        exact le_trans (le_stepBound codec rt.base u id c _ hbl (by intro t h; cases h))
          (Nat.le_add_left _ _)
      | message cr src msg ps =>
        exact le_trans (le_stepBound codec rt.base u id c _ hbl (by intro t h; cases h))
          (Nat.le_add_left _ _)

def Part (st : State P) : Prop :=
  EdgeStepAll.CoreInvar pcall0 codec st ∧ ClocksAgree st ∧
    (ViewParams st ∧ ViewLeaders st ∧ DurationsAgree st ∧ EntriesBounded st) ∧ PcertsConsistent pcall0 codec st ∧ VotedInvar.NodeCertsVoted st ∧
    CtxJustifyVoted pcall0 codec st

theorem part_congr (st1 st2 : State P)
    (he : st1.extra = st2.extra) (hn : st1.nodes = st2.nodes)
    (h : Part pcall0 codec st1) : Part pcall0 codec st2 := by
  obtain ⟨s1, d1, t1, e1, n1⟩ := st1
  obtain ⟨s2, d2, t2, e2, n2⟩ := st2
  simp only at he hn
  subst he hn
  exact h

theorem chainEdgeInvar_part (st : State P) (h : Part pcall0 codec st)
    (hentry : CtxEntryChecked pcall0 codec st)
    (hpay : CtxPayloadChecked pcall0 codec st)
    (hpc : RefExtraFull.VcertxPayloadChecked pcall0 codec st)
    (hheld : InvarCtx.HeldOk pcall0 codec st) (hso : InvarCtx.SendOk pcall0 codec st)
    (hpo : InvarCtx.PayloadOk pcall0 codec st) (hlaws : ViewStaticLaws pcall0)
    (hcb : ClocksBehind st) (hdm : DeadlineMsent st) (hsb : SendNoneByzInvar st)
    (hls : LockSent st) (hps : PcertSend st) (huv : UnenteredVStableF st)
    (huc : UnenteredCleanF st) (hco : ConsecutiveHonestN st.nodes)
    (hcov : PcommitCoversF st) :
    ChainEdgeInvar pcall0 codec st :=
  chainEdgeInvar_of pcall0 codec st h.1 h.2.1 h.2.2.1.1 h.2.2.2.1 hentry hpay
    h.2.2.2.2.1 h.2.2.2.2.2 hpc hheld hso hpo h.2.2.1.2.1 hlaws
    h.2.2.1.2.2.1 h.2.2.1.2.2.2 hcb hdm hsb hls hps huv huc hco hcov

theorem part_st1 (st : State P)
    (rt : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (hI : ChainEdgeInvar pcall0 codec st)
    (hc : EdgeStepAll.CoreInvar pcall0 codec (EdgeStepAll.st1 pcall0 crypto codec st rt))
    (hp : PcertsConsistent pcall0 codec (EdgeStepAll.st1 pcall0 crypto codec st rt))
    (hcv : VotedInvar.NodeCertsVoted (EdgeStepAll.st1 pcall0 crypto codec st rt))
    (hjv : CtxJustifyVoted pcall0 codec (EdgeStepAll.st1 pcall0 crypto codec st rt)) :
    Part pcall0 codec (EdgeStepAll.st1 pcall0 crypto codec st rt) :=
  ⟨hc, clocksAgree_joinStep pcall0 crypto codec st rt hI.2.2.2.1 hI.2.2.2.2.clocks,
    ⟨viewParams_joinStep pcall0 crypto codec st rt hI.2.2.2.2.params _,
      viewLeaders_joinStep pcall0 crypto codec st rt hI.2.2.2.1 hI.2.2.2.2.leaders _ rfl,
      durationsAgree_joinStep pcall0 crypto codec st rt hI.2.2.2.2.durations _ rfl,
      entriesBounded_joinStep pcall0 crypto codec st rt hI.2.2.2.2.entriesBounded _ rfl⟩,
    hp, hcv, hjv⟩

noncomputable def qEmpty0 : HotStuffViewAPI.Query where
  nowPrepare _ := none
  nowPrecommit _ := none
  nowCommit _ := none
  nowViewChangeCertificate _ := none
  checkViewChangeCertificate _ _ := { get := fun _ => none }
  checkCertificate _ := { get := fun _ => none }
  checkCommitCertificate _ := { get := fun _ => none }
  nowEnterView _ := none
  nowProposal _ := none
  timedOut := Classical.ofNonempty
noncomputable def qEmpty : ProgramBuilder.NatQuery HotStuffViewAPI.Query :=
  ⟨fun _ => qEmpty0, 0⟩
theorem qEmpty_agrees {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) :
    CheckAnyAgrees pcall0 codec qEmpty st := by
  intro c v h; simp [qEmpty, qEmpty0, ChainImplementation.checkAny] at h

def PcertsKeptAbsent : Prop :=
  ∀ st tr d c l, tr.base = .local_ d c l →
    StepPremise pcall0 params crypto codec st tr none →
    PcertsConsistent pcall0 codec (nextState pcall0 crypto codec st tr none)

def EntryKept : Prop :=
  ∀ st tr q, StepPremise pcall0 params crypto codec st tr q →
    CtxEntryChecked pcall0 codec (nextState pcall0 crypto codec st tr q)

def PayloadKept : Prop :=
  ∀ st tr q, StepPremise pcall0 params crypto codec st tr q →
    CtxPayloadChecked pcall0 codec (nextState pcall0 crypto codec st tr q)

def PayCheckedKept : Prop :=
  ∀ st tr q, StepPremise pcall0 params crypto codec st tr q →
    RefExtraFull.VcertxPayloadChecked pcall0 codec
      (nextState pcall0 crypto codec st tr q)

def HeldKept : Prop :=
  ∀ st tr q, StepPremise pcall0 params crypto codec st tr q →
    InvarCtx.HeldOk pcall0 codec (nextState pcall0 crypto codec st tr q)

def SendOkKept : Prop :=
  ∀ st tr q, StepPremise pcall0 params crypto codec st tr q →
    InvarCtx.SendOk pcall0 codec (nextState pcall0 crypto codec st tr q)

def PayloadOkKept : Prop :=
  ∀ st tr q, StepPremise pcall0 params crypto codec st tr q →
    InvarCtx.PayloadOk pcall0 codec (nextState pcall0 crypto codec st tr q)

def CoversKept : Prop :=
  ∀ st tr q, StepPremise pcall0 params crypto codec st tr q →
    PcommitCoversF (nextState pcall0 crypto codec st tr q)

theorem part_local_some (hagree : PhaseAgree.PhasesAgree pcall0 codec)
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Query) (d : NodeID) (ctx : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d ctx l)
    (hP : StepPremise pcall0 params crypto codec st tr (some q)) :
    Part pcall0 codec (nextState pcall0 crypto codec st tr (some q)) := by
  obtain ⟨hcore, hcv, hjv⟩ := core_local pcall0 params crypto codec hagree st tr q d ctx l hb hP
  obtain ⟨hI, hQ, -⟩ := hP
  have hqv : ChildQueryValid pcall0 crypto codec st d
      (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
    have := hQ.2 q rfl
    rw [hb] at this ⊢
    exact this
  rw [Bridge.nextState_local pcall0 crypto codec st (some q) hb] at hcore hcv hjv ⊢
  refine part_st1 pcall0 crypto codec st _ hI hcore ?_ hcv hjv
  refine pcertsConsistent_joinStep pcall0 crypto codec st _ q _ hI.2.2.2.2.pcerts
    hI.2.2.2.2.params ?_ ?_ (checkStable pcall0 crypto codec hagree st _)
  · intro dest jctx l' hb'
    rw [Bridge.rTr_base_local crypto codec q hb] at hb'
    cases hb'
    exact ⟨ctx, fun w => ProofStep.context_kctx codec _ q ctx w⟩
  · intro c v h
    rw [checkAny_agrees hqv c] at h
    exact h

theorem nextState_tick_refused (st : State P)
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    (qy : Option Query) (hb : tr.base = .global .tick)
    (ht : ¬ (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st) :
    nextState pcall0 crypto codec st tr qy = st := by
  have hc := Bridge.rTr_base_global (M := M) (P := P) crypto codec qy hb
  unfold nextState
  simp only [ProofBuilder.next, hc]
  simp [ht]

theorem core_nodest (hagree : PhaseAgree.PhasesAgree pcall0 codec) (st : State P)
    (rt : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (hI : ChainEdgeInvar pcall0 codec st)
    (hjn : joinNodes pcall0 crypto codec st rt = st.nodes) :
    EdgeStepAll.CoreInvar pcall0 codec (EdgeStepAll.st1 pcall0 crypto codec st rt) ∧
      VotedInvar.NodeCertsVoted (EdgeStepAll.st1 pcall0 crypto codec st rt) ∧
      CtxJustifyVoted pcall0 codec (EdgeStepAll.st1 pcall0 crypto codec st rt) := by
  have hstab := checkStable pcall0 crypto codec hagree st rt
  have hnodes : (EdgeStepAll.st1 pcall0 crypto codec st rt).nodes = st.nodes := hjn
  obtain ⟨-, -, hnc, hlive, hm⟩ := hI
  have hnc' := joinNodes_certsChecked pcall0 crypto codec st rt hlive hnc
  have hlive' := joinStep_liveViews pcall0 crypto codec st rt hlive
  have hcl' : ∀ id n, HonestNode (EdgeStepAll.st1 pcall0 crypto codec st rt).nodes id n →
      NodeClauses pcall0 codec (EdgeStepAll.st1 pcall0 crypto codec st rt) n := by
    intro id n hn
    rw [hnodes] at hn
    exact EdgeStepAll.nodeClauses_stationary pcall0 codec st _ n hstab (hm.clauses id n hn)
  have hncv : VotedInvar.NodeCertsVoted (EdgeStepAll.st1 pcall0 crypto codec st rt) := by
    have h0 := hm.certsVoted
    unfold VotedInvar.NodeCertsVoted at h0 ⊢
    rw [hnodes]
    exact h0
  have hjv : CtxJustifyVoted pcall0 codec (EdgeStepAll.st1 pcall0 crypto codec st rt) := by
    have h0 := hm.justify
    unfold CtxJustifyVoted at h0 ⊢
    rw [hnodes]
    intro id n u val pay prop c hn hp hd hq
    obtain ⟨cv, h1, h2⟩ := h0 id n u val pay prop c hn hp hd hq
    exact ⟨cv, hstab c cv h1, h2⟩
  have hv' : VotesInvar pcall0 codec (EdgeStepAll.st1 pcall0 crypto codec st rt) :=
    fun id n hn => ⟨(hcl' id n hn).1, (hcl' id n hn).2.1⟩
  exact ⟨⟨⟨VotedInvar.chainInvar_of_voted pcall0 codec _ hv' hncv
      (VotedStep.justifyVoted_of' pcall0 codec _ hjv), fun id n hn =>
      ⟨(hcl' id n hn).1, (hcl' id n hn).2.1, (hcl' id n hn).2.2.1⟩⟩,
    hv', hnc', hlive', hcl'⟩, hncv, hjv⟩

theorem part_local_none (hagree : PhaseAgree.PhasesAgree pcall0 codec)
    (hpa : PcertsKeptAbsent pcall0 params crypto codec)
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (d : NodeID) (ctx : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d ctx l)
    (hP : StepPremise pcall0 params crypto codec st tr none) :
    Part pcall0 codec (nextState pcall0 crypto codec st tr none) := by
  have hp := hpa st tr d ctx l hb hP
  obtain ⟨hI, hQ, -⟩ := hP
  have habs : ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome = true) := by
    intro h
    have := hQ.1
    rw [hb] at this
    simpa using this.mp h
  have hnd : ∀ n, st.nodes[d]? ≠ some (some n) := by
    intro n hn
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hn
    exact habs ⟨hlt, by rw [getElem!_pos st.nodes d hlt, heq]; rfl⟩
  have hjn := KeptExtra.joinNodes_absent pcall0 crypto codec st (rTr crypto codec tr none)
    hI.2.2.2.1 (Bridge.rTr_base_local_none crypto codec hb) hnd
  rw [Bridge.nextState_local pcall0 crypto codec st none hb] at hp ⊢
  obtain ⟨hc, hcv, hjv⟩ := core_nodest pcall0 crypto codec hagree st _ hI hjn
  exact part_st1 pcall0 crypto codec st _ hI hc hp hcv hjv

theorem part_global (hagree : PhaseAgree.PhasesAgree pcall0 codec)
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query) (g : EnumeratedNetwork.GlobalTransition)
    (hb : tr.base = .global g)
    (hP : StepPremise pcall0 params crypto codec st tr q) :
    Part pcall0 codec (nextState pcall0 crypto codec st tr q) := by
  have hqn : q = none := by
    have := hP.2.1.1
    rw [hb] at this
    cases q <;> simp_all
  subst hqn
  have hI := hP.1
  have hpart0 : Part pcall0 codec st :=
    ⟨⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.clauses⟩, hI.2.2.2.2.clocks,
      ⟨hI.2.2.2.2.params, hI.2.2.2.2.leaders, hI.2.2.2.2.durations,
        hI.2.2.2.2.entriesBounded⟩, hI.2.2.2.2.pcerts, hI.2.2.2.2.certsVoted,
      hI.2.2.2.2.justify⟩
  by_cases hmove : g ≠ .noop ∧
      (g = .tick → (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st)
  · have hrb := Bridge.rTr_base_global (M := M) (P := P) crypto codec none hb
    have hjn := EdgeStepAll.joinNodes_global pcall0 crypto codec st
      (rTr crypto codec tr none) hI.2.2.2.1 g hrb
    have hext := Bridge.nextState_extra_global pcall0 crypto codec st none hb
      hmove.1 hmove.2
    have hnod := Bridge.nextState_nodes_global pcall0 crypto codec st none hb
    apply part_congr pcall0 codec
      (EdgeStepAll.st1 pcall0 crypto codec st (rTr crypto codec tr none)) _ hext.symm
      (by rw [hnod]; exact hjn)
    obtain ⟨hc, hcv, hjv⟩ := core_nodest pcall0 crypto codec hagree st _ hI hjn
    refine part_st1 pcall0 crypto codec st _ hI hc ?_ hcv hjv
    refine pcertsConsistent_joinStep pcall0 crypto codec st _ qEmpty _ hI.2.2.2.2.pcerts
      hI.2.2.2.2.params ?_ (qEmpty_agrees pcall0 codec st)
      (checkStable pcall0 crypto codec hagree st _)
    intro dest jctx l' hb'
    rw [hrb] at hb'
    cases hb'
  · have hst : nextState pcall0 crypto codec st tr none = st := by
      by_cases hn : g = .noop
      · subst hn; exact Bridge.nextState_noop pcall0 crypto codec st none hb
      · have ht : g = .tick ∧
            ¬ (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st := by
          by_contra hc
          apply hmove
          refine ⟨hn, fun hg => ?_⟩
          by_contra ht
          exact hc ⟨hg, ht⟩
        obtain ⟨rfl, ht⟩ := ht
        exact nextState_tick_refused pcall0 crypto codec st none hb ht
    rw [hst]
    exact hpart0

theorem nextState_time_ge' (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : st.time ≤ (nextState pcall0 crypto codec st tr qy).time := by
  unfold nextState ProofBuilder.next
  dsimp only
  split_ifs
  · exact le_rfl
  · rcases (rTr crypto codec tr qy).base with g | ⟨d, c, l⟩
    · cases g <;> first | exact le_rfl | exact Nat.le_succ _ | (dsimp only; split_ifs <;> simp)
    · exact le_rfl

theorem nextState_nodes' (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) :
    (nextState pcall0 crypto codec st tr qy).nodes = st.nodes ∨
      (nextState pcall0 crypto codec st tr qy).nodes =
        joinNodes pcall0 crypto codec st (rTr crypto codec tr qy) := by
  unfold nextState ProofBuilder.next
  dsimp only
  split_ifs
  · exact .inl rfl
  · rcases (rTr crypto codec tr qy).base with g | ⟨d, c, l⟩
    · cases g <;> exact .inl rfl
    · exact .inr rfl

theorem clocksBehind_next (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hI : ChainEdgeInvar pcall0 codec st) :
    ClocksBehind (nextState pcall0 crypto codec st tr qy) := by
  have hlive := hI.2.2.2.1
  have hy := hI.2.2.2.2.clocksBehind
  have ht := nextState_time_ge' pcall0 crypto codec st tr qy
  intro id n' hn'
  rcases nextState_nodes' pcall0 crypto codec st tr qy with h | h
  · rw [h] at hn'; exact le_trans (hy id n' hn') ht
  · rw [h] at hn'
    obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st _ id n' hn'
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (EdgeStepAll.live_record hlive hn 0)
    have hid := (ProofStep.honest_present st.nodes id n hn).1
    rw [joinNode_time pcall0 crypto codec st _ id n 0 x (hlive 0).1 hx hid]
    have h1 := hy id n hn
    have h3 : (viewNode n 0).time = x.time := by simp [viewNode, hx]
    rw [h3] at h1
    refine le_trans ?_ ht
    unfold stepClock
    split
    · split_ifs with h4 h5
      · exact max_le h5 h1
      · exact h1
      · exact h1
    · exact h1

theorem nextViewDeadline_isSome {Nonce' : Type}
    (st : AbstractHotStuffView.StateProxy P) (xz' : AbstractHotStuffView.Summary)
    (tr : AbstractHotStuffView.Transition P Nonce') (p : Bool)
    (h : (AbstractHotStuffView.nextViewDeadline st xz' tr p).isSome = true) :
    xz'.msent = true ∨ st.extra.vdeadline.isSome = true := by
  unfold AbstractHotStuffView.nextViewDeadline at h
  by_cases hm : xz'.msent = true
  · exact .inl hm
  · right
    split_ifs at h <;> simp_all

theorem majoritySent_mono (a b : List (Option AbstractHotStuffView.Node))
    (hl : a.length = b.length)
    (hh : ∀ i (ha : i < a.length) (hb : i < b.length), (a[i]).isSome = (b[i]).isSome)
    (hv : ∀ i (ha : i < a.length) (hb : i < b.length), (a[i]).isSome = true →
      (a[i]).get!.vcsent = true → (b[i]).get!.vcsent = true)
    (h : AbstractHotStuffView.MajoritySent a) : AbstractHotStuffView.MajoritySent b := by
  unfold AbstractHotStuffView.MajoritySent at *
  have hs : Partition.count (EnumeratedNetwork.honestNodes a) =
      Partition.count (EnumeratedNetwork.honestNodes b) := by
    have : EnumeratedNetwork.honestNodes a = EnumeratedNetwork.honestNodes b := by
      unfold EnumeratedNetwork.honestNodes
      apply List.ext_getElem (by simp [hl])
      intro i h1 h2
      simp only [List.getElem_map]
      exact hh i (by simpa using h1) (by simpa using h2)
    rw [this]
  rw [← hs]
  refine Quorum.majority_monotonic _ _ _ (Partition.less_eq _ _ ?_) h
  rw [Partition.sub_iff]
  refine ⟨by simp [AbstractHotStuffView.nodesSent, Dafny.Seq.gen, hl], ?_⟩
  intro i h1 h2 hi
  simp only [AbstractHotStuffView.nodesSent, Dafny.Seq.gen, List.getElem_ofFn,
    Bool.and_eq_true] at hi ⊢
  have h1' : i < a.length := by simpa [AbstractHotStuffView.nodesSent, Dafny.Seq.gen] using h1
  have h2' : i < b.length := by simpa [AbstractHotStuffView.nodesSent, Dafny.Seq.gen] using h2
  exact ⟨(hh i h1' h2') ▸ hi.1, hv i h1' h2' hi.1 hi.2⟩

theorem nextNodeLocal_vcsent_keep {M' Nonce' : Type} (pcall : AbstractHotStuffView.PrivateCall P)
    (crypto' : Cryptosystem Nonce') (codec' : Codec.Bytes M')
    (sp : AbstractHotStuffView.StateProxy P) (trk : AbstractHotStuffView.Transition P Nonce')
    (hv : sp.node.vcsent = true) :
    (AbstractHotStuffView.nextNodeLocal pcall crypto' codec' sp trk).vcsent = true := by
  unfold AbstractHotStuffView.nextNodeLocal
  dsimp only
  repeat' split
  all_goals simp_all

theorem joinNode_vcsent_keep (st : State P) (ctr : RefStep.ChildTr M P Nonce)
    (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n) (w : View)
    (x x' : AbstractHotStuffView.Node) (hx : n w = some x) (hv : x.vcsent = true)
    (h : joinNode pcall0 crypto codec st ctr id n w = some x') : x'.vcsent = true := by
  obtain ⟨x0, e, hx0, he, hc⟩ :=
    RefNodeJoin.joinNode_cases_at' pcall0 crypto codec st ctr id n hn w x' h
  rw [hx] at hx0
  cases hx0
  rcases hc with ⟨rfl, -⟩ | ⟨-, -, rfl⟩
  · exact hv
  · exact nextNodeLocal_vcsent_keep _ _ _ _ _ hv

noncomputable abbrev ctxK (M P Nonce : Type) :=
  ({ iter := [], kctx := ProofBuilder.overNatContext0
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce)) } :
    JoinProgram.MapContext Nat _)

noncomputable def vtrK (st : State P) (ctr : RefStep.ChildTr M P Nonce) (w : View) :
    AbstractNetwork.Transition HotStuffViewAPI.Context Nonce
      (AbstractHotStuffView.ExtraTransition P) :=
  { base := JoinNetwork.baseTransitionAt codec
      (ProofBuilder.wrapTransition crypto codec (ctxK M P Nonce) st ctr.base) w,
    abs := ctr.abs w }

theorem viewNode_joinNode' (st : State P) (ctr : RefStep.ChildTr M P Nonce)
    (id : NodeID) (n : Node)
    (w : View) (x : AbstractHotStuffView.Node) (e : AbstractHotStuffView.ExtraState P)
    (hx : n w = some x) (he : st.extra w = some e) :
    viewNode (joinNode pcall0 crypto codec st ctr id n) w =
      AbstractHotStuffView.nextNode (pcallAt pcall0 codec w) crypto
          (JoinProgram.codecAt codec w) (stAt st w e)
          (vtrK crypto codec st ctr w) id x := by
  have hme : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  have hmn : Dafny.IMap.Mem n w := by simp [Dafny.IMap.Mem, hx]
  have hge : Dafny.IMap.get st.extra w hme = e := by simp [Dafny.IMap.get, he]
  have hgx : Dafny.IMap.get n w hmn = x := by simp [Dafny.IMap.get, hx]
  have hm : Dafny.IMap.Mem st.extra w ∧ Dafny.IMap.Mem n w := ⟨hme, hmn⟩
  simp only [viewNode, joinNode, ProofBuilder.treeOverNatVertexNode, hm, hge, hgx]
  rw [dite_eq_left_of_eq_true (by simp), Option.getD_some]
  unfold ProofBuilder.treeOverNatVertexNodeKey
  simp only [vtrK, JoinNetwork.transitionAt]
  generalize JoinNetwork.baseTransitionAt codec _ w = b
  split
  · rfl
  · rfl

theorem joinExtra_at' (st : State P) (ctr : RefStep.ChildTr M P Nonce)
    (w : View) (e : AbstractHotStuffView.ExtraState P) (he : st.extra w = some e) :
    ∃ e', joinExtra pcall0 crypto codec st ctr w = some e' ∧
      (e' = e ∨ ∃ d c l node,
        (vtrK crypto codec st ctr w).base = .local_ d c l ∧
        HonestNode (stAt st w e).nodes d node ∧
        e' = AbstractHotStuffView.nextExtra (pcallAt pcall0 codec w) crypto
          (AbstractHotStuffView.proxy (stAt st w e) node) (vtrK crypto codec st ctr w)
          (AbstractHotStuffView.summarize st.time st.delay
            (AbstractHotStuffView.nextNodes (pcallAt pcall0 codec w) crypto
              (JoinProgram.codecAt codec w) (AbstractHotStuffView.proxy (stAt st w e) node)
              (stAt st w e).nodes (vtrK crypto codec st ctr w)))) := by
  have hm : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  have hge : Dafny.IMap.get st.extra w hm = e := by simp [Dafny.IMap.get, he]
  simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hm, dite_true, Option.some.injEq,
    exists_eq_left']
  unfold ProofBuilder.treeOverNatVertexExtraKey
  simp only [hge, vtrK, JoinNetwork.transitionAt]
  generalize JoinNetwork.baseTransitionAt codec _ w = b
  split
  · exact .inl rfl
  · rename_i hnb
    simp only [AbstractHotStuffView.spec, AbstractHotStuffView.nextBase]
    cases b with
    | global g => exact .inl rfl
    | local_ d c l =>
      simp only [ifHonest]
      split
      · rename_i node hn
        exact .inr ⟨d, c, l, node, rfl, hn, rfl⟩
      · exact .inl rfl

theorem nextNodes_join (st : State P) (hlive : LiveViews st)
    (ctr : RefStep.ChildTr M P Nonce) (w : View) (e : AbstractHotStuffView.ExtraState P)
    (he : st.extra w = some e) (d : NodeID) c l (node : AbstractHotStuffView.Node)
    (hb : (vtrK crypto codec st ctr w).base = .local_ d c l)
    (hn : HonestNode (stAt st w e).nodes d node) :
    AbstractHotStuffView.nextNodes (pcallAt pcall0 codec w) crypto
        (JoinProgram.codecAt codec w) (AbstractHotStuffView.proxy (stAt st w e) node)
        (stAt st w e).nodes (vtrK crypto codec st ctr w) =
      viewNodes (joinNodes pcall0 crypto codec st ctr) w := by
  have hd : (stAt st w e).nodes[d]? = some (some node) := hn
  simp only [AbstractHotStuffView.nextNodes, hb, ifHonest, hd]
  apply List.ext_getElem
  · simp [stAt, ProofBuilder.nodesOverNat, Dafny.Seq.gen, viewNodes, joinNodes_length]
  · intro i h1 h2
    have hi : i < st.nodes.length := by
      simpa [stAt, ProofBuilder.nodesOverNat, Dafny.Seq.gen] using h1
    simp only [viewNodes, List.getElem_map]
    rw [List.getElem_set]
    rcases ho : st.nodes[i] with _ | m
    · rw [joinNodes_getElem pcall0 crypto codec st ctr i hi, ho]
      split_ifs with hdi
      · subst hdi
        simp [stAt, ProofBuilder.nodesOverNat, Dafny.Seq.gen, ho] at hd
      · simp [stAt, ProofBuilder.nodesOverNat, Dafny.Seq.gen, ho]
    · have hmh : HonestNode st.nodes i m := by
        simp [HonestNode, List.getElem?_eq_getElem hi, ho]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (EdgeStepAll.live_record hlive hmh w)
      rw [RefExtraFull.joinNodes_getElem_some pcall0 crypto codec st ctr i hi m ho]
      have hj := viewNode_joinNode' pcall0 crypto codec st ctr i m w x e hx he
      simp only [joinNode, viewNode] at hj
      simp only [Option.map_some, hj]
      have h1' : i < (stAt st w e).nodes.length := by simpa using h1
      have hxi : (stAt st w e).nodes[i]'h1' = some x := by
        simp [stAt, ProofBuilder.nodesOverNat, Dafny.Seq.gen, ho, Dafny.IMap.Mem, hx,
          Dafny.IMap.get]
      unfold AbstractHotStuffView.nextNode
      rw [hb]
      dsimp only
      split_ifs with hdi hdi'
      · subst hdi
        have : node = x := by
          rw [List.getElem?_eq_getElem h1', hxi] at hd; simpa using hd.symm
        subst this; rfl
      all_goals first
        | exact hxi
        | exact absurd ⟨hdi.symm, h1'⟩ hdi'
        | (rename_i h7; exact absurd h7.1.symm hdi)

theorem viewNodes_join_mono (st : State P) (hlive : LiveViews st)
    (ctr : RefStep.ChildTr M P Nonce) (w : View)
    (h : AbstractHotStuffView.MajoritySent (viewNodes st.nodes w)) :
    AbstractHotStuffView.MajoritySent (viewNodes (joinNodes pcall0 crypto codec st ctr) w) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (hlive w).1
  refine majoritySent_mono _ _ (by simp [viewNodes, joinNodes_length]) ?_ ?_ h
  · intro i ha hb
    have hi : i < st.nodes.length := by simpa [viewNodes] using ha
    simp only [viewNodes, List.getElem_map]
    rcases ho : st.nodes[i] with _ | m
    · rw [joinNodes_getElem pcall0 crypto codec st ctr i hi, ho]; rfl
    · rw [RefExtraFull.joinNodes_getElem_some pcall0 crypto codec st ctr i hi m ho]; simp
  · intro i ha hb hs hv
    have hi : i < st.nodes.length := by simpa [viewNodes] using ha
    simp only [viewNodes, List.getElem_map] at hs hv ⊢
    rcases ho : st.nodes[i] with _ | m
    · rw [ho] at hs; simp at hs
    · rw [ho] at hv
      rw [RefExtraFull.joinNodes_getElem_some pcall0 crypto codec st ctr i hi m ho]
      have hmh : HonestNode st.nodes i m := by
        simp [HonestNode, List.getElem?_eq_getElem hi, ho]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (EdgeStepAll.live_record hlive hmh w)
      have hj := viewNode_joinNode' pcall0 crypto codec st ctr i m w x e hx he
      simp only [joinNode, viewNode] at hj
      simp only [Option.map_some, Option.get!_some, hj]
      have hv' : x.vcsent = true := by simpa [hx] using hv
      unfold AbstractHotStuffView.nextNode
      split
      · split_ifs
        · exact nextNodeLocal_vcsent_keep _ _ _ _ _ hv'
        · exact hv'
      · exact hv'

theorem deadlineMsent_join (st : State P) (hlive : LiveViews st) (hy : DeadlineMsent st)
    (ctr : RefStep.ChildTr M P Nonce) (w : View) (e' : AbstractHotStuffView.ExtraState P)
    (he' : joinExtra pcall0 crypto codec st ctr w = some e')
    (hs : e'.vdeadline.isSome = true) :
    AbstractHotStuffView.MajoritySent (viewNodes (joinNodes pcall0 crypto codec st ctr) w) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (hlive w).1
  have hold : e.vdeadline.isSome = true →
      AbstractHotStuffView.MajoritySent (viewNodes (joinNodes pcall0 crypto codec st ctr) w) :=
    fun h => viewNodes_join_mono pcall0 crypto codec st hlive ctr w (hy w e he h)
  obtain ⟨e'', he'', hc⟩ := joinExtra_at' pcall0 crypto codec st ctr w e he
  rw [he'] at he''
  cases he''
  rcases hc with rfl | ⟨d, c, l, node, hb, hn, rfl⟩
  · exact hold hs
  · simp only [AbstractHotStuffView.nextExtra, hb] at hs
    rcases nextViewDeadline_isSome _ _ _ _ hs with hm | hm
    · rw [← nextNodes_join pcall0 crypto codec st hlive ctr w e he d c l node hb hn]
      simpa [AbstractHotStuffView.summarize] using hm
    · exact hold (by simpa [AbstractHotStuffView.proxy, stAt] using hm)

theorem deadlineMsent_next (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hI : ChainEdgeInvar pcall0 codec st) :
    DeadlineMsent (nextState pcall0 crypto codec st tr qy) := by
  have hlive := hI.2.2.2.1
  have hy := hI.2.2.2.2.deadlineMsent
  have hj : ∀ ctr, (nextState pcall0 crypto codec st tr qy).extra =
      joinExtra pcall0 crypto codec st ctr →
      (nextState pcall0 crypto codec st tr qy).nodes = joinNodes pcall0 crypto codec st ctr →
      DeadlineMsent (nextState pcall0 crypto codec st tr qy) := by
    intro ctr hx hn w e' he' hs
    rw [hn]
    rw [hx] at he'
    exact deadlineMsent_join pcall0 crypto codec st hlive hy ctr w e' he' hs
  cases hb : tr.base with
  | local_ d ctx l =>
    exact hj _ (Bridge.nextState_extra_local pcall0 crypto codec st qy hb)
      (Bridge.nextState_nodes_local pcall0 crypto codec st qy hb)
  | global g =>
    by_cases hmove : g ≠ .noop ∧
        (g = .tick → (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st)
    · have hrb := Bridge.rTr_base_global (M := M) (P := P) crypto codec qy hb
      have hjn := EdgeStepAll.joinNodes_global pcall0 crypto codec st
        (rTr crypto codec tr qy) hlive g hrb
      refine hj _ (Bridge.nextState_extra_global pcall0 crypto codec st qy hb
        hmove.1 hmove.2) ?_
      rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb]
      exact hjn.symm
    · have hst : nextState pcall0 crypto codec st tr qy = st := by
        by_cases hn : g = .noop
        · subst hn; exact Bridge.nextState_noop pcall0 crypto codec st qy hb
        · have ht : g = .tick ∧
              ¬ (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st := by
            by_contra hc
            apply hmove
            refine ⟨hn, fun hg => ?_⟩
            by_contra ht
            exact hc ⟨hg, ht⟩
          obtain ⟨rfl, ht⟩ := ht
          exact nextState_tick_refused pcall0 crypto codec st qy hb ht
      rw [hst]; exact hy

theorem not_esent_of_clean (nodes : List (Option AbstractHotStuffView.Node))
    (hcl : ∀ d x, HonestNode nodes d x → x.vcsent = false) (t dl : Runtime.Time) :
    (AbstractHotStuffView.summarize t dl nodes).esent = false := by
  simp only [AbstractHotStuffView.summarize, AbstractHotStuffView.ExistsSent]
  rcases Nat.eq_zero_or_pos (Partition.count (AbstractHotStuffView.nodesSent nodes)) with h0 | hc
  · simp [h0]
  exfalso
  obtain ⟨i, hi, hti⟩ := ChainRestriction.exists_true_of_count_pos _ hc
  simp only [AbstractHotStuffView.nodesSent, Dafny.Seq.gen, List.length_ofFn] at hi
  simp only [AbstractHotStuffView.nodesSent, Dafny.Seq.gen, List.getElem_ofFn,
    Bool.and_eq_true] at hti
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hti.1
  have hh : HonestNode nodes i x := by
    unfold HonestNode; rw [List.getElem?_eq_getElem hi]; simpa using hx
  have := hcl i x hh
  rw [hx] at hti
  simp [this] at hti

theorem vstable_join_unentered (st : State P) (ctr : RefStep.ChildTr M P Nonce)
    (w : View) (e : AbstractHotStuffView.ExtraState P) (he : st.extra w = some e)
    (hv : e.vstable = true)
    (hun : ∀ d x, HonestNode (stAt st w e).nodes d x →
      x.eproof.isNone = true ∧ x.vcsent = false) :
    ∃ e', joinExtra pcall0 crypto codec st ctr w = some e' ∧ e'.vstable = true := by
  obtain ⟨e', he', hc⟩ := joinExtra_at' pcall0 crypto codec st ctr w e he
  refine ⟨e', he', ?_⟩
  rcases hc with rfl | ⟨d, c, l, node, hb, hn, rfl⟩
  · exact hv
  · simp only [AbstractHotStuffView.nextExtra, hb, decide_eq_true_eq]
    unfold AbstractHotStuffView.NextViewProtocolStable
    refine Or.inl ⟨by simpa [AbstractHotStuffView.proxy, stAt] using hv, Or.inr ?_⟩
    unfold AbstractHotStuffView.PerturbViewProtocolStable
    have hnode := hun d node hn
    rintro (h | ⟨_, h⟩)
    · unfold AbstractHotStuffView.NodeFirstSendOk at h
      rw [hb] at h
      have h0 : node.eproof = none := Option.isNone_iff_eq_none.1 hnode.1
      cases l <;> simp [AbstractHotStuffView.proxy, h0] at h
    · unfold AbstractHotStuffView.NodeEarlySendOk at h
      rw [hb] at h
      cases l <;> simp only [false_and, and_false] at h
      · have h2 := h.2.1
        simp only [AbstractHotStuffView.proxy] at h2
        rw [not_esent_of_clean _ (fun d x hx => (hun d x hx).2)] at h2
        exact absurd h2 (by decide)

theorem extra_params_next' (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (u : View) :
    ((nextState pcall0 crypto codec st tr qy).extra u).map (·.params) =
      (st.extra u).map (·.params) := by
  cases hb : tr.base with
  | global g => rw [KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb]
  | local_ d ctx l =>
    rw [Bridge.nextState_extra_local pcall0 crypto codec st qy hb]
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hlive u).1
    have hs := joinExtra_live pcall0 crypto codec st (rTr crypto codec tr qy) u (hlive u).1
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hs
    have he'' : joinExtra pcall0 crypto codec st (rTr crypto codec tr qy) u = some e' := he'
    rw [he'', he, Option.map_some, Option.map_some,
      joinExtra_params pcall0 crypto codec st _ u e e' he he'']

theorem nodes_length' (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) :
    (nextState pcall0 crypto codec st tr qy).nodes.length = st.nodes.length := by
  cases hb : tr.base with
  | global g => rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb]
  | local_ d ctx l =>
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb, joinNodes_length]

theorem honest_pre' (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (id : NodeID) (n' : Node)
    (h : HonestNode (nextState pcall0 crypto codec st tr qy).nodes id n') :
    ∃ n, HonestNode st.nodes id n := by
  cases hb : tr.base with
  | global g =>
    rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb] at h
    exact ⟨n', h⟩
  | local_ d ctx l =>
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb] at h
    obtain ⟨n, hn, -⟩ := joinNodes_honest_pre pcall0 crypto codec st _ id n' h
    exact ⟨n, hn⟩

theorem honestLeader_pre' (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (w : View)
    (h : ∃ id, ((nextState pcall0 crypto codec st tr qy).extra w).map (fun ex =>
        AbstractHotStuffView.leader ex.params
          (nextState pcall0 crypto codec st tr qy).nodes.length) = some id ∧
      ∃ node, HonestNode (nextState pcall0 crypto codec st tr qy).nodes id node) :
    ∃ id, (st.extra w).map (fun ex =>
        AbstractHotStuffView.leader ex.params st.nodes.length) = some id ∧
      ∃ node, HonestNode st.nodes id node := by
  obtain ⟨id, hid, n', hn'⟩ := h
  obtain ⟨n, hn⟩ := honest_pre' pcall0 crypto codec st tr qy id n' hn'
  refine ⟨id, ?_, n, hn⟩
  rw [nodes_length' pcall0 crypto codec st tr qy] at hid
  have hm : ∀ (o : Option (AbstractHotStuffView.ExtraState P)) (L : Nat),
      o.map (fun ex => AbstractHotStuffView.leader ex.params L) =
        (o.map (·.params)).map (fun p => AbstractHotStuffView.leader p L) := by
    intro o L; cases o <;> rfl
  rw [hm] at hid ⊢
  rw [← extra_params_next' pcall0 crypto codec st tr qy hlive w]
  exact hid

theorem sendNoneByz_join (st : State P) (hlive : LiveViews st)
    (hy : SendNoneByzInvar st) (ctr : RefStep.ChildTr M P Nonce) (w : View)
    (e' : AbstractHotStuffView.ExtraState P) (v : ViewValue)
    (he' : joinExtra pcall0 crypto codec st ctr w = some e')
    (hs : e'.send = some (v, none))
    (hL0 : ∃ id, (st.extra w).map (fun ex =>
        AbstractHotStuffView.leader ex.params st.nodes.length) = some id ∧
      ∃ node, HonestNode st.nodes id node) : False := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (hlive w).1
  have hpost : (joinExtra pcall0 crypto codec st ctr w).bind (·.send) = some (v, none) := by
    rw [he']; exact hs
  cases h0 : e.send with
  | some s =>
    have hk := KeptSend.joinExtra_send_kept' pcall0 crypto codec st ctr w e he s h0
    rw [hpost] at hk
    cases hk
    exact hy w e v he h0 hL0
  | none =>
    obtain ⟨d, c1, l1, stk, trk, l, x, -, hse, hsn, -, htrk, -, harm⟩ :=
      KeptSend.joinExtra_send_new pcall0 crypto codec st ctr w e he h0 _ hpost
    rcases harm with ⟨-, val, pay, oc, -, hv⟩ | ⟨-, hm, -⟩
    · simp at hv
    · have hnlo : ¬ (AbstractHotStuffView.proxy stk x).leaderok = true := by
        unfold AbstractHotStuffView.MaliciousSendTransitionOk at hm
        rw [htrk] at hm
        cases l <;> simp only at hm
        exact hm.1
      apply hnlo
      obtain ⟨id, hid, n, hn⟩ := hL0
      rw [he, Option.map_some] at hid
      have hid' := Option.some.inj hid
      have hlen : (ProofBuilder.nodesOverNat st.nodes w).length = st.nodes.length := by
        simp [ProofBuilder.nodesOverNat, Dafny.Seq.gen, List.length_ofFn]
      simp only [AbstractHotStuffView.proxy, decide_eq_true_eq, hse, hsn]
      rw [hlen, hid']
      exact ⟨_, viewNode_honest hlive hn w⟩

theorem sendNoneByz_next (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hI : ChainEdgeInvar pcall0 codec st) :
    SendNoneByzInvar (nextState pcall0 crypto codec st tr qy) := by
  have hlive := hI.2.2.2.1
  have hy := hI.2.2.2.2.sendNoneByz
  intro w e' v he' hs hL
  have hL0 := honestLeader_pre' pcall0 crypto codec st tr qy hlive w hL
  have hj : ∀ ctr, (nextState pcall0 crypto codec st tr qy).extra =
      joinExtra pcall0 crypto codec st ctr → False := by
    intro ctr hx
    rw [hx] at he'
    exact sendNoneByz_join pcall0 crypto codec st hlive hy ctr w e' v he' hs hL0
  cases hb : tr.base with
  | local_ d ctx l =>
    exact hj _ (Bridge.nextState_extra_local pcall0 crypto codec st qy hb)
  | global g =>
    by_cases hmove : g ≠ .noop ∧
        (g = .tick → (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st)
    · exact hj _ (Bridge.nextState_extra_global pcall0 crypto codec st qy hb
        hmove.1 hmove.2)
    · have hst : nextState pcall0 crypto codec st tr qy = st := by
        by_cases hn : g = .noop
        · subst hn; exact Bridge.nextState_noop pcall0 crypto codec st qy hb
        · have ht : g = .tick ∧
              ¬ (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st := by
            by_contra hc
            apply hmove
            refine ⟨hn, fun hg => ?_⟩
            by_contra ht
            exact hc ⟨hg, ht⟩
          obtain ⟨rfl, ht⟩ := ht
          exact nextState_tick_refused pcall0 crypto codec st qy hb ht
      rw [hst] at he'
      exact hy w e' v he' hs hL0

theorem lockSent_next (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hI : ChainEdgeInvar pcall0 codec st) :
    LockSent (nextState pcall0 crypto codec st tr qy) := by
  have hy := hI.2.2.2.2.lockSent
  intro id n' w hn' hl e' he'
  have hkeep : ∀ ctr, (nextState pcall0 crypto codec st tr qy).extra =
      joinExtra pcall0 crypto codec st ctr →
      (∃ e, st.extra w = some e ∧ e.send.isSome = true) → e'.send.isSome = true := by
    intro ctr hx ⟨e, he, hs⟩
    obtain ⟨s, h0⟩ := Option.isSome_iff_exists.mp hs
    have hk := KeptSend.joinExtra_send_kept' pcall0 crypto codec st ctr w e he s h0
    rw [← hx, he'] at hk
    simp only [Option.bind_some] at hk
    simp [hk]
  have hold : ∀ n, HonestNode st.nodes id n → (viewNode n w).lock.isSome = true →
      ∃ e, st.extra w = some e ∧ e.send.isSome = true := by
    intro n hn hl0
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (hI.2.2.2.1 w).1
    exact ⟨e, he, hy id n w hn hl0 e he⟩
  cases hb : tr.base with
  | local_ d ctx l =>
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb] at hn'
    obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st _ id n' hn'
    apply hkeep _ (Bridge.nextState_extra_local pcall0 crypto codec st qy hb)
    rcases joinNode_lockSent pcall0 crypto codec st _ id n w hl with h | h
    · exact hold n hn h
    · exact h
  | global g =>
    rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb] at hn'
    by_cases hmove : g ≠ .noop ∧
        (g = .tick → (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st)
    · exact hkeep _ (Bridge.nextState_extra_global pcall0 crypto codec st qy hb
        hmove.1 hmove.2) (hold n' hn' hl)
    · have hst : nextState pcall0 crypto codec st tr qy = st := by
        by_cases hn : g = .noop
        · subst hn; exact Bridge.nextState_noop pcall0 crypto codec st qy hb
        · have ht : g = .tick ∧
              ¬ (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st := by
            by_contra hc
            apply hmove
            refine ⟨hn, fun hg => ?_⟩
            by_contra ht
            exact hc ⟨hg, ht⟩
          obtain ⟨rfl, ht⟩ := ht
          exact nextState_tick_refused pcall0 crypto codec st qy hb ht
      rw [hst] at he'
      exact hy id n' w hn' hl e' he'

theorem pcertSend_next (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hI : ChainEdgeInvar pcall0 codec st) :
    PcertSend (nextState pcall0 crypto codec st tr qy) := by
  have hy := hI.2.2.2.2.pcertSend
  intro id n' w c hn' hl e' he'
  have hkeep : ∀ ctr, (nextState pcall0 crypto codec st tr qy).extra =
      joinExtra pcall0 crypto codec st ctr →
      (∃ e, st.extra w = some e ∧ e.send.map Prod.fst = some c.2) →
      e'.send.map Prod.fst = some c.2 := by
    intro ctr hx ⟨e, he, hs⟩
    cases hse : e.send with
    | none => rw [hse] at hs; cases hs
    | some s =>
      have hk := KeptSend.joinExtra_send_kept' pcall0 crypto codec st ctr w e he s hse
      rw [← hx, he'] at hk
      simp only [Option.bind_some] at hk
      rw [hse] at hs; rw [hk]; exact hs
  have hold : ∀ n, HonestNode st.nodes id n → (viewNode n w).pcert = some c →
      ∃ e, st.extra w = some e ∧ e.send.map Prod.fst = some c.2 := by
    intro n hn hl0
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (hI.2.2.2.1 w).1
    exact ⟨e, he, hy id n w c hn hl0 e he⟩
  cases hb : tr.base with
  | local_ d ctx l =>
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb] at hn'
    obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st _ id n' hn'
    apply hkeep _ (Bridge.nextState_extra_local pcall0 crypto codec st qy hb)
    rcases joinNode_pcertSend pcall0 crypto codec st _ id n w c hl with h | h
    · exact hold n hn h
    · exact h
  | global g =>
    rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb] at hn'
    by_cases hmove : g ≠ .noop ∧
        (g = .tick → (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st)
    · exact hkeep _ (Bridge.nextState_extra_global pcall0 crypto codec st qy hb
        hmove.1 hmove.2) (hold n' hn' hl)
    · have hst : nextState pcall0 crypto codec st tr qy = st := by
        by_cases hn : g = .noop
        · subst hn; exact Bridge.nextState_noop pcall0 crypto codec st qy hb
        · have ht : g = .tick ∧
              ¬ (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st := by
            by_contra hc
            apply hmove
            refine ⟨hn, fun hg => ?_⟩
            by_contra ht
            exact hc ⟨hg, ht⟩
          obtain ⟨rfl, ht⟩ := ht
          exact nextState_tick_refused pcall0 crypto codec st qy hb ht
      rw [hst] at he'
      exact hy id n' w c hn' hl e' he'

theorem honest_viewNodes' {nodes : List (Option ChainRestriction.Node)} {w : View}
    {d : NodeID} {x : AbstractHotStuffView.Node} (h : HonestNode (viewNodes nodes w) d x) :
    ∃ n, HonestNode nodes d n ∧ x = viewNode n w := by
  unfold HonestNode viewNodes at h
  rw [List.getElem?_map] at h
  cases hn : nodes[d]? with
  | none => simp [hn] at h
  | some o =>
    cases o with
    | none => simp [hn] at h
    | some n =>
      simp [hn] at h
      exact ⟨n, hn, by rw [← h]; rfl⟩

theorem unentered_pre' (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (u : View)
    (h : ∀ id n, HonestNode (nextState pcall0 crypto codec st tr qy).nodes id n →
      (viewNode n u).eproof.isNone = true) :
    ∀ id n, HonestNode st.nodes id n → (viewNode n u).eproof.isNone = true := by
  intro id n hn
  cases hc : (viewNode n u).eproof with
  | none => rfl
  | some p =>
    exfalso
    obtain ⟨id', n', hn', he'⟩ := LiveInvar.entriesKept_nextState pcall0 crypto codec st tr qy
      hlive id n u hn (by simp [hc])
    have := h id' n' hn'
    rw [Option.isNone_iff_eq_none] at this
    rw [this] at he'
    cases he'

theorem unenteredVStable_next (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hinv : ChainEdgeInvar pcall0 codec st) :
    UnenteredVStableF (nextState pcall0 crypto codec st tr qy) := by
  have hV := hinv.2.2.2.2.unenteredVStable
  have hlive : LiveViews st := hinv.2.2.2.1
  intro u hun ex hex
  have hp := extra_params_next' pcall0 crypto codec st tr qy hlive u
  cases he : st.extra u with
  | none => rw [hex, he] at hp; cases hp
  | some e =>
    have hun0 := unentered_pre' pcall0 crypto codec st tr qy hlive u hun
    have hcl : ∀ id n, HonestNode st.nodes id n →
        (viewNode n u).eproof.isNone = true ∧ (viewNode n u).vcsent = false := by
      intro id n hn
      refine ⟨hun0 id n hn, ?_⟩
      have hve' := (hinv.2.2.2.2.clauses id n hn).2.2.2.2.2 u
      cases hc : (viewNode n u).vcsent with
      | false => rfl
      | true =>
        have h1 := hve'.2.2 hc
        have h2 := hun0 id n hn
        rw [Option.isNone_iff_eq_none] at h2
        rw [h2] at h1
        cases h1
    have hvs : VStable (nextState pcall0 crypto codec st tr qy) u := by
      unfold VStable
      cases hb : tr.base with
      | global g =>
        rw [KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb]
        exact ⟨e, he, hV u hun0 e he⟩
      | local_ d ctx l =>
        rw [Bridge.nextState_extra_local pcall0 crypto codec st qy hb]
        refine vstable_join_unentered pcall0 crypto codec st
          (rTr crypto codec tr qy) u e he (hV u hun0 e he) ?_
        intro d' x hx
        have hx' : HonestNode (viewNodes st.nodes u) d' x := by
          rw [← nodesOverNat_eq hlive u]; exact hx
        obtain ⟨n, hn, rfl⟩ := honest_viewNodes' hx'
        exact hcl d' n hn
    obtain ⟨e', he', hv'⟩ := hvs
    rw [hex] at he'
    cases he'
    exact hv'

def UnenteredK (st : State P) (u : View) : Prop :=
  ∀ id n, HonestNode st.nodes id n → (viewNode n u).eproof.isNone = true

theorem cstable_kept_unenteredK {Pr : Type} (pcall : AbstractHotStuffView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (st : AbstractHotStuffView.StateProxy Pr)
    (tr : AbstractHotStuffView.Transition Pr Nonce) (xz' : AbstractHotStuffView.Summary)
    (d : NodeID) (ctx : HotStuffViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hnp : ¬ ((match l with | .interrupt => True | _ => False) ∧
        (match ctx.interrupt () with | .propose .. => True | _ => False)))
    (hb : tr.base = .local_ d ctx l)
    (hcs : st.extra.cstable = true)
    (hact : (st.xz.active || (!st.xz.committed && st.extra.committing)) = true)
    (hne : (AbstractHotStuffView.nextNodeEntryProof pcall crypto st tr).isSome = false)
    (hsn : st.extra.send = none) (hlok : st.leaderok = true) :
    (AbstractHotStuffView.nextExtra pcall crypto st tr xz').cstable = true := by
  simp only [AbstractHotStuffView.nextExtra, hb]
  apply decide_eq_true
  unfold AbstractHotStuffView.NextCommitProtocolStable
  simp only [hb]
  rw [if_pos ⟨hcs, hact, fun h => by rw [hne] at h; cases h⟩]
  refine Or.inr (Or.inl ?_)
  unfold AbstractHotStuffView.PerturbCommitProtocolStable
  simp only [hb]
  rintro (h | ⟨-, h⟩ | h | ⟨-, -, h⟩)
  · exact h hlok
  · simp [hsn] at h
  · obtain ⟨h1, h2⟩ := h
    refine hnp ⟨?_, h2⟩
    cases l <;> first | trivial | exact False.elim h1
  · rw [hne] at h; cases h

def StepUnenteredK (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (u : View) (e : AbstractHotStuffView.ExtraState P) : Prop :=
  ∀ d c l node,
    (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u).base = .local_ d c l →
    HonestNode (stAt st u e).nodes d node →
    let sp := AbstractHotStuffView.proxy (stAt st u e) node
    (AbstractHotStuffView.nextNodeEntryProof (pcallAt pcall0 codec u) crypto sp
        (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u)).isSome = false ∧
      (sp.xz.active || (!sp.xz.committed && sp.extra.committing)) = true ∧
      sp.extra.send = none ∧ sp.leaderok = true ∧
      ¬ ((match l with | .interrupt => True | _ => False) ∧
        (match c.interrupt () with | .propose .. => True | _ => False)) ∧
      ¬ AbstractHotStuffView.VoteEntersOnStep (pcallAt pcall0 codec u) crypto sp
        (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u)

theorem active_of_unenteredK (nodes : List (Option AbstractHotStuffView.Node))
    (hun : ∀ d x, HonestNode nodes d x → x.eproof.isNone = true) (t dl : Runtime.Time) :
    (AbstractHotStuffView.summarize t dl nodes).active = true := by
  simp only [AbstractHotStuffView.summarize, decide_eq_true_eq]
  rintro id ⟨x, hx, he, -⟩
  have := hun id x hx
  rw [Option.isNone_iff_eq_none] at this
  rw [this] at he
  cases he

theorem propose_decodesK (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hS : RefAssemble.StepPremise pcall0 params crypto codec st tr qy)
    (u : View) (e : AbstractHotStuffView.ExtraState P) (d : NodeID) c l
    (node : AbstractHotStuffView.Node)
    (hb' : (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u).base = .local_ d c l)
    (hn : HonestNode (stAt st u e).nodes d node)
    (val : ViewValue) (pay : ViewProof) (oc : Option ValueCertificate)
    (h : c.interrupt () = .propose val pay oc) :
    (HotStuffBlock.decodeProposal pay).isSome = true := by
  have hpres := RefContext.present_of_honest_overNat st u d node hn
  simp only [KeptInvar.vtrK, rTr] at hb'
  obtain ⟨c0, l0, hw⟩ := ProofStep.baseTransitionAt_dest codec _ u d c l hb'
  obtain ⟨c1, l1, hr⟩ := ProofStep.wrap_dest crypto codec _ st _ d c0 l0 hw
  rcases hb : tr.base with g | ⟨d2, c2, l2⟩
  · rw [hb] at hr; simp [ProofBuilder.restrictTransition] at hr
  rw [hb] at hr hb'
  have hdd : d2 = d := by
    simp only [ProofBuilder.restrictTransition] at hr
    exact (EnumeratedNetwork.Transition.local_.injEq _ _ _ _ _ _ ▸ hr).1
  subst hdd
  have hqv := hS.2.1
  rw [hb] at hqv
  obtain ⟨q, rfl⟩ : ∃ q, qy = some q :=
    Option.isSome_iff_exists.mp (hqv.1.mp hpres)
  have hres : ProofBuilder.restrictTransition ChainImplementation.context crypto
      codec (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.ctx0 (some q) (.local_ d2 c2 l2) =
      .local_ d2 (ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ d2 c2 l2)) q c2) l2 := rfl
  rw [hres] at hb'
  have hs : (st.nodes[d2]'hpres.1).isSome = true := by
    rw [← getElem!_pos st.nodes d2 hpres.1]; exact hpres.2
  rw [ProofStep.wrap_local crypto codec _ st d2 _ l2 hpres.1 hs] at hb'
  have hc := ProofStep.baseTransitionAt_ctx codec d2 _ l2 u d2 c l hb'
  rw [ProofStep.context_kctx] at hc
  subst hc
  exact RefContext.viewInterrupt_decodes c2 u val pay oc h

theorem tr_local_ofK (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (u : View) (d : NodeID) c l
    (hb' : (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u).base = .local_ d c l) :
    ∃ c2 l2, tr.base = .local_ d c2 l2 := by
  simp only [KeptInvar.vtrK, rTr] at hb'
  obtain ⟨c0, l0, hw⟩ := ProofStep.baseTransitionAt_dest codec _ u d c l hb'
  obtain ⟨c1, l1, hr⟩ := ProofStep.wrap_dest crypto codec _ st _ d c0 l0 hw
  rcases hb : tr.base with g | ⟨d2, c2, l2⟩
  · rw [hb] at hr; simp [ProofBuilder.restrictTransition] at hr
  rw [hb] at hr
  have hdd : d2 = d := by
    simp only [ProofBuilder.restrictTransition] at hr
    exact (EnumeratedNetwork.Transition.local_.injEq _ _ _ _ _ _ ▸ hr).1
  subst hdd
  exact ⟨c2, l2, rfl⟩

theorem entry_none_of_postK (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (u : View)
    (e : AbstractHotStuffView.ExtraState P) (he : st.extra u = some e)
    (h : UnenteredK (nextState pcall0 crypto codec st tr qy) u)
    (d : NodeID) c l (node : AbstractHotStuffView.Node)
    (hb' : (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u).base = .local_ d c l)
    (hn : HonestNode (stAt st u e).nodes d node) :
    (AbstractHotStuffView.nextNodeEntryProof (pcallAt pcall0 codec u) crypto
        (AbstractHotStuffView.proxy (stAt st u e) node)
        (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u)).isSome = false := by
  obtain ⟨c2, l2, hb⟩ := tr_local_ofK crypto codec st tr qy u d c l hb'
  have hj := KeptInvar.nextNodes_join pcall0 crypto codec st hlive (rTr crypto codec tr qy)
    u e he d c l node hb' hn
  rw [← Bridge.nextState_nodes_local pcall0 crypto codec st qy hb] at hj
  have hd : (stAt st u e).nodes[d]? = some (some node) := hn
  simp only [AbstractHotStuffView.nextNodes, hb', ifHonest, hd] at hj
  have hlt : d < (stAt st u e).nodes.length := (List.getElem?_eq_some_iff.mp hd).1
  have hh : HonestNode (viewNodes (nextState pcall0 crypto codec st tr qy).nodes u) d
      (AbstractHotStuffView.nextNodeLocal (pcallAt pcall0 codec u) crypto
        (JoinProgram.codecAt codec u) (AbstractHotStuffView.proxy (stAt st u e) node)
        (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u)) := by
    rw [← hj]
    show (List.set _ _ _)[d]? = _
    rw [List.getElem?_set_self hlt]
  obtain ⟨n', hn', hx⟩ := honest_viewNodes' hh
  have h1 := h d n' hn'
  rw [← hx, VoterEntered.nextNodeLocal_eproof_local _ _ _ _ _ hb'] at h1
  cases hq : AbstractHotStuffView.nextNodeEntryProof (pcallAt pcall0 codec u) crypto
      (AbstractHotStuffView.proxy (stAt st u e) node)
      (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u) with
  | none => rfl
  | some _ => rw [hq] at h1; cases h1

theorem send_kept_unenteredK {Pr : Type} (pcall : AbstractHotStuffView.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (st : AbstractHotStuffView.StateProxy Pr)
    (tr : AbstractHotStuffView.Transition Pr Nonce) (xz' : AbstractHotStuffView.Summary)
    (d : NodeID) (ctx : HotStuffViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hnp : ¬ ((match l with | .interrupt => True | _ => False) ∧
        (match ctx.interrupt () with | .propose .. => True | _ => False)))
    (hb : tr.base = .local_ d ctx l)
    (hsn : st.extra.send = none) (hlok : st.leaderok = true)
    (hnv : ¬ AbstractHotStuffView.VoteEntersOnStep pcall crypto st tr) :
    (AbstractHotStuffView.nextExtra pcall crypto st tr xz').send = none := by
  have hs : AbstractHotStuffView.nextSend pcall crypto st tr = none := by
    unfold AbstractHotStuffView.nextSend
    rw [if_neg (by simp [hsn])]
    rw [if_neg ?_]
    · rw [if_neg ?_]
      · exact hsn
      unfold AbstractHotStuffView.MaliciousSendTransitionOk
      rw [hb]
      cases l with
      | message _ _ _ _ => rintro ⟨h, -⟩; exact h hlok
      | interrupt => simp
      | timeout _ => simp
    unfold AbstractHotStuffView.HonestSendTransitionOk
    rw [hb]
    cases l with
    | interrupt => rintro ⟨-, -, -, h⟩; exact hnp ⟨trivial, h⟩
    | message _ _ _ _ => rintro ⟨-, -, -, h, -⟩; exact hnv h
    | timeout _ => simp
  simp only [AbstractHotStuffView.nextExtra, hb]
  split
  · exact hs
  · exact hsn

theorem honest_stAtK (st : State P) (hlive : LiveViews st) (u : View)
    (e : AbstractHotStuffView.ExtraState P) (d : NodeID) (x : AbstractHotStuffView.Node)
    (hx : HonestNode (stAt st u e).nodes d x) :
    ∃ n, HonestNode st.nodes d n ∧ x = viewNode n u := by
  have hx' : HonestNode (viewNodes st.nodes u) d x := by
    rw [← nodesOverNat_eq hlive u]; exact hx
  exact honest_viewNodes' hx'

theorem entered_of_voteEntersOnStepK {Pr Nn : Type}
    (pcall : AbstractHotStuffView.PrivateCall Pr)
    (crypto : Cryptosystem Nn)
    (st : AbstractHotStuffView.StateProxy Pr)
    (tr : AbstractHotStuffView.Transition Pr Nn)
    (h : AbstractHotStuffView.VoteEntersOnStep pcall crypto st tr) :
    (AbstractHotStuffView.nextNodeEntryProof pcall crypto st tr).isSome =
      true := by
  obtain ⟨base, abs⟩ := tr
  unfold AbstractHotStuffView.VoteEntersOnStep at h
  unfold AbstractHotStuffView.nextNodeEntryProof
  simp only at h ⊢
  cases base with
  | global g => exact h.elim
  | local_ dest ctx l =>
    cases l with
    | message cr src msg ps =>
      revert h
      generalize EnumeratedNetwork.transitionEvent crypto
        (.local_ dest ctx (.message cr src msg ps)) = evt
      cases evt with
      | message msg' sigs =>
        rintro ⟨hne, p, hp, hc⟩
        have he : st.node.eproof.isSome = false := by simpa using hne
        simp only [he, Bool.false_eq_true, ↓reduceIte, hp, hc]
        split <;> simp
      | interrupt => intro h; exact h.elim
      | timeout t => intro h; exact h.elim
    | interrupt => exact h.elim
    | timeout t => exact h.elim

theorem stepUnentered_ofK (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hS : RefAssemble.StepPremise pcall0 params crypto codec st tr qy)
    (u : View) (e : AbstractHotStuffView.ExtraState P) (he : st.extra u = some e)
    (hl : honestLeader st u) (hun0 : UnenteredK st u)
    (hun : UnenteredK (nextState pcall0 crypto codec st tr qy) u)
    (hsn : e.send = none) :
    StepUnenteredK pcall0 crypto codec st tr qy u e := by
  have hlive : LiveViews st := hS.1.2.2.2.1
  intro d c l node hb' hn
  have hne := entry_none_of_postK pcall0 crypto codec st tr qy hlive u e he hun d c l node hb' hn
  have hall : ∀ d x, HonestNode (stAt st u e).nodes d x → x.eproof.isNone = true := by
    intro d x hx
    obtain ⟨n, hn, rfl⟩ := honest_stAtK st hlive u e d x hx
    exact hun0 d n hn
  refine ⟨hne, ?_, hsn, ?_, ?_, ?_⟩
  rotate_left 3
  ·
    intro hv
    have := entered_of_voteEntersOnStepK _ _ _ _ hv
    rw [hne] at this
    cases this
  · simp only [AbstractHotStuffView.proxy]
    rw [active_of_unenteredK _ hall]
    rfl
  · obtain ⟨id, hid, n, hn⟩ := hl
    have hx : HonestNode (stAt st u e).nodes id (viewNode n u) := by
      show (ProofBuilder.nodesOverNat st.nodes u)[id]? = _
      rw [nodesOverNat_eq hlive u]
      have hn' : st.nodes[id]? = some (some n) := hn
      simp only [viewNodes, List.getElem?_map, hn', Option.map_some, viewNode]
    have hlen : (stAt st u e).nodes.length = st.nodes.length := by
      show (ProofBuilder.nodesOverNat st.nodes u).length = _
      rw [nodesOverNat_eq hlive u]; simp [viewNodes]
    simp only [leaderAt, he, Option.map_some, Option.some.injEq] at hid
    simp only [AbstractHotStuffView.proxy, decide_eq_true_eq]
    rw [hlen]
    show ∃ node, HonestNode (stAt st u e).nodes
      (AbstractHotStuffView.leader e.params st.nodes.length) node
    rw [hid]
    exact ⟨_, hx⟩
  · rintro ⟨hli, hpr⟩
    have hnone : node.eproof = none := Option.isNone_iff_eq_none.mp (hall d node hn)
    cases l with
    | message _ _ _ _ => exact hli
    | timeout _ => exact hli
    | interrupt =>
      cases hc : c.interrupt () with
      | noop => rw [hc] at hpr; exact hpr
      | wake p => rw [hc] at hpr; exact hpr
      | propose val pay oc =>
        have hdec := propose_decodesK pcall0 params crypto codec st tr qy hS u e d c _ node
          hb' hn val pay oc hc
        have hq : (AbstractHotStuffView.nextNodeEntryProof (pcallAt pcall0 codec u) crypto
            (AbstractHotStuffView.proxy (stAt st u e) node)
            (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) u)).isSome = true := by
          unfold AbstractHotStuffView.nextNodeEntryProof
          simp only [AbstractHotStuffView.proxy, hnone, Option.isSome_none, hb', hc]
          simpa [AbstractHotStuffView.proposalEntry] using hdec
        rw [hne] at hq
        cases hq

theorem unenteredCleanF_next (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hS : RefAssemble.StepPremise pcall0 params crypto codec st tr qy)
    (hU : UnenteredCleanF st) :
    UnenteredCleanF (nextState pcall0 crypto codec st tr qy) := by
  have hlive : LiveViews st := hS.1.2.2.2.1
  intro u hl hun ex hex
  have hl0 := honestLeader_pre' pcall0 crypto codec st tr qy hlive u hl
  have hp := extra_params_next' pcall0 crypto codec st tr qy hlive u
  cases he : st.extra u with
  | none => rw [hex, he] at hp; cases hp
  | some e =>
    have hun0 := unentered_pre' pcall0 crypto codec st tr qy hlive u hun
    obtain ⟨hc0, hs0⟩ := hU u hl0 hun0 e he
    have hstep := stepUnentered_ofK pcall0 params crypto codec st tr qy hS u e he hl0 hun0
      hun hs0
    cases hb : tr.base with
    | global g =>
      rw [KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb, he] at hex
      cases hex
      exact ⟨hc0, hs0⟩
    | local_ d0 ctx0 l0 =>
      rw [Bridge.nextState_extra_local pcall0 crypto codec st qy hb] at hex
      obtain ⟨e', he', hcase⟩ :=
        KeptInvar.joinExtra_at' pcall0 crypto codec st (rTr crypto codec tr qy) u e he
      rw [hex] at he'
      cases he'
      rcases hcase with h0 | ⟨d, c, l, node, hb', hn, h0⟩
      · rw [h0]; exact ⟨hc0, hs0⟩
      · rw [h0]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hstep d c l node hb' hn
        exact ⟨cstable_kept_unenteredK _ crypto _ _ _ d c l h5 hb'
            (by simpa [AbstractHotStuffView.proxy, stAt] using hc0) h2 h1 h3 h4,
          send_kept_unenteredK _ crypto _ _ _ d c l h5 hb' h3 h4 h6⟩

theorem honest_post' (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (id : NodeID) (n : Node) (h : HonestNode st.nodes id n) :
    ∃ n', HonestNode (nextState pcall0 crypto codec st tr qy).nodes id n' := by
  cases hb : tr.base with
  | global g =>
    rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb]
    exact ⟨n, h⟩
  | local_ d ctx l =>
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb]
    have hi : id < st.nodes.length := (List.getElem?_eq_some_iff.mp h).1
    have hl : id < (joinNodes pcall0 crypto codec st (rTr crypto codec tr qy)).length := by
      rw [joinNodes_length]; exact hi
    have hn : st.nodes[id] = some n := (List.getElem?_eq_some_iff.mp h).2
    refine ⟨ProofBuilder.treeOverNatVertexNode
          (AbstractHotStuffView.spec (Private := P) (Message := M)
            (Nonce := Nonce)) crypto codec pcall0 st (rTr crypto codec tr qy) id n, ?_⟩
    show (joinNodes pcall0 crypto codec st (rTr crypto codec tr qy))[id]? = _
    rw [List.getElem?_eq_getElem hl,
      joinNodes_getElem pcall0 crypto codec st (rTr crypto codec tr qy) id hi, hn]
    rfl

theorem consecutive_next (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (h : ConsecutiveHonestN st.nodes) :
    ConsecutiveHonestN (nextState pcall0 crypto codec st tr qy).nodes := by
  obtain ⟨i, a, b, ha, hb⟩ := h
  obtain ⟨a', ha'⟩ := honest_post' pcall0 crypto codec st tr qy i a ha
  rw [← nodes_length' pcall0 crypto codec st tr qy] at hb
  obtain ⟨b', hb'⟩ := honest_post' pcall0 crypto codec st tr qy _ b hb
  exact ⟨i, a', b', ha', hb'⟩

theorem invarKept_of (hagree : PhaseAgree.PhasesAgree pcall0 codec)
    (hpa : PcertsKeptAbsent pcall0 params crypto codec)
    (hen : EntryKept pcall0 params crypto codec)
    (hpy : PayloadKept pcall0 params crypto codec)
    (hpck : PayCheckedKept pcall0 params crypto codec)
    (hhk : HeldKept pcall0 params crypto codec)
    (hsok : SendOkKept pcall0 params crypto codec)
    (hpok : PayloadOkKept pcall0 params crypto codec)
    (hcovK : CoversKept pcall0 params crypto codec) :
    RefAssemble.InvarKept pcall0 params crypto codec := by
  intro st tr q hP
  refine chainEdgeInvar_part pcall0 codec _ ?_ (hen st tr q hP) (hpy st tr q hP)
    (hpck st tr q hP)
    (hhk st tr q hP) (hsok st tr q hP) (hpok st tr q hP) hP.1.2.2.2.2.laws
    (clocksBehind_next pcall0 crypto codec st tr q hP.1)
    (deadlineMsent_next pcall0 crypto codec st tr q hP.1)
    (sendNoneByz_next pcall0 crypto codec st tr q hP.1)
    (lockSent_next pcall0 crypto codec st tr q hP.1)
    (pcertSend_next pcall0 crypto codec st tr q hP.1)
    (unenteredVStable_next pcall0 crypto codec st tr q hP.1)
    (unenteredCleanF_next pcall0 params crypto codec st tr q hP hP.1.2.2.2.2.unenteredClean)
    (consecutive_next pcall0 crypto codec st tr q hP.1.2.2.2.2.consecutive)
    (hcovK st tr q hP)
  cases hb : tr.base with
  | global g => exact part_global pcall0 params crypto codec hagree st tr q g hb hP
  | local_ d ctx l =>
    cases q with
    | none => exact part_local_none pcall0 params crypto codec hagree hpa st tr d ctx l hb hP
    | some q => exact part_local_some pcall0 params crypto codec hagree st tr q d ctx l hb hP

end KeptInvar

end ChainRestriction
