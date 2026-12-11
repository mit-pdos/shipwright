import Lib4H.Chain.KeptInvar
import Lib4H.Chain.InvarCtx

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace KeptCtx

open RefAssemble
open KeptInvar

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))

def Four (st : State P) : Prop :=
  RefContext.EntryChecked pcall0 codec st ∧ InvarCtx.HeldOk pcall0 codec st ∧
    InvarCtx.PayloadOk pcall0 codec st ∧ InvarCtx.SendOk pcall0 codec st

theorem four_congr (st1 st2 : State P)
    (he : st1.extra = st2.extra) (hn : st1.nodes = st2.nodes)
    (h : Four pcall0 codec st1) : Four pcall0 codec st2 := by
  obtain ⟨s1, d1, t1, e1, n1⟩ := st1
  obtain ⟨s2, d2, t2, e2, n2⟩ := st2
  simp only at he hn
  subst he hn
  exact h

theorem four_pre (st : State P) (hI : ChainEdgeInvar pcall0 codec st) :
    Four pcall0 codec st :=
  ⟨hI.2.2.2.2.entry, hI.2.2.2.2.held, hI.2.2.2.2.payloadOk, hI.2.2.2.2.sendOk⟩

theorem honest_interpret {st : State P} {id : NodeID} {n : Node}
    (h : HonestNode st.nodes id n) :
    HonestNode (st.nodes.map (Option.map interpretNode)) id (interpretNode n) := by
  unfold HonestNode at h ⊢
  rw [List.getElem?_map, h]; rfl

theorem four_st1 (hrefl : InvarCtx.VcertxRefl pcall0 codec)
    (hagree : PhaseAgree.PhasesAgree pcall0 codec) (st : State P)
    (rt : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (hg : InvarCtx.StepCtxGood pcall0 codec st rt)
    (h : Four pcall0 codec st) :
    Four pcall0 codec (EdgeStepAll.st1 pcall0 crypto codec st rt) := by
  have hstab : InvarCtx.AnyStable pcall0 codec (interpretPrivate st)
      (InvarCtx.postPriv pcall0 crypto codec st rt (joinNodes pcall0 crypto codec st rt)) :=
    checkStable pcall0 crypto codec hagree st rt
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨InvarCtx.entryChecked_step pcall0 crypto codec st rt hrefl hstab hg h1,
    InvarCtx.heldOk_step pcall0 crypto codec st rt hrefl hstab hg h2,
    InvarCtx.payloadOk_step pcall0 crypto codec st rt hstab hg h3,
    InvarCtx.sendOk_step pcall0 crypto codec st rt hrefl _ hstab hg h4⟩

theorem joinExtra_send_absent (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    {d : NodeID} {c : JoinProgram.MapContext View HotStuffViewAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce} (hb : tr.base = .local_ d c l)
    (hnd : ∀ n, st.nodes[d]? ≠ some (some n))
    (w : View) (e e' : AbstractHotStuffView.ExtraState P)
    (he : st.extra w = some e)
    (he' : joinExtra pcall0 crypto codec st tr w = some e')
    (val : ViewValue) (pay : ViewProof)
    (hs : e'.send = some (val, some pay)) :
    e.send = some (val, some pay) := by
  have hm : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hm, dite_true,
    Option.some.injEq] at he'
  subst he'
  have hge : Dafny.IMap.get st.extra w hm = e := by simp [Dafny.IMap.get, he]
  unfold ProofBuilder.treeOverNatVertexExtraKey at hs
  simp only [hge] at hs
  split at hs
  · exact hs
  · rcases InvarCtx.nextBase_send (pcallAt pcall0 codec w) crypto
        (JoinProgram.codecAt codec w) _ _ val pay hs with
      hs | ⟨dest, ctx, l, x, oc, hb', hx, hi⟩
    · exact hs
    · exfalso
      obtain ⟨hd, hsx⟩ := nodesOverNat_present st.nodes w dest x hx
      simp only [JoinNetwork.transitionAt] at hb'
      obtain ⟨c0, l0, hw⟩ := ProofStep.baseTransitionAt_dest codec _ w dest ctx
        l hb'
      obtain ⟨c1, l1, htb⟩ := ProofStep.wrap_dest crypto codec _ st tr.base
        dest c0 l0 hw
      rw [hb] at htb
      cases htb
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsx
      exact hnd n (by rw [List.getElem?_eq_getElem hd, hn])

theorem four_absent (hrefl : InvarCtx.VcertxRefl pcall0 codec)
    (hagree : PhaseAgree.PhasesAgree pcall0 codec) (st : State P)
    (rt : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    {d : NodeID} {c : JoinProgram.MapContext View HotStuffViewAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce} (hb : rt.base = .local_ d c l)
    (hnd : ∀ n, st.nodes[d]? ≠ some (some n))
    (hjn : joinNodes pcall0 crypto codec st rt = st.nodes)
    (h : Four pcall0 codec st) :
    Four pcall0 codec (EdgeStepAll.st1 pcall0 crypto codec st rt) := by
  have hstab : InvarCtx.AnyStable pcall0 codec (interpretPrivate st)
      (InvarCtx.postPriv pcall0 crypto codec st rt (joinNodes pcall0 crypto codec st rt)) :=
    checkStable pcall0 crypto codec hagree st rt
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hon : ∀ id n, HonestNode (EdgeStepAll.st1 pcall0 crypto codec st rt).nodes id n →
      HonestNode st.nodes id n := by
    intro id n hn
    have : (EdgeStepAll.st1 pcall0 crypto codec st rt).nodes = st.nodes := hjn
    rw [this] at hn; exact hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id n w hn hs
    exact InvarCtx.checkEntry_stable pcall0 crypto codec st rt _ hrefl hstab w _
      (h1 id n w (hon id n hn) hs)
  · intro id n w hn hs
    obtain ⟨rq, hk⟩ := h2 id n w (hon id n hn) hs
    exact ⟨rq, InvarCtx.proposalOk_stable pcall0 crypto codec st rt _ hrefl hstab w _ rq hk⟩
  · intro id n w q hn hq
    exact hstab _ _ (h3 id n w q (hon id n hn) hq)
  · intro w e' val pay he' hs
    have he'' : joinExtra pcall0 crypto codec st rt w = some e' := he'
    have hm : Dafny.IMap.Mem st.extra w := by
      simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra] at he''
      split at he''
      · assumption
      · cases he''
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hm
    obtain ⟨p, rq, hd, hok, hv⟩ := h4 w e val pay he
      (joinExtra_send_absent pcall0 crypto codec st rt hb hnd w e e' he he'' val pay hs)
    exact ⟨p, rq, hd,
      InvarCtx.proposalOk_stable pcall0 crypto codec st rt _ hrefl hstab w _ rq hok, hv⟩

theorem four_kept (hrefl : InvarCtx.VcertxRefl pcall0 codec)
    (hagree : PhaseAgree.PhasesAgree pcall0 codec)
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hP : StepPremise pcall0 params crypto codec st tr qy) :
    Four pcall0 codec (nextState pcall0 crypto codec st tr qy) := by
  have hI := hP.1
  cases hb : tr.base with
  | local_ d ctx l =>
    rw [Bridge.nextState_local pcall0 crypto codec st qy hb]
    cases qy with
    | none =>
      obtain ⟨-, hQ, -⟩ := hP
      have habs : ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome = true) := by
        intro h
        have := hQ.1
        rw [hb] at this
        simpa using this.mp h
      have hnd : ∀ n, st.nodes[d]? ≠ some (some n) := by
        intro n hn
        obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hn
        exact habs ⟨hlt, by rw [getElem!_pos st.nodes d hlt, heq]; rfl⟩
      have hb' := Bridge.rTr_base_local_none (M := M) (P := P) crypto codec hb
      have hjn := KeptExtra.joinNodes_absent pcall0 crypto codec st
        (rTr crypto codec tr none) hI.2.2.2.1 hb' hnd
      exact four_absent pcall0 crypto codec hrefl hagree st _ hb' hnd hjn
        (four_pre pcall0 codec st hI)
    | some q =>
      obtain ⟨-, hQ, hA⟩ := hP
      have hqv : ChildQueryValid pcall0 crypto codec st d
          (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
        have := hQ.2 q rfl
        rw [hb] at this ⊢
        exact this
      refine four_st1 pcall0 crypto codec hrefl hagree st _ ?_
        (four_pre pcall0 codec st hI)
      refine InvarCtx.stepCtxGood_of pcall0 crypto codec st _ hqv
        (viewChangeLocalized_of hqv hI.2.2.2.2.params) ?_
      intro dest jctx l' hb'
      rw [Bridge.rTr_base_local crypto codec q hb] at hb'
      cases hb'
      have hpres : d < st.nodes.length ∧ st.nodes[d]!.isSome = true := by
        have := hQ.1
        rw [hb] at this
        simpa using this
      obtain ⟨hd, hsome⟩ := hpres
      rw [getElem!_pos st.nodes d hd] at hsome
      obtain ⟨dn, hdn⟩ := Option.isSome_iff_exists.mp hsome
      have hhon : HonestNode st.nodes d dn := by simp [HonestNode, hd, hdn]
      simp only [aCond, ProofBuilder.ContextStepAt, AbstractChain.contextStep,
        AbstractChain.ContextStep, hb] at hA
      have hN : (ProofBuilder.semiInterpretStateExtra codec
          (refinement pcall0 params crypto).refst
          (refinement pcall0 params crypto).refn st).nodes =
          st.nodes.map (Option.map interpretNode) :=
        istate_nodes codec st
      rw [hN] at hA
      obtain ⟨-, -, -, hS4, hS5, -, -⟩ := hA (interpretNode dn) (honest_interpret hhon)
      exact ⟨ctx, fun w => ProofStep.context_kctx codec _ q ctx w, hS4, hS5⟩
  | global g =>
    have hqn : qy = none := by
      have := hP.2.1.1
      rw [hb] at this
      cases qy <;> simp_all
    subst hqn
    by_cases hmove : g ≠ .noop ∧
        (g = .tick → (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st)
    · have hrb := Bridge.rTr_base_global (M := M) (P := P) crypto codec none hb
      have hjn := EdgeStepAll.joinNodes_global pcall0 crypto codec st
        (rTr crypto codec tr none) hI.2.2.2.1 g hrb
      have hext := Bridge.nextState_extra_global pcall0 crypto codec st none hb
        hmove.1 hmove.2
      have hnod := Bridge.nextState_nodes_global pcall0 crypto codec st none hb
      apply four_congr pcall0 codec
        (EdgeStepAll.st1 pcall0 crypto codec st (rTr crypto codec tr none)) _ hext.symm
        (by rw [hnod]; exact hjn)
      refine four_st1 pcall0 crypto codec hrefl hagree st _ ?_
        (four_pre pcall0 codec st hI)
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
      exact four_pre pcall0 codec st hI

def NewAnswersChecked (st st' : State P) : Prop :=
  ∀ w e e', st.extra w = some e → st'.extra w = some e' → ∀ p c,
    ((pcallAt pcall0 codec w).vcertx e.priv
      (routedAt pcall0 codec (interpretPrivate st)) p).isSome = false →
    (pcallAt pcall0 codec w).vcertx e'.priv
      (routedAt pcall0 codec (interpretPrivate st')) p = some (some c) →
    (privateCheckAny pcall0 codec (interpretPrivate st') c).isSome = true

theorem payChecked_step (hrefl : InvarCtx.VcertxRefl pcall0 codec)
    (hagree : PhaseAgree.PhasesAgree pcall0 codec) (st st' : State P)
    (rt : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (hext : st'.extra = joinExtra pcall0 crypto codec st rt)
    (hpc : RefExtraFull.VcertxPayloadChecked pcall0 codec st)
    (hnew : NewAnswersChecked pcall0 codec st st') :
    RefExtraFull.VcertxPayloadChecked pcall0 codec st' := by
  intro w e' he' p c hv
  have he'' : joinExtra pcall0 crypto codec st rt w = some e' := by rw [← hext]; exact he'
  have hm : Dafny.IMap.Mem st.extra w := by
    have h2 := he''
    simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra] at h2
    split at h2
    · assumption
    · cases h2
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hm
  have hstab : ∀ c v, privateCheckAny pcall0 codec (interpretPrivate st) c = some v →
      privateCheckAny pcall0 codec (interpretPrivate st') c = some v :=
    fun c v h => PhaseAgree.checkAny_stable' pcall0 crypto codec st st' rt hext hagree c v h
  by_cases hs : ((pcallAt pcall0 codec w).vcertx e.priv
      (routedAt pcall0 codec (interpretPrivate st)) p).isSome = true
  · have hmono : AbstractHotStuffView.CheckEarlierPrepareCertificateMonotonic
        (routedAt pcall0 codec (interpretPrivate st))
        (routedAt pcall0 codec (interpretPrivate st')) := by
      intro c hc
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
      rw [hv]; exact hstab c v hv
    have heq : (pcallAt pcall0 codec w).vcertx e.priv
        (routedAt pcall0 codec (interpretPrivate st)) p =
        (pcallAt pcall0 codec w).vcertx e'.priv
        (routedAt pcall0 codec (interpretPrivate st')) p := by
      rcases joinExtra_priv pcall0 crypto codec st rt w e e' he he'' with hp | hp
      · rw [hp]; exact hrefl w e.priv _ _ p ⟨hmono, hs⟩
      · obtain ⟨-, -, -, h4⟩ := hp
        exact h4 _ _ p ⟨hmono, hs⟩
    rw [← heq] at hv
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp (hpc w e he p c hv)
    rw [hstab c v hv']; rfl
  · exact hnew w e e' he he' p c (by simpa using hs) hv

def PayNewKept : Prop :=
  ∀ st tr q, StepPremise pcall0 params crypto codec st tr q →
    NewAnswersChecked pcall0 codec st (nextState pcall0 crypto codec st tr q)

theorem payCheckedKept_of (hrefl : InvarCtx.VcertxRefl pcall0 codec)
    (hagree : PhaseAgree.PhasesAgree pcall0 codec)
    (hnew : PayNewKept pcall0 params crypto codec) :
    PayCheckedKept pcall0 params crypto codec := by
  intro st tr qy hP
  have hpc : RefExtraFull.VcertxPayloadChecked pcall0 codec st := hP.1.2.2.2.2.payChecked
  have hn := hnew st tr qy hP
  cases hb : tr.base with
  | local_ d ctx l =>
    rw [Bridge.nextState_local pcall0 crypto codec st qy hb] at hn ⊢
    exact payChecked_step pcall0 crypto codec hrefl hagree st _ _ rfl hpc hn
  | global g =>
    by_cases hmove : g ≠ .noop ∧
        (g = .tick → (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st)
    · exact payChecked_step pcall0 crypto codec hrefl hagree st _ _
        (Bridge.nextState_extra_global pcall0 crypto codec st qy hb hmove.1 hmove.2) hpc hn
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
      rw [hst]; exact hpc

def VcertxAnswersEarlier : Prop :=
  ∀ w priv (earlier : ValueCertificate → Option ViewValue) p c,
    (pcallAt pcall0 codec w).vcertx priv earlier p = some (some c) →
      (earlier c).isSome = true

theorem payNewKept_of_laws (hans : VcertxAnswersEarlier pcall0 codec) :
    PayNewKept pcall0 params crypto codec :=
  fun _ _ _ _ w _ e' _ _ p c _ hv => hans w e'.priv _ p c hv

section Targets

variable (hrefl : InvarCtx.VcertxRefl pcall0 codec)
    (hagree : PhaseAgree.PhasesAgree pcall0 codec)
include hrefl hagree

theorem heldKept_of : HeldKept pcall0 params crypto codec := fun st tr q hP =>
  (four_kept pcall0 params crypto codec hrefl hagree st tr q hP).2.1

theorem sendOkKept_of : SendOkKept pcall0 params crypto codec := fun st tr q hP =>
  (four_kept pcall0 params crypto codec hrefl hagree st tr q hP).2.2.2

theorem payloadOkKept_of : PayloadOkKept pcall0 params crypto codec := fun st tr q hP =>
  (four_kept pcall0 params crypto codec hrefl hagree st tr q hP).2.2.1

theorem payloadKept_of : PayloadKept pcall0 params crypto codec := fun st tr q hP =>
  InvarCtx.payloadChecked_of pcall0 codec _
    (four_kept pcall0 params crypto codec hrefl hagree st tr q hP).2.2.1

theorem entryKept_of : EntryKept pcall0 params crypto codec := fun st tr q hP =>
  (four_kept pcall0 params crypto codec hrefl hagree st tr q hP).1

end Targets

end KeptCtx

end ChainRestriction
