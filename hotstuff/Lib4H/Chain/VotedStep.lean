import Lib4H.Chain.VotedInvar
import Lib4H.Chain.SendStable

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace VotedStep

open EdgeStepAll VotedInvar

section Step

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)

theorem joinNodes_certsCheckedPre (hlive : LiveViews st)
    (hnc : NodeCertsChecked pcall0 codec st) (id : NodeID) (n : Node) (w : View)
    (hn : HonestNode st.nodes id n) :
    ((viewNode (joinNode pcall0 crypto codec st tr id n) w).pcommit = true →
      ∃ e c, st.extra w = some e ∧
        (viewNode (joinNode pcall0 crypto codec st tr id n) w).pcert = some c ∧
        (pcallAt pcall0 codec w).pcertx e.priv c.1 = some c.2) ∧
    ((viewNode (joinNode pcall0 crypto codec st tr id n) w).cvote = true →
      ∃ e c, st.extra w = some e ∧
        (viewNode (joinNode pcall0 crypto codec st tr id n) w).lock = some c ∧
        (pcallAt pcall0 codec w).pccertx e.priv c.1 = some c.2) := by
  obtain ⟨hxl, hvn⟩ := hlive w
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hxl
  have hid : id < st.nodes.length := (List.getElem?_eq_some_iff.mp hn).1
  have hget : st.nodes[id] = some n := by
    have h0 : st.nodes[id]? = some (some n) := hn
    rw [List.getElem?_eq_getElem hid] at h0; simpa using h0
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hvn id hid n hget)
  obtain ⟨x', e', hjn, -, hcase⟩ :=
    joinKey_step pcall0 crypto codec st tr id n w x e hn hx he
  have hv' : viewNode (joinNode pcall0 crypto codec st tr id n) w = x' := by
    simp [viewNode, hjn]
  have hv : viewNode n w = x := by simp [viewNode, hx]
  obtain ⟨hpc, hcv⟩ := hnc id n w hn
  rw [hv] at hpc hcv
  have hpc' : x.pcommit = true → ∃ c, x.pcert = some c ∧
      (pcallAt pcall0 codec w).pcertx e.priv c.1 = some c.2 := by
    intro h
    obtain ⟨e0, c, he0, h1, h2⟩ := hpc h
    rw [he] at he0; cases he0
    exact ⟨c, h1, h2⟩
  have hcv' : x.cvote = true → ∃ c, x.lock = some c ∧
      (pcallAt pcall0 codec w).pccertx e.priv c.1 = some c.2 := by
    intro h
    obtain ⟨e0, c, he0, h1, h2⟩ := hcv h
    rw [he] at he0; cases he0
    exact ⟨c, h1, h2⟩
  rw [hv']
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases hcase with ⟨rfl, -⟩ | ⟨sp, trk, hsp, hse, rfl, -⟩
    · obtain ⟨c, h1, h2⟩ := hpc' h
      exact ⟨e, c, he, h1, h2⟩
    · rcases ViewStep.nextNodeLocal_pcert_cases _ crypto _ sp trk with h1 | h1
      · rw [h1.1]; rw [h1.2, hsp] at h
        obtain ⟨c, h3, h4⟩ := hpc' h
        exact ⟨e, c, he, hsp ▸ h3, h4⟩
      · obtain ⟨-, c, hc, -, hck, -, hpre, -⟩ := h1
        refine ⟨e, c, he, hc, ?_⟩
        have hm := (ViewStep.stepPriv_monotonic _ sp trk).1 c.1
          (by rw [hpre]; rfl)
        rw [← hse, hm, hck]
  · rcases hcase with ⟨rfl, -⟩ | ⟨sp, trk, hsp, hse, rfl, -⟩
    · obtain ⟨c, h1, h2⟩ := hcv' h
      exact ⟨e, c, he, h1, h2⟩
    · rcases ViewStep.nextNodeLocal_lock_cases _ crypto _ sp trk with h1 | h1
      · rw [h1.1]; rw [h1.2, hsp] at h
        obtain ⟨c, h3, h4⟩ := hcv' h
        exact ⟨e, c, he, hsp ▸ h3, h4⟩
      · obtain ⟨-, c, hc, -, hck, -, hpre, -⟩ := h1
        refine ⟨e, c, he, hc, ?_⟩
        have hm := (ViewStep.stepPriv_monotonic _ sp trk).2.1 c.1
          (by rw [hpre]; rfl)
        rw [← hse, hm, hck]

theorem nodeCertsVoted_next (hlive : LiveViews st)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st) :
    NodeCertsVoted (st1 pcall0 crypto codec st tr) := by
  intro id n' w hn'
  obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st tr id n' hn'
  obtain ⟨hp, hc⟩ := joinNodes_certsCheckedPre pcall0 crypto codec st tr hlive
    hnc id n w hn
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e, c, he, h1, h2⟩ := hp h
    refine ⟨c, h1, ?_⟩
    have := (hvc w e he).1 c.1 (by rw [h2]; rfl)
    rw [h2] at this
    exact ChecksVotedStep.prepareSend_next pcall0 crypto codec st tr hlive w c.2 this
  · obtain ⟨e, c, he, h1, h2⟩ := hc h
    refine ⟨c, h1, ?_⟩
    have := (hvc w e he).2.1 c.1 (by rw [h2]; rfl)
    rw [h2] at this
    exact SendStable.precommitSendStable pcall0 crypto codec st tr hlive w c.2 this

def JustifyVoted' {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ id n u val pay prop c, HonestNode st.nodes id n →
    (viewNode n u).pvote = some (val, pay) →
    HotStuffBlock.decodeProposal pay = some prop →
    prop.highQC = some c →
    ∃ cv, privateCheckAny pcall0 codec (interpretPrivate st) c = some cv ∧
      AbstractHotStuffView.computePrepareSend (viewNodes st.nodes c.view) =
        some cv

theorem justifyVoted_of' {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h : JustifyVoted' pcall0 codec st) : JustifyVoted pcall0 codec st := by
  intro id n u val pay prop c cv hn hp hd hq hck
  obtain ⟨cv', h1, h2⟩ := h id n u val pay prop c hn hp hd hq
  rw [hck] at h1; cases h1; exact h2

def CheckAnyStable : Prop :=
  ∀ c v, privateCheckAny pcall0 codec (interpretPrivate st) c = some v →
    privateCheckAny pcall0 codec
      (interpretPrivate (st1 pcall0 crypto codec st tr)) c = some v

def PreVoteSound : Prop :=
  ∀ id n, HonestNode st.nodes id n → ∀ u,
    VoteSoundAt pcall0 codec st u
      (viewNode (joinNode pcall0 crypto codec st tr id n) u)

theorem justifyVoted'_next (hlive : LiveViews st)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st)
    (hstab : CheckAnyStable pcall0 crypto codec st tr)
    (hpre : PreVoteSound pcall0 crypto codec st tr) :
    JustifyVoted' pcall0 codec (st1 pcall0 crypto codec st tr) := by
  intro id n' u val pay prop c hn' hp hd hq
  obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st tr id n' hn'
  obtain ⟨prop', hd', -, -, hpar⟩ := hpre id n hn u val pay hp
  rw [hd] at hd'; cases hd'
  rw [hq] at hpar
  simp only [AbstractChain.parentOkAt, interpretPrivateCall] at hpar
  cases hck : privateCheckAny pcall0 codec (interpretPrivate st) c with
  | none => rw [hck] at hpar; cases hpar
  | some cv =>
    refine ⟨cv, hstab c cv hck, ?_⟩
    exact ChecksVotedStep.prepareSend_next pcall0 crypto codec st tr hlive
      c.view cv (checkedPrepare_of_views pcall0 codec st hvc hnc c cv hck)

theorem preVoteSound_of (hlive : LiveViews st)
    (hcl : ∀ id n, HonestNode st.nodes id n → NodeClauses pcall0 codec st n)
    (hdest : ∀ id n, HonestNode st.nodes id n →
      (∃ dest jctx l, tr.base = .local_ dest jctx l ∧ id = dest) →
      ∀ u, VoteSoundAt pcall0 codec st u
        (viewNode (joinNode pcall0 crypto codec st tr id n) u)) :
    PreVoteSound pcall0 crypto codec st tr := by
  intro id n hn
  by_cases hd : ∃ dest jctx l, tr.base = .local_ dest jctx l ∧ id = dest
  · exact hdest id n hn hd
  · rw [joinNode_stationary pcall0 crypto codec st tr hlive id n hn
      (fun dest jctx l hb hid => hd ⟨dest, jctx, l, hb, hid⟩)]
    exact (hcl id n hn).1

theorem justifyVoted'_of_checks (hv : VotesInvar pcall0 codec st)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st) : JustifyVoted' pcall0 codec st := by
  intro id n u val pay prop c hn hp hd hq
  obtain ⟨prop', hd', -, -, hpar⟩ := (hv id n hn).1 u val pay hp
  rw [hd] at hd'; cases hd'
  rw [hq] at hpar
  simp only [AbstractChain.parentOkAt, interpretPrivateCall] at hpar
  cases hck : privateCheckAny pcall0 codec (interpretPrivate st) c with
  | none => rw [hck] at hpar; cases hpar
  | some cv => exact ⟨cv, rfl, checkedPrepare_of_views pcall0 codec st hvc hnc c cv hck⟩

theorem voted_congr (st2 : State P) (he : st.extra = st2.extra)
    (hn : st.nodes = st2.nodes)
    (h : NodeCertsVoted st ∧ JustifyVoted' pcall0 codec st) :
    NodeCertsVoted st2 ∧ JustifyVoted' pcall0 codec st2 := by
  obtain ⟨s1, d1, t1, e1, n1⟩ := st
  obtain ⟨s2, d2, t2, e2, n2⟩ := st2
  simp only at he hn
  subst he hn
  exact h

theorem nodeClauses_dest' (st' : State P)
    (hcheck : ∀ c v, privateCheckAny pcall0 codec (interpretPrivate st) c =
      some v → privateCheckAny pcall0 codec (interpretPrivate st') c = some v)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (ctx : ChainAPI.Context) (dest : NodeID)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest (ChainImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) qy ctx) l)
    (n : Node) (hn : HonestNode st.nodes dest n)
    (hinv : CoreInvar pcall0 codec st)
    (hq : CheckAnyAgrees pcall0 codec qy st)
    (hS1 : AbstractChain.LockCovers (interpretNode n) ctx.toReads)
    (hS2 : AbstractChain.AcceptCovered (interpretNode n) ctx.toReads)
    (hS6 : AbstractChain.ProposeCovered (interpretPrivateCall pcall0 codec)
      (interpretExtra st) (interpretNode n) dest
      (EnumeratedNetwork.transitionEvent crypto tr.base) ctx.toReads
      (ctx.interrupt ()))
    (hcorr : CertEntersCorr pcall0 crypto codec st tr.base dest n
      (ChainEntersNext pcall0 codec st ctx.toReads n dest
        (EnumeratedNetwork.transitionEvent crypto tr.base))) :
    NodeClauses pcall0 codec st' (joinNode pcall0 crypto codec st tr dest n) := by
  obtain ⟨-, -, -, -, hcl⟩ := hinv
  have hold := hcl dest n hn
  set evt := EnumeratedNetwork.transitionEvent crypto tr.base with hevt
  set msgv := AbstractChain.msgViewOf (interpretPrivateCall pcall0 codec) evt
  set ent := ChainEntersNext pcall0 codec st ctx.toReads n dest evt
  have hk : ∀ w, (ChainImplementation.context codec evt qy ctx).kctx w =
      { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w } :=
    fun w => ProofStep.context_kctx codec evt qy ctx w
  have hmsgv : ChainImplementation.messageView codec evt = msgv :=
    messageView_msgViewOf pcall0 codec evt
  have hS6' : ∀ u b qc e, ctx.interrupt () = .propose u b qc e →
      u ≤ ctx.curView () ∨ msgv = some u ∨
      ∃ v, u = v + 1 ∧ msgv = some v ∧ ent v :=
    ProofStep.proposeCovered_form _ _ _ dest evt ctx.toReads _ msgv rfl hS6
  have hleft : ViewLeftOk tr.base ctx.toReads := by
    intro d j l' hb' w
    rw [hb] at hb'
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
    obtain ⟨-, rfl, -⟩ := hb'
    exact context_viewLeftOk codec evt qy ctx w
  have hcnew := hcnew_of_join pcall0 crypto codec st tr dest n hn ctx.toReads
    ent hleft hcorr
  have hdec' := ProofStep.joinNode_proofDecodes_chain pcall0 crypto codec st tr
    dest n hn qy (fun d j l' hb' => by
      rw [hb] at hb'
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
      obtain ⟨-, rfl, -⟩ := hb'
      exact ⟨ctx, hk⟩) hold.2.2.2.2.1
  have hpnew := joinNode_hpnewFull pcall0 crypto codec st tr dest n hn qy ctx
    dest _ l hb hk msgv ent hmsgv hS6'
  exact edgeStep_node pcall0 codec st _ n _ ctx.toReads qy msgv ent hold hS1 hS2
    hq hcheck (joinNodes_cvoteLocked pcall0 crypto codec st tr dest n)
    (joinNodes_votedHeld pcall0 crypto codec st tr dest n)
    (fun h => VoterEntered.joinNodes_voterEntered pcall0 crypto codec st tr dest n h hdec')
    hdec' hcnew hpnew

theorem coreInvar_join' (hinv : CoreInvar pcall0 codec st)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hstab : CheckAnyStable pcall0 crypto codec st tr)
    (hdest : ∀ id n, HonestNode st.nodes id n →
      (∃ dest jctx l, tr.base = .local_ dest jctx l ∧ id = dest) →
      NodeClauses pcall0 codec (st1 pcall0 crypto codec st tr)
        (joinNode pcall0 crypto codec st tr id n) ∧
      ∀ u, VoteSoundAt pcall0 codec st u
        (viewNode (joinNode pcall0 crypto codec st tr id n) u)) :
    CoreInvar pcall0 codec (st1 pcall0 crypto codec st tr) ∧
      NodeCertsVoted (st1 pcall0 crypto codec st tr) ∧
      JustifyVoted' pcall0 codec (st1 pcall0 crypto codec st tr) := by
  obtain ⟨-, -, hnc, hlive, hcl⟩ := hinv
  have hnc' := joinNodes_certsChecked pcall0 crypto codec st tr hlive hnc
  have hlive' := joinStep_liveViews pcall0 crypto codec st tr hlive
  have hcl' : ∀ id n', HonestNode (st1 pcall0 crypto codec st tr).nodes id n' →
      NodeClauses pcall0 codec (st1 pcall0 crypto codec st tr) n' := by
    intro id n' hn'
    obtain ⟨n, hn, rfl⟩ :=
      joinNodes_honest_pre pcall0 crypto codec st tr id n' hn'
    by_cases hd : ∃ dest jctx l, tr.base = .local_ dest jctx l ∧ id = dest
    · exact (hdest id n hn hd).1
    · rw [joinNode_stationary pcall0 crypto codec st tr hlive id n hn
        (fun dest jctx l hb hid => hd ⟨dest, jctx, l, hb, hid⟩)]
      exact nodeClauses_stationary pcall0 codec st _ n hstab (hcl id n hn)
  have hpre := preVoteSound_of pcall0 crypto codec st tr hlive hcl
    (fun id n hn hd => (hdest id n hn hd).2)
  have hncv := nodeCertsVoted_next pcall0 crypto codec st tr hlive hvc hnc
  have hjv := justifyVoted'_next pcall0 crypto codec st tr hlive hvc hnc hstab hpre
  have hv' : VotesInvar pcall0 codec (st1 pcall0 crypto codec st tr) :=
    fun id n hn => ⟨(hcl' id n hn).1, (hcl' id n hn).2.1⟩
  exact ⟨⟨⟨chainInvar_of_voted pcall0 codec _ hv' hncv
      (justifyVoted_of' pcall0 codec _ hjv), fun id n hn =>
      ⟨(hcl' id n hn).1, (hcl' id n hn).2.1, (hcl' id n hn).2.2.1⟩⟩,
    hv', hnc', hlive', hcl'⟩, hncv, hjv⟩

end Step

theorem coreInvar_next'' {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (tickOk : State P → Prop) (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (ctx0 : JoinProgram.MapContext View HotStuffViewAPI.Context) (qy : Query)
    (pb : EnumeratedNetwork.Transition ChainAPI.Context Nonce)
    (htr : tr.base = ProofBuilder.restrictTransition ChainImplementation.context
      crypto codec ctx0 (some qy) pb)
    (stA : AbstractChain.State (Private P))
    (hAn : stA.nodes = st.nodes.map (Option.map interpretNode))
    (hAe : stA.extra = interpretExtra st)
    (trA : AbstractChain.Transition (Private P) Nonce) (htrA : trA.base = pb)
    (hctx : AbstractChain.ContextStep crypto (interpretPrivateCall pcall0 codec)
      stA trA)
    (id0 : NodeID)
    (hqv : ChildQueryValid pcall0 crypto codec st id0
      (EnumeratedNetwork.transitionEvent crypto pb) qy)
    (hid0 : ∀ dest ctx l, pb = .local_ dest ctx l → id0 = dest)
    (hinv : CoreInvar pcall0 codec st) (hpv : ViewParams st)
    (hstab : CheckAnyStable pcall0 crypto codec st tr) :
    let st' := ProofBuilder.next tickOk
      (ProofBuilder.treeOverNatVertexExtra
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0)
      (ProofBuilder.treeOverNatVertexNode
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0) st tr
    CoreInvar pcall0 codec st' ∧ NodeCertsVoted st' ∧
      JustifyVoted' pcall0 codec st' := by
  intro st'
  obtain ⟨-, hv, hnc, hlive, hcl⟩ := id hinv
  have hvc := viewChecksVoted hqv hlive
  have hq : CheckAnyAgrees pcall0 codec qy st := fun c v h => by
    rw [checkAny_agrees hqv c] at h; exact h
  have hev : EnumeratedNetwork.transitionEvent crypto tr.base =
      EnumeratedNetwork.transitionEvent crypto pb := by
    rw [htr]; exact restrict_event _ crypto codec ctx0 (some qy) pb
  rcases joinNext_cases pcall0 crypto codec tickOk st _ tr rfl with
    hs | ⟨hext, hnodes⟩
  · show CoreInvar pcall0 codec st' ∧ NodeCertsVoted st' ∧
      JustifyVoted' pcall0 codec st'
    rw [show st' = st from hs]
    exact ⟨hinv, nodeCertsVoted_of_checks pcall0 codec st hvc hnc,
      justifyVoted'_of_checks pcall0 codec st hv hvc hnc⟩
  have hnodes' : st'.nodes = joinNodes pcall0 crypto codec st tr := by
    cases hpb : pb with
    | global g =>
      rw [hpb] at htr
      rcases hnodes with hn | hn
      · rw [hn]
        exact (joinNodes_global pcall0 crypto codec st tr hlive g htr).symm
      · exact hn
    | local_ d c l =>
      rw [hpb] at htr
      show (ProofBuilder.next _ _ _ st tr).nodes = _
      unfold ProofBuilder.next
      rw [htr]
      simp only [ProofBuilder.restrictTransition, reduceCtorEq, false_and,
        ite_false]
  have hmain : CoreInvar pcall0 codec (st1 pcall0 crypto codec st tr) ∧
      NodeCertsVoted (st1 pcall0 crypto codec st tr) ∧
      JustifyVoted' pcall0 codec (st1 pcall0 crypto codec st tr) := by
    apply coreInvar_join' pcall0 crypto codec st tr hinv hvc hstab
    rintro i n hn ⟨d, j, l, hb, hid⟩
    subst d
    cases hpb : pb with
    | global g => rw [hpb] at htr; rw [htr] at hb; cases hb
    | local_ dest ctx l0 =>
      have htr' : tr.base = .local_ dest (ChainImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto pb) qy ctx) l0 := by
        rw [htr, hpb]; rfl
      rw [htr'] at hb
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hb
      obtain ⟨hd, -, -⟩ := hb
      subst dest
      have hbase : tr.base = .local_ i (ChainImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) qy ctx) l0 := by
        rw [hev]; exact htr'
      have hnA : HonestNode stA.nodes i (interpretNode n) := by
        rw [hAn]
        show (st.nodes.map (Option.map interpretNode))[i]? = some (some _)
        rw [List.getElem?_map]
        have hn' : st.nodes[i]? = some (some n) := hn
        rw [hn']; rfl
      have hc := hctx
      unfold AbstractChain.ContextStep at hc
      rw [htrA, hpb] at hc
      obtain ⟨hS1, hS2, -, -, -, hS6, -⟩ := hc _ hnA
      rw [hAe, ← hpb, ← hev] at hS6
      have hqv' : ChildQueryValid pcall0 crypto codec st i
          (EnumeratedNetwork.transitionEvent crypto tr.base) qy := by
        rw [hev, ← hid0 i ctx l0 hpb]; exact hqv
      have hcorr := certEntersCorr_chain (n := n) tr.base ctx hqv' hlive hpv hv
        hnc (fun i m hm => (hcl i m hm).2.2.2.2.1) hn (fun d' j' l' hb' => by
          rw [hbase] at hb'
          simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
          exact hb'.2.1.symm)
      exact ⟨nodeClauses_dest' pcall0 crypto codec st tr _ hstab qy ctx i l0
          hbase n hn hinv hq hS1 hS2 hS6 hcorr,
        (nodeClauses_dest' pcall0 crypto codec st tr st (fun _ _ h => h) qy ctx
          i l0 hbase n hn hinv hq hS1 hS2 hS6 hcorr).1⟩
  obtain ⟨h1, h2⟩ := voted_congr pcall0 codec (st1 pcall0 crypto codec st tr) st'
    hext.symm hnodes'.symm hmain.2
  exact ⟨coreInvar_congr pcall0 codec (st1 pcall0 crypto codec st tr) st'
    hext.symm hnodes'.symm hmain.1, h1, h2⟩

end VotedStep

end ChainRestriction
