import Lib4H.Chain.EdgeStepFull
import Lib4H.Chain.ProofStep
import Lib4H.Chain.CommitVoteStep
import Lib4H.Chain.RefQueryFull

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace EdgeStepAll

theorem restrict_event {M Context Context0 NN Query : Type}
    (fn : ProgramQuery.TransparentContext M Query Context Context0)
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : Context)
    (qy : Option Query) (b : EnumeratedNetwork.Transition Context0 NN) :
    EnumeratedNetwork.transitionEvent crypto
        (ProofBuilder.restrictTransition fn crypto codec ctx0 qy b) =
      EnumeratedNetwork.transitionEvent crypto b := by
  cases b with
  | global g => rfl
  | local_ d c l => cases l <;> rfl

theorem messageView_msgViewOf {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (evt : Event) :
    ChainImplementation.messageView codec evt =
      AbstractChain.msgViewOf (interpretPrivateCall pcall0 codec) evt := by
  cases evt <;> simp [ChainImplementation.messageView, AbstractChain.msgViewOf,
    interpretPrivateCall]

theorem live_record {P : Type} {st : State P} (hlive : LiveViews st)
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n) (w : View) :
    (n w).isSome = true := by
  obtain ⟨hlt, -⟩ := ProofStep.honest_present st.nodes id n hn
  have hn' : st.nodes[id]? = some (some n) := hn
  rw [List.getElem?_eq_getElem hlt] at hn'
  exact (hlive w).2 id hlt n (by simpa using hn')

section Join

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)

theorem joinNode_stationary (hlive : LiveViews st) (id : NodeID) (n : Node)
    (hn : HonestNode st.nodes id n)
    (hnd : ∀ dest jctx l, tr.base = .local_ dest jctx l → id ≠ dest) :
    joinNode pcall0 crypto codec st tr id n = n := by
  funext w
  have hnw := live_record hlive hn w
  have hm : Dafny.IMap.Mem st.extra w ∧ Dafny.IMap.Mem n w := ⟨(hlive w).1, hnw⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hnw
  have hgx : Dafny.IMap.get n w hm.2 = x := by simp [Dafny.IMap.get, hx]
  simp only [joinNode, ProofBuilder.treeOverNatVertexNode, hm, and_self,
    dite_true]
  rw [hx]
  congr 1
  unfold ProofBuilder.treeOverNatVertexNodeKey
  simp only [hgx]
  split
  · rfl
  · simp only [AbstractHotStuffView.spec, ProofBuilder.Vertex.build,
      AbstractHotStuffView.nextNode]
    split
    · rename_i dest c l hb
      split_ifs with hid
      · exfalso
        simp only [JoinNetwork.transitionAt] at hb
        obtain ⟨c0, l0, hw⟩ := ProofStep.baseTransitionAt_dest codec _ w dest c l hb
        obtain ⟨c1, l1, htb⟩ := ProofStep.wrap_dest crypto codec _ st tr.base dest
          c0 l0 hw
        exact hnd dest c1 l1 htb hid.1
      · rfl
    · rfl

theorem joinNodes_global (hlive : LiveViews st) (g : EnumeratedNetwork.GlobalTransition)
    (hb : tr.base = .global g) :
    joinNodes pcall0 crypto codec st tr = st.nodes := by
  apply List.ext_getElem
  · exact joinNodes_length pcall0 crypto codec st tr
  · intro i h1 h2
    rw [joinNodes_getElem pcall0 crypto codec st tr i h2]
    cases hi : st.nodes[i] with
    | none => rfl
    | some n =>
      simp only [Option.map_some]
      have hn : HonestNode st.nodes i n := by
        show st.nodes[i]? = some (some n)
        rw [List.getElem?_eq_getElem h2, hi]
      congr 1
      exact joinNode_stationary pcall0 crypto codec st tr hlive i n hn
        (fun d j l h => by rw [hb] at h; cases h)

end Join

theorem nodeClauses_stationary {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st st' : State P) (n : Node)
    (hcheck : ∀ c v, privateCheckAny pcall0 codec (interpretPrivate st) c =
      some v → privateCheckAny pcall0 codec (interpretPrivate st') c = some v)
    (h : NodeClauses pcall0 codec st n) : NodeClauses pcall0 codec st' n := by
  obtain ⟨hs, ha, hc, hh, hd⟩ := h
  exact ⟨fun u => voteSoundAt_mono pcall0 codec st st' hcheck u _ (hs u),
    ha, hc, hh, hd⟩

theorem joinNode_hpnewFull {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (ctx : ChainAPI.Context) (dest : NodeID)
    (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest jctx l)
    (hk : ∀ w, jctx.kctx w =
      { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w })
    (msgv : Option View) (entersNext : View → Prop)
    (hmsgv : ChainImplementation.messageView codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) = msgv)
    (hS6 : ∀ u b qc e, ctx.interrupt () = .propose u b qc e →
      u ≤ ctx.curView () ∨ msgv = some u ∨
      ∃ v, u = v + 1 ∧ msgv = some v ∧ entersNext v) :
    ∀ u val pay, (viewNode (joinNode pcall0 crypto codec st tr id n) u).pvote =
        some (val, pay) →
      (viewNode n u).pvote = some (val, pay) ∨
      (((ChainImplementation.unsealProposal ctx.toReads qy u pay).get ()).isSome
          = true ∧
        val = ((ChainImplementation.unsealProposal ctx.toReads qy u pay).get
          ()).get!.1 ∧
        (ChainImplementation.viewReads ctx.toReads qy u).mayVote pay = true ∧
        ((viewNode n u).vproof.isSome = true ∨ msgv = some u ∨
          u ≤ ctx.toReads.curView () ∨
          ∃ v, u = v + 1 ∧ msgv = some v ∧ entersNext v)) := by
  intro u val pay hp
  rcases ProofStep.joinNode_hpnew pcall0 crypto codec st tr id n hn qy ctx dest
      jctx l hb hk msgv entersNext hmsgv hS6 u val pay hp with h | ⟨hmay, hw⟩
  · exact Or.inl h
  have hvn : ∀ (x' : AbstractHotStuffView.Node),
      joinNode pcall0 crypto codec st tr id n u = some x' →
      viewNode (joinNode pcall0 crypto codec st tr id n) u = x' :=
    fun x' hx' => by simp [viewNode, hx']
  cases hx' : joinNode pcall0 crypto codec st tr id n u with
  | none =>
    simp only [viewNode, hx', Option.getD_none] at hp
    simp [AbstractHotStuffView.initNode] at hp
  | some x' =>
    rw [hvn x' hx'] at hp
    obtain ⟨x, e, hx, -, hc⟩ :=
      ProofStep.joinNode_cases_at pcall0 crypto codec st tr id n hn u x' hx'
    have hvx : viewNode n u = x := by simp [viewNode, hx]
    rcases hc with hc | ⟨sp, hsp, -, hc⟩
    · subst hc; left; rw [hvx]; exact hp
    · rcases ViewStep.nextNodeLocal_pvote_cases _ crypto _ sp
          (JoinNetwork.transitionAt codec tr u) with h1 | h1
      · left; rw [hvx, ← hsp, ← h1, ← hc]; exact hp
      · obtain ⟨-, val', pay', hp', -, d, c, l', htb, hun, hval, -, -⟩ := h1
        rw [hc, hp'] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        simp only [JoinNetwork.transitionAt, hb] at htb
        have hc' := ProofStep.baseTransitionAt_ctx codec dest jctx l u d c l' htb
        rw [hc', hk u] at hun hval
        exact Or.inr ⟨hun, hval, hmay, hw⟩

def CoreInvar {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  EdgeInvar pcall0 codec st ∧ VotesInvar pcall0 codec st ∧
  NodeCertsChecked pcall0 codec st ∧ LiveViews st ∧
  ∀ id n, HonestNode st.nodes id n → NodeClauses pcall0 codec st n

theorem coreInvar_congr {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st1 st2 : State P)
    (he : st1.extra = st2.extra) (hn : st1.nodes = st2.nodes)
    (h : CoreInvar pcall0 codec st1) : CoreInvar pcall0 codec st2 := by
  obtain ⟨s1, d1, t1, e1, n1⟩ := st1
  obtain ⟨s2, d2, t2, e2, n2⟩ := st2
  simp only at he hn
  subst he hn
  exact h

theorem viewChecksVoted_congr {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st1 st2 : State P)
    (he : st1.extra = st2.extra) (hn : st1.nodes = st2.nodes)
    (h : ViewChecksVoted pcall0 codec st1) : ViewChecksVoted pcall0 codec st2 := by
  obtain ⟨s1, d1, t1, e1, n1⟩ := st1
  obtain ⟨s2, d2, t2, e2, n2⟩ := st2
  simp only at he hn
  subst he hn
  exact h

section Assembly

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)

noncomputable abbrev st1 : State P :=
  { st with extra := joinExtra pcall0 crypto codec st tr,
            nodes := joinNodes pcall0 crypto codec st tr }

theorem coreInvar_join (hinv : CoreInvar pcall0 codec st)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hvc' : ViewChecksVoted pcall0 codec (st1 pcall0 crypto codec st tr))
    (hdest : ∀ id n, HonestNode st.nodes id n →
      (∃ dest jctx l, tr.base = .local_ dest jctx l ∧ id = dest) →
      NodeClauses pcall0 codec (st1 pcall0 crypto codec st tr)
        (joinNode pcall0 crypto codec st tr id n)) :
    CoreInvar pcall0 codec (st1 pcall0 crypto codec st tr) := by
  obtain ⟨-, -, hnc, hlive, hcl⟩ := hinv
  have hnc' := joinNodes_certsChecked pcall0 crypto codec st tr hlive hnc
  have hlive' := joinStep_liveViews pcall0 crypto codec st tr hlive
  have hcheck : ∀ c v, privateCheckAny pcall0 codec (interpretPrivate st) c =
      some v → privateCheckAny pcall0 codec
        (interpretPrivate (st1 pcall0 crypto codec st tr)) c = some v :=
    fun c v h => checkAny_stable pcall0 crypto codec st _ tr rfl (Or.inr rfl)
      hvc hnc hvc' hnc' c v h
  have hcl' : ∀ id n', HonestNode (st1 pcall0 crypto codec st tr).nodes id n' →
      NodeClauses pcall0 codec (st1 pcall0 crypto codec st tr) n' := by
    intro id n' hn'
    obtain ⟨n, hn, rfl⟩ :=
      joinNodes_honest_pre pcall0 crypto codec st tr id n' hn'
    by_cases hd : ∃ dest jctx l, tr.base = .local_ dest jctx l ∧ id = dest
    · exact hdest id n hn hd
    · rw [joinNode_stationary pcall0 crypto codec st tr hlive id n hn
        (fun dest jctx l hb hid => hd ⟨dest, jctx, l, hb, hid⟩)]
      exact nodeClauses_stationary pcall0 codec st _ n hcheck (hcl id n hn)
  obtain ⟨he, hv⟩ := edgeStep_edgeInvar pcall0 codec _ hcl' hvc' hnc'
  exact ⟨he, hv, hnc', hlive', hcl'⟩

theorem nodeClauses_dest (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (ctx : ChainAPI.Context) (dest : NodeID)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest (ChainImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) qy ctx) l)
    (n : Node) (hn : HonestNode st.nodes dest n)
    (hinv : CoreInvar pcall0 codec st)
    (hq : CheckAnyAgrees pcall0 codec qy st)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hvc' : ViewChecksVoted pcall0 codec (st1 pcall0 crypto codec st tr))
    (hS1 : AbstractChain.LockCovers (interpretNode n) ctx.toReads)
    (hS2 : AbstractChain.AcceptCovered (interpretNode n) ctx.toReads)
    (hS6 : AbstractChain.ProposeCovered (interpretPrivateCall pcall0 codec)
      (interpretExtra st) (interpretNode n) dest
      (EnumeratedNetwork.transitionEvent crypto tr.base) ctx.toReads
      (ctx.interrupt ()))
    (hcorr : CertEntersCorr pcall0 crypto codec st tr.base dest n
      (ChainEntersNext pcall0 codec st ctx.toReads n dest
        (EnumeratedNetwork.transitionEvent crypto tr.base))) :
    NodeClauses pcall0 codec (st1 pcall0 crypto codec st tr)
      (joinNode pcall0 crypto codec st tr dest n) := by
  obtain ⟨-, -, hnc, hlive, hcl⟩ := hinv
  have hnc' := joinNodes_certsChecked pcall0 crypto codec st tr hlive hnc
  have hcheck : ∀ c v, privateCheckAny pcall0 codec (interpretPrivate st) c =
      some v → privateCheckAny pcall0 codec
        (interpretPrivate (st1 pcall0 crypto codec st tr)) c = some v :=
    fun c v h => checkAny_stable pcall0 crypto codec st _ tr rfl (Or.inr rfl)
      hvc hnc hvc' hnc' c v h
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

theorem coreInvar_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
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
    (hvc' : ViewChecksVoted pcall0 codec (ProofBuilder.next tickOk
      (ProofBuilder.treeOverNatVertexExtra
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0)
      (ProofBuilder.treeOverNatVertexNode
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0) st tr)) :
    CoreInvar pcall0 codec (ProofBuilder.next tickOk
      (ProofBuilder.treeOverNatVertexExtra
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0)
      (ProofBuilder.treeOverNatVertexNode
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0) st tr) := by
  obtain ⟨-, hv, hnc, hlive, hcl⟩ := id hinv
  have hvc := viewChecksVoted hqv hlive
  have hq : CheckAnyAgrees pcall0 codec qy st := fun c v h => by
    rw [checkAny_agrees hqv c] at h; exact h
  have hev : EnumeratedNetwork.transitionEvent crypto tr.base =
      EnumeratedNetwork.transitionEvent crypto pb := by
    rw [htr]; exact restrict_event _ crypto codec ctx0 (some qy) pb
  rcases joinNext_cases pcall0 crypto codec tickOk st _ tr rfl with
    hs | ⟨hext, hnodes⟩
  · rw [hs]; exact hinv
  have hnodes' : (ProofBuilder.next tickOk
      (ProofBuilder.treeOverNatVertexExtra
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0)
      (ProofBuilder.treeOverNatVertexNode
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0) st tr).nodes =
      joinNodes pcall0 crypto codec st tr := by
    cases hpb : pb with
    | global g =>
      rw [hpb] at htr
      rcases hnodes with hn | hn
      · rw [hn]
        exact (joinNodes_global pcall0 crypto codec st tr hlive g htr).symm
      · exact hn
    | local_ d c l =>
      rw [hpb] at htr
      unfold ProofBuilder.next
      rw [htr]
      simp only [ProofBuilder.restrictTransition, reduceCtorEq, false_and,
        ite_false]
  have hvc1 : ViewChecksVoted pcall0 codec (st1 pcall0 crypto codec st tr) :=
    viewChecksVoted_congr pcall0 codec _ _ hext hnodes' hvc'
  apply coreInvar_congr pcall0 codec (st1 pcall0 crypto codec st tr) _
    hext.symm hnodes'.symm
  apply coreInvar_join pcall0 crypto codec st tr hinv hvc hvc1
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
    exact nodeClauses_dest pcall0 crypto codec st tr qy ctx i l0 hbase n hn
      hinv hq hvc hvc1 hS1 hS2 hS6 hcorr

end Assembly

end EdgeStepAll

end ChainRestriction
