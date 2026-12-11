import Lib4H.HotStuffLogService.EntryLearned2

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace EntryArms2

open LiveRef LiveGlue LiveViews LiveTaskLS PhaseCover CoverFacts MeasureV3 InvarChain
open PhaseGhost EntryLearned CoverFacts4 EntryLearned2 EntryArms

section Node

theorem commitGe_of_qcle {a : AbstractChainState.Node} {b : Option AbstractChainState.QC}
    {v : View} (h : CommitGe a v) (hle : AbstractChainState.QCLe a.commitQC b) :
    ∃ q, b = some q ∧ v ≤ q.1.view := by
  obtain ⟨q, hq, hv⟩ := h
  obtain ⟨y, hy, hle'⟩ := hle q hq
  exact ⟨y, hy, Nat.le_trans hv hle'⟩

theorem applyOpt_commitQC_eq {α : Type}
    (f : AbstractChainState.Node → α → AbstractChainState.Node)
    (hf : ∀ m x, (f m x).commitQC = m.commitQC) (m : AbstractChainState.Node) (o : Option α) :
    (AbstractChainState.applyOpt f m o).commitQC = m.commitQC := by
  cases o with
  | none => rfl
  | some x => exact hf m x

theorem applyContext_qcle (m : AbstractChainState.Node) (ctx : ChainStateAPI.Context) :
    AbstractChainState.QCLe m.commitQC (AbstractChainState.applyContext m ctx).commitQC := by
  unfold AbstractChainState.applyContext
  dsimp only
  rw [CoverFacts2.applyOptEnter_commitQC, CoverFacts2.applyOptLearnQC_commitQC]
  have h := CoverFacts2.applyOptCommitted_commitQC
    (AbstractChainState.applyOpt AbstractChainState.applyPrecommitted
      (AbstractChainState.applyOpt AbstractChainState.applyPrepared
        (AbstractChainState.applyOpt AbstractChainState.learnQC m (ctx.proposalQC ()))
        (ctx.prepared ())) (ctx.precommitted ())) (ctx.committed ())
  rwa [applyOpt_commitQC_eq AbstractChainState.applyPrecommitted (fun m x => by
      unfold AbstractChainState.applyPrecommitted
      rw [CoverFacts2.learnLock_commitQC, CoverFacts2.learnQC_commitQC]),
    applyOpt_commitQC_eq AbstractChainState.applyPrepared
      (fun m x => CoverFacts2.learnQC_commitQC m x.2),
    CoverFacts2.applyOptLearnQC_commitQC] at h

variable {P2 Nonce : Type}

theorem nextNode_cases (pcall : AbstractChainState.PrivateCall) (crypto : Cryptosystem Nonce)
    (S : AbstractChainState.State P2) (T : AbstractChainState.Transition P2 Nonce) (id : NodeID)
    (nd : AbstractChainState.Node) {ctx : ChainStateAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce} (hb : T.base = .local_ id ctx l) :
    AbstractChainState.nextNode pcall crypto S T id nd = nd ∨
    AbstractChainState.QCLe (AbstractChainState.applyContext nd ctx).commitQC
      (AbstractChainState.nextNode pcall crypto S T id nd).commitQC := by
  rcases T with ⟨base, abs⟩
  simp only at hb
  subst hb
  have e : AbstractChainState.nextNode pcall crypto S ⟨.local_ id ctx l, abs⟩ id nd =
      AbstractChainState.nextNodeLocal pcall crypto S ⟨.local_ id ctx l, abs⟩ nd := by
    simp [AbstractChainState.nextNode]
  rw [e]
  cases l with
  | timeout t =>
    simp only [AbstractChainState.nextNodeLocal]
    split
    · exact Or.inl rfl
    · right
      have hf : ∀ d tm, (AbstractChainState.fetchedNode d
          (AbstractChainState.timeoutNode nd ctx tm) tm).commitQC =
          (AbstractChainState.applyContext nd ctx).commitQC := by
        intro d tm; unfold AbstractChainState.fetchedNode
        split <;> simp [AbstractChainState.timeoutNode]
      split
      · simp only; rw [hf]; exact AbstractChainState.QCLe.refl _
      · rw [hf]; exact AbstractChainState.QCLe.refl _
  | _ =>
    right
    simp only [AbstractChainState.nextNodeLocal]
    split <;> rw [AbstractChainState.retargetF_commitQC]
    · exact CoverFacts2.node3_commitQC (AbstractChainState.stepNode nd ctx _ _) _ _
    · exact AbstractChainState.QCLe.trans
        (CoverFacts2.node3_commitQC (AbstractChainState.stepNode nd ctx _ _) _ _)
        (CoverFacts2.applyOptLearned_commitQC _ _)

theorem nextNode_acceptEntered (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce)
    (S : AbstractChainState.State P2) (T : AbstractChainState.Transition P2 Nonce) (id : NodeID)
    (nd : AbstractChainState.Node) {ctx : ChainStateAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce} (hb : T.base = .local_ id ctx l)
    (hl : ∀ t, l ≠ .timeout t)
    (hown : AbstractChainState.ownMessage pcall
      (EnumeratedNetwork.transitionEvent crypto T.base) = false) :
    ∃ node3, AbstractChainState.nextNode pcall crypto S T id nd =
      AbstractChainState.retarget (AbstractChainState.applyOpt
        AbstractChainState.applyLearned node3 (AbstractChainState.acceptEntered ctx node3)) := by
  rcases T with ⟨base, abs⟩
  simp only at hb hown
  subst hb
  have e : AbstractChainState.nextNode pcall crypto S ⟨.local_ id ctx l, abs⟩ id nd =
      AbstractChainState.nextNodeLocal pcall crypto S ⟨.local_ id ctx l, abs⟩ nd := by
    simp [AbstractChainState.nextNode]
  rw [e]
  cases l with
  | timeout t => exact absurd rfl (hl t)
  | _ =>
    simp only [AbstractChainState.nextNodeLocal, hown]
    exact ⟨_, rfl⟩

theorem epl_nextNode (pcall : AbstractChainState.PrivateCall) (crypto : Cryptosystem Nonce)
    (S : AbstractChainState.State P2) (T : AbstractChainState.Transition P2 Nonce) (id : NodeID)
    (nd : AbstractChainState.Node) (h : EntryProofLearnedNode nd)
    (hent : ∀ ctx l, T.base = .local_ id ctx l → ∀ w p c, ctx.entered () = some (w, p) →
      nd.curView < w → HotStuffBlock.decodeEntry p = some (.commit c) →
      AbstractChainState.QCLe (AbstractChainState.applyContext nd ctx).commitQC
        (AbstractChainState.nextNode pcall crypto S T id nd).commitQC →
      CommitGe (AbstractChainState.nextNode pcall crypto S T id nd) c.view) :
    EntryProofLearnedNode (AbstractChainState.nextNode pcall crypto S T id nd) := by
  rcases hT : T.base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · have e : AbstractChainState.nextNode pcall crypto S T id nd = nd := by
      simp [AbstractChainState.nextNode, hT]
    rw [e]; exact h
  · by_cases hid : id = dest
    · subst hid
      rcases nextNode_cases pcall crypto S T id nd hT with e | hle
      · rw [e]; exact h
      have e : AbstractChainState.nextNode pcall crypto S T id nd =
          AbstractChainState.nextNodeLocal pcall crypto S T nd := by
        simp [AbstractChainState.nextNode, hT]
      intro c hc
      rcases AbstractChainState.nextNodeLocal_entry pcall crypto S T nd id ctx l hT with
        ⟨-, he⟩ | ⟨hE, hlt⟩
      · rw [e, he] at hc
        obtain ⟨q, hq, hv⟩ := commitGe_of_qcle (h c hc)
          (AbstractChainState.QCLe.trans (applyContext_qcle nd ctx) hle)
        exact ⟨q, hq, hv⟩
      · rw [← e] at hE hlt
        exact hent ctx l hT _ _ c hE hlt hc hle
    · have e : AbstractChainState.nextNode pcall crypto S T id nd = nd := by
        simp [AbstractChainState.nextNode, hT, hid]
      rw [e]; exact h

end Node

theorem orElse3_some {α : Type} (a b c : Option α) (x : α) (h : (a <|> b <|> c) = some x) :
    a = some x ∨ b = some x ∨ c = some x := by
  cases a with
  | some y => exact Or.inl h
  | none =>
    cases b with
    | some y => exact Or.inr (Or.inl h)
    | none => exact Or.inr (Or.inr h)

theorem filter_some {α : Type} (f : α → Bool) (o : Option α) (x : α)
    (h : o.filter f = some x) : o = some x := by
  cases o with
  | none => simp [Option.filter] at h
  | some y =>
    simp only [Option.filter] at h
    split at h
    · exact h
    · cases h

theorem map_some {α β : Type} (g : α → β) (o : Option α) (x : β)
    (h : o.map g = some x) : ∃ y, o = some y ∧ g y = x := by
  cases o with
  | none => cases h
  | some y => exact ⟨y, rfl, Option.some.inj h⟩

section Step

variable {M CS P1 P2 Nonce : Type}

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem entered_cases (evt : Event) (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ)
    {w : View} {p : ViewProof}
    (h : (HotStuffLogServiceImplementation.readings wf codec evt q chk).entered =
      some (w, p)) :
    (∃ v c val, (HotStuffLogServiceImplementation.readings wf codec evt q
        chk).committed = some (v, c, val) ∧ p = HotStuffBlock.entryCommit c) ∨
    (∃ vp, p = HotStuffBlock.entryViewChange vp) ∨
    (HotStuffLogServiceImplementation.readings wf codec evt q chk).nowEnter =
      some (w, p) := by
  unfold HotStuffLogServiceImplementation.readings at h
  simp only at h
  rcases orElse3_some _ _ _ _ h with h1 | h1 | h1
  · obtain ⟨⟨v, c, val⟩, hy, hg⟩ := map_some _ _ _ (filter_some _ _ _ h1)
    cases hg
    exact Or.inl ⟨v, c, val, hy, rfl⟩
  · obtain ⟨⟨v, vp, val⟩, -, hg⟩ := map_some _ _ _ (filter_some _ _ _ h1)
    cases hg
    exact Or.inr (Or.inl ⟨vp, rfl⟩)
  · exact Or.inr (Or.inr (filter_some _ _ _ h1))

theorem cs_ctx (hqv0 : StepQueryValid pcall0 crypto codec st tr qy)
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n)
    {ctx : ChainStateAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx l) :
    ∃ q trctx l', qy = some q ∧ tr.base = .local_ id trctx l' ∧
      ctx = (HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.second := by
  have hqv := hqv0
  replace hqv := hqv.1
  obtain ⟨C1, l1, hb1, hc1, -⟩ := transition2_ctx _ _ _ _ hb (honest_nodes1 hn)
  obtain ⟨C, l0, hb0, hc0, -⟩ := transition1_ctx _ _ _ _ hb1 hn
  have hloc : ∃ trctx l', tr.base = .local_ id trctx l' := by
    rcases htb : tr.base with ⟨g⟩ | ⟨d', trctx, l'⟩
    · simp [rTr, ProofBuilder.restrictTransition, htb] at hb0
    · simp only [rTr, ProofBuilder.restrictTransition, htb] at hb0
      cases hb0
      exact ⟨_, _, rfl⟩
  obtain ⟨trctx, l', htb⟩ := hloc
  obtain ⟨q, rfl⟩ : ∃ q, qy = some q := by
    have := hqv.1.1 (by rw [htb]; exact ⟨HonestNode.lt hn, HonestNode.isSome hn⟩)
    exact Option.isSome_iff_exists.1 this
  obtain ⟨trctx', htb', hC⟩ := rTr_ctx wf crypto codec tr q hb0
  refine ⟨q, trctx', _, rfl, htb', ?_⟩
  rw [hc1, hc0, hC]

def FromEnterLearned : Prop :=
  ∀ (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query),
    Invar wf pcall0 crypto codec st → StepQueryValid pcall0 crypto codec st tr qy →
    MsgViewDecodes (chainPC pcall0 codec) (chainCodec codec) →
    ∀ (id : NodeID) (n : Node) (q : Query) (ctx : ChainStateAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce) (w : View) (p : ViewProof)
      (c : ValueCertificate) (chk : ReplicatedLogServiceAPI.CheckQ),
    HonestNode st.nodes id n → qy = some q →
    (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx l →
    (HotStuffLogServiceImplementation.readings wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q chk).nowEnter = some (w, p) →
    n.first.second.curView < w → HotStuffBlock.decodeEntry p = some (.commit c) →
    (∃ x, (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q chk).committed = some x ∧
        c.view ≤ x.2.1.view) ∨
    ((HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q chk).committed = none ∧
      (∀ t, l ≠ .timeout t) ∧
      AbstractChainState.ownMessage (csPC pcall0 codec)
        (EnumeratedNetwork.transitionEvent crypto
          (InvarCover.csTr wf crypto codec st tr qy).base) = false ∧
      ∃ v0, commitAcc (chainPC pcall0 codec) (Ex st).priv c = some v0)

theorem entryProofLearnedStep_of
    (hR : FromEnterLearned (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf) :
    EntryProofLearnedStep (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf := by
  intro pcall0 crypto codec st tr qy hinv hqv hMV hepl id n' hn'
  obtain ⟨n, hn, hor⟩ := InvarCover.nextState_honest wf pcall0 crypto codec st tr qy hn'
  rcases hor with e | ⟨-, e⟩
  · subst e; exact hepl id _ hn
  rw [e]
  refine epl_nextNode _ crypto _ _ id _ (hepl id n hn) ?_
  intro ctx l hb w p c hE hlt hdec hle
  obtain ⟨q, trctx, l', rfl, htb, hctx⟩ := cs_ctx wf pcall0 crypto codec st tr _ hqv hn hb
  have hE' : (HotStuffLogServiceImplementation.readings wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).entered = some (w, p) := by
    rw [hctx] at hE; exact hE
  have fin : ∀ x, (HotStuffLogServiceImplementation.readings wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).committed = some x →
      c.view ≤ x.2.1.view →
      CommitGe (AbstractChainState.nextNode (csPC pcall0 codec) crypto (csSt st)
        (InvarCover.csTr wf crypto codec st tr (some q)) id n.first.second) c.view := by
    intro x hx hv
    have hcm : ctx.committed () = some x := by rw [hctx]; exact hx
    obtain ⟨y, hy, hle'⟩ := AbstractChainState.QCLe.trans
      (CoverFacts2.applyContext_commitQC n.first.second ctx hcm) hle x.2 rfl
    exact ⟨y, hy, Nat.le_trans hv hle'⟩
  rcases entered_cases wf codec _ q trctx.checkRequest hE' with ⟨v, c0, val, hc0, rfl⟩ | ⟨vp, rfl⟩ | hnow
  · rw [HotStuffBlock.decodeEntry_entryCommit] at hdec
    cases hdec
    exact fin _ hc0 (Nat.le_refl _)
  · rw [HotStuffBlock.decodeEntry_entryViewChange] at hdec; cases hdec
  · rcases hR pcall0 crypto codec st tr _ hinv hqv hMV id n q ctx l w p c trctx.checkRequest hn rfl hb hnow hlt hdec with
      ⟨x, hx, hv⟩ | ⟨hnone, hl, hown, v0, hacc⟩
    · exact fin x hx hv
    · obtain ⟨node3, e3⟩ := nextNode_acceptEntered (csPC pcall0 codec) crypto _ _ id
        n.first.second hb hl hown
      rw [e3]
      have hc : ctx.enteredCommit () = some c := by
        rw [hctx]
        show HotStuffLogServiceImplementation.enteredCert
          (HotStuffLogServiceImplementation.readings wf codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).committed
          (HotStuffLogServiceImplementation.readings wf codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).nowEnter = some c
        rw [hnone, hnow]
        simp [HotStuffLogServiceImplementation.enteredCert, hdec]
      have hck : (ctx.checkCommit c ()).isSome = true := by
        rw [checkCommit_acc wf pcall0 crypto codec st tr _ hqv hn hb c, hacc]; rfl
      have h3 := commitGe_acceptEntered ctx node3 c hc hck
      unfold CommitGe at h3 ⊢
      rwa [AbstractChainState.retargetF_commitQC]

end Step

theorem chain_commit_of_step {P1 Nonce : Type} (pcall : AbstractChain.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State P1)
    (T : AbstractChain.Transition P1 Nonce) (id : NodeID) (nd : AbstractChain.Node) (w : View)
    {cctx : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : T.base = .local_ id cctx l) (hlt : id < S.nodes.length)
    (hs : AbstractChain.CommitStep pcall S.extra cctx.toReads (nd.views w) id
      (EnumeratedNetwork.transitionEvent crypto T.base) w) :
    ((AbstractChain.nextNode pcall crypto S T id nd).views w).commit.isSome = true := by
  rcases T with ⟨base, abs⟩
  simp only at hb
  subst hb
  have hs' := hs
  obtain ⟨-, -, ⟨qc, hqc, -⟩, -⟩ := hs'
  simp only [AbstractChain.nextNode, AbstractChain.nextNodeLocal,
    AbstractChain.nextViewNode, and_self, hlt, ite_true]
  split_ifs with hp
  · rw [hqc]; rfl
  · exact absurd hs hp

section Step2

variable {M CS P1 P2 Nonce : Type}

theorem msgCommitView_holds (wf : Runtime.Message → Bool) :
    EntryLearned2.MsgCommitView (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf := by
  intro pcall0 crypto codec st tr qy hinv hqv id n n' u p q trctx l0 x hP hcm
  obtain ⟨hn, hn', hnone, hsome, -, rfl, htb, ⟨cr, src, msg, presigs, hbC⟩, hnow⟩ := hP
  obtain ⟨q', trctx', l0', hq', htb', -, hlC, -, hchq, -⟩ :=
    InvarCover.chain_step_ctx wf pcall0 crypto codec st tr _ hqv.1 hn hbC
  cases hq'
  rw [htb] at htb'
  obtain ⟨-, rfl, rfl⟩ := EnumeratedNetwork.Transition.local_.inj htb'
  obtain ⟨sigs, hev⟩ : ∃ sigs, EnumeratedNetwork.transitionEvent crypto
      (InvarCover.chainTr wf crypto codec st tr (some q)).base = .message msg sigs := by
    rw [hbC]; exact ⟨_, rfl⟩
  have hevJ : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs := by
    have hev' := hev
    rw [hbC] at hev'
    rw [htb]; exact InvarCover.LStep.event' hlC id id _ trctx hev'
  have hv := hchq.1 n.first.first (honest_nodes1 (honest_nodes1 hn))
  obtain ⟨w, hmw, hstep⟩ := ((hv.1 _).1).1 (by rw [hcm]; rfl)
  have hmu := ((hv.2.2.2.1 _).2 (u + 1) p hnow).1
  rw [hmw] at hmu
  cases hmu
  obtain ⟨n0, hn0, hor⟩ := InvarCover.nextState_honest wf pcall0 crypto codec st tr _ hn'
  obtain rfl := HonestNode.unique hn hn0
  rcases hor with e | ⟨e1, -⟩
  · rw [e] at hsome; rw [hsome] at hnone; cases hnone
  · refine ⟨u + 1, Nat.le_succ u, ?_⟩
    rw [e1]
    exact chain_commit_of_step _ crypto _ _ id _ (u + 1) hbC
      (HonestNode.lt (honest_nodes1 (honest_nodes1 hn))) (by rw [hev, ← hevJ]; exact hstep)

theorem entryCheckGivesCert_holds (wf : Runtime.Message → Bool) :
    EntryLearned2.EntryCheckGivesCert (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf := by
  intro pcall0 crypto codec st tr qy _hinv hqv id n n' u p q trctx l0 c hP hdec
  obtain ⟨hn, -, -, -, -, rfl, -, ⟨cr, src, msg, presigs, hbC⟩, hnow⟩ := hP
  obtain ⟨q', -, -, hq', -, -, -, -, hchq, -⟩ :=
    InvarCover.chain_step_ctx wf pcall0 crypto codec st tr _ hqv.1 hn hbC
  cases hq'
  have hv := hchq.1 n.first.first (honest_nodes1 (honest_nodes1 hn))
  obtain ⟨-, hck, -⟩ := (hv.2.2.2.1 _).2 (u + 1) p hnow
  have hsecA := hchq.2.2.2.2.1
  have hsecE := hchq.2.2.2.2.2
  have hcc := hsecE.2.2.2 (u + 1) p c hck hdec
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.1 hcc
  have he := hsecE.2.2.1 c (by rw [hval]; rfl)
  have ha := (hsecA.2.2.2 c val hval).1
  refine ⟨val, ?_⟩
  simp only [commitAcc]
  split
  · exact ha
  · rename_i hh; exact absurd he hh

theorem cs_ctx_l (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hqv0 : StepQueryValid pcall0 crypto codec st tr qy)
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n)
    {ctx : ChainStateAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx l) :
    ∃ q trctx l', qy = some q ∧ tr.base = .local_ id trctx l' ∧ InvarChain.LStep l l' := by
  obtain ⟨C1, l1, hb1, -, hl1⟩ := transition2_ctx _ _ _ _ hb (honest_nodes1 hn)
  obtain ⟨C, l0, hb0, -, hl0⟩ := transition1_ctx _ _ _ _ hb1 hn
  obtain ⟨q, trctx, l', rfl, htb, -⟩ := cs_ctx wf pcall0 crypto codec st tr qy hqv0 hn hb
  obtain ⟨trctx', htb', -⟩ := rTr_ctx wf crypto codec tr q hb0
  rw [htb] at htb'
  cases htb'
  exact ⟨q, trctx, _, rfl, htb, hl1.trans hl0⟩

theorem transition2_first_interrupt {NN M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
      (JoinProgram2Sum.X2 N1 N2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN
      (JoinProgram2Sum.X2 T1 T2)) {d : NodeID} {c : C2}
    {l : EnumeratedNetwork.LocalTransition NN}
    (h : (AbstractProtocol2Sum.transition2 codec ctx0 st tr).base = .local_ d c l)
    {C : JoinProgram2Sum.X2 C1 C2} {cr src msg ps} {m : M1}
    (htb : tr.base = .local_ d C (.message cr src msg ps))
    (hm : codec.dec msg = some (.first m)) : l = .interrupt := by
  rcases tr with ⟨base, abs⟩
  simp only at htb
  subst htb
  simp only [AbstractProtocol2Sum.transition2, AbstractProtocol2Sum.wrapTransition] at h
  split_ifs at h <;>
    simp [AbstractProtocol2Sum.lockstep2, hm] at h <;> exact h.2.symm

theorem transition1_first_message {NN M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
      (JoinProgram2Sum.X2 N1 N2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN
      (JoinProgram2Sum.X2 T1 T2)) {d : NodeID} {c : C1}
    {l : EnumeratedNetwork.LocalTransition NN}
    (h : (AbstractProtocol2Sum.transition1 codec ctx0 st tr).base = .local_ d c l)
    {C : JoinProgram2Sum.X2 C1 C2} {cr src msg ps} {m : M1}
    (htb : tr.base = .local_ d C (.message cr src msg ps))
    (hm : codec.dec msg = some (.first m)) : l = .message cr src msg ps := by
  rcases tr with ⟨base, abs⟩
  simp only at htb
  subst htb
  simp only [AbstractProtocol2Sum.transition1, AbstractProtocol2Sum.wrapTransition] at h
  split_ifs at h <;>
    simp [AbstractProtocol2Sum.lockstep1, hm] at h <;> exact h.2.symm

theorem chain_l_eq (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (q : Query)
    (hMV : MsgViewDecodes (chainPC pcall0 codec) (chainCodec codec))
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n)
    {cctx : ChainAPI.Context} {lC : EnumeratedNetwork.LocalTransition Nonce}
    (hbC : (InvarCover.chainTr wf crypto codec st tr (some q)).base = .local_ id cctx lC)
    {trctx cr src msg ps} (htb : tr.base = .local_ id trctx (.message cr src msg ps)) {w : View}
    (hw : (chainPC pcall0 codec).msgView msg = some w) : lC = .message cr src msg ps := by
  obtain ⟨m, hm⟩ := hMV msg w hw
  obtain ⟨h1, m', h0⟩ := decode_first codec hm
  obtain ⟨C1, l1, hb1, -, -⟩ := transition1_ctx _ _ _ _ hbC (honest_nodes1 hn)
  obtain ⟨C, l0, hb0, -, -⟩ := transition1_ctx _ _ _ _ hb1 hn
  obtain ⟨trctx', htb', -⟩ := rTr_ctx wf crypto codec tr q hb0
  rw [htb] at htb'
  obtain ⟨-, -, rfl⟩ := EnumeratedNetwork.Transition.local_.inj htb'
  have e1 := transition1_first_message _ _ _ _ hb1 hb0 h0
  subst e1
  exact transition1_first_message _ _ _ _ hbC hb1 h1

theorem cs_own_no_view (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hMV : MsgViewDecodes (chainPC pcall0 codec) (chainCodec codec))
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n)
    {ctx : ChainStateAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx l) {w : View}
    (hw : AbstractChain.msgViewOf (chainPC pcall0 codec)
      (EnumeratedNetwork.transitionEvent crypto tr.base) = some w) :
    AbstractChainState.ownMessage (csPC pcall0 codec)
      (EnumeratedNetwork.transitionEvent crypto
        (InvarCover.csTr wf crypto codec st tr qy).base) = false := by
  rw [hb]
  cases l with
  | interrupt => simp [EnumeratedNetwork.transitionEvent, AbstractChainState.ownMessage]
  | timeout t => simp [EnumeratedNetwork.transitionEvent, AbstractChainState.ownMessage]
  | message cr src msg ps =>
    exfalso
    obtain ⟨C1, l1, hb1, -, hl1⟩ := transition2_ctx _ _ _ _ hb (honest_nodes1 hn)
    obtain ⟨C, l0, hb0, -, hl0⟩ := transition1_ctx _ _ _ _ hb1 hn
    have e1 : l1 = .message cr src msg ps := by
      rcases hl1 with h | ⟨h, -⟩
      · exact h.symm
      · cases h
    subst e1
    have e0 : l0 = .message cr src msg ps := by
      rcases hl0 with h | ⟨h, -⟩
      · exact h.symm
      · cases h
    subst e0
    have hloc : ∃ trctx, tr.base = .local_ id trctx (.message cr src msg ps) := by
      rcases htb : tr.base with ⟨g⟩ | ⟨d', trctx, l'⟩
      · simp [rTr, ProofBuilder.restrictTransition, htb] at hb0
      · simp only [rTr, ProofBuilder.restrictTransition, htb] at hb0
        cases hb0
        exact ⟨_, rfl⟩
    obtain ⟨trctx, htb⟩ := hloc
    rw [htb] at hw
    have hmv : (chainPC pcall0 codec).msgView msg = some w := hw
    obtain ⟨m, hm⟩ := hMV msg w hmv
    have h1 : (AbstractProtocol2Sum.codec1 codec).dec msg = some (.first m) := by
      change SumCodec2.decode1 (SumCodec2.decode1 codec.dec) msg = some m at hm
      show SumCodec2.decode1 codec.dec msg = _
      unfold SumCodec2.decode1 at hm ⊢
      simp only at hm ⊢
      split at hm
      · rename_i v hv
        cases hm
        rw [hv]
      · cases hm
    have := transition2_first_interrupt _ _ _ _ hb hb1 h1
    cases this

theorem fromEnterLearned_of (wf : Runtime.Message → Bool) :
    FromEnterLearned (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf := by
  intro pcall0 crypto codec st tr qy _hinv hqv hMV id n q ctx l w p c chk hn hq hb hE _hlt hdec
  obtain ⟨q', trctx, l', hq', htb, hL⟩ := cs_ctx_l wf pcall0 crypto codec st tr qy hqv hn hb
  rw [hq] at hq'; cases hq'
  have hqv1 := hqv
  replace hqv1 := hqv1.1
  have hQ := hqv1.2 q hq
  rw [htb] at hQ
  have hch := hQ.1.1
  rw [← htb] at hch
  have hv := hch.1 n.first.first (honest_nodes1 (honest_nodes1 hn))
  obtain ⟨hmw, hck, -⟩ := (hv.2.2.2.1 _).2 w p hE
  have hsecA := hch.2.2.2.2.1
  have hsecE := hch.2.2.2.2.2
  have hJ := hsecE.1 w p hck
  unfold AbstractChain.EntryJustified at hJ
  rw [hdec] at hJ
  obtain ⟨-, hcv, -⟩ := hJ
  rcases hcm : (HotStuffLogServiceImplementation.readings wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q chk).committed with _ | ⟨v', c', val'⟩
  · right
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro t ht
      subst ht
      rcases hL with h | ⟨h, -⟩
      · subst h
        rw [htb] at hmw
        simp [EnumeratedNetwork.transitionEvent, AbstractChain.msgViewOf] at hmw
      · cases h
    · cases ho : AbstractChainState.ownMessage (csPC pcall0 codec)
          (EnumeratedNetwork.transitionEvent crypto
            (InvarCover.csTr wf crypto codec st tr qy).base)
      · rfl
      · rw [cs_own_no_view wf pcall0 crypto codec st tr qy hMV hn hb hmw] at ho
        cases ho
    · have hcc := hsecE.2.2.2 w p c hck hdec
      obtain ⟨val, hval⟩ := Option.isSome_iff_exists.1 hcc
      have he := hsecE.2.2.1 c (by rw [hval]; rfl)
      have ha := (hsecA.2.2.2 c val hval).1
      refine ⟨val, ?_⟩
      simp only [commitAcc]
      split
      · exact ha
      · rename_i hh; exact absurd he hh
  · left
    refine ⟨(v', c', val'), rfl, ?_⟩
    obtain ⟨hmv', hcv', -⟩ := (hv.1 _).2 v' c' val' hcm
    rw [hmw] at hmv'
    cases hmv'
    show c.view ≤ c'.view
    rw [hcv, hcv']
    exact Nat.sub_le _ _

end Step2

end EntryArms2

end HotStuffLogServiceRestriction
