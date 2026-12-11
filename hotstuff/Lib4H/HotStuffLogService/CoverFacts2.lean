import Lib4H.HotStuffLogService.EntryLearned

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace CoverFacts2

open CoverFacts InvarCover MeasureV3

variable {M CS P1 P2 Nonce : Type}

theorem learnQC_commitQC (m : AbstractChainState.Node) (cv : AbstractChainState.QC) :
    (AbstractChainState.learnQC m cv).commitQC = m.commitQC := by
  rw [AbstractChainState.learnQC_eq]; cases HotStuffBlock.blockOfValue cv.2 <;> rfl

theorem learnLock_commitQC (m : AbstractChainState.Node) (cv : AbstractChainState.QC) :
    (AbstractChainState.learnLock m cv).commitQC = m.commitQC := by
  unfold AbstractChainState.learnLock; split <;> (try split) <;> rfl

theorem applyCommitted_commitQC (m : AbstractChainState.Node)
    (c : View × AbstractChainState.QC) :
    AbstractChainState.QCLe m.commitQC (AbstractChainState.applyCommitted m c).commitQC ∧
    AbstractChainState.QCLe (some c.2) (AbstractChainState.applyCommitted m c).commitQC := by
  unfold AbstractChainState.applyCommitted
  rw [AbstractChainState.learnCommit_eq]
  dsimp only
  rw [learnLock_commitQC, learnQC_commitQC]
  exact ⟨(AbstractChainState.raise_spec _ _).2.1, (AbstractChainState.raise_spec _ _).2.2⟩

theorem applyLearned_commitQC (m : AbstractChainState.Node)
    (c : View × AbstractChainState.QC) :
    AbstractChainState.QCLe m.commitQC (AbstractChainState.applyLearned m c).commitQC := by
  unfold AbstractChainState.applyLearned
  rw [AbstractChainState.learnCommit_eq]
  dsimp only
  rw [learnQC_commitQC]
  exact (AbstractChainState.raise_spec _ _).2.1

theorem applyOptLearned_commitQC (m : AbstractChainState.Node)
    (o : Option (View × AbstractChainState.QC)) :
    AbstractChainState.QCLe m.commitQC
      (AbstractChainState.applyOpt AbstractChainState.applyLearned m o).commitQC := by
  cases o with
  | none => exact AbstractChainState.QCLe.refl _
  | some c => exact applyLearned_commitQC m c

theorem applyOptCommitted_commitQC (m : AbstractChainState.Node)
    (o : Option (View × AbstractChainState.QC)) :
    AbstractChainState.QCLe m.commitQC
      (AbstractChainState.applyOpt AbstractChainState.applyCommitted m o).commitQC := by
  cases o with
  | none => exact AbstractChainState.QCLe.refl _
  | some c => exact (applyCommitted_commitQC m c).1

theorem applyOptLearnQC_commitQC (m : AbstractChainState.Node)
    (o : Option AbstractChainState.QC) :
    (AbstractChainState.applyOpt AbstractChainState.learnQC m o).commitQC = m.commitQC := by
  cases o with
  | none => rfl
  | some c => exact learnQC_commitQC m c

theorem applyOptEnter_commitQC (m : AbstractChainState.Node)
    (o : Option (View × ViewProof)) :
    (AbstractChainState.applyOpt AbstractChainState.enter m o).commitQC = m.commitQC := by
  cases o with
  | none => rfl
  | some wp =>
    show (AbstractChainState.enter m wp).commitQC = m.commitQC
    unfold AbstractChainState.enter; split_ifs <;> rfl

theorem applyContext_commitQC (m : AbstractChainState.Node) (ctx : ChainStateAPI.Context)
    {x : View × AbstractChainState.QC} (hx : ctx.committed () = some x) :
    AbstractChainState.QCLe (some x.2) (AbstractChainState.applyContext m ctx).commitQC := by
  unfold AbstractChainState.applyContext
  rw [hx]
  dsimp only
  rw [applyOptEnter_commitQC, applyOptLearnQC_commitQC]
  exact (applyCommitted_commitQC _ x).2

theorem node3_commitQC (n : AbstractChainState.Node) (o1 : Option AbstractChainState.QC)
    (o2 : Option (View × AbstractChainState.QC)) :
    AbstractChainState.QCLe n.commitQC
      (AbstractChainState.applyOpt AbstractChainState.applyLearned
        (AbstractChainState.applyOpt AbstractChainState.learnQC n o1) o2).commitQC := by
  have h := applyOptLearned_commitQC (AbstractChainState.applyOpt AbstractChainState.learnQC n o1) o2
  rwa [applyOptLearnQC_commitQC] at h

theorem cs_nextNode_committed {P2 : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractChainState.State P2)
    (T : AbstractChainState.Transition P2 Nonce) (id : NodeID)
    (nd : AbstractChainState.Node) {ctx : ChainStateAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : T.base = .local_ id ctx l) (hnt : ∀ t, l ≠ .timeout t)
    {x : View × AbstractChainState.QC} (hx : ctx.committed () = some x) :
    AbstractChainState.QCLe (some x.2)
      (AbstractChainState.nextNode pcall crypto S T id nd).commitQC := by
  rcases T with ⟨base, abs⟩
  simp only at hb
  subst hb
  have e : AbstractChainState.nextNode pcall crypto S ⟨.local_ id ctx l, abs⟩ id nd =
      AbstractChainState.nextNodeLocal pcall crypto S ⟨.local_ id ctx l, abs⟩ nd := by
    simp [AbstractChainState.nextNode]
  rw [e]
  have hs : ∀ evt now, AbstractChainState.QCLe (some x.2)
      (AbstractChainState.stepNode nd ctx evt now).commitQC :=
    fun _ _ => applyContext_commitQC nd ctx hx
  unfold AbstractChainState.nextNodeLocal
  cases l with
  | timeout t => exact absurd rfl (hnt t)
  | interrupt =>
    dsimp only
    split <;> rw [AbstractChainState.retargetF_commitQC]
    · exact (hs _ _).trans (node3_commitQC _ _ _)
    · exact ((hs _ _).trans (node3_commitQC _ _ _)).trans (applyOptLearned_commitQC _ _)
  | message cr src msg presigs =>
    dsimp only
    split <;> rw [AbstractChainState.retargetF_commitQC]
    · exact (hs _ _).trans (node3_commitQC _ _ _)
    · exact ((hs _ _).trans (node3_commitQC _ _ _)).trans (applyOptLearned_commitQC _ _)

theorem commitCert_message (pcall : AbstractChain.PrivateCall P1) (priv : P1)
    (r : ChainAPI.Reads) (id : NodeID) (evt : Event) (w : View) {qc : AbstractChain.QC}
    (h : AbstractChain.commitCert pcall priv r id evt w = some qc) :
    ∃ msg sigs, evt = .message msg sigs ∧ pcall.msgView msg = some w := by
  unfold AbstractChain.commitCert at h
  split at h
  · rename_i msg sigs
    by_cases hv : pcall.msgView msg = some w
    · exact ⟨msg, sigs, rfl, hv⟩
    · rw [if_neg hv] at h; cases h
  · cases h

theorem chain_commit_cases (pcall : AbstractChain.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State P1)
    (T : AbstractChain.Transition P1 Nonce) (id : NodeID)
    (nd : AbstractChain.Node) (w : View)
    (h : ((AbstractChain.nextNode pcall crypto S T id nd).views w).commit.isSome = true) :
    (nd.views w).commit.isSome = true ∨
    ∃ cctx l, T.base = .local_ id cctx l ∧
      AbstractChain.CommitStep pcall S.extra cctx.toReads (nd.views w) id
        (EnumeratedNetwork.transitionEvent crypto T.base) w := by
  rcases T with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨d, c, l⟩
  · exact Or.inl h
  · by_cases hid : id = d ∧ id < S.nodes.length
    · obtain ⟨rfl, _⟩ := hid
      simp only [AbstractChain.nextNode, AbstractChain.nextNodeLocal,
        AbstractChain.nextViewNode, and_self, *, ite_true] at h
      split_ifs at h with hp
      · exact Or.inr ⟨c, l, rfl, hp⟩
      · exact Or.inl h
    · simp only [AbstractChain.nextNode, hid, ite_false] at h
      exact Or.inl h

theorem honestCommitLearned_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hL : HonestCommitLearned st) :
    HonestCommitLearned (nextState wf pcall0 crypto codec st tr qy) := by
  intro id n' u hn' hc
  obtain ⟨n, hn, hcase⟩ := InvarCover.nextState_honest wf pcall0 crypto codec st tr qy hn'
  rcases hcase with rfl | ⟨e1, e2⟩
  · exact hL id n' u hn hc
  have hg := StoreFacts.grows_of_inv (csPC pcall0 codec) crypto (csSt st)
    (InvarCover.csTr wf crypto codec st tr qy) id n.first.second (hinv.2.2.2 id n hn).1
  rw [e1] at hc
  rcases chain_commit_cases _ crypto _ _ id _ u hc with hold | ⟨cctx, lC, hbC, hstep⟩
  · obtain ⟨cv, hcv, hle⟩ := hL id n u hn hold
    obtain ⟨y, hy, hxy⟩ := hg.commitQC cv hcv
    exact ⟨y, e2 ▸ hy, Nat.le_trans hle hxy⟩
  obtain ⟨qc0, hqc0, -⟩ := hstep.2.2.1
  obtain ⟨msg, sigs, hev, hmv⟩ := commitCert_message _ _ _ _ _ _ hqc0
  have hstepM : AbstractChain.CommitStep (chainPC pcall0 codec)
      (chainSt st).extra cctx.toReads (n.first.first.views u) id
      (.message msg sigs) u := hev ▸ hstep
  rw [hbC] at hev
  obtain ⟨q, trctx, l0, rfl, htb, hcc, hlC, ⟨lS, hbS, hlS⟩, hchq, _⟩ :=
    InvarCover.chain_step_ctx wf pcall0 crypto codec st tr qy hqv hn hbC
  have hevJ : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs := by
    rw [htb]; exact InvarCover.LStep.event' hlC id id cctx trctx hev
  have hnt : ∀ t, lC ≠ .timeout t := by
    intro t ht; subst ht; simp [EnumeratedNetwork.transitionEvent] at hev
  have hntS : ∀ t, lS ≠ .timeout t :=
    InvarChain.LStep.not_timeout hlS (InvarCover.LStep.not_timeout' hlC hnt)
  have hcom := (hchq.1 n.first.first (honest_nodes1 (honest_nodes1 hn))).1 cctx.toReads
  have hstepJ : AbstractChain.CommitStep (chainPC pcall0 codec)
      (chainSt st).extra cctx.toReads (n.first.first.views u) id
      (EnumeratedNetwork.transitionEvent crypto tr.base) u := by
    rw [hevJ]; exact hstepM
  have hmvJ : AbstractChain.msgViewOf (chainPC pcall0 codec)
      (EnumeratedNetwork.transitionEvent crypto tr.base) = some u := by
    rw [hevJ]; exact hmv
  obtain ⟨⟨w', c, val⟩, hsome⟩ := Option.isSome_iff_exists.1 (hcom.1.2 ⟨u, hmvJ, hstepJ⟩)
  obtain ⟨hmv', hcv, _⟩ := hcom.2 w' c val hsome
  rw [hmvJ, Option.some.injEq] at hmv'
  subst hmv'
  subst hcc
  obtain ⟨y, hy, hle⟩ := cs_nextNode_committed (csPC pcall0 codec) crypto _
    _ id n.first.second hbS hntS hsome (c, val) rfl
  exact ⟨y, e2 ▸ hy, by first | (rw [← hcv]; exact hle) | (rw [hcv] at hle; exact hle)⟩

theorem vgOk_of_execAt (value : ViewProof → ProtocolDefinitions.Value)
    (wf : Runtime.Message → Bool) (size : NodeID) {st : State P1 P2}
    (hwf : AbstractChain.ChainWellFormed (Ex st).certified) {h : Nat} {x : RClientsAPI.Key}
    (hx : ExecKey.ExecAt wf size (ExecKey.decLog value (Ex st)) h x) :
    ∃ v, PhaseGhost.VgOk st h v := by
  obtain ⟨w, hw, -⟩ := ExecKey.execAt_some (wf := wf) (size := size) hx
  have hd : (decidedBlock (Ex st) h).isSome = true := by
    unfold ExecKey.decLog at hw
    cases hb : decidedBlock (Ex st) h with
    | none => rw [hb] at hw; cases hw
    | some _ => rfl
  have hD : ∃ b, DecidedBlock (Ex st) h b := by
    unfold decidedBlock at hd
    split at hd
    · assumption
    · cases hd
  obtain ⟨b, v, bv, u, hc, hcv, hcu, hext, hh⟩ := hD
  have hle := LogFacts.extends_height hwf hext hcv b hcu
  exact ⟨v, hc, bv, hcv, by omega⟩

theorem csTickOk_of_fair (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hf : LiveGlue.ChildFair wf pcall0 crypto codec st tr qy .tickF) :
    AbstractChainState.TickOk (csSt st) := by
  obtain ⟨_, hok⟩ := hf
  simp only [childSpec, AbstractProtocol2Sum.spec, AbstractChainState.spec, AbstractChain.spec,
    AbstractRClients.spec] at hok
  exact hok.1.2

end CoverFacts2

end HotStuffLogServiceRestriction
