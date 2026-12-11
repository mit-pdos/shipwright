import Lib4H.HotStuffLogService.InvarChain

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace InvarCover

noncomputable def innerTr {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :=
  AbstractProtocol2Sum.transition1 codec
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).ctx0 st (rTr wf crypto codec tr qy)

noncomputable def chainTr {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    AbstractChain.Transition P1 Nonce :=
  AbstractProtocol2Sum.transition1 (AbstractProtocol2Sum.codec1 codec)
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).ctx0.first (AbstractProtocol2Sum.state1 st)
    (innerTr wf crypto codec st tr qy)

noncomputable def csTr {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    AbstractChainState.Transition P2 Nonce :=
  AbstractProtocol2Sum.transition2 (AbstractProtocol2Sum.codec1 codec)
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).ctx0.first (AbstractProtocol2Sum.state1 st)
    (innerTr wf crypto codec st tr qy)

theorem nextState_honest {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) {id : NodeID}
    {node' : Node}
    (h : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id node') :
    ∃ node, HonestNode st.nodes id node ∧
      (node' = node ∨
      (node'.first.first = AbstractChain.nextNode (chainPC pcall0 codec) crypto
        (chainSt st) (chainTr wf crypto codec st tr qy) id node.first.first ∧
      node'.first.second = AbstractChainState.nextNode (csPC pcall0 codec) crypto
        (csSt st) (csTr wf crypto codec st tr qy) id node.first.second)) := by
  obtain ⟨n, hn, hc⟩ := InvarChain.next_honest_cases _ _ _ st _ h
  refine ⟨n, hn, ?_⟩
  rcases hc with e | ⟨_, e⟩
  · exact Or.inl e
  · subst e; exact Or.inr ⟨rfl, rfl⟩

theorem LStep.not_timeout' {NN : Type}
    {l' l : EnumeratedNetwork.LocalTransition NN} (h : InvarChain.LStep l' l)
    (hl : ∀ t, l' ≠ .timeout t) : ∀ t, l ≠ .timeout t := by
  rcases h with rfl | ⟨_, cr, s, m, p, rfl⟩
  · exact hl
  · intro t ht; cases ht

theorem transition1_fwd {Nonce M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
      (JoinProgram2Sum.X2 N1 N2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce
      (JoinProgram2Sum.X2 T1 T2)) {d : NodeID} {C : JoinProgram2Sum.X2 C1 C2}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : tr.base = .local_ d C l)
    {n : JoinProgram2Sum.X2 N1 N2} (hn : HonestNode st.nodes d n) :
    ∃ l', (AbstractProtocol2Sum.transition1 codec ctx0 st tr).base =
      .local_ d C.first l' ∧ InvarChain.LStep l' l := by
  rcases tr with ⟨base, abs⟩
  cases h
  simp only [AbstractProtocol2Sum.transition1, AbstractProtocol2Sum.wrapTransition]
  rw [if_pos ⟨HonestNode.lt hn, HonestNode.isSome hn⟩]
  exact InvarChain.lockstep1_local codec d C l

theorem transition2_fwd {Nonce M1 M2 C1 C2 S1 S2 N1 N2 T1 T2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (ctx0 : JoinProgram2Sum.X2 C1 C2)
    (st : ProofBuilder.AbstractState (JoinProgram2Sum.X2 S1 S2)
      (JoinProgram2Sum.X2 N1 N2))
    (tr : AbstractNetwork.Transition (JoinProgram2Sum.X2 C1 C2) Nonce
      (JoinProgram2Sum.X2 T1 T2)) {d : NodeID} {C : JoinProgram2Sum.X2 C1 C2}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : tr.base = .local_ d C l)
    {n : JoinProgram2Sum.X2 N1 N2} (hn : HonestNode st.nodes d n) :
    ∃ l', (AbstractProtocol2Sum.transition2 codec ctx0 st tr).base =
      .local_ d C.second l' ∧ InvarChain.LStep l' l := by
  rcases tr with ⟨base, abs⟩
  cases h
  simp only [AbstractProtocol2Sum.transition2, AbstractProtocol2Sum.wrapTransition]
  rw [if_pos ⟨HonestNode.lt hn, HonestNode.isSome hn⟩]
  exact InvarChain.lockstep2_local codec d C l

variable {P1 : Type}

theorem phaseCert_message (pcall : AbstractChain.PrivateCall P1)
    (f : View → PreprepareAPI.UnsealQ → P1 → NodeID → Runtime.Message →
      List Signature → Option AbstractChain.QC)
    (check : P1 → ValueCertificate → Option ViewValue) (priv : P1)
    (r : ChainAPI.Reads) (id : NodeID) (evt : Event) (w : View)
    (h : (AbstractChain.phaseCert pcall f check priv r id evt w).isSome = true) :
    ∃ msg sigs, evt = .message msg sigs ∧ pcall.msgView msg = some w := by
  unfold AbstractChain.phaseCert at h
  split at h
  · rename_i msg sigs
    split_ifs at h with hv
    · exact ⟨msg, sigs, rfl, hv⟩
    · simp at h
  · simp at h

theorem acceptPay_message (pcall : AbstractChain.PrivateCall P1) (priv : P1)
    (r : ChainAPI.Reads) (id : NodeID) (evt : Event) (w : View)
    (h : (AbstractChain.acceptPay pcall priv r id evt w).isSome = true) :
    ∃ msg sigs, evt = .message msg sigs ∧ pcall.msgView msg = some w := by
  unfold AbstractChain.acceptPay at h
  split at h
  · rename_i msg sigs
    split_ifs at h with hv
    · exact ⟨msg, sigs, rfl, hv⟩
    · simp at h
  · simp at h

theorem ownProposal_some {Nonce : Type} (pcall : AbstractChain.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (priv : P1) (vn : AbstractChain.ViewNode)
    (T : AbstractChain.Transition P1 Nonce) (w : View) (b : AbstractChain.Block)
    (h : AbstractChain.ownProposal pcall crypto priv vn T w = some b) :
    ∃ d cctx l, T.base = .local_ d cctx l ∧
      AbstractChain.ProposeSeen pcall priv vn d cctx l
        (EnumeratedNetwork.transitionEvent crypto T.base) w ∧
      ∃ qc e, cctx.interrupt () = .propose w b qc e := by
  unfold AbstractChain.ownProposal at h
  split at h
  · rename_i d cctx l hb
    split_ifs at h with hs
    split at h
    · rename_i w' b' qc e hi
      split_ifs at h with hw
      cases h; subst hw
      exact ⟨d, cctx, l, hb, by first | exact hs | (rw [hb]; exact hs), qc, e, hi⟩
    · cases h
  · cases h

theorem chain_accepted_cases {Nonce : Type} (pcall : AbstractChain.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State P1)
    (T : AbstractChain.Transition P1 Nonce) (id : NodeID)
    (nd : AbstractChain.Node) (w : View)
    (h : ((AbstractChain.nextNode pcall crypto S T id nd).views w).accepted.isSome
      = true) :
    (nd.views w).accepted.isSome = true ∨
    ∃ cctx l, T.base = .local_ id cctx l ∧
      (AbstractChain.AcceptStep pcall S.extra.priv cctx.toReads (nd.views w) id
          (EnumeratedNetwork.transitionEvent crypto T.base) w ∨
        (AbstractChain.ProposeSeen pcall S.extra.priv (nd.views w) id cctx l
            (EnumeratedNetwork.transitionEvent crypto T.base) w ∧
          ∃ b qc e, cctx.interrupt () = .propose w b qc e)) := by
  rcases T with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨d, c, l⟩
  · exact Or.inl h
  · by_cases hid : id = d ∧ id < S.nodes.length
    · obtain ⟨rfl, _⟩ := hid
      simp only [AbstractChain.nextNode, AbstractChain.nextNodeLocal,
        AbstractChain.nextViewNode, and_self, *, ite_true] at h
      by_cases ha : (nd.views w).accepted.isSome = true
      · exact Or.inl ha
      cases hop : AbstractChain.ownProposal pcall crypto S.extra.priv (nd.views w)
          ⟨.local_ id c l, abs⟩ w with
      | some b =>
        obtain ⟨d', cctx, l', hb', hs, qc, e, hi⟩ :=
          ownProposal_some pcall crypto _ _ _ w b hop
        cases hb'
        exact Or.inr ⟨_, _, rfl, Or.inr ⟨hs, b, qc, e, hi⟩⟩
      | none =>
        by_cases hp : AbstractChain.AdoptStep pcall S.extra.priv c.toReads
            (nd.views w) id
            (EnumeratedNetwork.transitionEvent crypto (.local_ id c l)) w
        · exact Or.inr ⟨c, l, rfl, Or.inl hp.1⟩
        · simp only [ha, hop, hp, Bool.false_eq_true, ite_false] at h
    · simp only [AbstractChain.nextNode, hid, ite_false] at h
      exact Or.inl h

theorem applyContext_curView (n : AbstractChainState.Node)
    (ctx : ChainStateAPI.Context) :
    n.curView ≤ (AbstractChainState.applyContext n ctx).curView ∧
    ∀ v p, ctx.entered () = some (v, p) →
      v ≤ (AbstractChainState.applyContext n ctx).curView := by
  have hopt : ∀ {α : Type} (f : AbstractChainState.Node → α → AbstractChainState.Node),
      (∀ m a, (f m a).curView = m.curView) →
      ∀ m o, (AbstractChainState.applyOpt f m o).curView = m.curView := by
    intro α f hf m o
    cases o with
    | none => rfl
    | some a => exact hf m a
  have hq : ∀ m cv, (AbstractChainState.learnQC m cv).curView = m.curView :=
    fun m cv => congrArg Prod.fst (AbstractChainState.learnQC_view m cv)
  have hpc : ∀ m c, (AbstractChainState.applyPrecommitted m c).curView = m.curView :=
    fun m c => congrArg Prod.fst (AbstractChainState.applyPrecommitted_view m c)
  have hc : ∀ m c, (AbstractChainState.applyCommitted m c).curView = m.curView :=
    fun m c => congrArg Prod.fst (AbstractChainState.applyCommitted_view m c)
  unfold AbstractChainState.applyContext
  dsimp only
  generalize hn5 : AbstractChainState.applyOpt AbstractChainState.learnQC
    (AbstractChainState.applyOpt AbstractChainState.applyCommitted
      (AbstractChainState.applyOpt AbstractChainState.applyPrecommitted
        (AbstractChainState.applyOpt AbstractChainState.applyPrepared
          (AbstractChainState.applyOpt AbstractChainState.learnQC n
            (ctx.proposalQC ())) (ctx.prepared ())) (ctx.precommitted ()))
      (ctx.committed ())) (ctx.enteredQC ()) = n5
  have h5 : n5.curView = n.curView := by
    have hp : ∀ m c, (AbstractChainState.applyPrepared m c).curView = m.curView :=
      fun m c => hq m c.2
    rw [← hn5, hopt _ hq, hopt _ hc, hopt _ hpc, hopt _ hp, hopt _ hq]
  cases he : ctx.entered () with
  | none =>
    refine ⟨by simp [AbstractChainState.applyOpt, h5], fun v p h => by cases h⟩
  | some wp =>
    have key : n5.curView ≤ (AbstractChainState.enter n5 wp).curView ∧
        wp.1 ≤ (AbstractChainState.enter n5 wp).curView := by
      unfold AbstractChainState.enter
      split_ifs with hgt
      · exact ⟨Nat.le_of_lt hgt, Nat.le_refl _⟩
      · exact ⟨Nat.le_refl _, Nat.le_of_not_gt hgt⟩
    refine ⟨h5 ▸ key.1, fun v p h => ?_⟩
    cases h
    exact key.2

theorem retarget_curView (n : AbstractChainState.Node) :
    (AbstractChainState.retarget n).curView = n.curView :=
  AbstractChainState.retarget_pres (fun m => m.curView) (fun _ _ _ => rfl) n

theorem cs_nextNode_curView {P2 Nonce : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractChainState.State P2)
    (T : AbstractChainState.Transition P2 Nonce) (id : NodeID)
    (nd : AbstractChainState.Node) :
    nd.curView ≤ (AbstractChainState.nextNode pcall crypto S T id nd).curView ∧
    ∀ ctx l, T.base = .local_ id ctx l → (∀ t, l ≠ .timeout t) →
      ∀ v p, ctx.entered () = some (v, p) →
        v ≤ (AbstractChainState.nextNode pcall crypto S T id nd).curView := by
  have hq : ∀ m o, (AbstractChainState.applyOpt AbstractChainState.learnQC m o).curView =
      m.curView := by
    intro m o; cases o with
    | none => rfl
    | some cv => exact congrArg Prod.fst (AbstractChainState.learnQC_view m cv)
  have hqc : ∀ m o,
      (AbstractChainState.applyOpt AbstractChainState.applyLearned m o).curView =
      m.curView := by
    intro m o; cases o with
    | none => rfl
    | some c => exact congrArg Prod.fst (AbstractChainState.applyLearned_view m c)
  have hen : ∀ (b : Bool) m o, (if b = true then m else
      AbstractChainState.applyOpt AbstractChainState.applyLearned m o).curView = m.curView := by
    intro b m o; split
    · rfl
    · exact hqc m o
  rcases T with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨d, c, l⟩
  · exact ⟨Nat.le_refl _, fun ctx l h => by cases h⟩
  · by_cases hid : id = d
    · subst hid
      have e : AbstractChainState.nextNode pcall crypto S ⟨.local_ id c l, abs⟩ id nd =
          AbstractChainState.nextNodeLocal pcall crypto S ⟨.local_ id c l, abs⟩ nd := by
        simp [AbstractChainState.nextNode]
      rw [e]
      unfold AbstractChainState.nextNodeLocal
      cases l with
      | timeout t =>
        refine ⟨?_, fun ctx l' h hl => by cases h; exact absurd rfl (hl t)⟩
        dsimp only
        unfold AbstractChainState.fetchedNode
        split_ifs <;> (try split) <;> (try split) <;>
          first
          | exact Nat.le_refl _
          | exact (applyContext_curView nd c).1
          | (simp only [AbstractChainState.timeoutNode, retarget_curView];
              exact (applyContext_curView nd c).1)
      | interrupt =>
        dsimp only
        simp only [← apply_ite AbstractChainState.retarget, retarget_curView]
        rw [hen, hqc, hq]
        refine ⟨(applyContext_curView nd c).1, fun ctx l' h _ v p hx => ?_⟩
        cases h
        exact (applyContext_curView nd _).2 v p hx
      | message cr src msg presigs =>
        dsimp only
        simp only [← apply_ite AbstractChainState.retarget, retarget_curView]
        rw [hen, hqc, hq]
        refine ⟨(applyContext_curView nd c).1, fun ctx l' h _ v p hx => ?_⟩
        cases h
        exact (applyContext_curView nd _).2 v p hx
    · have e : AbstractChainState.nextNode pcall crypto S ⟨.local_ d c l, abs⟩ id nd = nd := by
        simp [AbstractChainState.nextNode, hid]
      rw [e]
      refine ⟨Nat.le_refl _, fun ctx l' h => ?_⟩
      cases h; exact absurd rfl hid

theorem LStep.event' {NN A A' : Type} {crypto : Cryptosystem NN}
    {l' l : EnumeratedNetwork.LocalTransition NN} (h : InvarChain.LStep l' l)
    (d d' : NodeID) (c : A) (c' : A') {msg : Runtime.Message}
    {sigs : List Signature}
    (he : EnumeratedNetwork.transitionEvent crypto (.local_ d c l') =
      .message msg sigs) :
    EnumeratedNetwork.transitionEvent crypto (.local_ d' c' l) =
      .message msg sigs := by
  rcases h with rfl | ⟨rfl, _⟩
  · cases l' <;> simpa [EnumeratedNetwork.transitionEvent] using he
  · simp [EnumeratedNetwork.transitionEvent] at he

theorem chain_step_ctx {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n)
    {cctx : ChainAPI.Context} {lC : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (chainTr wf crypto codec st tr qy).base = .local_ id cctx lC) :
    ∃ q trctx l0, qy = some q ∧ tr.base = .local_ id trctx l0 ∧
      cctx = (HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first ∧
      InvarChain.LStep lC l0 ∧
      (∃ lS, (csTr wf crypto codec st tr qy).base = .local_ id
        (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.second
          lS ∧ InvarChain.LStep lS l0) ∧
      AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) id
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.first ∧
      AbstractChainState.QueryValid (csSt st) id
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.second := by
  obtain ⟨C1, l1, hb1, hc1, hl1⟩ := InvarChain.transition1_ctx
    (AbstractProtocol2Sum.codec1 codec) _ (AbstractProtocol2Sum.state1 st)
    (innerTr wf crypto codec st tr qy) hb (honest_nodes1 hn)
  obtain ⟨C, l0, hb0, hc0, hl0⟩ := InvarChain.transition1_ctx codec _ st
    (rTr wf crypto codec tr qy) hb1 hn
  obtain ⟨lS, hbS, hlS⟩ := transition2_fwd (AbstractProtocol2Sum.codec1 codec)
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).ctx0.first (AbstractProtocol2Sum.state1 st)
    (innerTr wf crypto codec st tr qy) hb1 (honest_nodes1 hn)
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
  have hQ := hqv.2 q rfl
  rw [htb] at hQ
  obtain ⟨trctx', htb', hC⟩ := InvarChain.rTr_ctx wf crypto codec tr q hb0
  rw [htb] at htb'
  cases htb'
  refine ⟨q, trctx, l0, rfl, htb, ?_, hl1.trans hl0, ⟨lS, ?_, hlS.trans hl0⟩, ?_, ?_⟩
  · rw [hc1, hc0, hC]
  · have := hbS; rw [hc0, hC] at this; exact this
  · rw [htb]; exact hQ.1.1
  · rw [htb]; exact hQ.1.2

theorem cs_curView_query {P2 : Type} {S : AbstractChainState.State P2} {id : NodeID}
    {evt : Event} {q : ChainStateAPI.Query} {nd : AbstractChainState.Node}
    (hn : HonestNode S.nodes id nd) (h : AbstractChainState.QueryValid S id evt q) :
    q.curView () = nd.curView := by
  unfold AbstractChainState.QueryValid ifHonest at h
  have e : S.nodes[id]? = some (some nd) := hn
  rw [e] at h
  exact h.1

theorem lockCovers_next {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    {id : NodeID} {node' : Node}
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id node') :
    LockCoversInv node' := by
  obtain ⟨n, hn, hc⟩ := nextState_honest wf pcall0 crypto codec st tr qy hn'
  have pre := (hinv.2.2.2 id n hn).2.1
  rcases hc with rfl | ⟨e1, e2⟩
  · exact pre
  intro w qc h
  rw [e1] at h
  rw [e2]
  have hmono := InvarChain.cs_nextNode_locked (csPC pcall0 codec) crypto (csSt st)
    (csTr wf crypto codec st tr qy) id n.first.second
  rcases InvarChain.chain_locked_cases _ crypto _ _ id _ w qc h with
    hold | ⟨cctx, lC, hbC, hstep⟩
  · obtain ⟨l, hl, hw⟩ := pre w qc hold
    obtain ⟨y, hy, hle⟩ := hmono.1 l hl
    exact ⟨y, hy, Nat.le_trans hw hle⟩
  obtain ⟨msg, sigs, hev, hmv⟩ := phaseCert_message _ _ _ _ _ _ _ _
    (by obtain ⟨_, _, _, _, qc0, hq0, _⟩ := hstep; rw [hq0]; rfl)
  have hstepM : AbstractChain.PrecommitStep (chainPC pcall0 codec)
      (chainSt st).extra cctx.toReads (n.first.first.views w) id
      (.message msg sigs) w := hev ▸ hstep
  rw [hbC] at hev
  obtain ⟨q, trctx, l0, rfl, htb, hcc, hlC, ⟨lS, hbS, hlS⟩, hchq, _⟩ :=
    chain_step_ctx wf pcall0 crypto codec st tr qy hqv hn hbC
  have hevJ : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs := by
    rw [htb]; exact LStep.event' hlC id id cctx trctx hev
  have hnt : ∀ t, lC ≠ .timeout t := by
    intro t ht; subst ht; simp [EnumeratedNetwork.transitionEvent] at hev
  have hntS : ∀ t, lS ≠ .timeout t :=
    InvarChain.LStep.not_timeout hlS (LStep.not_timeout' hlC hnt)
  have hpre := ((hchq.1 n.first.first (honest_nodes1 (honest_nodes1 hn))).2.2.1)
  have hstepJ : AbstractChain.PrecommitStep (chainPC pcall0 codec)
      (chainSt st).extra cctx.toReads (n.first.first.views w) id
      (EnumeratedNetwork.transitionEvent crypto tr.base) w := by
    rw [hevJ]; exact hstepM
  obtain ⟨⟨w', c, val⟩, hsome⟩ :=
    Option.isSome_iff_exists.1 ((hpre cctx.toReads).1 w hstepJ)
  obtain ⟨hmv', hcv, _⟩ := (hpre cctx.toReads).2 w' c val hsome
  rw [hevJ] at hmv'
  simp only [AbstractChain.msgViewOf, hmv, Option.some.injEq] at hmv'
  subst hmv'
  subst hcc
  obtain ⟨y, hy, hle⟩ := hmono.2 _ lS hbS hntS _ hsome (c, val) rfl
  exact ⟨y, hy, by first | (rw [← hcv]; exact hle) | (rw [hcv] at hle; exact hle)⟩

theorem entered_cover (cv w : View)
    (oc : Option (View × ValueCertificate × ViewValue))
    (ov : Option (View × ViewProof × Option (ValueCertificate × ViewValue)))
    (oe : Option (View × ViewProof))
    (hC : ∀ x, oc = some x → x.1 = w) (hV : ∀ x, ov = some x → x.1 = w)
    (hE : ∃ p, oe = some (w, p)) :
    w ≤ cv ∨ ∃ v p,
      (((oc.map fun (v, c, _) => (v + 1, HotStuffBlock.entryCommit c)).filter
          fun (e : View × ViewProof) => decide (e.1 > cv)) <|>
        ((ov.map fun (v, p, _) => (v + 1, HotStuffBlock.entryViewChange p)).filter
          fun (e : View × ViewProof) => decide (e.1 > cv)) <|>
        (oe.filter fun (e : View × ViewProof) => decide (e.1 > cv))) =
        some (v, p) ∧ w ≤ v := by
  by_cases hw : w ≤ cv
  · exact Or.inl hw
  have hw' : cv < w := Nat.lt_of_not_le hw
  right
  obtain ⟨p, rfl⟩ := hE
  cases oc with
  | some x =>
    obtain ⟨v, c, val⟩ := x
    have hv : v = w := hC _ rfl
    subst hv
    have h1 : cv < v + 1 := Nat.lt_succ_of_lt hw'
    refine ⟨v + 1, HotStuffBlock.entryCommit c, ?_, Nat.le_succ v⟩
    simp [Option.filter, h1]
  | none =>
    cases ov with
    | some x =>
      obtain ⟨v, pp, pl⟩ := x
      have hv : v = w := hV _ rfl
      subst hv
      have h1 : cv < v + 1 := Nat.lt_succ_of_lt hw'
      refine ⟨v + 1, HotStuffBlock.entryViewChange pp, ?_, Nat.le_succ v⟩
      simp [Option.filter, h1]
    | none =>
      refine ⟨w, p, ?_, Nat.le_refl _⟩
      simp [Option.filter, hw']

theorem proposal_pview {M CS : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M CS CL)) (evt : Event) (q : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    {x : View × HotStuffBlock.Block × Option ValueCertificate × ViewProof ×
      RClientsAPI.Key}
    (h : (HotStuffLogServiceImplementation.readings wf codec evt q
      chk).proposal = some x) :
    x.1 = (HotStuffLogServiceImplementation.readings wf codec evt q
      chk).pview := by
  simp only [HotStuffLogServiceImplementation.readings] at h ⊢
  split at h
  · cases h
  ·
    split_ifs at h
    all_goals
      split at h
      · obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.1 h
        split at h
        · cases h
          rfl
        · cases h
      · cases h

theorem chainInterrupt_propose
    (r : HotStuffLogServiceImplementation.Readings) {w : View}
    {b : HotStuffBlock.Block} {qc : Option ValueCertificate} {e : ViewProof}
    (h : HotStuffLogServiceImplementation.chainInterrupt r =
      .propose w b qc e) :
    ∃ x, r.proposal = some x ∧ x.1 = w := by
  unfold HotStuffLogServiceImplementation.chainInterrupt at h
  split at h
  · rename_i v b' qc' e' k hp
    cases h
    exact ⟨_, hp, rfl⟩
  · split at h
    · cases h
    · cases h

theorem acceptCovered_next {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    {id : NodeID} {node' : Node}
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id node') :
    AcceptCoveredInv node' := by
  obtain ⟨n, hn, hc⟩ := nextState_honest wf pcall0 crypto codec st tr qy hn'
  have pre := (hinv.2.2.2 id n hn).2.2.1
  rcases hc with rfl | ⟨e1, e2⟩
  · exact pre
  intro w h
  rw [e1] at h
  rw [e2]
  have hmono := cs_nextNode_curView (csPC pcall0 codec) crypto (csSt st)
    (csTr wf crypto codec st tr qy) id n.first.second
  rcases chain_accepted_cases _ crypto _ _ id _ w h with
    hold | ⟨cctx, lC, hbC, hcase⟩
  · exact Nat.le_trans (pre w hold) hmono.1
  obtain ⟨q, trctx, l0, rfl, htb, hcc, hlC, ⟨lS, hbS, hlS⟩, hchq, hcsq⟩ :=
    chain_step_ctx wf pcall0 crypto codec st tr qy hqv hn hbC
  have hcv := cs_curView_query (honest_nodes2 (honest_nodes1 hn)) hcsq
  have hnt : ∀ t, lC ≠ .timeout t := by
    intro t ht; subst ht
    rcases hcase with hstep | ⟨hs, _⟩
    · obtain ⟨msg, sigs, hev, _⟩ := acceptPay_message _ _ _ _ _ _ hstep.2
      rw [hbC] at hev
      simp [EnumeratedNetwork.transitionEvent] at hev
    · rcases hs with hs | ⟨_, hv⟩
      · simp [AbstractChain.SeesInterrupt] at hs
      · rw [hbC] at hv
        simp [AbstractChain.EntryVoteStep, AbstractChain.voteEntry,
          EnumeratedNetwork.transitionEvent] at hv
  have hntS : ∀ t, lS ≠ .timeout t :=
    InvarChain.LStep.not_timeout hlS (LStep.not_timeout' hlC hnt)
  suffices hcov : w ≤ q.first.second.curView () ∨ ∃ v p,
      (HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.second.entered ()
        = some (v, p) ∧ w ≤ v by
    rcases hcov with hle | ⟨v, p, hent, hle⟩
    · rw [hcv] at hle; exact Nat.le_trans hle hmono.1
    · exact Nat.le_trans hle (hmono.2 _ lS hbS hntS v p hent)
  subst hcc
  rcases hcase with hstep | ⟨_, b, qc, e, hi⟩
  ·
    obtain ⟨msg, sigs, hev, hmv⟩ := acceptPay_message _ _ _ _ _ _ hstep.2
    have hstepM : AbstractChain.AcceptStep (chainPC pcall0 codec)
        (chainSt st).extra.priv
        (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first.toReads
        (n.first.first.views w) id (.message msg sigs) w := hev ▸ hstep
    rw [hbC] at hev
    have hevJ : EnumeratedNetwork.transitionEvent crypto tr.base =
        .message msg sigs := by
      rw [htb]; exact LStep.event' hlC id id _ trctx hev
    obtain ⟨hcom, _, _, hent, hvc, _⟩ :=
      hchq.1 n.first.first (honest_nodes1 (honest_nodes1 hn))
    have hstepJ : AbstractChain.AcceptStep (chainPC pcall0 codec)
        (chainSt st).extra.priv
        (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first.toReads
        (n.first.first.views w) id
        (EnumeratedNetwork.transitionEvent crypto tr.base) w := by
      rw [hevJ]; exact hstepM
    have hmsg : AbstractChain.msgViewOf (chainPC pcall0 codec)
        (EnumeratedNetwork.transitionEvent crypto tr.base) = some w := by
      rw [hevJ]; exact hmv
    refine entered_cover _ w _ _ _ ?_ ?_ ((hent _).1 w hstepJ)
    · rintro ⟨v, c, val⟩ hx
      have := ((hcom _).2 v c val hx).1
      rw [hmsg] at this; cases this; rfl
    · rintro ⟨v, p, pl⟩ hx
      have := ((hvc _).2 v p pl hx).1
      rw [hmsg] at this; cases this; rfl
  ·
    obtain ⟨x, hx, hxw⟩ := chainInterrupt_propose _ hi
    have hpv := proposal_pview wf codec _ q _ hx
    rw [hxw] at hpv
    subst hpv
    simp only [HotStuffLogServiceImplementation.readings]
    split
    · rename_i v p he
      exact Or.inr ⟨v, p, he, Nat.le_refl _⟩
    · exact Or.inl (Nat.le_refl _)

theorem invarChain_next {M CS P1 P2 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy) :
    let st' := nextState wf pcall0 crypto codec st tr qy
    let ch' := st'.extra.first.first
    ChainSafe ch' ∧
    ∀ id node', HonestNode st'.nodes id node' →
      AbstractChainState.Inv (CertP (chainPC pcall0 codec) ch') (CertPL ch')
        (CertPC ch') node'.first.second ∧
      LockCoversInv node' ∧ AcceptCoveredInv node' := by
  intro st' ch'
  refine ⟨InvarChain.chainSafe_next_of_invar wf pcall0 crypto codec st tr qy hinv,
    fun id node' hn' => ⟨?_, ?_, ?_⟩⟩
  · exact InvarChain.csInv_next wf pcall0 crypto codec st tr qy hinv hqv hn'
  · exact lockCovers_next wf pcall0 crypto codec st tr qy hinv hqv hn'
  · exact acceptCovered_next wf pcall0 crypto codec st tr qy hinv hqv hn'

end InvarCover

end HotStuffLogServiceRestriction
