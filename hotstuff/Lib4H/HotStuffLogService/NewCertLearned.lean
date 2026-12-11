import Lib4H.HotStuffLogService.PrepareCoversLS
import Lib4H.HotStuffLogService.InvarCover

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace NewCertLearnedInv

open LiveClosedLS PrepareCoversInv EntryFresh

section PerNode

theorem learnQC_gain {w : View} (m : AbstractChainState.Node) (cv : AbstractChainState.QC)
    (hv : cv.1.view = w) : PrepAt w (AbstractChainState.learnQC m cv) := by
  obtain ⟨p', hp', hle, -⟩ := QcLedger.learnQC_prep m cv
  exact ⟨p', hp', hv ▸ hle⟩

theorem applyContext_gain {w : View} (n : AbstractChainState.Node) (ctx : ChainStateAPI.Context)
    (h : (∃ v qc, ctx.prepared () = some (v, qc) ∧ qc.1.view = w) ∨
      (∃ v qc, ctx.precommitted () = some (v, qc) ∧ qc.1.view = w) ∨
      (∃ v qc, ctx.committed () = some (v, qc) ∧ qc.1.view = w)) :
    PrepAt w (AbstractChainState.applyContext n ctx) := by
  unfold AbstractChainState.applyContext
  dsimp only
  refine applyOpt_pa _ enter_pa _ _ (applyOpt_pa _ learnQC_pa _ _ ?_)
  rcases h with ⟨v, qc, hp, hv⟩ | ⟨v, qc, hp, hv⟩ | ⟨v, qc, hp, hv⟩
  · refine applyOpt_pa _ applyCommitted_pa _ _ ?_
    refine applyOpt_pa _ (fun n a h => learnLock_pa _ _ (learnQC_pa _ _ h)) _ _ ?_
    rw [hp]
    exact learnQC_gain _ qc hv
  · refine applyOpt_pa _ applyCommitted_pa _ _ ?_
    rw [hp]
    exact learnLock_pa _ _ (learnQC_gain _ qc hv)
  · rw [hp]
    exact learnCommit_pa _ _ (learnLock_pa _ _ (learnQC_gain _ qc hv))

theorem cs_nextNode_gain {Private Nonce : Type} {w : View} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractChainState.State Private)
    (tr : AbstractChainState.Transition Private Nonce) {d : NodeID} {ctx : ChainStateAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce} (hb : tr.base = .local_ d ctx l)
    (hl : ∀ t, l ≠ .timeout t) (n : AbstractChainState.Node)
    (h : ∀ m, PrepAt w (AbstractChainState.applyContext m ctx)) :
    PrepAt w (AbstractChainState.nextNode pcall crypto st tr d n) := by
  rcases tr with ⟨base, abs⟩
  simp only at hb
  subst hb
  have hs : ∀ m evt now, PrepAt w (AbstractChainState.stepNode m ctx evt now) := by
    intro m evt now
    unfold AbstractChainState.stepNode
    exact pa_of_prep rfl (h m)
  simp only [AbstractChainState.nextNode, if_true]
  unfold AbstractChainState.nextNodeLocal
  cases l with
  | timeout t => exact absurd rfl (hl t)
  | interrupt =>
    dsimp only
    split <;> first
      | exact retarget_pa _ (applyOpt_pa _ applyLearned_pa _ _
          (applyOpt_pa _ learnQC_pa _ _ (hs _ _ _)))
      | exact retarget_pa _ (applyOpt_pa _ applyLearned_pa _ _ (applyOpt_pa _ applyLearned_pa _ _
          (applyOpt_pa _ learnQC_pa _ _ (hs _ _ _))))
  | message cr src msg ps =>
    dsimp only
    split <;> first
      | exact retarget_pa _ (applyOpt_pa _ applyLearned_pa _ _
          (applyOpt_pa _ learnQC_pa _ _ (hs _ _ _)))
      | exact retarget_pa _ (applyOpt_pa _ applyLearned_pa _ _ (applyOpt_pa _ applyLearned_pa _ _
          (applyOpt_pa _ learnQC_pa _ _ (hs _ _ _))))

end PerNode

section ChainSide

variable {Pr Nonce : Type}

theorem chain_views_local' (pcall : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State Pr)
    (T : AbstractChain.Transition Pr Nonce) (id : NodeID) (nd : AbstractChain.Node) (w : View)
    {cctx : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : T.base = .local_ id cctx l) (hlt : id < S.nodes.length) :
    (AbstractChain.nextNode pcall crypto S T id nd).views w =
      AbstractChain.nextViewNode pcall crypto S nd.time T w (nd.views w) := by
  rcases T with ⟨base, abs⟩
  simp only at hb
  subst hb
  simp only [AbstractChain.nextNode, AbstractChain.nextNodeLocal, and_self, hlt, ite_true]

theorem chain_gain (pcall : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State Pr)
    (T : AbstractChain.Transition Pr Nonce) (id : NodeID) (nd : AbstractChain.Node) (w : View)
    {cctx : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : T.base = .local_ id cctx l) (hlt : id < S.nodes.length)
    (hold : ¬ HasCert nd w) (hnew : HasCert (AbstractChain.nextNode pcall crypto S T id nd) w) :
    AbstractChain.PrepareStep pcall S.extra.priv cctx.toReads (nd.views w) id
        (EnumeratedNetwork.transitionEvent crypto T.base) w ∨
      AbstractChain.PrecommitStep pcall S.extra cctx.toReads (nd.views w) id
        (EnumeratedNetwork.transitionEvent crypto T.base) w ∨
      AbstractChain.CommitStep pcall S.extra cctx.toReads (nd.views w) id
        (EnumeratedNetwork.transitionEvent crypto T.base) w := by
  unfold HasCert at hold hnew
  rw [chain_views_local' pcall crypto S T id nd w hb hlt] at hnew
  rcases T with ⟨base, abs⟩
  simp only at hb
  subst hb
  simp only [AbstractChain.nextViewNode] at hnew ⊢
  have key : ∀ {α : Type} {c : Prop} [Decidable c] {a b : Option α},
      (if c then a else b).isSome = true → ¬ c → b.isSome = true := by
    intro α c _ a b h hc; rwa [if_neg hc] at h
  rcases hnew with hn | hn | hn
  · by_cases hc : AbstractChain.PrepareStep pcall S.extra.priv cctx.toReads (nd.views w) id
        (EnumeratedNetwork.transitionEvent crypto (.local_ id cctx l)) w
    · exact Or.inl hc
    · exact absurd (Or.inl (key hn fun h => hc h.1)) hold
  · by_cases hc : AbstractChain.PrecommitStep pcall S.extra cctx.toReads (nd.views w) id
        (EnumeratedNetwork.transitionEvent crypto (.local_ id cctx l)) w
    · exact Or.inr (Or.inl hc)
    · exact absurd (Or.inr (Or.inl (key hn fun h => hc h.1))) hold
  · by_cases hc : AbstractChain.CommitStep pcall S.extra cctx.toReads (nd.views w) id
        (EnumeratedNetwork.transitionEvent crypto (.local_ id cctx l)) w
    · exact Or.inr (Or.inr hc)
    · exact absurd (Or.inr (Or.inr (key hn hc))) hold

theorem phaseCert_msg (pcall : AbstractChain.PrivateCall Pr) {priv : Pr} {r : ChainAPI.Reads}
    {id : NodeID} {evt : Event} {w : View} {f check}
    (h : (AbstractChain.phaseCert pcall f check priv r id evt w).isSome = true) :
    AbstractChain.msgViewOf pcall evt = some w ∧ ∃ msg sigs, evt = .message msg sigs := by
  unfold AbstractChain.phaseCert at h
  split at h
  · rename_i msg sigs
    split at h
    · exact ⟨by assumption, msg, sigs, rfl⟩
    · simp at h
  · simp at h

theorem commitCert_msg (pcall : AbstractChain.PrivateCall Pr) {priv : Pr} {r : ChainAPI.Reads}
    {id : NodeID} {evt : Event} {w : View}
    (h : (AbstractChain.commitCert pcall priv r id evt w).isSome = true) :
    AbstractChain.msgViewOf pcall evt = some w ∧ ∃ msg sigs, evt = .message msg sigs := by
  unfold AbstractChain.commitCert at h
  split at h
  · rename_i msg sigs
    split at h
    · exact ⟨by assumption, msg, sigs, rfl⟩
    · simp at h
  · simp at h

theorem step_msg (pcall : AbstractChain.PrivateCall Pr) {ex : AbstractChain.ExtraState Pr}
    {r : ChainAPI.Reads} {vn : AbstractChain.ViewNode} {id : NodeID} {evt : Event} {w : View}
    (h : AbstractChain.PrepareStep pcall ex.priv r vn id evt w ∨
      AbstractChain.PrecommitStep pcall ex r vn id evt w ∨
      AbstractChain.CommitStep pcall ex r vn id evt w) :
    AbstractChain.msgViewOf pcall evt = some w ∧ ∃ msg sigs, evt = .message msg sigs := by
  rcases h with h | h | h
  · exact phaseCert_msg pcall h.2
  · obtain ⟨-, -, -, -, qc, hqc, -⟩ := h
    exact phaseCert_msg pcall (by rw [hqc]; rfl)
  · obtain ⟨-, -, ⟨qc, hqc, -⟩, -⟩ := h
    exact commitCert_msg pcall (by rw [hqc]; rfl)

end ChainSide

variable {M CS P1 P2 Nonce : Type}

section step

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem newCertLearned_holds (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy) :
    NewCertLearned wf pcall0 crypto codec st tr qy := by
  intro id N hN w hold hnew
  cases hbC : (JoinStep.chainTr wf crypto codec st tr qy).base with
  | global g =>
    exfalso; apply hold
    simpa [AbstractChain.nextNode, hbC] using hnew
  | local_ d cctx lC =>
    by_cases hc : id = d ∧ id < (chainSt st).nodes.length
    · obtain ⟨rfl, hlt⟩ := hc
      have hstep := chain_gain _ crypto _ _ id _ w hbC hlt hold hnew
      obtain ⟨hmw, msg, sigs, hE⟩ := step_msg _ hstep
      obtain ⟨q, trctx, l0, rfl, htb, hcc, hL, ⟨lS, hbS, hLS⟩, hQ, -⟩ :=
        InvarCover.chain_step_ctx wf pcall0 crypto codec st tr _ hq.1 hN hbC
      rw [hbC] at hE hmw hstep
      have hlC : ∃ cr src ps, lC = .message cr src msg ps := by
        cases lC with
        | interrupt => simp [EnumeratedNetwork.transitionEvent] at hE
        | timeout t => simp [EnumeratedNetwork.transitionEvent] at hE
        | message cr src m ps =>
          simp only [EnumeratedNetwork.transitionEvent, Event.message.injEq] at hE
          exact ⟨cr, src, ps, by rw [hE.1]⟩
      obtain ⟨cr, src, ps, rfl⟩ := hlC
      have hl0 : l0 = .message cr src msg ps := by
        rcases hL with h | ⟨h, -⟩
        · exact h.symm
        · cases h
      subst hl0
      have hev : EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ id cctx
            (EnumeratedNetwork.LocalTransition.message cr src msg ps)) =
          EnumeratedNetwork.transitionEvent crypto tr.base := by
        rw [htb]; rfl
      rw [hev] at hstep hmw
      have hlS : ∀ t, lS ≠ .timeout t := by
        intro t ht
        subst ht
        rcases hLS with h | ⟨h, -⟩ <;> cases h
      refine cs_nextNode_gain _ crypto _ _ hbS hlS _ (fun m => applyContext_gain m _ ?_)
      have hv := hQ.1 N.first.first (honest_nodes1 (honest_nodes1 hN))
      subst hcc
      rcases hstep with hs | hs | hs
      · obtain ⟨⟨w', c, val⟩, hx⟩ := Option.isSome_iff_exists.mp ((hv.2.1 _).1 w hs)
        obtain ⟨hmw', hcw, -⟩ := (hv.2.1 _).2 w' c val hx
        rw [hmw] at hmw'
        cases hmw'
        exact Or.inl ⟨_, (c, val), hx, hcw⟩
      · obtain ⟨⟨w', c, val⟩, hx⟩ := Option.isSome_iff_exists.mp ((hv.2.2.1 _).1 w hs)
        obtain ⟨hmw', hcw, -⟩ := (hv.2.2.1 _).2 w' c val hx
        rw [hmw] at hmw'
        cases hmw'
        exact Or.inr (Or.inl ⟨_, (c, val), hx, hcw⟩)
      · obtain ⟨⟨w', c, val⟩, hx⟩ :=
          Option.isSome_iff_exists.mp (((hv.1 _).1).2 ⟨w, hmw, hs⟩)
        obtain ⟨hmw', hcw, -⟩ := (hv.1 _).2 w' c val hx
        rw [hmw] at hmw'
        cases hmw'
        exact Or.inr (Or.inr ⟨_, (c, val), hx, hcw⟩)
    · exfalso; apply hold
      simpa [AbstractChain.nextNode, hbC, hc] using hnew

theorem prepareCoversLS_next' (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (h : PrepareCoversLS st) : PrepareCoversLS (nextState wf pcall0 crypto codec st tr qy) :=
  prepareCoversLS_next wf pcall0 crypto codec st tr qy
    (newCertLearned_holds wf pcall0 crypto codec st tr qy hq) h

theorem pair_next' (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (h : PrecommitCovers.PrecommitQ st ∧ PrepareCoversLS st) :
    PrecommitCovers.PrecommitQ (nextState wf pcall0 crypto codec st tr qy) ∧
      PrepareCoversLS (nextState wf pcall0 crypto codec st tr qy) :=
  pair_next wf pcall0 crypto codec st tr qy hq
    (newCertLearned_holds wf pcall0 crypto codec st tr qy hq) h

end step

end NewCertLearnedInv

end HotStuffLogServiceRestriction
