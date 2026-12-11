import Lib4H.HotStuffLogService.LedgerStep
import Lib4H.HotStuffLogService.LogFacts

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace NodeCond

open JoinStep

variable {M CS P1 P2 Nonce : Type}

theorem clTr_dest (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) {d : NodeID}
    {trctx : ReplicatedLogServiceAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d trctx l) :
    ∃ c l', (clTr wf crypto codec st tr qy).base = .local_ d c l' ∧
      InvarChain.LStep l' l := by
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  simp only [clTr, AbstractProtocol2Sum.transition2,
    AbstractProtocol2Sum.wrapTransition, rTr, ProofBuilder.restrictTransition]
  split_ifs
  · obtain ⟨l', e, hl⟩ := InvarChain.lockstep2_local codec d _ l
    exact ⟨_, l', e, hl⟩
  · obtain ⟨l', e, hl⟩ := InvarChain.lockstep2_local codec d _ l
    exact ⟨_, l', e, hl⟩

theorem step_at (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy) {d : NodeID}
    {trctx : ReplicatedLogServiceAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d trctx l) {n : Node}
    (hn : HonestNode st.nodes d n) :
    ∃ q l', qy = some q ∧
      (clTr wf crypto codec st tr qy).base =
        .local_ d (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).second
          l' ∧
      InvarChain.LStep l' l ∧
      AbstractChain.NowCommitOk (chainPC pcall0 codec) (chainSt st)
        n.first.first d (EnumeratedNetwork.transitionEvent crypto tr.base)
        q.first.first.nowCommit ∧
      AbstractChainState.QueryValidHelper
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.second
        n.first.second ∧
      AbstractRClients.QueryValidHelper (clSt st) d q.second n.second ∧
      AbstractChain.CheckAnySecure (chainPC pcall0 codec) (chainSt st) := by
  obtain ⟨c, l', hT, hl⟩ := clTr_dest wf crypto codec st tr qy hb
  obtain ⟨q, trctx', l0, hq, htb, hc, hch, hcs, hcl⟩ :=
    LedgerStep.clCtx_at wf pcall0 crypto codec st tr qy hqv hT hn
  rw [hb] at htb
  cases htb
  subst hc
  exact ⟨q, l', hq, hT, hl,
    (hch.1 n.first.first (honest_nodes1 (honest_nodes1 hn))).1, hcs, hcl,
    hch.2.2.2.2.1⟩

theorem rec_eq (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters)) (st : State P1 P2)
    (hinv : Invar wf pcall0 crypto codec st) {d : NodeID} {n : Node}
    (hn : HonestNode st.nodes d n) (q : Query) (evt : Event)
    (hch : AbstractChain.NowCommitOk (chainPC pcall0 codec) (chainSt st)
      n.first.first d evt q.first.first.nowCommit)
    (hcs : AbstractChainState.QueryValidHelper evt q.first.second
      n.first.second)
    (hcl : AbstractRClients.QueryValidHelper (clSt st) d q.second n.second)
    (hsec : AbstractChain.CheckAnySecure (chainPC pcall0 codec) (chainSt st))
    (ast : HSLedgerLogService.State (Private P1 P2))
    (hast : ast.extra = interpretExtra pcall0 params codec st)
    (chk : ReplicatedLogServiceAPI.CheckQ) :
    (HotStuffLogServiceImplementation.readings wf codec evt q chk).decision =
      HSLedgerLogService.recorded ((interpretPrivateCall wf pcall0) codec) ast
        d evt chk :=
  (decision_eq wf codec evt q chk (chainPC pcall0 codec) (chainSt st)
    (clSt st) d n hch hcs hcl).trans
    (recorded_eq wf pcall0 codec params st hsec hinv.2.1 hn
      (hinv.2.2.2 d n hn).1 ast hast evt chk).symm

theorem next_at (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) {d : NodeID} {n : Node}
    (hn : HonestNode st.nodes d n) :
    ∃ n', HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes d n' ∧
      n'.second = AbstractRClients.nextNode (clPC pcall0 codec) crypto
        (clSt st) (clTr wf crypto codec st tr qy) d n.second := by
  obtain ⟨n', hn', -⟩ := LedgerStep.next_honest_fwd _ _ _ st
    (rTr wf crypto codec tr qy) hn
  obtain ⟨m, hm, -, -, e3⟩ :=
    JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  have hmn : m = n := LogFacts.honest_unique hm hn
  subst hmn
  exact ⟨n', hn', e3⟩

theorem relayed_spec (crypto : Cryptosystem Nonce) (st st' : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) {d : NodeID}
    {trctx : ReplicatedLogServiceAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d trctx l) {n n' : Node}
    (hn : HonestNode st.nodes d n) (hn' : HonestNode st'.nodes d n') :
    (∀ k, relayedOf st st' tr = some k →
      k ∈ n'.second.held ∧ k ∉ n.second.held) ∧
    ((∃ k, k ∈ n'.second.held ∧ k ∉ n.second.held) →
      HotStuffLogServiceImplementation.run
        (EnumeratedNetwork.transitionEvent crypto tr.base) = true →
      (relayedOf st st' tr).isSome = true) := by
  have g1 : st.nodes[d]!.get! = n := (honestNode_iff_get!.1 hn).2.2
  have g2 : st'.nodes[d]!.get! = n' := (honestNode_iff_get!.1 hn').2.2
  unfold relayedOf
  rw [hb]
  cases l with
  | message cr src msg ps =>
    simp only [g1, g2]
    refine ⟨fun k hk => ?_, fun hex _ => ?_⟩
    · split at hk
      · rename_i h
        cases hk
        exact Classical.choose_spec h
      · cases hk
    · rw [dif_pos hex]
      rfl
  | interrupt =>
    refine ⟨fun k hk => (by cases hk), fun _ hrun => ?_⟩
    cases hrun
  | timeout t =>
    refine ⟨fun k hk => (by cases hk), fun _ hrun => ?_⟩
    cases hrun

theorem node_condition (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (params : List (Option ImplParameters))
    (I : Cryptosystem Nonce → Codec.Bytes (Message M CS CL) →
      State P1 P2 → Prop)
    (hI : ∀ st, I crypto codec st → Invar wf pcall0 crypto codec st) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionNode
    crypto codec (childSpec (M := M) (CS := CS) (P1 := P1)
      (P2 := P2) (Nonce := Nonce)).ctx0
    (HotStuffLogServiceImplementation.context wf) I
    (refinement wf pcall0 params crypto).refst
    (refinement wf pcall0 params crypto).refn
    (refinement wf pcall0 params crypto).reftr
    ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).extra' crypto codec pcall0)
    ((aVx (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf).extra' crypto codec (interpretPrivateCall wf pcall0))
    ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).node' crypto codec pcall0)
    ((aVx (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf).node' crypto codec (interpretPrivateCall wf pcall0))
    (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).Tickp
    ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).Qyp crypto codec pcall0)
    (fun ast atr => AbstractReplicatedLogService.ContextStep ast atr) := by
  intro st tr0 query id h
  obtain ⟨hI', hqv, hid, hsome, hctx⟩ := h
  have hinv := hI st hI'
  have hn : HonestNode st.nodes id (st.nodes[id]!.get hsome) :=
    honestNode_iff_get.2 ⟨⟨hid, hsome⟩, rfl⟩
  generalize st.nodes[id]!.get hsome = n at hn ⊢
  obtain ⟨base, abs⟩ := tr0
  cases base with
  | global g => rfl
  | local_ d trctx l =>
    set tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2) := ⟨.local_ d trctx l, abs⟩ with htr
    have hb : tr.base = .local_ d trctx l := rfl
    let ast := ProofBuilder.semiInterpretStateExtra codec
      (refinement wf pcall0 params crypto).refst
      (refinement wf pcall0 params crypto).refn st
    let atr : AbstractReplicatedLogService.Transition (Private P1 P2) Nonce :=
      { base := tr.base,
        abs := (refinement wf pcall0 params crypto).reftr crypto codec st tr
          query }
    have hbase : atr.base = .local_ d trctx l := rfl
    show ({ ledger :=
              (AbstractRClients.nextNode (clPC pcall0 codec) crypto (clSt st)
                (clTr wf crypto codec st tr query) id n.second).ledger,
            held :=
              (AbstractRClients.nextNode (clPC pcall0 codec) crypto (clSt st)
                (clTr wf crypto codec st tr query) id n.second).held.keys } :
          HSLedgerLogService.Node) =
      HSLedgerLogService.nextNode wf ((interpretPrivateCall wf pcall0) codec)
        crypto ast atr id
        { ledger := n.second.ledger, held := n.second.held.keys }
    by_cases hd : d = id
    · subst hd
      obtain ⟨q, l', hq, hT, hl, hch, hcs, hcl, hsec⟩ :=
        step_at wf pcall0 crypto codec st tr query hqv hb hn
      subst hq
      have hrec := rec_eq wf pcall0 crypto codec params st hinv hn q
        (EnumeratedNetwork.transitionEvent crypto tr.base) hch hcs hcl hsec
        ast rfl trctx.checkRequest
      have hTc : InvarAuthStep.TargetCtx st (.local_ d trctx l) :=
        InvarAuthStep.targetCtx_of wf pcall0 params crypto codec st atr hctx
      obtain ⟨n', hn', e'⟩ :=
        next_at wf pcall0 crypto codec st tr (some q) hn
      have hloc : n'.second = AbstractRClients.nextNodeLocal (clPC pcall0 codec)
          crypto (clSt st) (clTr wf crypto codec st tr (some q)) n.second := by
        rw [e']
        unfold AbstractRClients.nextNode
        rw [hT]
        simp only [↓reduceIte]
      obtain ⟨hr1, hr2⟩ := relayed_spec crypto st
        (nextState wf pcall0 crypto codec st tr (some q)) tr hb hn hn'
      rw [hloc] at hr1 hr2
      have key := NodeStep.rclients_step wf pcall0 crypto codec q (clSt st)
        (clTr wf crypto codec st tr (some q)) ast atr hbase hT hl n.second
        hcl.2.2.2.2.2.2.2.1 hcl.2.2.2.2.2.2.2.2 rfl hrec hr1 hr2
        (hTc ⟨n, hn⟩).1.2.2.1
      unfold AbstractRClients.nextNode HSLedgerLogService.nextNode
      rw [hT, hbase]
      simp only [↓reduceIte]
      exact key
    · obtain ⟨c, l', hT, -⟩ := clTr_dest wf crypto codec st tr query hb
      unfold AbstractRClients.nextNode HSLedgerLogService.nextNode
      rw [hT, hbase]
      simp only [hd, Ne.symm hd, ↓reduceIte]

end NodeCond

end HotStuffLogServiceRestriction
