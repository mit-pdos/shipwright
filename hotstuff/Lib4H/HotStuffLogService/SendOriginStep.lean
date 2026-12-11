import Lib4H.HotStuffLogService.SendOrigin

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace SendOriginStep

open Measure MeasureV2 MeasureV3 ExecKey

variable {M CS P1 P2 Nonce : Type}

theorem fp_counter (n : AbstractRClients.Node) (view : View)
    (e : RClientsAPI.ExpectedQ) (i : Nat) (a : ProtocolDefinitions.Value)
    (p : ViewProof) (k : RClientsAPI.Key)
    (h : AbstractRClients.firstProposable n view e i = some (a, p, k)) :
    k.2 = e k.1 := by
  unfold AbstractRClients.firstProposable at h
  split at h
  · cases h
  · dsimp only at h
    split at h <;> split at h
    all_goals first
      | exact fp_counter n view e (i + 1) a p k h
      | rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, hk⟩ := h
        subst hk
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hc.2
termination_by n.arrivals.length - i
decreasing_by all_goals (simp_wf; omega)

theorem leader_ledger (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (q : Query)
    (hqv : LogFacts.QV pcall0 crypto codec st tr (some q)) {d : NodeID}
    {trctx : ReplicatedLogServiceAPI.Context}
    {l0 : EnumeratedNetwork.LocalTransition Nonce}
    (htb : tr.base = .local_ d trctx l0) {n n' : Node}
    (hn : HonestNode st.nodes d n)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr (some q)).nodes d n') :
    ((HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q
        trctx.checkRequest).run = false ∧
      n'.second.ledger = n.second.ledger) ∨
    n'.second.ledger = (ExecutionLedger.step wf (clSt st).extra.params.issuers 0
      n.second.ledger
      (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).decision
      (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).run).1 := by
  rw [JoinFacts.ledger_join wf pcall0 crypto codec st tr (some q) hn hn']
  obtain ⟨q', l', hq, hT, hl, -⟩ :=
    NodeCond.step_at wf pcall0 crypto codec st tr (some q) hqv htb hn
  cases hq
  unfold AbstractRClients.nextNode
  rw [hT]
  simp only [↓reduceIte]
  by_cases ht : ∃ t, l' = .timeout t
  · obtain ⟨t, rfl⟩ := ht
    left
    refine ⟨?_, by rw [NodeStep.rc_timeout _ crypto _ _ n.second hT]⟩
    rcases hl with hl | ⟨hl, -⟩
    · subst hl
      rw [htb]; rfl
    · cases hl
  · right
    rw [NodeStep.rc_ledger _ crypto _ _ n.second hT (fun t e => ht ⟨t, e⟩)]
    rfl

theorem leader_expected (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (q : Query)
    (hqv : LogFacts.QV pcall0 crypto codec st tr (some q)) {d : NodeID}
    {trctx : ReplicatedLogServiceAPI.Context}
    {l0 : EnumeratedNetwork.LocalTransition Nonce}
    (htb : tr.base = .local_ d trctx l0) {n n' : Node}
    (hn : HonestNode st.nodes d n)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr (some q)).nodes d n')
    (hcl : AbstractRClients.QueryValidHelper (clSt st) d q.second n.second)
    (src : NodeID) :
    ExecutionLedger.expected n'.second.ledger src =
      (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).expected src := by
  have hLQ := hcl.2.2.2.1
  have hexp : (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).expected =
      HotStuffLogServiceImplementation.expected wf q.second
        (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).run
        (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).decision := rfl
  rw [hexp]
  unfold HotStuffLogServiceImplementation.expected
  rcases leader_ledger wf pcall0 crypto codec st tr q hqv htb hn hn' with ⟨hr, he⟩ | he
  · rw [he, hr]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (hLQ.2.2.1 src).symm
  · rw [he]
    cases (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).run
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hLQ.2.2.1]
      unfold ExecutionLedger.step ExecutionLedger.record
      simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    · simp only [↓reduceIte]
      rw [hLQ.2.2.2.1]

theorem leader_exec (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (q : Query)
    (hqv : LogFacts.QV pcall0 crypto codec st tr (some q)) {d : NodeID}
    {trctx : ReplicatedLogServiceAPI.Context}
    {l0 : EnumeratedNetwork.LocalTransition Nonce}
    (htb : tr.base = .local_ d trctx l0) {n n' : Node}
    (hn : HonestNode st.nodes d n)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr (some q)).nodes d n')
    (hcl : AbstractRClients.QueryValidHelper (clSt st) d q.second n.second) :
    n'.second.ledger.exec =
      HotStuffLogServiceImplementation.frontier wf q.second
        (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).run
        (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).decision := by
  have hLQ := hcl.2.2.2.1
  unfold HotStuffLogServiceImplementation.frontier
  rcases leader_ledger wf pcall0 crypto codec st tr q hqv htb hn hn' with ⟨hr, he⟩ | he
  · rw [he, hr]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hLQ.2.2.2.2.2.1.symm
  · rw [he]
    cases (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).run
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hLQ.2.2.2.2.2.1]
      unfold ExecutionLedger.step ExecutionLedger.record
      simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    · simp only [↓reduceIte]
      rw [hLQ.2.2.2.2.1]

def NewSendBelow (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) : Prop :=
  ∀ u val pf b d trctx l0 n', (Ex st).send u = none →
    (Ex (nextState wf pcall0 crypto codec st tr qy)).send u = some (val, some pf) →
    AbstractChain.blockOf val = some b → tr.base = .local_ d trctx l0 →
    HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes d n' →
    n'.second.ledger.exec ≤ b.height ∨
      ¬ DecidedBlock (Ex (nextState wf pcall0 crypto codec st tr qy)) b.height b

theorem newSendBelow_holds (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hqv : LiveRef.StepQueryValid pcall0 crypto codec st tr qy) :
    NewSendBelow wf pcall0 crypto codec st tr qy := by
  intro u val pf b d trctx l0 n' h0 h1 hb htb hn'
  obtain ⟨d0, n, q, trctx0, l00, b', qc, e, k, hn, rfl, htb0, hcl, hp, hb'⟩ :=
    ProposalFresh.newSendIsProposal_of wf pcall0 crypto codec st tr _ hqv.1
      u val pf h0 h1
  rw [htb] at htb0
  cases htb0
  rw [hb'] at hb
  cases hb
  left
  rw [leader_exec wf pcall0 crypto codec st tr q hqv.1 htb hn hn' hcl]
  let r := HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest
  obtain ⟨_, _, _, _, _, _, _, hge⟩ :=
    proposal_some_height r.pentry _ (q.second.heldRequest r.pview r.expected)
      r.highQC r.pview u b qc e k hp
  exact hge

theorem newSendOrigin_of (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : LiveRef.StepQueryValid pcall0 crypto codec st tr qy) :
    SendOrigin.NewSendOrigin reqValue wf (clSt st).extra.params.issuers st
      (nextState wf pcall0 crypto codec st tr qy) := by
  intro u val pf b k h0 h1 hb hk
  obtain ⟨d, n, q, trctx, l0, b', qc, e, k', hn, hq, htb, hcl, hp, hb'⟩ :=
    ProposalFresh.newSendIsProposal_of wf pcall0 crypto codec st tr qy hqv.1
      u val pf h0 h1
  rw [hb] at hb'
  cases hb'
  subst hq
  obtain ⟨-, v', proof, hpick, hblk⟩ :=
    ProposalFresh.readings_proposal_pick wf pcall0 codec st d _ q
      trctx.checkRequest n hcl hp
  have hheld := (hinv.2.2.2 d n hn).2.2.2.2.2.2
  have hpk : ProposalFresh.PickBlockKey reqValue n.second :=
    ProposalFresh.pickBlockKey_of _ fun k hk => (hheld k hk).1
  have hkk := hpk _ _ _ _ _ _ _ hpick hblk
  rw [hk] at hkk
  cases hkk
  obtain ⟨n', hn'0, -⟩ := LedgerStep.next_honest_fwd _ _ _ st
    (rTr wf crypto codec tr (some q)) hn
  have hn' : HonestNode (nextState wf pcall0 crypto codec st tr (some q)).nodes d n' :=
    hn'0
  refine ⟨⟨d, n', hn', ?_, newSendBelow_holds wf pcall0 crypto codec st tr _ hqv
    u val pf b d trctx l0 n' h0 h1 hb htb hn'⟩, ?_⟩
  · rw [leader_expected wf pcall0 crypto codec st tr q hqv.1 htb hn hn' hcl]
    exact (fp_counter _ _ _ _ _ _ _ hpick).symm
  · intro w hw
    obtain ⟨hmem, hget⟩ := firstProposable_held _ _ _ _ _ _ _ hpick
    have hreq : b.request = some (RClientsImplementation.packRequest proof v') := by
      unfold HotStuffLogServiceImplementation.blockOn at hblk
      split at hblk
      · cases hblk; rfl
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 hblk
        rw [← e]
    have hw' : w = v' := by
      unfold HotStuffBlock.valueOf at hw
      rw [hreq] at hw
      simp only [Option.map_some, Option.some.injEq, reqValue,
        RClientsImplementation.valueOfRequest, unpackRequest_pack] at hw
      exact hw.symm
    have hsrc := hcl.2.2.2.2.2.2.2.1.1 _ hmem
    have hwf := (hheld _ hmem).2.2.2
    rw [Dafny.Map.get!, Dafny.Map.get_eq_get? _ _ hmem] at hwf
    simp only [Option.get!_some] at hwf
    rw [hget] at hwf
    exact ⟨hsrc, hw' ▸ hwf⟩

theorem newSendOriginStep_holds (wf : Runtime.Message → Bool) :
    SendOrigin.NewSendOriginStep (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce) wf := by
  intro pcall0 crypto codec st tr qy hinv hqv
  exact newSendOrigin_of wf pcall0 crypto codec st tr qy hinv.1.1 hqv

end SendOriginStep

end HotStuffLogServiceRestriction
