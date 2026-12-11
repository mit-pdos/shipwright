import Lib4H.HotStuffLogService.LedgerCover

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace NodesFoldStep

variable {M CS P1 P2 Nonce : Type}

def NodesFold (wf : Runtime.Message → Bool) (st : State P1 P2) : Prop :=
  ∀ id n, HonestNode st.nodes id n →
    ReplicatedLogServiceRestriction.ExecOk wf (logOf reqValue st)
      st.extra.second.params.issuers n.second.ledger

theorem record_get (l : ExecutionLedger.Ledger) (k : SeqNum) (v : ViewValue)
    (hnot : k ∉ l.log) (hge : k ≥ l.low) :
    (ExecutionLedger.record l (some (k, v))).log.get? k = some v := by
  have hc : l.log.contains k = false := by
    cases h : l.log.contains k
    · rfl
    · exact absurd ((Dafny.Map.mem_iff_get?_isSome _ _).2 h) hnot
  unfold ExecutionLedger.record
  simp only [Option.isSome_some, Option.get!_some, hc, hge, decide_true,
    Bool.and_self, Bool.not_false, ↓reduceIte, Dafny.Map.get?_insert_eq]

theorem nodesFold_init {pcall0 : PrePrivateCall M CS CL P1 P2}
    {st : State P1 P2} (wf : Runtime.Message → Bool)
    (hi : ChildInit pcall0 st) : NodesFold wf st := by
  intro id n hn
  obtain ⟨-, -, h3⟩ := node_init hi hn
  rw [h3]
  refine ⟨ReplicatedLogServiceRestriction.fold_size _ _ _ _, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro k hk
    simp [AbstractRClients.initNode, ExecutionLedger.init,
      Dafny.Map.empty] at hk
  · intro k hk
    simp [AbstractRClients.initNode, ExecutionLedger.init,
      Dafny.Map.empty] at hk
  · simp [AbstractRClients.initNode, ExecutionLedger.init]
  · intro k hk
    simp [AbstractRClients.initNode, ExecutionLedger.init] at hk
  · intro k hk
    simp [AbstractRClients.initNode, ExecutionLedger.init] at hk
  · intro src hsrc
    have hf : AbstractReplicatedLogService.fold wf (logOf reqValue st)
        st.extra.second.params.issuers
        AbstractRClients.initNode.ledger.exec =
        AbstractReplicatedLogService.initLogged
          st.extra.second.params.issuers := rfl
    rw [hf]
    simp only [AbstractReplicatedLogService.initLogged]
    rw [getElem!_pos _ src (by simpa using hsrc)]
    simp [ExecutionLedger.expected, AbstractRClients.initNode,
      ExecutionLedger.init, Dafny.Map.empty]

theorem cl_ledger_cases (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy)
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n) :
    (AbstractRClients.nextNode (clPC pcall0 codec) crypto (clSt st)
      (JoinStep.clTr wf crypto codec st tr qy) id n.second).ledger =
      n.second.ledger ∨
    ∃ d run, (AbstractRClients.nextNode (clPC pcall0 codec) crypto (clSt st)
      (JoinStep.clTr wf crypto codec st tr qy) id n.second).ledger =
      (ExecutionLedger.step wf st.extra.second.params.issuers 0
        n.second.ledger d run).1 := by
  unfold AbstractRClients.nextNode
  rcases hb : (JoinStep.clTr wf crypto codec st tr qy).base with
    g | ⟨dest, c, l⟩
  · exact Or.inl rfl
  simp only
  by_cases hd : id = dest
  · simp only [hd, ↓reduceIte]
    subst hd
    by_cases hto : ∃ t, l = .timeout t
    · obtain ⟨t, rfl⟩ := hto
      rw [NodeStep.rc_timeout _ crypto _ _ n.second hb]
      exact Or.inl rfl
    · rw [NodeStep.rc_ledger _ crypto _ _ n.second hb
        (fun t e => hto ⟨t, e⟩)]
      obtain ⟨q, trctx, l0, _, htb, hc, -⟩ :=
        LedgerStep.clCtx_at wf pcall0 crypto codec st tr qy hqv hb hn
      subst hc
      exact Or.inr ⟨_, _, rfl⟩
  · simp only [hd, ↓reduceIte, true_or]

theorem nodesFold_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy)
    (hfold : NodesFold wf st) :
    NodesFold wf (nextState wf pcall0 crypto codec st tr qy) := by
  intro id node' hn'
  set st' := nextState wf pcall0 crypto codec st tr qy with hst'
  have hI : st'.extra.second.params.issuers =
      st.extra.second.params.issuers := by
    rw [hst', JoinStep.cl_extra_eq]
  rw [hI]
  obtain ⟨n, hn, -, -, e3⟩ :=
    JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  have hstab : ∀ m b, DecidedBlock st.extra.first.first m b →
      DecidedBlock st'.extra.first.first m b := by
    rw [hst', JoinStep.chain_extra_eq]
    obtain ⟨hc, hm⟩ := nextBase_grows (chainPC pcall0 codec) crypto
      (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy)
    exact fun m b h => decidedBlock_mono hc hm h
  have huniq' := (InvarAuthStep.decidedUnique_next wf pcall0 crypto codec st
    tr qy hinv).2
  have hfm := LedgerStep.frontierMax_mono wf pcall0 crypto codec st tr qy
  have hext : ReplicatedLogServiceRestriction.LogExtends (logOf reqValue st)
      (logOf reqValue st') := by
    intro k hk
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk
    have hv' := logOf_mono _ st st' hstab huniq' hfm k v hv
    refine ⟨?_, ?_⟩
    · show (logOf reqValue st' k).isSome = true
      rw [hv']; rfl
    · rw [hv, hv']
  have hold := hfold id n hn
  have hlog := LedgerStep.ledgerLogged_next wf pcall0 crypto codec st tr qy
    hinv hqv hn'
  have hcases := cl_ledger_cases wf pcall0 crypto codec st tr qy hqv hn
  rw [← e3] at hcases
  rcases hcases with e | ⟨d, run, e⟩
  · rw [e]
    exact ReplicatedLogServiceRestriction.execOk_extend wf _ _ _ _ hold hext
  · rw [e]
    refine (ReplicatedLogServiceRestriction.stepOk wf _ _ _ 0 _ d run hold
      hext ?_).1
    rintro ⟨hs, hnot, hge⟩
    obtain ⟨⟨k, v⟩, rfl⟩ := Option.isSome_iff_exists.1 hs
    simp only [Option.get!_some] at hnot hge ⊢
    have hget : node'.second.ledger.log.get? k = some v := by
      rw [e, LedgerCover.step_log_eq]
      exact record_get _ k v hnot hge
    have hk := hlog k v hget
    refine ⟨?_, ?_⟩
    · show (logOf reqValue st' k).isSome = true
      rw [hk]; rfl
    · rw [hk]; rfl

end NodesFoldStep

end HotStuffLogServiceRestriction
