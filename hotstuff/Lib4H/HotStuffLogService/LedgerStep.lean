import Lib4H.HotStuffLogService.InvarAuthStep
import Lib4H.HotStuffLogService.Recorded
import Lib4H.HotStuffLogService.NodeStep
import Lib4H.HotStuffLogService.LogStep

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LedgerStep

theorem executeOne_log (wf : Runtime.Message → Bool) (size : NodeID)
    (l : ExecutionLedger.Ledger) :
    (ExecutionLedger.executeOne wf size l).1.log = l.log :=
  (ExecutionLedger.executeOneWith_log wf size l (l.log.get! l.exec)).1

theorem execute_log (wf : Runtime.Message → Bool) (size : NodeID)
    (stop : SeqNum) (b : Nat) : ∀ l : ExecutionLedger.Ledger,
    (ExecutionLedger.execute wf size l b stop).1.log = l.log := by
  induction b with
  | zero =>
    intro l
    unfold ExecutionLedger.execute
    simp
  | succ b ih =>
    intro l
    unfold ExecutionLedger.execute
    split
    · rfl
    · have h1 := executeOne_log wf size l
      rcases e : ExecutionLedger.executeOne wf size l with ⟨l1, cs, ks⟩
      rw [e] at h1
      simp only [Nat.add_sub_cancel]
      have h2 := ih l1
      rcases e2 : ExecutionLedger.execute wf size l1 b stop with ⟨l2, cs', ks'⟩
      rw [e2] at h2
      simp only at h2 ⊢
      rw [h2, h1]

theorem step_log (wf : Runtime.Message → Bool) (size : NodeID)
    (period : SeqNum) (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision)
    (run : Bool) (k : SeqNum) (v : ViewValue)
    (h : (ExecutionLedger.step wf size period l d run).1.log.get? k = some v) :
    l.log.get? k = some v ∨ d = some (k, v) := by
  have hrec : (ExecutionLedger.step wf size period l d run).1.log =
      (ExecutionLedger.record l d).log := by
    unfold ExecutionLedger.step
    split
    · exact execute_log wf size _ _ _
    · rfl
  rw [hrec] at h
  unfold ExecutionLedger.record at h
  split at h
  · rename_i hc
    simp only at h
    rw [Dafny.Map.get?_insert_eq] at h
    split at h
    · rename_i hk
      right
      cases d with
      | none => simp at hc
      | some dv =>
        obtain ⟨k', v'⟩ := dv
        simp only [Option.get!_some] at hk h
        cases h; subst hk; rfl
    · exact Or.inl h
  · exact Or.inl h

theorem next_honest_fwd {E T N C Nonce : Type}
    (tickOk : ProofBuilder.AbstractState E N → Prop)
    (ne : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → E)
    (nn : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (st : ProofBuilder.AbstractState E N)
    (tr : AbstractNetwork.Transition C Nonce T) {id : NodeID} {n : N}
    (h : HonestNode st.nodes id n) :
    ∃ n', HonestNode (ProofBuilder.next tickOk ne nn st tr).nodes id n' ∧
      (n' = n ∨ n' = nn st tr id n) := by
  unfold ProofBuilder.next
  split_ifs
  · exact ⟨n, h, Or.inl rfl⟩
  · rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨d, c, l⟩
    · cases g <;> exact ⟨n, h, Or.inl rfl⟩
    · refine ⟨nn st ⟨.local_ d c l, abs⟩ id n, ?_, Or.inr rfl⟩
      have hl : id < st.nodes.length := HonestNode.lt h
      have hn : st.nodes[id] = some n := by
        unfold HonestNode at h
        rw [List.getElem?_eq_getElem hl] at h
        exact Option.some.inj h
      show (ProofBuilder.nextNodes nn st _)[id]? = _
      simp only [ProofBuilder.nextNodes, Dafny.Seq.gen, List.getElem?_ofFn]
      rw [dif_pos hl]
      simp [hn]

theorem cs_frontier_ge {P2 Nonce : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractChainState.State P2)
    (tr : AbstractChainState.Transition P2 Nonce) (id : NodeID)
    (n : AbstractChainState.Node) :
    n.frontier ≤ (AbstractChainState.nextNode pcall crypto st tr id n).frontier := by
  unfold AbstractChainState.nextNode
  cases hb : tr.base with
  | global g => exact Nat.le_refl _
  | local_ dest ctx l =>
    simp only
    split_ifs
    · rw [AbstractChainState.nextNodeLocal_frontier pcall crypto st tr n dest ctx l
        hb]
      split_ifs <;> omega
    · exact Nat.le_refl _

theorem foldl_frontier_le (l : List (Option Node)) (acc M : Nat)
    (hacc : acc ≤ M) (h : ∀ n, some n ∈ l → n.first.second.frontier ≤ M) :
    l.foldl (fun m o => match o with
      | some n => max m n.first.second.frontier
      | none => m) acc ≤ M := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons o l ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun n hn => h n (List.mem_cons_of_mem _ hn))
    cases o with
    | none => exact hacc
    | some n => exact Nat.max_le.2 ⟨hacc, h n (List.mem_cons_self ..)⟩

variable {M CS P1 P2 Nonce : Type}

theorem frontierMax_mono (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    frontierMax st.nodes ≤
      frontierMax (nextState wf pcall0 crypto codec st tr qy).nodes := by
  unfold frontierMax
  apply foldl_frontier_le _ 0 _ (Nat.zero_le _)
  intro n hmem
  obtain ⟨id, hid⟩ := List.mem_iff_getElem?.1 hmem
  obtain ⟨n', hn', hc⟩ := next_honest_fwd _ _ _ st (rTr wf crypto codec tr qy)
    (show HonestNode st.nodes id n from hid)
  refine Nat.le_trans ?_ (frontier_le_max hn')
  rcases hc with rfl | rfl
  · exact Nat.le_refl _
  · rw [JoinStep.childNode_eq]
    exact cs_frontier_ge _ crypto _ _ id _

theorem clCtx_at (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    {d : NodeID} {c : RClientsAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : (JoinStep.clTr wf crypto codec st tr qy).base = .local_ d c l)
    {n : Node} (hn : HonestNode st.nodes d n) :
    ∃ q trctx l0, qy = some q ∧ tr.base = .local_ d trctx l0 ∧
      c = (HotStuffLogServiceImplementation.context wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).second ∧
      AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.first ∧
      AbstractChainState.QueryValidHelper
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.second
        n.first.second ∧
      AbstractRClients.QueryValidHelper (clSt st) d q.second n.second := by
  obtain ⟨C, l0, hb0, hc0⟩ := JoinStep.transition2_local _ _ _ _ h hn
  obtain ⟨q, trctx, hq, htb, hC, h1, h2, h3⟩ :=
    JoinStep.rTrCtx_at wf pcall0 crypto codec st tr qy hqv hb0 hn
  exact ⟨q, trctx, l0, hq, htb, by rw [hc0, hC], h1, h2, h3⟩

theorem cl_nextNode_log {Nonce : Type} (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractRClients.State)
    (tr : AbstractRClients.Transition Nonce) (id : NodeID)
    (n : AbstractRClients.Node) (k : SeqNum) (v : ViewValue)
    (h : (AbstractRClients.nextNode pcall crypto st tr id n).ledger.log.get? k =
      some v) :
    n.ledger.log.get? k = some v ∨
      ∃ c l, tr.base = .local_ id c l ∧ c.record () = some (k, v) := by
  unfold AbstractRClients.nextNode at h
  cases hb : tr.base with
  | global g => rw [hb] at h; exact Or.inl h
  | local_ dest c l =>
    rw [hb] at h
    simp only at h
    by_cases hd : id = dest
    · simp only [hd, ↓reduceIte] at h
      subst hd
      by_cases hto : ∃ t, l = .timeout t
      · obtain ⟨t, rfl⟩ := hto
        rw [NodeStep.rc_timeout pcall crypto st tr n hb] at h
        exact Or.inl h
      · rw [NodeStep.rc_ledger pcall crypto st tr n hb
          (fun t e => hto ⟨t, e⟩)] at h
        unfold AbstractRClients.stepped at h
        rcases step_log _ _ _ _ _ _ k v h with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨c, l, rfl, h'⟩
    · simp only [hd, ↓reduceIte] at h; exact Or.inl h

theorem ledgerLogged_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    {id : NodeID} {node' : Node}
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes id node') :
    ∀ k v, node'.second.ledger.log.get? k = some v →
      logOf reqValue
        (nextState wf pcall0 crypto codec st tr qy) k = some v := by
  intro k v hk
  set st' := nextState wf pcall0 crypto codec st tr qy with hst'
  obtain ⟨n, hn, -, -, e3⟩ :=
    JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  have hnv := hinv.2.2.2 id n hn
  have hstab : ∀ m b, DecidedBlock st.extra.first.first m b →
      DecidedBlock st'.extra.first.first m b := by
    rw [hst', JoinStep.chain_extra_eq]
    obtain ⟨hc, hm⟩ := nextBase_grows (chainPC pcall0 codec) crypto
      (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy)
    exact fun m b h => decidedBlock_mono hc hm h
  have huniq' := (InvarAuthStep.decidedUnique_next wf pcall0 crypto codec st tr
    qy hinv).2
  have hfm := frontierMax_mono wf pcall0 crypto codec st tr qy
  rw [e3] at hk
  rcases cl_nextNode_log _ crypto _ _ id n.second k v hk with hold |
    ⟨c, l, hb, hrec⟩
  · exact logOf_mono _ st st' hstab huniq' hfm k v
      (hnv.2.2.2.2.2.1.2 k v hold)
  · obtain ⟨q, trctx, l0, _, htb, hc, hch, hcs, hcl⟩ :=
      clCtx_at wf pcall0 crypto codec st tr qy hqv hb hn
    subst hc
    have hhon : HonestNode (chainSt st).nodes id n.first.first :=
      honest_nodes1 (honest_nodes1 hn)
    have hd : (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q
        trctx.checkRequest).decision = some (k, v) := hrec
    rw [decision_eq wf codec _ q trctx.checkRequest (chainPC pcall0 codec)
      (chainSt st) (clSt st) id n (hch.1 n.first.first hhon).1 hcs hcl]
      at hd
    obtain ⟨hfr, b, hb', hv⟩ := decision_decided wf (chainPC pcall0 codec)
      (chainSt st) hch.2.2.2.2.1 n id _ trctx.checkRequest hnv.1 hd
    unfold logOf
    rw [if_pos (Nat.le_trans (hfr ▸ frontier_le_max hn) hfm),
      decidedBlock_eq huniq' (hstab k b hb'), hv]
    rfl

theorem invarAuthFull_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinvE : InvarE wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hT : InvarAuthStep.TargetCtx st tr.base) :
    let st' := nextState wf pcall0 crypto codec st tr qy
    let chpc := chainPC pcall0 codec
    let ch' := st'.extra.first.first
    ChainSafe ch' ∧
    (∀ n b b', DecidedBlock ch' n b → DecidedBlock ch' n b' → b = b') ∧
    CertifiedAuthentic wf ch' ∧
    ∀ id node', HonestNode st'.nodes id node' →
      RequestsVerify wf ch' node' ∧
      EntryVerifies chpc ch' node' ∧
      DecisionsLogged reqValue st' node' ∧
      HeldOk wf node' := by
  intro st' chpc ch'
  obtain ⟨hs, hu, hca, hnodes⟩ :=
    InvarAuthStep.invarAuth_next wf pcall0 crypto codec st tr qy hinvE hqv hT
  exact ⟨hs, hu, hca, fun id node' hn' =>
    let h := hnodes id node' hn'
    ⟨h.1, h.2.1,
      ⟨h.2.2.1, ledgerLogged_next wf pcall0 crypto codec st tr qy hinvE.1 hqv
        hn'⟩, h.2.2.2⟩⟩

end LedgerStep

end HotStuffLogServiceRestriction
