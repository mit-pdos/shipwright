import Lib4H.HotStuffLogService.PhaseRunsFetch
import Lib4H.HotStuffLogService.ViewsResidue

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace JoinFacts

open Measure MeasureV3 AheadCount PhaseRunsFetch

variable {M CS P1 P2 Nonce : Type}

theorem node_join (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) {src : NodeID}
    {node node' : Node} (hn : HonestNode st.nodes src node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes src node') :
    node'.first.second = AbstractChainState.nextNode (csPC pcall0 codec) crypto
        (csSt st) (JoinStep.csTr wf crypto codec st tr qy) src node.first.second ∧
    node'.second = AbstractRClients.nextNode (clPC pcall0 codec) crypto
        (clSt st) (JoinStep.clTr wf crypto codec st tr qy) src node.second := by
  obtain ⟨n, hn0, -, e2, e3⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  obtain rfl := HonestNode.unique hn0 hn
  exact ⟨e2, e3⟩

theorem ledger_join (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) {src : NodeID}
    {node node' : Node} (hn : HonestNode st.nodes src node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes src node') :
    node'.second.ledger = (AbstractRClients.nextNode (clPC pcall0 codec) crypto
        (clSt st) (JoinStep.clTr wf crypto codec st tr qy) src node.second).ledger := by
  rw [(node_join wf pcall0 crypto codec st tr qy hn hn').2]

theorem nextNode_fetch {P : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) {S : AbstractChainState.State P}
    {T : AbstractChainState.Transition P Nonce} {asker holder : NodeID} {v : View}
    (hen : AbstractChainState.FetchEnabled S T asker holder v)
    (hfair : AbstractChainState.Fair pcall crypto (.fetchF asker holder v) S T)
    (cs : CsNode) :
    AbstractChainState.nextNode pcall crypto S T asker cs =
      AbstractChainState.nextNodeLocal pcall crypto S T cs := by
  have hc := hfair hen
  revert hc
  unfold AbstractChainState.nextNode
  cases hb : T.base with
  | local_ d ctx l =>
    cases l with
    | message cr sr msg =>
      intro hc
      obtain ⟨rfl, -⟩ := hc
      simp
    | _ => intro hc; simp at hc
  | global g => intro hc; simp at hc

theorem decidedBlock_spec {ex : AbstractChain.ExtraState P1} {n : Nat} {b : Block}
    (h : decidedBlock ex n = some b) : DecidedBlock ex n b := by
  unfold decidedBlock at h
  split at h
  · rename_i hx
    cases h
    exact Classical.choose_spec hx
  · cases h

theorem released_decided_key (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    {d : NodeID} {c : RClientsAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (JoinStep.clTr wf crypto codec st tr qy).base = .local_ d c l)
    {n : Node} (hn : HonestNode st.nodes d n) {s : Nat} {x : RClientsAPI.Key}
    (hx : c.decided () = some (s, some x)) :
    DecidedKey reqValue (Ex st) x := by
  obtain ⟨q, trctx, l0, _, htb, hc, hch, hcs, hcl⟩ :=
    LedgerStep.clCtx_at wf pcall0 crypto codec st tr qy hqv hb hn
  subst hc
  have hnv := hinv.2.2.2 d n hn
  have hhon : HonestNode (chainSt st).nodes d n.first.first :=
    honest_nodes1 (honest_nodes1 hn)
  set evt := EnumeratedNetwork.transitionEvent crypto tr.base
  have hk : (HotStuffLogServiceImplementation.readings wf codec evt q
        trctx.checkRequest).decisionKey =
      (HotStuffLogServiceImplementation.readings wf codec evt q
        trctx.checkRequest).decision.bind
        (fun p => HotStuffLogServiceImplementation.keyOf p.2) := rfl
  have hx' : ((HotStuffLogServiceImplementation.readings wf codec evt q
      trctx.checkRequest).decision.map
      fun p => (p.1, (HotStuffLogServiceImplementation.readings wf codec evt q
        trctx.checkRequest).decisionKey))
      = some (s, some x) := hx
  rw [hk] at hx'
  have hde := decision_eq wf codec evt q trctx.checkRequest
    (chainPC pcall0 codec) (chainSt st) (clSt st) d n
    (hch.1 n.first.first hhon).1 hcs hcl
  revert hx'
  rw [hde]
  cases hdd : decisionOf wf (chainPC pcall0 codec) (chainSt st).extra n d evt
      trctx.checkRequest with
  | none => intro h; simp at h
  | some p =>
    intro h
    obtain ⟨hv, b, hb', hvb⟩ := decision_decided wf (chainPC pcall0 codec)
      (chainSt st) hch.2.2.2.2.1 n d _ trctx.checkRequest hnv.1 hdd
    refine ⟨p.1, b, hb', ?_⟩
    simp only [Option.map_some, Option.bind_some, Prod.mk.injEq,
      Option.some.injEq] at h
    rw [blockKey, ← hvb]
    exact h.2

theorem executeBatch_keys_mem (wf : Runtime.Message → Bool) (size : NodeID) (x : RClientsAPI.Key) :
    ∀ (cvs : List ClientValueCodec.ClientValue) (l : ExecutionLedger.Ledger),
      x ∈ (ExecutionLedger.executeBatch wf size l cvs).2.2 →
      x ∈ cvs.map ClientValueCodec.keyOf := by
  intro cvs
  induction cvs with
  | nil => intro l hx; simp [ExecutionLedger.executeBatch] at hx
  | cons cv cvs ih =>
    intro l hx
    rw [ExecutionLedger.executeBatch] at hx
    split at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [ClientValueCodec.keyOf]
      · exact List.mem_cons_of_mem _ (ih _ hx)
    · exact List.mem_cons_of_mem _ (ih _ hx)

theorem executeOne_keys_mem (wf : Runtime.Message → Bool) (size : NodeID) (x : RClientsAPI.Key)
    (l : ExecutionLedger.Ledger) (hx : x ∈ (ExecutionLedger.executeOne wf size l).2.2) :
    ∃ k v, l.log.get? k = some (some v) ∧
      x ∈ (ClientValueCodec.decodeBatch v).map ClientValueCodec.keyOf := by
  unfold ExecutionLedger.executeOne at hx
  cases hv : l.log.get! l.exec with
  | none => simp [hv] at hx
  | some v =>
    simp only [hv, Option.isNone_some, Bool.false_eq_true, ite_false, Option.get!_some] at hx
    refine ⟨l.exec, v, ?_, executeBatch_keys_mem wf size x _ _ hx⟩
    unfold Dafny.Map.get! at hv
    cases hg : l.log.get? l.exec with
    | none => simp [hg] at hv
    | some w => rw [hg] at hv; simp at hv; rw [hv]

theorem execute_keys_mem (wf : Runtime.Message → Bool) (size : NodeID) (x : RClientsAPI.Key)
    (stop : SeqNum) (b : Nat) : ∀ l : ExecutionLedger.Ledger,
    x ∈ (ExecutionLedger.execute wf size l b stop).2.2 →
    ∃ k v, l.log.get? k = some (some v) ∧
      x ∈ (ClientValueCodec.decodeBatch v).map ClientValueCodec.keyOf := by
  induction b with
  | zero =>
    intro l hx
    unfold ExecutionLedger.execute at hx
    simp at hx
  | succ b ih =>
    intro l hx
    revert hx
    unfold ExecutionLedger.execute
    split
    · intro hx; simp at hx
    · have h1 := LedgerStep.executeOne_log wf size l
      have h1k := executeOne_keys_mem wf size x l
      rcases e : ExecutionLedger.executeOne wf size l with ⟨l1, cs, ks⟩
      rw [e] at h1 h1k
      simp only [Nat.add_sub_cancel]
      have h2 := ih l1
      rcases e2 : ExecutionLedger.execute wf size l1 b stop with ⟨l2, cs', ks'⟩
      rw [e2] at h2
      intro hx
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact h1k hx
      · obtain ⟨k, v, hk, hm⟩ := h2 hx
        simp only at h1
        exact ⟨k, v, h1 ▸ hk, hm⟩

theorem step_keys_mem (wf : Runtime.Message → Bool) (size : NodeID) (x : RClientsAPI.Key)
    (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision)
    (hx : x ∈ (ExecutionLedger.step wf size 0 l d true).2.2) :
    ∃ k v, (l.log.get? k = some (some v) ∨ d = some (k, some v)) ∧
      x ∈ (ClientValueCodec.decodeBatch v).map ClientValueCodec.keyOf := by
  simp only [ExecutionLedger.step, ite_true, ExecutionLedger.run] at hx
  obtain ⟨k, v, hk, hm⟩ := execute_keys_mem wf size x _ _ _ hx
  refine ⟨k, v, ?_, hm⟩
  have hs : (ExecutionLedger.step wf size 0 l d true).1.log.get? k = some (some v) := by
    simp only [ExecutionLedger.step, ite_true, ExecutionLedger.run]
    rw [LedgerStep.execute_log]; exact hk
  exact LedgerStep.step_log wf size 0 l d true k _ hs

theorem decidedKey_of_batch {value : ViewProof → ProtocolDefinitions.Value}
    {ex : AbstractChain.ExtraState P1} {k : Nat} {b : Block} {w : ProtocolDefinitions.Value}
    {x : RClientsAPI.Key} (hb : DecidedBlock ex k b)
    (hw : HotStuffBlock.valueOf b value = some w) (hnb : ClientValueCodec.isBatch w = false)
    (hm : x ∈ (ClientValueCodec.decodeBatch w).map ClientValueCodec.keyOf) :
    DecidedKey value ex x := by
  refine ⟨k, b, hb, ?_⟩
  unfold ClientValueCodec.decodeBatch at hm
  simp only [hnb, Bool.false_eq_true, ite_false, List.map_cons, List.map_nil,
    List.mem_singleton] at hm
  rw [blockKey, hw, hm]
  rfl

theorem released_executed_key (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    {d : NodeID} {c : RClientsAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (JoinStep.clTr wf crypto codec st tr qy).base = .local_ d c l)
    {n : Node} (hn : HonestNode st.nodes d n) {x : RClientsAPI.Key}
    (hx : x ∈ (AbstractRClients.stepped (clSt st).extra.params n.second
      c).2.2) :
    DecidedKey reqValue (Ex st) x := by
  obtain ⟨q, trctx, l0, _, htb, hc, hch, hcs, hcl⟩ :=
    LedgerStep.clCtx_at wf pcall0 crypto codec st tr qy hqv hb hn
  subst hc
  have hnv := hinv.2.2.2 d n hn
  have hhon : HonestNode (chainSt st).nodes d n.first.first :=
    honest_nodes1 (honest_nodes1 hn)
  set evt := EnumeratedNetwork.transitionEvent crypto tr.base
  have hx' : x ∈ (ExecutionLedger.step wf (clSt st).extra.params.issuers 0
      n.second.ledger
      (HotStuffLogServiceImplementation.readings wf codec evt q
        trctx.checkRequest).decision
      (HotStuffLogServiceImplementation.readings wf codec evt q
        trctx.checkRequest).run).2.2 := hx
  cases hrun : (HotStuffLogServiceImplementation.readings wf codec evt q
      trctx.checkRequest).run with
  | false =>
    rw [hrun] at hx'
    simp [ExecutionLedger.step] at hx'
  | true =>
    rw [hrun] at hx'
    obtain ⟨k, w, hkw, hm⟩ := step_keys_mem wf _ x _ _ hx'
    have hblk : ∃ b, DecidedBlock st.extra.first.first k b ∧
        HotStuffBlock.valueOf b reqValue = some w := by
      rcases hkw with hold | hdec
      · have hl := hnv.2.2.2.2.2.1.2 k _ hold
        unfold logOf at hl
        split at hl
        · obtain ⟨b, hb1, hb2⟩ := Option.map_eq_some_iff.1 hl
          exact ⟨b, decidedBlock_spec hb1, hb2⟩
        · cases hl
      · have hde := decision_eq wf codec evt q trctx.checkRequest
          (chainPC pcall0 codec) (chainSt st) (clSt st) d n
          (hch.1 n.first.first hhon).1 hcs hcl
        rw [hde] at hdec
        obtain ⟨-, b, hb', hvb⟩ := decision_decided wf (chainPC pcall0 codec)
          (chainSt st) hch.2.2.2.2.1 n d _ trctx.checkRequest hnv.1 hdec
        exact ⟨b, hb', hvb.symm⟩
    obtain ⟨b, hbd, hbw⟩ := hblk
    obtain ⟨_, _, u, -, -, hcert, -, -⟩ := id hbd
    have hnb : ClientValueCodec.isBatch w = false := by
      unfold HotStuffBlock.valueOf at hbw
      obtain ⟨rq, hrq, hrw⟩ := Option.map_eq_some_iff.1 hbw
      obtain ⟨p, v, hun, -, -, hvb⟩ := hinv.2.2.1.1 u b rq hcert hrq
      have hv : reqValue rq = v := by
        simp [reqValue, RClientsImplementation.valueOfRequest, hun]
      rw [← hrw, hv]
      exact hvb
    exact decidedKey_of_batch hbd hbw hnb hm

def ReleasedDecidedH (value : ViewProof → ProtocolDefinitions.Value)
    (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) : Prop :=
  ∀ d c l, (JoinStep.clTr wf crypto codec st tr qy).base = .local_ d c l →
    ∀ n, HonestNode st.nodes d n →
    ∀ x, (Released (AbstractRClients.stepped (clSt st).extra.params n.second
        c).2.2 (c.decided ()) x ∨ ∃ s, c.decided () = some (s, some x)) →
      DecidedKey value (Ex st) x

theorem releasedDecidedH (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy) :
    ReleasedDecidedH reqValue wf crypto codec st tr qy := by
  intro d c l hb n hn x hr
  rcases hr with hx | ⟨s, hs⟩
  · exact released_executed_key wf pcall0 crypto codec st tr qy hinv hqv hb hn hx
  · exact released_decided_key wf pcall0 crypto codec st tr qy hinv hqv hb hn hs

end JoinFacts

end HotStuffLogServiceRestriction
