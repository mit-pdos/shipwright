import Lib4H.HotStuffLogService.SrcGuardFacts

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace HeldFacts

open LiveRef

def HeldOkN (params : AbstractRClients.Parameters) (n : AbstractRClients.Node) : Prop :=
  AbstractRClients.AllocCnt params n ∧ AbstractRClients.HeldAbove n

theorem heldOkN_init (params : AbstractRClients.Parameters) :
    HeldOkN params AbstractRClients.initNode := by
  refine ⟨⟨fun k hk => ?_, fun s => ?_, ?_⟩, fun k hk => ?_⟩
  · simp [AbstractRClients.initNode, Dafny.Map.empty] at hk
  · rw [RClientsRemoveNetwork.allocationEq]
    simp [AbstractRClients.initNode, AbstractRClients.heldOf, Dafny.Map.empty]
    rfl
  · simp [AbstractRClients.initNode, Dafny.Map.empty]
    rfl
  · simp [AbstractRClients.initNode, Dafny.Map.empty] at hk

theorem heldOkN_nextNodeLocal {Nonce : Type} (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractRClients.State)
    (T : AbstractRClients.Transition Nonce) (n : AbstractRClients.Node)
    (h : HeldOkN S.extra.params n) :
    HeldOkN S.extra.params (AbstractRClients.nextNodeLocal pcall crypto S T n) := by
  obtain ⟨hAC, hHA⟩ := h
  rcases hb : T.base with g | ⟨d, c, l⟩
  · have e : AbstractRClients.nextNodeLocal pcall crypto S T n = n := by
      unfold AbstractRClients.nextNodeLocal; rw [hb]
    rw [e]; exact ⟨hAC, hHA⟩
  by_cases hto : ∃ t, l = .timeout t
  · obtain ⟨t, rfl⟩ := hto
    rw [NodeStep.rc_timeout pcall crypto S T n hb]
    exact ⟨hAC, hHA⟩
  have hl : ∀ t, l ≠ .timeout t := fun t e => hto ⟨t, e⟩
  set E := ExecutionLedger.expected (AbstractRClients.stepped S.extra.params n c).1 with hE
  have hsame : (AbstractRClients.nextNodeLocal pcall crypto S T n).held =
        (AbstractRClients.admit_ S.extra.params (NodeStep.node2Of S.extra.params n c) E
          c.wellformed (AbstractRClients.offered pcall c
            (EnumeratedNetwork.transitionEvent crypto T.base))).held ∧
      (AbstractRClients.nextNodeLocal pcall crypto S T n).load =
        (AbstractRClients.admit_ S.extra.params (NodeStep.node2Of S.extra.params n c) E
          c.wellformed (AbstractRClients.offered pcall c
            (EnumeratedNetwork.transitionEvent crypto T.base))).load ∧
      (AbstractRClients.nextNodeLocal pcall crypto S T n).allocation =
        (AbstractRClients.admit_ S.extra.params (NodeStep.node2Of S.extra.params n c) E
          c.wellformed (AbstractRClients.offered pcall c
            (EnumeratedNetwork.transitionEvent crypto T.base))).allocation := by
    unfold AbstractRClients.nextNodeLocal
    rw [hb]
    cases l with
    | timeout t => exact absurd rfl (hl t)
    | interrupt => exact RClientsRemoveNetwork.mark_same _ _
    | message _ _ _ _ => exact RClientsRemoveNetwork.mark_same _ _
  obtain ⟨hA2, -⟩ := NodeStep.release_iff S.extra.params n c hAC hHA
  have hA3 := (RClientsRemoveNetwork.admit_cnt S.extra.params
    (NodeStep.node2Of S.extra.params n c) E c.wellformed
    (AbstractRClients.offered pcall c (EnumeratedNetwork.transitionEvent crypto T.base)) hA2).1
  refine ⟨RClientsRemoveNetwork.allocCnt_same _ _ _ hA3 hsame, fun k hk => ?_⟩
  rw [NodeStep.rc_ledger pcall crypto S T n hb hl]
  rcases (NodeStep.rc_held pcall crypto S T n hb hl hAC hHA k).1 hk with ⟨-, hge⟩ |
    ⟨x, -, hok, rfl⟩
  · exact hge
  · exact (NodeStep.admitted_new S.extra.params n c hAC hHA x hok).2

theorem heldOkN_nextNode {Nonce : Type} (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractRClients.State)
    (T : AbstractRClients.Transition Nonce) (id : NodeID) (n : AbstractRClients.Node)
    (h : HeldOkN S.extra.params n) :
    HeldOkN S.extra.params (AbstractRClients.nextNode pcall crypto S T id n) := by
  unfold AbstractRClients.nextNode
  split
  · split
    · exact heldOkN_nextNodeLocal pcall crypto S T n h
    · exact h
  · exact h

variable {M CS P1 P2 Nonce : Type}

def HeldInv (st : State P1 P2) : Prop :=
  ∀ id n, HonestNode st.nodes id n → HeldOkN (clSt st).extra.params n.second

theorem heldInv_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : HeldInv st := by
  intro id n hn
  rw [(node_init hi hn).2.2]
  exact heldOkN_init _

theorem heldInv_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (h : HeldInv st) :
    HeldInv (nextState wf pcall0 crypto codec st tr qy) := by
  intro id n' hn'
  obtain ⟨n, hn, -, -, e⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  rw [e, SrcGuardFacts.cl_params_next]
  exact heldOkN_nextNode _ crypto _ _ id n.second (h id n hn)

theorem heldAbove_of {st : State P1 P2} (h : HeldInv st) {id : NodeID} {n : Node}
    (hn : HonestNode st.nodes id n) {k : RClientsAPI.Key} (hk : k ∈ n.second.held) :
    ExecutionLedger.expected n.second.ledger k.1 ≤ k.2 :=
  (h id n hn).2 k hk

theorem heldSrc_lt {st : State P1 P2} (h : HeldInv st) {id : NodeID} {n : Node}
    (hn : HonestNode st.nodes id n) {k : RClientsAPI.Key} (hk : k ∈ n.second.held) :
    k.1 < (clSt st).extra.params.issuers :=
  (h id n hn).1.1 k hk

end HeldFacts

end HotStuffLogServiceRestriction
