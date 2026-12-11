import Lib4H.HotStuffLogService.StoreFacts
import Lib4H.HotStuffLogService.Edge

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveRef

variable {M CS P1 P2 Nonce O : Type}

abbrev LsPrefix := Orders.NatPow 7 Nat

def lsLess : Order.T LsPrefix := Orders.NatThenN 7 Orders.Nat_

theorem lsLess_wf : Order.WellFounded lsLess :=
  Orders.natThenN_spec 7 Orders.Nat_ Orders.nat_spec

def HS (iss : Nat) (node : AbstractRClients.Node) : Prop :=
  ∀ k, k ∈ node.held → k.1 < iss

theorem hs_admit {iss : Nat} {node : AbstractRClients.Node} (h : HS iss node)
    (params : AbstractRClients.Parameters) (hp : params.issuers = iss)
    (expected wellformed oc) :
    HS iss (AbstractRClients.admit_ params node expected wellformed oc) := by
  unfold AbstractRClients.admit_
  split
  · rename_i hok
    split
    · rename_i c
      intro k hk
      simp only [Dafny.Map.mem_insert] at hk
      rcases hk with rfl | hk
      · exact hp ▸ hok.1
      · exact h k hk
    · exact h
  · exact h

theorem hs_nextNode (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractRClients.State)
    (T : AbstractRClients.Transition Nonce) (id : NodeID)
    (node : AbstractRClients.Node) (h : HS S.extra.params.issuers node) :
    HS S.extra.params.issuers
      (AbstractRClients.nextNode pcall crypto S T id node) := by
  unfold AbstractRClients.nextNode
  split
  · split
    · unfold AbstractRClients.nextNodeLocal
      split
      · split
        · exact h
        · intro k hk
          rw [InvarAuthStep.mark_held] at hk
          refine hs_admit (fun k hk => ?_) S.extra.params rfl _ _ _ k hk
          rw [InvarAuthStep.unflightDecided_held] at hk
          exact h k (InvarAuthStep.release_heldSub _ _ k hk).1
      · exact h
    · exact h
  · exact h

def HeldSrcs (st : State P1 P2) : Prop :=
  ∀ id n, HonestNode st.nodes id n →
    HS st.extra.second.params.issuers n.second

theorem heldSrcs_init {pcall0 : PrePrivateCall M CS CL P1 P2}
    {st : State P1 P2} (hi : ChildInit pcall0 st) : HeldSrcs st := by
  intro id n hn k hk
  rw [(node_init hi hn).2.2] at hk
  simp [AbstractRClients.initNode, Dafny.Map.empty] at hk

theorem heldSrcs_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (h : HeldSrcs st) :
    HeldSrcs (nextState wf pcall0 crypto codec st tr qy) := by
  intro id n' hn'
  obtain ⟨n, hn, -, -, e⟩ :=
    JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  rw [JoinStep.cl_extra_eq, e]
  exact hs_nextNode _ _ _ _ _ _ (h id n hn)

def MsgViewExactC (pcall0 : PrePrivateCall M CS CL P1 P2)
    (codec : Codec.Bytes (Message M CS CL)) : Prop :=
  ∀ msg (m : View × M), (chainCodec codec).dec msg = some m →
    (chainPC pcall0 codec).msgView msg = some m.1

def LiveInv (pcall0 : PrePrivateCall M CS CL P1 P2)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) : Prop :=
  PhaseViews.ViewsInv st ∧ LiveResolve.HeldOfArrivals st ∧
    MeasureV3.SendsFiniteH st ∧ ViewsResidue.NodeDecidedSound reqValue st ∧
    ViewsHyps.HeldSub st ∧ MsgViewExactC pcall0 codec ∧ HeldSrcs st

def InvarLive (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2) : Prop :=
  InvarE wf pcall0 crypto codec st ∧ LiveInv pcall0 codec st

theorem liveInv_init {pcall0 : PrePrivateCall M CS CL P1 P2}
    (codec : Codec.Bytes (Message M CS CL)) {st : State P1 P2}
    (hi : ChildInit pcall0 st) : LiveInv pcall0 codec st :=
  ⟨PhaseViews.viewsInv_init hi, ViewsResidue.heldOfArrivals_init hi,
    ViewsHyps.sendsFiniteH_init hi, ViewsResidue.nodeDecidedSound_init _ hi,
    ViewsHyps.heldSub_init hi, hi.1.2.2.2.2.2.2.2.2 (chainCodec codec),
    heldSrcs_init hi⟩

theorem liveInv_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hE : InvarE wf pcall0 crypto codec st)
    (hqv : LogFacts.QV pcall0 crypto codec st tr qy)
    (hT : InvarAuthStep.TargetCtx st tr.base)
    (h : LiveInv pcall0 codec st) :
    LiveInv pcall0 codec (nextState wf pcall0 crypto codec st tr qy) :=
  ⟨PhaseViews.viewsInv_next wf pcall0 crypto codec st tr qy hE hqv hT h.1,
    ViewsResidue.heldOfArrivals_next wf pcall0 crypto codec st tr qy h.2.1,
    ViewsHyps.sendsFiniteH_next wf pcall0 crypto codec st tr qy h.2.2.1,
    StoreFacts.nodeDecidedSound_next_edge wf pcall0 crypto codec st tr qy
      hE.1 hqv h.2.2.2.1,
    ViewsHyps.heldSub_next wf pcall0 crypto codec st tr qy h.2.2.2.2.1,
    h.2.2.2.2.2.1,
    heldSrcs_next wf pcall0 crypto codec st tr qy h.2.2.2.2.2.2⟩

def StepQueryValid (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) : Prop :=
  LogFacts.QV pcall0 crypto codec st tr qy ∧
    InvarAuthStep.TargetCtx st tr.base

theorem invarLive_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (h : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy) :
    InvarLive wf pcall0 crypto codec
      (nextState wf pcall0 crypto codec st tr qy) :=
  ⟨invarE_next wf pcall0 crypto codec st tr qy h.1
      (invar_next wf pcall0 crypto codec st tr qy h.1 hq.1 hq.2),
    liveInv_next wf pcall0 crypto codec st tr qy h.1 hq.1 hq.2 h.2⟩

def auxAnd (J K : Assemble.AuxInv M CS P1 P2) : Assemble.AuxInv M CS P1 P2 :=
  fun pcall0 codec st => J pcall0 codec st ∧ K pcall0 codec st

theorem auxKept_and {J K : Assemble.AuxInv M CS P1 P2}
    {wf : Runtime.Message → Bool}
    (hJ : Assemble.AuxKept (Nonce := Nonce) J wf)
    (hK : Assemble.AuxKept (Nonce := Nonce) K wf) :
    Assemble.AuxKept (Nonce := Nonce) (auxAnd J K) wf :=
  fun pcall0 crypto codec =>
    ⟨fun st hi hl => ⟨(hJ pcall0 crypto codec).1 st hi hl,
        (hK pcall0 crypto codec).1 st hi hl⟩,
     fun st tr qy hL hqv hT h =>
       ⟨(hJ pcall0 crypto codec).2 st tr qy hL hqv hT h.1,
        (hK pcall0 crypto codec).2 st tr qy hL hqv hT h.2⟩⟩

end LiveRef

end HotStuffLogServiceRestriction
