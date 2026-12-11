import Lib4H.HotStuffLogService.PhaseDecide

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace FetchDecideFacts

open LiveRef LiveGlue
open Measure PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts PhaseFetchT PhaseCover PhaseDecide

variable {M CS P1 P2 Nonce : Type}

theorem pA_keyFetchT {h0 : State P1 P2 → NodeID → NodeID → Nat}
    {hr : State P1 P2 → NodeID → View → Nat × Nat} {st : State P1 P2} {h src : NodeID}
    {cnt : ProtocolDefinitions.Counter} :
    pA (keyFetchT h0 hr st h src cnt) = Task.aComp st h src cnt := by
  by_cases hA : Task.aComp st h src cnt = 0
  · unfold keyFetchT
    split
    · rfl
    · rw [hA]
  · obtain ⟨n, hn⟩ := honest_of_aComp_pos (Nat.pos_of_ne_zero hA)
    rw [keyFetchT_of hn src]; rfl

theorem pPhase_keyFetchT {h0 : State P1 P2 → NodeID → NodeID → Nat}
    {hr : State P1 P2 → NodeID → View → Nat × Nat} {st : State P1 P2} {h src : NodeID}
    {cnt : ProtocolDefinitions.Counter} (hpos : 0 < Task.aComp st h src cnt) :
    pPhase (keyFetchT h0 hr st h src cnt) = 1 := by
  obtain ⟨n, hn⟩ := honest_of_aComp_pos hpos
  rw [keyFetchT_of hn src]; rfl

theorem pA_keyDecide {h0 : State P1 P2 → NodeID → NodeID → Nat} {st : State P1 P2}
    {h src : NodeID} {cnt : ProtocolDefinitions.Counter} :
    pA (keyDecide h0 st h src cnt) = Task.aComp st h src cnt := by
  by_cases hA : Task.aComp st h src cnt = 0
  · unfold keyDecide
    split
    · rfl
    · rw [hA]
  · obtain ⟨n, hn⟩ := honest_of_aComp_pos (Nat.pos_of_ne_zero hA)
    rw [keyDecide_of hn src]; rfl

theorem pPhase_keyDecide {h0 : State P1 P2 → NodeID → NodeID → Nat} {st : State P1 P2}
    {h src : NodeID} {cnt : ProtocolDefinitions.Counter} :
    pPhase (keyDecide h0 st h src cnt) = 0 := by
  unfold keyDecide
  split <;> rfl

theorem msgRuns_of (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hq : StepQueryValid pcall0 crypto codec st tr qy) {src : NodeID}
    {node : Node} (hn : HonestNode st.nodes src node) :
    NotRunNotMsg (JoinStep.csTr wf crypto codec st tr qy) tr.base src := by
  intro ctx l hb hr hm
  obtain ⟨q, trctx, l0, _, _, hc, -⟩ := JoinStep.csCtx_at wf pcall0 crypto codec st tr qy hq.1 hb hn
  obtain ⟨c, cr, s, m, o, hm⟩ := hm
  apply hr
  rw [hc, hm]
  rfl

def RetargetInv (st : State P1 P2) : Prop :=
  ∀ src node, HonestNode st.nodes src node → AbstractChainState.RetargetOk node.first.second

theorem retargetInv_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : RetargetInv st := by
  intro src node hn
  rw [(node_init hi hn).2.1]
  exact AbstractChainState.retargetOk_initNode

theorem retargetInv_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hI : InvarLive wf pcall0 crypto codec st) (hR : RetargetInv st) :
    RetargetInv (nextState wf pcall0 crypto codec st tr qy) := by
  intro src node' hn'
  obtain ⟨n, hn0, -, e2, -⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  rw [e2]
  exact AbstractChainState.nextNode_retargetOk _ crypto _ _ src _ (hI.1.1.2.2.2 src n hn0).1
    (hR src n hn0)

end FetchDecideFacts

end HotStuffLogServiceRestriction
