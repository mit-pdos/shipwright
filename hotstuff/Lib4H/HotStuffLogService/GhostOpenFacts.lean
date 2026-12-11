import Lib4H.HotStuffLogService.PhaseGhostL
import Lib4H.HotStuffLogService.SendOriginStep
import Lib4H.HotStuffLogService.LiveClosedX
import Lib4H.HotStuffLogService.IndepFacts2
import Lib4H.HotStuffLogService.QcLedger

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace GhostOpenFacts

open LiveRef LiveGlue Measure MeasureV2 MeasureV3 ExecKey LearnTargets PhaseViews PhaseGhostL

variable {M CS P1 P2 Nonce : Type}

section Ctx

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

def DecisionAdvances : Prop :=
  ∀ d c l, (JoinStep.clTr wf crypto codec st tr qy).base = .local_ d c l →
    ∀ n n', HonestNode st.nodes d n →
      HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes d n' →
      ∀ s x, c.decided () = some (s, some x) → s < n'.first.second.frontier

theorem covered_of_lt_qcNext {cs : AbstractChainState.Node} {s : Nat}
    (h : s < SrcGuardFacts.qcNext cs.commitQC) : Covered cs s := by
  unfold Covered commitHeight
  unfold SrcGuardFacts.qcNext at h
  rcases hq : cs.commitQC with _ | ⟨q, val⟩
  · rw [hq] at h; simp at h
  · rw [hq] at h
    dsimp only at h
    rcases hb : HotStuffBlock.blockOfValue val with _ | b
    · rw [hb] at h; simp at h
    · rw [hb] at h
      refine ⟨b.height, ?_, ?_⟩
      · simp [hb]
      · simp at h; omega

theorem decRecCover_init {st : State P1 P2} (hi : ChildInit pcall0 st) :
    SrcPick.DecRecCover st := by
  intro id n hn k s hk
  rw [(node_init hi hn).2.2] at hk
  simp [AbstractRClients.initNode, Dafny.Map.empty] at hk

theorem decRecCover_next (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hinv' : Invar wf pcall0 crypto codec (nextState wf pcall0 crypto codec st tr qy))
    (hF' : QcLedger.FrontierLeCommit pcall0 codec (nextState wf pcall0 crypto codec st tr qy))
    (hadv : DecisionAdvances wf pcall0 crypto codec st tr qy)
    (h : SrcPick.DecRecCover st) :
    SrcPick.DecRecCover (nextState wf pcall0 crypto codec st tr qy) := by
  intro id n' hn' k s hk
  obtain ⟨n, hn, -, -, e⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  rw [e] at hk
  refine SrcPick.dr_nextNode _ _ _ _ _ _ (fun _ s => Covered n'.first.second s) ?_ ?_ k s hk
  · intro k s hks
    obtain ⟨m, hm, hcov⟩ := IndepFacts.commitKept_of wf pcall0 crypto codec st tr qy id hI hq
      n s hn (h id n hn k s hks)
    rw [LogFacts.honest_unique hm hn'] at hcov
    exact hcov
  · intro ctx l hb s x hx
    have hlt := hadv id ctx l hb n n' hn hn' s x hx
    exact covered_of_lt_qcNext
      (Nat.lt_of_lt_of_le hlt (QcLedger.frontier_le_commitNext hinv' hF' hn'))

end Ctx

end GhostOpenFacts

end HotStuffLogServiceRestriction
