import Lib4H.HotStuffLogService.PhaseViewsX
import Lib4H.HotStuffLogService.LiveCurEntered
import Lib4H.HotStuffLogService.RunExec
import Lib4H.HotStuffLogService.SendOrigin
import Lib4H.HotStuffLogService.PhaseGhost
import Lib4H.HotStuffLogService.CoverFacts2
import Lib4H.HotStuffLogService.CoverFacts3
import Lib4H.HotStuffLogService.LearnArms2
import Lib4H.HotStuffLogService.CoverFacts4
import Lib4H.HotStuffLogService.PendingKept
import Lib4H.HotStuffLogService.PendingAcc
import Lib4H.HotStuffLogService.EntryLearned2
import Lib4H.HotStuffLogService.EntryArms2
import Lib4H.HotStuffLogService.EntryArms3
import Lib4H.HotStuffLogService.FetchDecideFacts
import Lib4H.HotStuffLogService.FetchDecideFacts2
import Lib4H.HotStuffLogService.FirstEntry2
import Lib4H.HotStuffLogService.VotedStored
import Lib4H.HotStuffLogService.VoteStores
import Lib4H.HotStuffLogService.DecidedSome

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveClosedLS

open LiveRef LiveGlue LiveViews LiveTaskLS
open Measure MeasureV2 MeasureV3 MeasureV4 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
open PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts PhaseViewsX
open ViewsHyps (K0Proposable)
open LiveGap (ChainNoGapFrom)

variable {M CS P1 P2 Nonce : Type}

def lenC (st : State P1 P2) : Nat := (clSt st).extra.params.issuers

theorem lenC_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    lenC (nextState wf pcall0 crypto codec st tr qy) = lenC st := by
  show (nextState wf pcall0 crypto codec st tr qy).extra.second.params.issuers =
    st.extra.second.params.issuers
  rw [JoinStep.cl_extra_eq]

def VPreX (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h src : NodeID) : Prop :=
  InvarLive wf pcall0 crypto codec st ∧ StepQueryValid pcall0 crypto codec st tr qy ∧
    ExecKey.ExpectedCanon reqValue wf (lenC st) st ∧
    AllHold st (nextKey st h src) ∧
    ¬ ExecKey.ExecKey reqValue wf (lenC st) (Ex st) (nextKey st h src)

def LiveContextCore {Private : Type} (st : AbstractChain.State Private)
    (node : AbstractChain.Node) (ctx : ChainAPI.Context) : Prop :=
  ctx.failures () ≤ ctx.curView () ∧
  AbstractChain.CurReached st ctx.toReads ∧
  AbstractChain.LockReal node ctx.toReads ∧
  AbstractChain.MayVoteSend st node ctx.toReads

def LiveStepCore {Private : Type} (st : AbstractChain.State Private)
    (tr : AbstractChain.Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ => ∀ node, HonestNode st.nodes dest node → LiveContextCore st node ctx
  | .global _ => True
end LiveClosedLS

end HotStuffLogServiceRestriction
