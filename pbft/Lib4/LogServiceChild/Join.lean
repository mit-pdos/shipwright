import Lib4.Log.Spec
import Lib4.LogManager.Spec
import Lib4.CoreReq.Spec
import Lib4.Epochs.Spec
import Lib4.Pbft3.ReplicatedLogServiceAPI
import Framework.Pbftaux.Spec.AbstractProtocol2Sum

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum)

namespace LogServiceJoin

abbrev LMPC (Private : Type) :=
  Codec.Bytes LogManagerAPI.Message → AbstractLogManager.PrivateCall Private

abbrev CRPC := Codec.Bytes CoreReqAPI.Message → AbstractCoreReq.PrivateCall

abbrev LMSig (Private : Type) :=
  AbstractLogManager.sig (LMPC Private) Private LogManagerAPI.Message

abbrev CRSig := AbstractCoreReq.sig CRPC CoreReqAPI.Message

abbrev CoreSig (Private : Type) := AbstractProtocol2Sum.sig (LMSig Private) CRSig

noncomputable def coreSpec {Private Nonce : Type} : ProofBuilder.Vertex (CoreSig Private) Nonce :=
  AbstractProtocol2Sum.spec AbstractLogManager.spec AbstractCoreReq.spec

abbrev CoreNode := JoinProgram2Sum.X2 AbstractLogManager.Node AbstractCoreReq.Node

abbrev Node :=
  JoinToExample.X2 (JoinToExample.X2 AbstractLog.Node CoreNode) AbstractEpochs.Node

abbrev CoreExtraState (P2 : Type) :=
  JoinProgram2Sum.X2 (AbstractLogManager.ExtraState P2) AbstractCoreReq.ExtraState

abbrev ExtraState (P1 P2 P4 : Type) :=
  JoinToExample.X2 (JoinToExample.X2 (AbstractLog.ExtraState P1) (CoreExtraState P2))
    (AbstractEpochs.ExtraState P4)

abbrev CoreExtraTransition (P2 : Type) :=
  JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition P2)
    AbstractCoreReq.ExtraTransition

abbrev ExtraTransition (P1 P2 P4 : Type) :=
  JoinToExample.X2 (JoinToExample.X2 (AbstractLog.ExtraTransition P1) (CoreExtraTransition P2))
    (AbstractEpochs.ExtraTransition P4)

abbrev CoreTask := JoinProgram2Sum.U2 AbstractLogManager.Task AbstractCoreReq.Task

abbrev Task :=
  JoinToExample.U2 (JoinToExample.U2 AbstractLog.Task CoreTask) AbstractEpochs.Task

abbrev PrePrivateCall (M P1 P2 P4 : Type) :=
  JoinToExample.X2 (JoinToExample.X2
      (Codec.Bytes (SeqNum × M) → AbstractLog.PrivateCall P1)
      (JoinProgram2Sum.X2 (LMPC P2) CRPC))
    (Codec.Bytes (Nat × EpochVoteAPI.Message) → AbstractEpochs.PrivateCall P4)

abbrev sig (PC P1 P2 P4 M : Type) :
    ProofBuilder.Sig ReplicatedLogServiceAPI.ParametersJ PC M :=
  .mk (ExtraState P1 P2 P4) (ExtraTransition P1 P2 P4) Node
    ReplicatedLogServiceAPI.ContextJ ReplicatedLogServiceAPI.QueryJ Task

noncomputable def spec {M P1 P2 P4 Nonce : Type} :
    ProofBuilder.Vertex (sig (PrePrivateCall M P1 P2 P4) P1 P2 P4
      (ReplicatedLogServiceAPI.Message3 M)) Nonce :=
  AbstractProtocol2Sum.spec
    (AbstractProtocol2Sum.spec
      (AbstractLog.spec (Private := P1) (M := M) (Nonce := Nonce))
      (coreSpec (Private := P2) (Nonce := Nonce)))
    (AbstractEpochs.spec (Private := P4) (Message := Nat × EpochVoteAPI.Message)
      (Nonce := Nonce))

def ParamsOk {P2 Nonce : Type} :
    List (Option ReplicatedLogServiceAPI.ParametersJ) → Prop :=
  ProofBuilder.TreeFrom2ParamsOk
      (ProofBuilder.TreeFrom2ParamsOk
        (ProofBuilder.Params.Agree SlotMultiviewAPI.Parameters.toPublicParameters)
        (ProofBuilder.TreeFrom2ParamsOk
          (AbstractLogManager.proofSpec (Private := P2) (Nonce := Nonce)).ParamsOk
          (AbstractCoreReq.proofSpec (Nonce := Nonce)).ParamsOk))
      (ProofBuilder.Params.Agree EpochMultiviewAPI.Parameters.toPublicParameters)

noncomputable def contextStep {M P1 P2 P4 Nonce : Type} :
    (sig (PrePrivateCall M P1 P2 P4) P1 P2 P4
      (ReplicatedLogServiceAPI.Message3 M)).ContextStep Nonce :=
  AbstractProtocol2Sum.contextStep (AbstractProtocol2Sum.spec
      (AbstractLog.spec (Private := P1) (M := M) (Nonce := Nonce))
      (coreSpec (Private := P2) (Nonce := Nonce)))
    (AbstractEpochs.spec (Private := P4) (Message := Nat × EpochVoteAPI.Message)
      (Nonce := Nonce))
    (AbstractProtocol2Sum.contextStep
      (AbstractLog.spec (Private := P1) (M := M) (Nonce := Nonce))
      (coreSpec (Private := P2) (Nonce := Nonce))
      AbstractLog.contextStep
      none)
    AbstractEpochs.contextStep

end LogServiceJoin
