import Lib4.ReplicatedLogService.CoreView.NodeOk
import Lib4.ReplicatedLogService.CoreView.Readings
import Lib4.Pbft3.ParamsQuorum
import Framework.Linkaux.OkFrom

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace CoreView

variable {Private Nonce : Type}

def pp (p : CoreAPI.Parameters) : CoreAPI.Parameters × CoreAPI.Parameters := (p, p)

theorem cp0_eq (params : List (Option CoreAPI.Parameters)) :
    JoinNetwork2.computeParams0 (ProofBuilder.mapParams pp params) = params := by
  rw [ProofBuilder.Params.computeParams0_map, ProofBuilder.Params.mapParams_map,
    List.map_map, Option.map_comp_map]
  induction params with
  | nil => rfl
  | cons a t ih => cases a <;> simp_all [pp]

theorem cp1_eq (params : List (Option CoreAPI.Parameters)) :
    JoinNetwork2.computeParams1 (ProofBuilder.mapParams pp params) = params := by
  rw [ProofBuilder.Params.computeParams1_map, ProofBuilder.Params.mapParams_map,
    List.map_map, Option.map_comp_map]
  induction params with
  | nil => rfl
  | cons a t ih => cases a <;> simp_all [pp]

def StateOk (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (params : List (Option CoreAPI.Parameters)) : Prop :=
  ProofBuilder.TransparentSemiReducedConditionsState crypto codec refst refn Invar
    (ProofBuilder.InitAt (ProofBuilder.mapParams pp params)
      ((LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Init pc
        (ProofBuilder.mapParams pp params)))
    (ProofBuilder.PublicInit (S := CSig Private) params
      ((ReplicatedLogServiceRestriction.lsCoreSpec (P2 := Private) (Nonce := Nonce)).Init
        (apcall pc) params))
    (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Tickp
    (ReplicatedLogServiceRestriction.lsCoreSpec (P2 := Private) (Nonce := Nonce)).Tickp

def QueryOk (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) : Prop :=
  ProofBuilder.TransparentSemiReducedConditionsQuery crypto codec Invar
    ((LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Qyp crypto codec pc)
    ((ReplicatedLogServiceRestriction.lsCoreSpec (P2 := Private) (Nonce := Nonce)).Qyp crypto codec
      (apcall pc))
    refst refn qyFn

def TransitionOk (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) : Prop :=
  ProofBuilder.TransparentSemiReducedConditionsTransition crypto codec
    (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 ctxFn Invar refst refn reftr
    (LogServiceJoin.coreSpec.extra' crypto codec pc)
    ((ReplicatedLogServiceRestriction.lsCoreSpec (P2 := Private) (Nonce := Nonce)).extra' crypto codec
      (apcall pc))
    (LogServiceJoin.coreSpec.node' crypto codec pc)
    (LogServiceJoin.coreSpec (Nonce := Nonce)).Tickp (qokE pc crypto codec) (fun _ _ => True)

theorem contextOk (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) :
    ProofBuilder.TransparentSemiReducedConditionsContext crypto codec
      (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).ctx0 ctxFn Invar refst refn reftr
      (qokE pc crypto codec)
      (ProofBuilder.ContextStepAt (childContextStep (Private := Private) (Nonce := Nonce))
        crypto codec pc)
      (fun _ _ => True) :=
  fun _ _ _ _ => trivial

end CoreView
