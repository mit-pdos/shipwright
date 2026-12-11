import Framework.NodeRuntime
import Lib4.Pbft3.ExecutionLedger
import Lib4.Pbft3.CoreAPI
import Lib4.Pbft3.CoreReqAPI
import Lib4.Pbft3.LogManagerAPI
import Lib4.Pbft3.EpochVoteAPI
import Lib4.Pbft3.JoinToExample
import Lib4.Pbft3.LogAPI
import Lib4.Pbft3.EpochMultiviewAPI

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum)

namespace ReplicatedLogServiceAPI

abbrev Counter := ProtocolDefinitions.Counter

abbrev Command := ExecutionLedger.Command

@[ext]
structure PublicParameters where
  capacity : SeqNum
  allotment : SeqNum
  period : SeqNum
  window : SeqNum
  issuers : NodeID
  deriving DecidableEq, Repr, Inhabited

structure Parameters (PrivParams : Type) extends PublicParameters where
  priv : PrivParams
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size {PrivParams : Type} (p : Parameters PrivParams) :
    NodeID :=
  p.dir.size

abbrev CheckQ := ProtocolDefinitions.ViewProof →
  RuntimeLibrary.FutureOption ProtocolDefinitions.Value

structure Context where
  incoming : Unit → Option CoreAPI.Candidate
  readRequest : ProtocolDefinitions.ViewProof → Option CoreAPI.Candidate
  checkRequest : CheckQ
  snapshot : Unit → Runtime.Message
  deriving Nonempty

structure Query where
  delivered : CheckQ → List Command
  install : CheckQ → Option (SeqNum × List Counter × Runtime.Message)
  epoch : Unit → Nat

abbrev SplitMessage := JoinProgram2Sum.U2 LogManagerAPI.Message CoreReqAPI.Message

abbrev Message3 (M : Type) :=
  JoinToExample.U2 (JoinToExample.U2 (SeqNum × M) SplitMessage)
    (Nat × EpochVoteAPI.Message)

def keyOfVal (v : ProtocolDefinitions.Value) : CoreAPI.Key :=
  ClientValueCodec.keyOf (ClientValueCodec.decode v)

def keyOfValImpl (v : ProtocolDefinitions.Value) : CoreAPI.Key :=
  let r1 := StreamCodec.decodeNatAt v 0
  (r1.1, (StreamCodec.decodeNatAt v r1.2).1)

@[csimp] theorem keyOfVal_eq_impl : @keyOfVal = @keyOfValImpl := by
  funext v
  simp only [keyOfVal, keyOfValImpl, ClientValueCodec.decode_eq_impl,
    ClientValueCodec.decodeImpl, ClientValueCodec.keyOf]

def heldOf (held : Finset CoreAPI.Key) (src : NodeID) : Nat :=
  (held.filter (fun k => k.1 = src)).card

def ServiceConfigured (size : NodeID) (params : PublicParameters) : Prop :=
  params.capacity > 0 ∧
  params.allotment > 0 ∧
  params.allotment * size < params.capacity ∧
  0 < params.period ∧
  params.period < params.window

abbrev ParametersJ :=
  (LogAPI.Parameters × (CoreAPI.Parameters × CoreAPI.Parameters)) ×
    EpochMultiviewAPI.Parameters

abbrev QueryJ :=
  JoinToExample.X2 (JoinToExample.X2 LogAPI.Query
      (JoinToExample.X2 LogManagerAPI.Query CoreReqAPI.Query))
    EpochMultiviewAPI.Query

abbrev ContextJ :=
  JoinToExample.X2 (JoinToExample.X2 LogAPI.Context
      (JoinToExample.X2 LogManagerAPI.Context CoreReqAPI.Context))
    EpochMultiviewAPI.Context

end ReplicatedLogServiceAPI
