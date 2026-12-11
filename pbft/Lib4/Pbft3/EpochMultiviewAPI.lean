import Lib4.Pbft3.EpochVoteAPI
import Lib4.Pbft3.SummaryCodec
import Lib4.Pbft3.ParamsQuorum

open Runtime (NodeID Time Future)
open ProtocolDefinitions (ViewProof)

namespace EpochMultiviewAPI

@[ext]
structure PublicParameters where
  duration0 : Time
  deriving DecidableEq, Repr, Inhabited

structure Parameters extends PublicParameters where
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

abbrev CheckPayloadQ := EpochVoteAPI.CheckPayloadQ

abbrev CheckPayloadAtQ := Nat → Runtime.Message → Future

abbrev CheckEpochQ := Nat → ViewProof → Future

abbrev MergeQ := Nat → ViewProof → Option SummaryCodec.Merged

structure Context where
  wake : Unit → Option Nat
  summary : Nat → Runtime.Message
  checkPayload : CheckPayloadAtQ
  deriving Nonempty

structure Query where
  nowCertificate : CheckPayloadAtQ → Option (Nat × ViewProof)
  checkEpoch : CheckPayloadAtQ → CheckEpochQ
  merge : MergeQ
  nowVote : CheckPayloadAtQ → Option Nat
  voted : Nat → Bool
  maxVoted : Nat → Option Nat

end EpochMultiviewAPI
