import Framework.Std.Program.RuntimeLibrary
import Lib4.Pbft3.ProtocolDefinitions

open Runtime (NodeID Time Future)
open ProtocolDefinitions (ViewProof)

namespace EpochVoteAPI

@[ext]
structure PublicParameters where
  duration0 : Time
  view : Nat
  deriving DecidableEq, Repr, Inhabited

structure Parameters extends PublicParameters where
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

inductive InterruptR where
  | wake (pay : Runtime.Message)
  | noop
  deriving DecidableEq, Repr, Inhabited

abbrev InterruptQ := Unit → InterruptR

abbrev CheckPayloadQ := Runtime.Message → Future

structure Context where
  interrupt : InterruptQ
  payload : Unit → Runtime.Message
  checkPayload : CheckPayloadQ
  deriving Nonempty

structure Query where
  voted : Unit → Bool
  hasCertificate : Unit → Bool
  nowCertificate : CheckPayloadQ → RuntimeLibrary.FutureOption ViewProof
  checkReceivedMessage : CheckPayloadQ → ViewProof → Future
  nowVote : CheckPayloadQ → Future
  payloads : ViewProof → Option (List Runtime.Message)

inductive Message where
  | rawVote (pay : Runtime.Message)
  | vote (src : NodeID) (raw : Runtime.Message)
  deriving DecidableEq, Repr, Inhabited

end EpochVoteAPI
