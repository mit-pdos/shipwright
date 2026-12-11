import Framework.Std.Program.RuntimeLibrary
import Lib4.Pbft3.ProtocolDefinitions

open Runtime (NodeID Time)
open ProtocolDefinitions (View ViewValue ViewProof)

namespace ClientAPI

@[ext]
structure PublicParameters where
  client : NodeID
  duration : Time
  deriving DecidableEq, Repr, Inhabited

structure Parameters (PrivParams : Type) extends PublicParameters where
  priv : PrivParams
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size {PrivParams : Type} (p : Parameters PrivParams) :
    NodeID :=
  p.dir.size

inductive InterruptR where
  | sendRequest (val : ProtocolDefinitions.Value)
  | sendResponse (oval : ViewValue)
  | noop
  deriving DecidableEq, Repr, Inhabited

abbrev InterruptQ := Unit → InterruptR

structure Context where
  interrupt : InterruptQ
  nowCommitView : View → Bool
  deriving Nonempty

structure Query where
  nowSendableMessage : RuntimeLibrary.FutureOption
      (ProtocolDefinitions.Value × ViewProof)
  nowTerminate : RuntimeLibrary.FutureOption ViewValue
  checkReceivedMessage : ViewProof →
      RuntimeLibrary.FutureOption ProtocolDefinitions.Value
  currentLeader : Unit → NodeID

  outstandingRequest : Unit → Option (ProtocolDefinitions.Value × ViewProof)

end ClientAPI
