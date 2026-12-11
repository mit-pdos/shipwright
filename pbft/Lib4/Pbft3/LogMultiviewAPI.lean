import Framework.Std.Program.RuntimeLibrary
import Lib4.Pbft3.ProtocolDefinitions

open Runtime (NodeID Time)
open ProtocolDefinitions (SeqNum View ViewValue ViewProof)

namespace LogMultiviewAPI

@[ext]
structure PublicParameters where
  leader0 : NodeID
  duration0 : Time
  deriving DecidableEq, Repr, Inhabited

structure Parameters extends PublicParameters where
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

inductive InterruptR where
  | send (val : ViewValue) (pay : ViewProof)
  | noop
  deriving DecidableEq, Repr, Inhabited

abbrev InterruptQ := Unit → InterruptR

abbrev UnsealQ :=
  ViewProof → RuntimeLibrary.FutureOption ViewValue

structure Context where
  interrupt : InterruptQ
  unseal_ : UnsealQ
  request : Unit → Option (ProtocolDefinitions.Value × ViewProof)
  deriving Nonempty

structure Query where
  nowCommit : UnsealQ → Option (SeqNum × ViewValue)
  nowCommitView : View → UnsealQ → Bool

end LogMultiviewAPI
