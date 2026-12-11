import Framework.Std.Program.RuntimeLibrary
import Lib4.Pbft3.ProtocolDefinitions

open Runtime (NodeID)
open ProtocolDefinitions (ViewValue)

namespace OptionalBroadcastAPI

@[ext]
structure PublicParameters where
  client : NodeID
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
  | send (val : ProtocolDefinitions.Value) (leader : NodeID)
  | noop
  deriving DecidableEq, Repr, Inhabited

abbrev InterruptQ := Unit → InterruptR

structure Context where
  interrupt : InterruptQ
  deriving Nonempty

structure Query where
  nowTerminate : RuntimeLibrary.FutureOption ViewValue

end OptionalBroadcastAPI
