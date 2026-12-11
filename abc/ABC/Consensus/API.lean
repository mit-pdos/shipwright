import Framework.NodeRuntime
import Framework.Link.Params
import ABC.Common

open Runtime (NodeID)

namespace ConsensusAPI

structure Parameters where
  leader : NodeID
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

structure Context where
  propose : Unit → Option ByteArray
  deriving Nonempty

structure Query where
  decided : Unit → Option ByteArray

end ConsensusAPI
