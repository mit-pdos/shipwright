import Framework.Std.Program.RuntimeLibrary
import Lib4.Pbft3.ExecutionLedger
import Lib4.Pbft3.ReplicatedLogServiceAPI

open Runtime (NodeID Time)
open ProtocolDefinitions (SeqNum View ViewProof Value)

namespace RClientsAPI

abbrev Counter := ProtocolDefinitions.Counter

abbrev Key := CoreAPI.Key

@[ext]
structure PublicParameters extends
    toLS : ReplicatedLogServiceAPI.PublicParameters where
  leader0 : NodeID
  deriving DecidableEq, Repr, Inhabited

structure Parameters extends PublicParameters where
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

abbrev Cast := SeqNum × List Counter × Runtime.Message

abbrev ExpectedQ := NodeID → Counter

structure Context where
  incoming : Unit → Option CoreAPI.Candidate
  readRequest : ViewProof → Option CoreAPI.Candidate
  wellformed : Runtime.Message → Bool
  decided : Unit → Option (Nat × Option Key)
  proposed : Unit → Option (View × Option Key)
  entered : Unit → Option View
  curView : Unit → View
  record : Unit → ExecutionLedger.Decision
  run : Unit → Bool
  snapshot : Unit → Runtime.Message
  deriving Nonempty

structure Query where
  heldRequest : View → ExpectedQ → Option (Value × ViewProof × Key)
  proposedIn : Unit → Option View
  requestValue : ViewProof → Value
  delivered : (Runtime.Message → Bool) → ExecutionLedger.Decision →
      List ExecutionLedger.Command
  executed : (Runtime.Message → Bool) → ExecutionLedger.Decision → List Key
  expected : ExpectedQ
  expectedAfter : (Runtime.Message → Bool) →
      ExecutionLedger.Decision → ExpectedQ
  progress : Unit → SeqNum
  recorded : SeqNum → Bool
  hi : Unit → SeqNum
  progressAfter : (Runtime.Message → Bool) → ExecutionLedger.Decision → SeqNum
  self : Unit → NodeID
  holds : View → Bool
  leads : View → Bool

end RClientsAPI
