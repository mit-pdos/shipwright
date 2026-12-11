import Lib4.Pbft3.CoreAPI

open Runtime (NodeID Time Future)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)

namespace LogManagerAPI

abbrev Key := CoreAPI.Key
abbrev ExpectedQ := CoreAPI.ExpectedQ
abbrev CheckCheckpointQ := CoreAPI.CheckCheckpointQ

structure Context where
  wellformed : Runtime.Message → Bool
  record : ExecutionLedger.Decision
  run : Bool
  snapshot : Unit → Runtime.Message
  stable : Option (SeqNum × Runtime.Message × Runtime.Message)
  decisionOf : SeqNum → Option (Nat × ValueCertificate)
  fetched : Option (SeqNum × Nat × ValueCertificate)
  base : SeqNum
  behind : Bool
  holding : Unit → Bool
  peerInitial : Unit → Bool
  wm : Unit → SeqNum
  wmCert : Unit → Runtime.Message
  deriving Nonempty

structure Query where
  delivered : (Runtime.Message → Bool) → ExecutionLedger.Decision →
      List ExecutionLedger.Command
  executed : (Runtime.Message → Bool) → ExecutionLedger.Decision → List Key
  expected : ExpectedQ
  expectedAfter : (Runtime.Message → Bool) →
      ExecutionLedger.Decision → ExpectedQ
  progress : Unit → SeqNum
  recorded : SeqNum → Bool
  recordedCount : Unit → Nat
  hi : Unit → SeqNum
  low : Unit → SeqNum
  stableCert : Unit → Runtime.Message
  stableState : Unit → Runtime.Message
  checkCheckpoint : CheckCheckpointQ
  window : Unit → SeqNum
  nowStable : Unit → RuntimeLibrary.FutureOption
    (SeqNum × Runtime.Message × Runtime.Message)
  progressAfter : (Runtime.Message → Bool) → ExecutionLedger.Decision → SeqNum
  installedAt : (Runtime.Message → Bool) → ExecutionLedger.Decision → Bool →
      Option (SeqNum × Runtime.Message × Runtime.Message) →
      Option (SeqNum × ExpectedQ)
  quiet : Unit → Bool
  initial : Unit → Bool

inductive Message where
  | fetch (asker : NodeID) (num : SeqNum)
  | decision (num : SeqNum) (depoch : Nat) (dcert : Runtime.Message)
  | checkpoint (voter : NodeID) (craw : Runtime.Message)
  | rawCheckpoint (cnum : SeqNum) (state : Runtime.Message)
  | stable (snum : SeqNum) (scert : Runtime.Message)
  deriving DecidableEq, Repr, Inhabited

end LogManagerAPI
