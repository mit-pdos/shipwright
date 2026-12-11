import Lib4.Pbft3.CoreAPI

open Runtime (NodeID Time Future)
open ProtocolDefinitions (SeqNum ViewProof)

namespace CoreReqAPI

abbrev Key := CoreAPI.Key
abbrev Candidate := CoreAPI.Candidate
abbrev ExpectedQ := CoreAPI.ExpectedQ
abbrev CheckEpochQ := CoreAPI.CheckEpochQ

structure Context where
  incoming : Unit → Option Candidate
  readRequest : ViewProof → Option Candidate
  expected : ExpectedQ
  wellformed : Runtime.Message → Bool
  executed : List Key
  decided : Option (SeqNum × List Key)
  proposed : List (SeqNum × Option Key)
  newCertificate : Option (Nat × ViewProof)
  checkEpoch : CheckEpochQ
  entered : Option (SeqNum × Nat)
  voting : Option Nat
  installed : Unit → Option (SeqNum × ExpectedQ)
  peerQuiet : Unit → Bool
  peerInitial : Unit → Bool
  behind : Bool
  certified : Option (SeqNum × Runtime.Message)
  deriving Nonempty

structure Query where
  epoch : Unit → Nat
  ecert : Unit → ViewProof
  suspected : Unit → Nat
  top : Unit → Nat
  slots : Unit → SeqNum
  leads : Nat → Bool
  woken : SeqNum → Bool
  pending : Unit → Nat
  heldBatch : ExpectedQ → List (ProtocolDefinitions.Value × ViewProof × Key)
  holds : Key → Bool
  relayed : Unit → Option ViewProof
  admitting : ExpectedQ → (Runtime.Message → Bool) → Option Candidate →
    Option (ProtocolDefinitions.Value × ViewProof × Key)
  self : Unit → NodeID
  ppspeculate : Unit → Nat
  maxBatch : Unit → Nat
  holding : Unit → Bool
  initial : Unit → Bool
  wm : Unit → SeqNum
  wmCert : Unit → Runtime.Message
  runs : Unit → List SlotRuns.Run
  runs_ok : SlotRuns.Covered (fun s => woken s = true) (runs ())

inductive Message where
  | epochCert (epoch : Nat) (cert : ViewProof)
  | relay (proof : ViewProof)
  deriving DecidableEq, Repr, Inhabited

end CoreReqAPI
