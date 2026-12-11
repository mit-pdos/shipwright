import Framework.Dafny.Core
import Framework.Std.Program.RuntimeLibrary
import Lib4.Pbft3.ExecutionLedger
import Lib4.Pbft3.SlotRuns

open Runtime (NodeID Time Future)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)

namespace CoreAPI

abbrev Counter := ProtocolDefinitions.Counter

abbrev Key := NodeID × Counter

@[ext]
structure PublicParameters where
  duration : Time
  capacity : SeqNum
  allotment : SeqNum
  vduration : Time
  leader0 : NodeID
  period : SeqNum
  window : SeqNum
  issuers : NodeID
  deriving DecidableEq, Repr, Inhabited

structure Parameters extends PublicParameters where
  dir : Runtime.Directory.Indexed
  id : NodeID
  ppspeculate : Nat
  maxBatch : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

abbrev CheckEpochQ := Nat → ViewProof → Future

abbrev CheckCheckpointQ :=
  SeqNum → Runtime.Message → RuntimeLibrary.FutureOption Runtime.Message

structure Candidate where
  key : Key
  val : ProtocolDefinitions.Value
  proof : ViewProof
  ok : Future

abbrev ExpectedQ := NodeID → Counter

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
  base : SeqNum
  behind : Bool
  decisionOf : SeqNum → Option (Nat × ValueCertificate)
  fetched : Option (SeqNum × Nat × ValueCertificate)
  record : ExecutionLedger.Decision
  run : Bool
  snapshot : Unit → Runtime.Message
  stable : Option (SeqNum × Runtime.Message × Runtime.Message)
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
  ppspeculate : Unit → Nat
  maxBatch : Unit → Nat
  nowStable : Unit → RuntimeLibrary.FutureOption
    (SeqNum × Runtime.Message × Runtime.Message)
  progressAfter : (Runtime.Message → Bool) → ExecutionLedger.Decision → SeqNum
  self : Unit → NodeID
  wm : Unit → SeqNum
  wmCert : Unit → Runtime.Message
  runs : Unit → List SlotRuns.Run
  runs_ok : SlotRuns.Covered (fun s => woken s = true) (runs ())

inductive Message where
  | epochCert (epoch : Nat) (cert : ViewProof)
  | fetch (asker : NodeID) (num : SeqNum)
  | decision (num : SeqNum) (depoch : Nat) (dcert : Runtime.Message)
  | relay (proof : ViewProof)
  | checkpoint (voter : NodeID) (craw : Runtime.Message)
  | rawCheckpoint (cnum : SeqNum) (state : Runtime.Message)
  | stable (snum : SeqNum) (scert : Runtime.Message)
  deriving DecidableEq, Repr, Inhabited

def remove (xs : List Key) (key : Key) : List Key :=
  if h : xs.length = 0 then
    []
  else
    (if xs[0]'(by omega) = key then [] else [xs[0]'(by omega)]) ++
        remove (xs.drop 1) key
termination_by xs.length
decreasing_by simp; omega

def witnessed {K : Type} (w : K → Option Time) (k : K) (time : Time)
    (delay : Time) : Option Time :=
  if h : Dafny.IMap.Mem w k then
    if time ≤ Dafny.IMap.get w k h + 1 ∧ Dafny.IMap.get w k h ≤ time + delay
    then some (Dafny.IMap.get w k h) else none
  else
    none

def rearm (prev : Option Time) (t : Time) : Time :=
  if prev.isSome = true ∧ prev.get! < t then prev.get! else t

end CoreAPI
