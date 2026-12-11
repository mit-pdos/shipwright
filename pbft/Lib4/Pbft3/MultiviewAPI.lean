import Lib4.Pbft3.EphemeralVoteAPI

open Runtime (NodeID Time)
open ProtocolDefinitions (View ViewValue ViewProof)

namespace MultiviewAPI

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

abbrev CheckViewProofQ := EphemeralVoteAPI.CheckViewProofQ

inductive InterruptR where
  | send (val : ViewValue) (pay : ViewProof)
  | noop
  deriving DecidableEq, Repr, Inhabited

abbrev InterruptQ := Unit → InterruptR

def interruptNoop : InterruptR :=
  .noop

abbrev UnsealQ := ViewProof → RuntimeLibrary.FutureOption ViewValue

structure Context where
  interrupt : InterruptQ
  unseal_ : UnsealQ
  deriving Nonempty

structure Query where
  nowCommit : UnsealQ → Option ViewValue
  nowCommitView : View → UnsealQ → Bool

end MultiviewAPI
