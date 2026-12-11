import Lib4H.HotStuff.Block
import Framework.Std.Program.RuntimeLibrary

open Runtime (NodeID Time)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace ChainStateAPI

@[ext]
structure PublicParameters where
  duration : Time
  deriving DecidableEq, Repr, Inhabited

structure Parameters extends PublicParameters where
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

structure Context where
  entered : Unit → Option (View × ViewProof)
  prepared : Unit → Option (View × ValueCertificate × ViewValue)
  precommitted : Unit → Option (View × ValueCertificate × ViewValue)
  committed : Unit → Option (View × ValueCertificate × ViewValue)
  proposalQC : Unit → Option (ValueCertificate × ViewValue)
  enteredQC : Unit → Option (ValueCertificate × ViewValue)
  checkCertificate : ValueCertificate → RuntimeLibrary.FutureOption ViewValue
  checkCommit : ValueCertificate → RuntimeLibrary.FutureOption ViewValue
  enteredCommit : Unit → Option ValueCertificate
  runs : Unit → Bool
  deriving Nonempty

structure Query where
  curView : Unit → View
  entryProof : View → Option ViewProof
  prepareQC : Unit → Option (ValueCertificate × ViewValue)
  lockedQC : Unit → Option ValueCertificate
  commitQC : Unit → Option (ValueCertificate × ViewValue)
  blockAt : View → Option HotStuffBlock.Block
  frontier : Unit → Nat
  nowDecided : Option (View × ValueCertificate × ViewValue) →
    Option (Nat × HotStuffBlock.Block)
  behind : Unit → Bool
  failures : Unit → Nat

end ChainStateAPI
