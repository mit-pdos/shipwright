import Lib4H.HotStuff.Block
import Framework.Std.Program.RuntimeLibrary

open Runtime (NodeID Time Future)
open ProtocolDefinitions (View ViewValue ViewProof Value ValueCertificate)

namespace ChainAPI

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
  | propose (view : View) (block : HotStuffBlock.Block)
      (highQC : Option ValueCertificate) (entry : ViewProof)
  | wake (view : View) (entry : ViewProof)
  | noop
  deriving DecidableEq, Repr, Inhabited

abbrev InterruptQ := Unit → InterruptR

structure Reads where
  curView : Unit → View
  entryProof : View → Option ViewProof
  lockedQC : Unit → Option ValueCertificate
  prepareQC : Unit → Option (ValueCertificate × ViewValue)
  checkRequest : ViewProof → RuntimeLibrary.FutureOption Value
  heldRequest : Unit → Bool
  failures : Unit → Nat
  deriving Nonempty

structure Context extends Reads where
  interrupt : InterruptQ
  deriving Nonempty

structure Query where
  nowPrepare : Reads → Option (View × ValueCertificate × ViewValue)
  nowPrecommit : Reads → Option (View × ValueCertificate × ViewValue)
  nowCommit : Reads → Option (View × ValueCertificate × ViewValue)
  nowViewChangeCertificate :
    Reads → Option (View × ViewProof × Option (ValueCertificate × ViewValue))
  nowEnterView : Reads → Option (View × ViewProof)
  nowProposal : Reads →
    Option (View × HotStuffBlock.Block × Option (ValueCertificate × ViewValue))
  checkEntry : View → ViewProof → Future
  highQCOf : View → ViewProof →
    RuntimeLibrary.FutureOption (Option (ValueCertificate × ViewValue))
  checkCertificate : ValueCertificate → RuntimeLibrary.FutureOption ViewValue

end ChainAPI
