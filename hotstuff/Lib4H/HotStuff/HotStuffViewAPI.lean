import Lib4H.HotStuff.Block
import Lib4H.HotStuff.HotStuffRoundAPI
import Lib4H.HotStuff.HSViewChangeVoteAPI

open Runtime (NodeID Time Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace HotStuffViewAPI

@[ext]
structure PublicParameters where
  leader0 : NodeID
  duration0 : Time
  view : View
  deriving DecidableEq, Repr, Inhabited

structure Parameters extends PublicParameters where
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

inductive InterruptR where
  | wake (proof : ViewProof)
  | propose (val : ViewValue) (pay : ViewProof)
      (ocert : Option ValueCertificate)
  | noop
  deriving DecidableEq, Repr, Inhabited

abbrev InterruptQ := Unit → InterruptR

structure Reads where
  unseal_ : PreprepareAPI.UnsealQ
  checkEntry : ViewProof → Future
  getPrepareCertificate : Unit → Option (ValueCertificate × ViewValue)
  checkEarlierCertificate :
    ValueCertificate → RuntimeLibrary.FutureOption ViewValue
  left : Future
  failures : Unit → Nat
  mayVote : ViewProof → Bool
  deriving Nonempty

structure Context extends Reads where
  interrupt : InterruptQ
  deriving Nonempty

structure Query where
  nowPrepare : Reads → Option (ValueCertificate × ViewValue)
  nowPrecommit : Reads → Option (ValueCertificate × ViewValue)
  nowCommit : Reads → Option (ValueCertificate × ViewValue)
  nowViewChangeCertificate :
    Reads → Option (ViewProof × Option (ValueCertificate × ViewValue))
  checkViewChangeCertificate : Reads → ViewProof →
    RuntimeLibrary.FutureOption (Option (ValueCertificate × ViewValue))
  checkCertificate : ValueCertificate → RuntimeLibrary.FutureOption ViewValue
  checkCommitCertificate :
    ValueCertificate → RuntimeLibrary.FutureOption ViewValue
  nowEnterView : Reads → Option ViewProof
  nowProposal :
    Reads → Option (HotStuffBlock.Block × Option (ValueCertificate × ViewValue))
  timedOut : Future

end HotStuffViewAPI
