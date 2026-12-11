import Lib4H.HotStuff.RelayedVoteAPI

open Runtime (NodeID Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace HotStuffRoundAPI

abbrev GetCertificateQ := RelayedVoteAPI.GetCertificateQ

abbrev CheckCertificateQ := RelayedVoteAPI.CheckCertificateQ

abbrev CheckViewProofQ := RelayedVoteAPI.CheckViewProofQ

inductive InterruptR where
  | wake (proof : ViewProof)
  | send (val : ViewValue) (proof : ViewProof) (ocert : Option ValueCertificate)
  | noop
  deriving DecidableEq, Repr, Inhabited

abbrev InterruptQ := Unit → InterruptR

abbrev UnsealQ := PreprepareAPI.UnsealQ

@[ext]
structure PublicParameters where
  leader0 : NodeID
  view : View
  deriving DecidableEq, Repr, Inhabited

structure Parameters extends PublicParameters where
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

structure Context where
  interrupt : InterruptQ
  unseal_ : UnsealQ
  mayVote : ViewProof → Bool
  stopped : Future
  retire : Future
  deriving Nonempty

structure Query where
  currentLeader : Unit → NodeID
  getPrepareCertificate : GetCertificateQ
  checkPrepareCertificate : CheckCertificateQ
  getPrecommitCertificate : GetCertificateQ
  checkPrecommitCertificate : CheckCertificateQ
  getCommitCertificate : GetCertificateQ
  checkCommitCertificate : CheckCertificateQ
  checkCertificate : CheckCertificateQ
  nowPrepare : CheckViewProofQ → Option (ValueCertificate × ViewValue)
  nowPrecommit : CheckViewProofQ → Option (ValueCertificate × ViewValue)
  nowCommit : CheckViewProofQ → Option (ValueCertificate × ViewValue)
  nowEnterView : UnsealQ → Future →
    Option (ViewProof × ViewValue × Option ValueCertificate)
  nowVoted : UnsealQ →
    Option (ViewProof × ViewValue × Option ValueCertificate)
  isCommitted : Unit → Bool

def checkViewProof (unseal_ : PreprepareAPI.UnsealQ) : CheckViewProofQ :=
  RelayedVoteAPI.checkViewProof unseal_

end HotStuffRoundAPI
