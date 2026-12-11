import Lib4.Pbft3.EphemeralVoteAPI

open Runtime (NodeID Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace EphemeralBroadcastAPI

abbrev GetCertificateQ := EphemeralVoteAPI.GetCertificateQ

abbrev CheckCertificateQ := EphemeralVoteAPI.CheckCertificateQ

abbrev CheckViewProofQ := EphemeralVoteAPI.CheckViewProofQ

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
  checkTimedOut : Future
  retire : Future
  hold : Future
  deriving Nonempty

structure Query where
  currentLeader : Unit → NodeID
  getPrepareCertificate : EphemeralVoteAPI.GetCertificateQ
  checkPrepareCertificate : EphemeralVoteAPI.CheckCertificateQ
  checkCommitCertificate : EphemeralVoteAPI.CheckCertificateQ
  nowPrepare : CheckViewProofQ → Option (ValueCertificate × ViewValue)
  nowCommit : CheckViewProofQ → Option ViewValue
  nowEnterView : PreprepareAPI.UnsealQ → Future →
    Option (ViewProof × ViewValue × Option ValueCertificate)
  isCommitted : Unit → Bool
  getCommitCertificate : EphemeralVoteAPI.GetCertificateQ

def checkViewProof (unseal_ : PreprepareAPI.UnsealQ) : CheckViewProofQ :=
  EphemeralVoteAPI.checkViewProof unseal_

end EphemeralBroadcastAPI
