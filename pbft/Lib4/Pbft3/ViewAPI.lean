import Lib4.Pbft3.EphemeralVoteAPI
import Lib4.Pbft3.ViewChangeVoteAPI
import Lib4.Pbft3.ParamsQuorum

open Runtime (NodeID Time)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace ViewAPI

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

abbrev CheckViewProofQ := EphemeralVoteAPI.CheckViewProofQ

abbrev CheckPrepareCertificateQ := ViewChangeVoteAPI.CheckPrepareCertificateQ

structure Context where
  pp : PreprepareAPI.Context
  checkEarlierPrepareCertificate : CheckPrepareCertificateQ
  deriving Nonempty

structure Query where
  nowCommit : PreprepareAPI.UnsealQ → Option ViewValue
  checkCurrent : Unit → Bool

  getCurrentPrepareCertificate : ViewChangeVoteAPI.GetCertificateQ
  checkCurrentPrepareCertificate : CheckPrepareCertificateQ

  checkSendableNewViewMessage : CheckPrepareCertificateQ →
    ViewChangeVoteAPI.CheckViewProofQ →
    RuntimeLibrary.FutureOption (ViewValue × Option ValueCertificate ×
        ViewProof)
  checkReceivedNewViewMessage : CheckPrepareCertificateQ →
    ViewProof → RuntimeLibrary.FutureOption (Option (ViewValue ×
          ValueCertificate))

def checkViewProof (unseal_ : PreprepareAPI.UnsealQ) : CheckViewProofQ :=
  fun (proof : ViewProof) => RuntimeLibrary.futureOptionBool (unseal_ proof)

end ViewAPI
