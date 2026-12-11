import Lib4.Pbft3.EphemeralVoteAPI
import Lib4.Pbft3.ViewChangeVoteAPI

open Runtime (NodeID Time)
open ProtocolDefinitions (SeqNum View ViewValue ViewProof ValueCertificate)

namespace LogViewAPI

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

inductive InterruptR where
  | send (num : SeqNum) (val : ViewValue) (pay : ViewProof)
      (ocert : Option ValueCertificate)
  | wake (pay : ViewProof) (val : ViewValue) (ocert : Option ValueCertificate)
  | noop
  deriving DecidableEq, Repr, Inhabited

abbrev InterruptQ := Unit → InterruptR

structure Context where
  interrupt : InterruptQ
  unseal_ : PreprepareAPI.UnsealQ
  checkEarlierPrepareCertificate : CheckPrepareCertificateQ
  deriving Nonempty

structure Query where
  nowCommit : PreprepareAPI.UnsealQ → Option (SeqNum × ViewValue)
  nextUnused : Unit → SeqNum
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

end LogViewAPI
