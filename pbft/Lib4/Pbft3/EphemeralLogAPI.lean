import Lib4.Pbft3.EphemeralBroadcastAPI
import Lib4.Pbft3.ViewChangeVoteAPI
import Lib4.Pbft3.ParamsQuorum

open Runtime (Future)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)

namespace EphemeralLogAPI

abbrev Parameters := EphemeralBroadcastAPI.Parameters

abbrev UnsealQ := PreprepareAPI.UnsealQ

def logWindow : SeqNum := 4

inductive InterruptR where
  | wake (num : SeqNum) (proof : ViewProof)
  | send (num : SeqNum) (val : ViewValue) (proof : ViewProof)
      (ocert : Option ValueCertificate)
  | noop
  deriving DecidableEq, Repr, Inhabited

abbrev InterruptQ := Unit → InterruptR

structure Context where
  interrupt : InterruptQ
  unseal_ : UnsealQ
  checkTimedOut : Future
  deriving Nonempty

structure Query where
  nextUnused : Unit → SeqNum
  getPrepareCertificate : ViewChangeVoteAPI.GetPrepareCertificateQ
  checkPrepareCertificate : ViewChangeVoteAPI.CheckPrepareCertificateQ
  nowCommit : UnsealQ → Option (SeqNum × ViewValue)
  nowEnterView : UnsealQ → Future → Option (SeqNum × ViewProof × ViewValue ×
        Option ValueCertificate)

end EphemeralLogAPI
