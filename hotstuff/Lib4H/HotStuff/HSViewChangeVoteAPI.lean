import Framework.Std.Program.RuntimeLibrary
import Lib4.Pbft3.ProtocolDefinitions

open Runtime (NodeID Time Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace HSViewChangeVoteAPI

@[ext]
structure PublicParameters where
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
  | wake (proof : ViewProof) (val : ViewValue) (ocert : Option ValueCertificate)
  | noop
  deriving DecidableEq, Repr, Inhabited

abbrev InterruptQ := Unit → InterruptR

abbrev GetCertificateQ :=
  Unit → Option (Option (ValueCertificate × ViewValue))

abbrev GetPrepareCertificateQ :=
  Unit → Option (ValueCertificate × ViewValue)

abbrev CheckPrepareCertificateQ :=
  ValueCertificate → RuntimeLibrary.FutureOption ViewValue

abbrev CheckViewProofQ := ViewProof → Future

structure Context where
  interrupt : InterruptQ
  getPrepareCertificate : GetPrepareCertificateQ
  checkPrepareCertificate : CheckPrepareCertificateQ
  checkViewProof : CheckViewProofQ
  left : Future
  failures : Unit → Nat
  deriving Nonempty

structure Query where
  getView : Unit → View
  checkCurrent : Unit → Bool
  checkTimedOut : Future
  getCertificate : GetCertificateQ
  nowSendableMessage : CheckPrepareCertificateQ → CheckViewProofQ →
    RuntimeLibrary.FutureOption (ViewValue × Option ValueCertificate ×
        ViewProof)
  checkReceivedMessage : CheckPrepareCertificateQ →
    ViewProof → RuntimeLibrary.FutureOption (Option (ViewValue ×
          ValueCertificate))
  nowEnterView : CheckPrepareCertificateQ → CheckViewProofQ →
    RuntimeLibrary.FutureOption ViewProof

end HSViewChangeVoteAPI
