import Lib4.Pbft3.PreprepareAPI

open Runtime (NodeID Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace EphemeralVoteAPI

@[ext]
structure PublicParameters where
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
  | send (val : ViewValue) (proof : ViewProof)
  | noop
  deriving DecidableEq, Repr, Inhabited

abbrev InterruptQ := Unit → InterruptR

def valDigest (hash : Runtime.Hasher) : ViewValue → Runtime.Message
  | some v => ByteArray.empty.push 1 ++ hash v
  | none => ByteArray.empty.push 0

abbrev DigestHintQ := Unit → Option (ViewValue × Runtime.Message)

def DigestHintOk (hash : Runtime.Hasher) (hint : DigestHintQ) : Prop :=
  ∀ v d, hint () = some (v, d) → d = valDigest hash v

abbrev CheckViewProofQ := ViewProof → Future

abbrev GetCertificateQ :=
  Unit → Option (ValueCertificate × ViewValue)

abbrev CheckCertificateQ :=
  ValueCertificate → RuntimeLibrary.FutureOption ViewValue

structure Context where
  interrupt : InterruptQ
  unseal_ : PreprepareAPI.UnsealQ
  retire : Future
  hold : Future
  dhint : DigestHintQ := fun () => none
  deriving Nonempty

def checkViewProof (unseal_ : PreprepareAPI.UnsealQ) : CheckViewProofQ :=
  fun (proof : ViewProof) => RuntimeLibrary.futureOptionBool (unseal_ proof)

structure Query where
  getCertificate : GetCertificateQ
  checkCertificate : CheckCertificateQ
  getViewProof : RuntimeLibrary.FutureOption ViewProof
  nowEnterView : PreprepareAPI.UnsealQ → Option (ViewProof ×
    ViewValue × Option ValueCertificate)
  nowSendableMessage : CheckViewProofQ → Option (ViewValue ×
    ViewProof × ValueCertificate)
  hasCertificate : Unit → Bool
  sendDigest : DigestHintQ := fun () => none

end EphemeralVoteAPI
