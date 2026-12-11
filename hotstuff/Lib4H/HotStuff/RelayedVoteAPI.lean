import Lib4.Pbft3.EphemeralVoteAPI

open Runtime (NodeID Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace RelayedVoteAPI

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

abbrev InterruptR := EphemeralVoteAPI.InterruptR

abbrev InterruptQ := EphemeralVoteAPI.InterruptQ

abbrev CheckViewProofQ := EphemeralVoteAPI.CheckViewProofQ

abbrev GetCertificateQ := EphemeralVoteAPI.GetCertificateQ

abbrev CheckCertificateQ := EphemeralVoteAPI.CheckCertificateQ

abbrev Context := EphemeralVoteAPI.Context

abbrev Query := EphemeralVoteAPI.Query

def checkViewProof (unseal_ : PreprepareAPI.UnsealQ) : CheckViewProofQ :=
  EphemeralVoteAPI.checkViewProof unseal_

def leader (p : Parameters) : NodeID :=
  ProtocolDefinitions.leader p.leader0 p.size p.view

end RelayedVoteAPI
