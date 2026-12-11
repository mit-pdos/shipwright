import Framework.Std.Program.RuntimeLibrary
import Lib4.Pbft3.SummaryCodec
import Lib4.Pbft3.EpochProofCodec
import Lib4.Pbft3.ParamsQuorum

open Runtime (NodeID Future)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)

namespace SlotMultiviewAPI

@[ext]
structure PublicParameters where
  leader0 : NodeID
  deriving DecidableEq, Repr, Inhabited

structure Parameters extends PublicParameters where
  dir : Runtime.Directory.Indexed
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Parameters.size (p : Parameters) : NodeID :=
  p.dir.size

inductive InterruptR where
  | propose (val : ViewValue) (pay : ViewProof)
  | noop
  deriving DecidableEq, Repr, Inhabited

abbrev InterruptQ := Unit → InterruptR

abbrev UnsealQ :=
  ViewProof → RuntimeLibrary.FutureOption ViewValue

abbrev CheckEpochQ := Nat → ViewProof → Future

abbrev MergeQ := Nat → ViewProof → Option SummaryCodec.Merged

structure Checks where
  unseal_ : UnsealQ
  checkEpoch : CheckEpochQ
  merge : MergeQ
  num : SeqNum
  deriving Nonempty

structure Context where
  interrupt : InterruptQ
  epoch : Nat
  checks : Checks
  stop : Nat → Bool
  retire : Bool
  hold : Bool
  deriving Nonempty

structure Query where
  nowCommit : Checks → Option ViewValue
  highest : Nat → Option (Nat × Nat × ValueCertificate)
  commitCert : Nat → Option (Nat × ValueCertificate)
  checkCert : Nat → Nat → ValueCertificate →
    RuntimeLibrary.FutureOption ViewValue
  nowEntered : Checks → Option (Nat × ViewProof)

abbrev Unsealed :=
  Option (ViewValue × Option ValueCertificate)

def epochUnseal (certx : Nat → Nat → ValueCertificate →
      Option ViewValue) (checks : SlotMultiviewAPI.Checks)
    (epoch : Nat) (pf : ViewProof) : Unsealed :=
  let op := EpochProofCodec.decode pf
  if op.isNone || op.get!.epoch != epoch then
    none
  else
    let ep := op.get!
    let om := checks.merge epoch ep.cert
    if om.isNone || !checks.checkEpoch epoch ep.cert () then
      none
    else if checks.num < om.get!.low || checks.num ≥ om.get!.limit then
      none
    else if checks.num ∈ om.get!.m then
      let entry := om.get!.m.get! checks.num
      if ep.request.isSome then
        none
      else
        let v := certx entry.epoch entry.kind entry.cert
        if v.isSome then some (v.get!, some entry.cert) else none
    else if ep.request.isNone then
      some (none, none)
    else
      let v := checks.unseal_ ep.request.get! ()
      if v.isSome then some (v.get!, none) else none

end SlotMultiviewAPI
