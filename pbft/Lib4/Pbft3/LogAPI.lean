import Lib4.Pbft3.SlotMultiviewAPI
import Lib4.Pbft3.ParamsQuorum

open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)

namespace LogAPI

abbrev Parameters := SlotMultiviewAPI.Parameters

abbrev UnsealQ := SlotMultiviewAPI.UnsealQ

abbrev CheckEpochQ := SlotMultiviewAPI.CheckEpochQ

abbrev MergeQ := SlotMultiviewAPI.MergeQ

abbrev Proposal :=
  SeqNum × ViewValue × ViewProof

structure Context where
  proposals : Unit → List Proposal
  epoch : Nat
  unseal_ : UnsealQ
  checkEpoch : CheckEpochQ
  merge : MergeQ
  stop : Nat → Bool
  low : SeqNum
  high : SeqNum
  deriving Nonempty

structure Query where
  nowCommit : UnsealQ → CheckEpochQ → MergeQ → Option (SeqNum × ViewValue)
  summary : SeqNum → SeqNum → Nat → List SummaryCodec.Entry
  commitCert : SeqNum → Nat → Option (Nat × ValueCertificate)
  checkCert : SeqNum → Nat → Nat → ValueCertificate →
    RuntimeLibrary.FutureOption ViewValue
  nowEntered : UnsealQ → CheckEpochQ → MergeQ →
    Option (SeqNum × Nat × ViewProof)

end LogAPI
