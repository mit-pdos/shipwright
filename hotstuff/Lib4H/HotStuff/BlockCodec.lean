import Lib4H.HotStuff.Block
import Framework.Dafny.Bytes

open Runtime (NodeID Signature)
open ProtocolDefinitions (ViewProof ValueCertificate)
open Classical

namespace HotStuffBlock

theorem decodeVoters_encodeVoters (voters : List (NodeID × Signature))
    (rest : Codec.BytesT) : ProtocolDefinitions.decodeVoters
        (ProtocolDefinitions.encodeVoters voters ++ rest) = (voters, rest) := by
  induction voters with
  | nil =>
    rw [ProtocolDefinitions.encodeVoters, ProtocolDefinitions.decodeVoters]
    simp
  | cons v vs ih =>
    rw [ProtocolDefinitions.encodeVoters, ProtocolDefinitions.decodeVoters]
    simp +arith [ih]

theorem decodeValueCertificate_encodeValueCertificate (c : ValueCertificate) :
    ProtocolDefinitions.decodeValueCertificate
      (ProtocolDefinitions.encodeValueCertificate c) = some c := by
  unfold ProtocolDefinitions.decodeValueCertificate
    ProtocolDefinitions.encodeValueCertificate
  simp only [ByteArray.append_assoc, StreamCodec.decodeNat_encodeNat_append,
    decodeVoters_encodeVoters]

theorem decodeProposal_encodeProposal (p : Proposal) :
    decodeProposal (encodeProposal p) = some p := by
  obtain ⟨b, hq, e⟩ := p
  have hb := StreamCodec.size_encodeNat_pos (encodeBlock b).size
  cases hq with
  | none =>
    simp only [encodeProposal, decodeProposal, ByteArray.append_assoc,
      StreamCodec.decodeNat_encodeNat_append, ByteArray.take_append_of_size,
      ByteArray.drop_append_of_size, decodeBlock_encodeBlock,
      ByteArray.size_append]
    simp
  | some c =>
    have hc := StreamCodec.size_encodeNat_pos
      (ProtocolDefinitions.encodeValueCertificate c).size
    simp only [encodeProposal, decodeProposal, ByteArray.append_assoc,
      StreamCodec.decodeNat_encodeNat_append, ByteArray.take_append_of_size,
      ByteArray.drop_append_of_size, decodeBlock_encodeBlock,
      ByteArray.size_append]
    simp [decodeValueCertificate_encodeValueCertificate]
    omega

theorem proposalCodec_invertible : Codec.Invertible proposalCodec := by
  intro p
  simp [Codec.invertibleFor, proposalCodec, decodeProposal_encodeProposal]

theorem blockCodec_invertible : Codec.Invertible blockCodec := by
  intro b
  simp [Codec.invertibleFor, blockCodec, decodeBlock_encodeBlock]

theorem decodeEntry_entryGenesis :
    decodeEntry entryGenesis = some .genesis := by
  decide

theorem decodeEntry_entryViewChange (vc : ViewProof) :
    decodeEntry (entryViewChange vc) = some (.viewChange vc) := by
  simp [decodeEntry, entryViewChange]

theorem decodeEntry_entryCommit (cert : ValueCertificate) :
    decodeEntry (entryCommit cert) = some (.commit cert) := by
  simp [decodeEntry, entryCommit, decodeValueCertificate_encodeValueCertificate]

end HotStuffBlock
