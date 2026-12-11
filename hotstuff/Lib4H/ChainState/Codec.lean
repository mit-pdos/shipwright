import Lib4H.HotStuff.ChainStateImplementation
import Lib4H.HotStuff.BlockCodec

open Classical

namespace ChainStateRemoveNetwork

theorem decodeMessage_encodeMessage (msg : ChainStateImplementation.Message) :
    ChainStateImplementation.decodeMessage
      (ChainStateImplementation.encodeMessage msg) = some msg := by
  cases msg with
  | fetch asker view =>
    have ha := StreamCodec.size_encodeNat_pos asker
    have hv := StreamCodec.size_encodeNat_pos view
    simp only [ChainStateImplementation.encodeMessage,
      ChainStateImplementation.decodeMessage, ByteArray.append_assoc,
      ByteArray.singleton_append_drop_one,
      StreamCodec.decodeNat_encodeNat_append, StreamCodec.decodeNat_encodeNat,
      ByteArray.size_append]
    simp [StreamCodec.encodeNat_ne_nil]
    omega
  | block view block cert =>
    have hv := StreamCodec.size_encodeNat_pos view
    have hb := StreamCodec.size_encodeNat_pos
      (HotStuffBlock.encodeBlock block).size
    simp only [ChainStateImplementation.encodeMessage,
      ChainStateImplementation.decodeMessage, ByteArray.append_assoc,
      ByteArray.singleton_append_drop_one,
      StreamCodec.decodeNat_encodeNat_append, ByteArray.take_append_of_size,
      ByteArray.drop_append_of_size, HotStuffBlock.decodeBlock_encodeBlock,
      HotStuffBlock.decodeValueCertificate_encodeValueCertificate,
      ByteArray.size_append]
    simp [StreamCodec.encodeNat_ne_nil]
    omega
  | commitCert cert =>
    have hv := StreamCodec.size_encodeNat_pos cert.view
    simp only [ChainStateImplementation.encodeMessage,
      ChainStateImplementation.decodeMessage,
      ByteArray.singleton_append_drop_one,
      HotStuffBlock.decodeValueCertificate_encodeValueCertificate,
      ByteArray.size_append]
    simp [ProtocolDefinitions.encodeValueCertificate, ByteArray.size_append]
    omega

theorem codec_invertible :
    Codec.Invertible ChainStateImplementation.messageCodec := by
  intro msg
  simp [Codec.invertibleFor, ChainStateImplementation.messageCodec,
    decodeMessage_encodeMessage]

end ChainStateRemoveNetwork
