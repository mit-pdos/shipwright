import Lib4H.HotStuff.RClientsImplementation

open Classical

namespace RClientsRemoveNetwork

theorem decodeMessage_encodeMessage (msg : RClientsImplementation.Message) :
    RClientsImplementation.decodeMessage
      (RClientsImplementation.encodeMessage msg) = some msg := by
  cases msg
  simp [RClientsImplementation.encodeMessage,
    RClientsImplementation.decodeMessage]

theorem codec_invertible :
    Codec.Invertible RClientsImplementation.messageCodec := by
  intro msg
  simp [Codec.invertibleFor, RClientsImplementation.messageCodec,
    decodeMessage_encodeMessage]

end RClientsRemoveNetwork
