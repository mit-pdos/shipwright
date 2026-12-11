import Framework.Codec
import Framework.NodeRuntime

namespace DissemMessage

inductive Message where
  | propose (v : ByteArray)
  | wake
  deriving DecidableEq, Repr, Inhabited

def encodeMessage (msg : Message) : Codec.BytesT :=
  match msg with
  | .propose v => [0].toByteArray ++ v
  | .wake => [1].toByteArray

def decodeMessage (data : Codec.BytesT) : Option Message :=
  if h : data.size = 0 then
    none
  else
    let tag := data[0]'(by omega)
    let rest := data.drop 1
    if tag = 0 then
      some (.propose rest)
    else if tag = 1 then
      if rest.size = 0 then some .wake else none
    else
      none

def messageCodec : Codec.Bytes Message :=
  { enc := encodeMessage, dec := decodeMessage }

theorem decode_encode (msg : Message) :
    decodeMessage (encodeMessage msg) = some msg := by
  cases msg with
  | propose v => simp [encodeMessage, decodeMessage]
  | wake => simp [encodeMessage, decodeMessage]

theorem codec_invertible : Codec.Invertible messageCodec := by
  intro msg
  simp [Codec.invertibleFor, messageCodec, decode_encode]

theorem encodeMessage_injective {a b : Message}
    (h : encodeMessage a = encodeMessage b) : a = b := by
  have ha := decode_encode a
  rw [h, decode_encode] at ha
  exact (Option.some.inj ha).symm

end DissemMessage
