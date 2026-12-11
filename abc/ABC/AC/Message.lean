import Framework.Codec
import Framework.NodeRuntime

open Runtime (NodeID Signature)

namespace ACMessage

inductive Message where
  | submit (j : NodeID) (v : ByteArray)
  | target (v : ByteArray)
  | light (v : ByteArray) (ts : Signature)
  | full (v : ByteArray) (cert : List (NodeID × Signature))
  | wake
  deriving DecidableEq, Repr, Inhabited

def encodeCert : List (NodeID × Signature) → ByteArray
  | [] => ByteArray.empty
  | (j, s) :: rest =>
    StreamCodec.encodeNat j ++
      (StreamCodec.encodeNat s.size ++ s ++ encodeCert rest)

def decodeCert : Nat → ByteArray → Option (List (NodeID × Signature))
  | 0, data => if data.size = 0 then some [] else none
  | n + 1, data =>
    let r := StreamCodec.decodeNat data
    let l := StreamCodec.decodeNat r.2
    if l.1 ≤ l.2.size then
      (decodeCert n (l.2.drop l.1)).map fun t => (r.1, l.2.take l.1) :: t
    else
      none

theorem decodeCert_encodeCert (cert : List (NodeID × Signature)) :
    decodeCert cert.length (encodeCert cert) = some cert := by
  induction cert with
  | nil => simp [decodeCert, encodeCert]
  | cons p rest ih =>
    obtain ⟨j, s⟩ := p
    simp [decodeCert, encodeCert, ByteArray.append_assoc, ih]

def encodeMessage (msg : Message) : Codec.BytesT :=
  match msg with
  | .submit j v => [0].toByteArray ++ (StreamCodec.encodeNat j ++ v)
  | .target v => [1].toByteArray ++ v
  | .light v ts => [2].toByteArray ++ (StreamCodec.encodeNat v.size ++ v ++ ts)
  | .full v cert =>
    [3].toByteArray ++ (StreamCodec.encodeNat v.size ++ v ++
      (StreamCodec.encodeNat cert.length ++ encodeCert cert))
  | .wake => [4].toByteArray

def decodeMessage (data : Codec.BytesT) : Option Message :=
  if h : data.size = 0 then
    none
  else
    let tag := data[0]'(by omega)
    let rest := data.drop 1
    if tag = 0 then
      let r := StreamCodec.decodeNat rest
      some (.submit r.1 r.2)
    else if tag = 1 then
      some (.target rest)
    else if tag = 2 then
      let r := StreamCodec.decodeNat rest
      if r.1 ≤ r.2.size then
        some (.light (r.2.take r.1) (r.2.drop r.1))
      else
        none
    else if tag = 3 then
      let r := StreamCodec.decodeNat rest
      if r.1 ≤ r.2.size then
        let c := StreamCodec.decodeNat (r.2.drop r.1)
        (decodeCert c.1 c.2).map fun cert => .full (r.2.take r.1) cert
      else
        none
    else if tag = 4 then
      if rest.size = 0 then some .wake else none
    else
      none

def messageCodec : Codec.Bytes Message :=
  { enc := encodeMessage, dec := decodeMessage }

theorem decode_encode (msg : Message) :
    decodeMessage (encodeMessage msg) = some msg := by
  cases msg with
  | submit j v =>
    have := StreamCodec.size_encodeNat_pos j
    simp [encodeMessage, decodeMessage]
  | target v => simp [encodeMessage, decodeMessage]
  | light v ts =>
    have := StreamCodec.size_encodeNat_pos v.size
    simp [encodeMessage, decodeMessage, ByteArray.append_assoc]
  | full v cert =>
    have := StreamCodec.size_encodeNat_pos v.size
    simp [encodeMessage, decodeMessage, ByteArray.append_assoc,
      decodeCert_encodeCert]
  | wake => simp [encodeMessage, decodeMessage]

theorem codec_invertible : Codec.Invertible messageCodec := by
  intro msg
  simp [Codec.invertibleFor, messageCodec, decode_encode]

theorem encodeMessage_injective {a b : Message}
    (h : encodeMessage a = encodeMessage b) : a = b := by
  have ha := decode_encode a
  rw [h, decode_encode] at ha
  exact (Option.some.inj ha).symm

end ACMessage
