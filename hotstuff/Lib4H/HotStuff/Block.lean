import Lib4.Pbft3.ProtocolDefinitions

open ProtocolDefinitions (View ViewValue ViewProof Value ValueCertificate)

namespace HotStuffBlock

structure Block where
  parentView : Option View
  height : Nat
  request : Option ViewProof
  deriving DecidableEq, Repr, Inhabited

def encodeBlock (b : Block) : Codec.BytesT :=
  let parent : Codec.BytesT := match b.parentView with
    | none => [0].toByteArray
    | some v => [1].toByteArray ++ StreamCodec.encodeNat v
  let request : Codec.BytesT := match b.request with
    | none => [0].toByteArray
    | some r => [1].toByteArray ++ StreamCodec.encodeNat r.size ++ r
  parent ++ StreamCodec.encodeNat b.height ++ request

def decodeParent (data : Codec.BytesT) : Option (Option View × Codec.BytesT) :=
  if h : data.size < 1 then
    none
  else if data[0]'(by omega) = 0 then
    some (none, data.drop 1)
  else if data[0]'(by omega) = 1 then
    if data.size < 2 then
      none
    else
      let r := StreamCodec.decodeNat (data.drop 1)
      some (some r.1, r.2)
  else
    none

def decodeRequest (data : Codec.BytesT) : Option (Option ViewProof) :=
  if h : data.size < 1 then
    none
  else if data[0]'(by omega) = 0 then
    if data.size = 1 then some none else none
  else if data[0]'(by omega) = 1 then
    if data.size < 2 then
      none
    else
      let r := StreamCodec.decodeNat (data.drop 1)
      if r.2.size = r.1 then some (some r.2) else none
  else
    none

def decodeBlock (data : Codec.BytesT) : Option Block :=
  match decodeParent data with
  | none => none
  | some (parentView, data1) =>
    if data1.size < 1 then
      none
    else
      let r := StreamCodec.decodeNat data1
      match decodeRequest r.2 with
      | none => none
      | some request =>
        some { parentView := parentView, height := r.1, request := request }

theorem decodeNat_encodeNat_push (k : Nat) (x : UInt8) :
    StreamCodec.decodeNat ((StreamCodec.encodeNat k).push x) =
      (k, [x].toByteArray) := by
  simpa using StreamCodec.decodeNat_encodeNat_append k [x].toByteArray

theorem not_lt_two (k n : Nat) :
    ¬ (1 + ((StreamCodec.encodeNat k).size + n) < 2) := by
  have := StreamCodec.size_encodeNat_pos k
  omega

theorem decodeBlock_encodeBlock (b : Block) :
    decodeBlock (encodeBlock b) = some b := by
  obtain ⟨pv, h, rq⟩ := b
  cases pv <;> cases rq <;>
    simp [encodeBlock, decodeBlock, decodeParent, decodeRequest,
      ByteArray.append_assoc, decodeNat_encodeNat_push, not_lt_two,
      StreamCodec.encodeNat_ne_nil]

def blockCodec : Codec.Bytes Block :=
  { enc := encodeBlock, dec := decodeBlock }

structure Proposal where
  block : Block
  highQC : Option ValueCertificate
  entry : ViewProof
  deriving DecidableEq, Repr, Inhabited

def encodeProposal (p : Proposal) : Codec.BytesT :=
  let block := encodeBlock p.block
  let cert : Codec.BytesT := match p.highQC with
    | none => [0].toByteArray
    | some c =>
      let bytes := ProtocolDefinitions.encodeValueCertificate c
      [1].toByteArray ++ StreamCodec.encodeNat bytes.size ++ bytes
  StreamCodec.encodeNat block.size ++ block ++ cert ++ p.entry

def decodeProposal (data : Codec.BytesT) : Option Proposal :=
  if data.size < 1 then
    none
  else
    let r1 := StreamCodec.decodeNat data
    if r1.2.size < r1.1 then
      none
    else
      match decodeBlock (r1.2.take r1.1) with
      | none => none
      | some block =>
        let data2 := r1.2.drop r1.1
        if h : data2.size < 1 then
          none
        else if data2[0]'(by omega) = 0 then
          some { block := block, highQC := none, entry := data2.drop 1 }
        else if data2[0]'(by omega) = 1 then
          if data2.size < 2 then
            none
          else
            let r2 := StreamCodec.decodeNat (data2.drop 1)
            if r2.2.size < r2.1 then
              none
            else
              match ProtocolDefinitions.decodeValueCertificate
                  (r2.2.take r2.1) with
              | none => none
              | some c =>
                some { block := block, highQC := some c,
                       entry := r2.2.drop r2.1 }
        else
          none

def proposalCodec : Codec.Bytes Proposal :=
  { enc := encodeProposal, dec := decodeProposal }

def entryGenesis : ViewProof :=
  [0].toByteArray

def entryViewChange (vc : ViewProof) : ViewProof :=
  [1].toByteArray ++ vc

def entryCommit (cert : ValueCertificate) : ViewProof :=
  [2].toByteArray ++ ProtocolDefinitions.encodeValueCertificate cert

inductive EntryProof where
  | genesis
  | viewChange (vc : ViewProof)
  | commit (cert : ValueCertificate)
  deriving DecidableEq, Repr, Inhabited

def decodeEntry (proof : ViewProof) : Option EntryProof :=
  if h : proof.size < 1 then
    none
  else if proof[0]'(by omega) = 0 then
    if proof.size = 1 then some .genesis else none
  else if proof[0]'(by omega) = 1 then
    some (.viewChange (proof.drop 1))
  else if proof[0]'(by omega) = 2 then
    (ProtocolDefinitions.decodeValueCertificate (proof.drop 1)).map .commit
  else
    none

def mayVote (lock : Option ValueCertificate)
    (highQC : Option ValueCertificate) : Bool :=
  match lock, highQC with
  | none, _ => true
  | some _, none => false
  | some l, some h => decide (h.view ≥ l.view)

def blockOfValue (val : ViewValue) : Option Block :=
  val.bind decodeBlock

def valueOf (block : Block) (valueOfRequest : ViewProof → Value) : ViewValue :=
  block.request.map valueOfRequest

end HotStuffBlock
