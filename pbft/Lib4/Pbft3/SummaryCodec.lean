import Lib4.Pbft3.ProtocolDefinitions

open ProtocolDefinitions (SeqNum ValueCertificate)

namespace SummaryCodec

structure Entry where
  slot : SeqNum
  epoch : Nat
  kind : Nat
  cert : ValueCertificate
  deriving DecidableEq, Repr, Inhabited

structure Summary where
  ckpt : SeqNum
  ckcert : Runtime.Message
  entries : List Entry
  deriving DecidableEq, Repr, Inhabited

def encodeEntry (e : Entry) : Codec.BytesT :=
  let cb := ProtocolDefinitions.encodeValueCertificate e.cert
  StreamCodec.encodeNat e.slot ++ StreamCodec.encodeNat e.epoch ++
    StreamCodec.encodeNat e.kind ++ StreamCodec.encodeNat cb.size ++ cb

def encodeEntries (s : List Entry) : Codec.BytesT :=
  if h : s.length = 0 then
    [0].toByteArray
  else
    [1].toByteArray ++ encodeEntry (s[0]'(by omega)) ++ encodeEntries (s.drop 1)
termination_by s.length
decreasing_by simp; omega

def decodeEntries (data : Codec.BytesT) : Option (List Entry) :=
  if h : data.size < 1 then
    none
  else if data[0]'(by omega) = 0 then
    some []
  else if data[0]'(by omega) ≠ 1 then
    none
  else
    let r1 := StreamCodec.decodeNat (data.drop 1)
    let slot := r1.1
    let data1 := r1.2
    let r2 := StreamCodec.decodeNat data1
    let epoch := r2.1
    let data2 := r2.2
    let r3 := StreamCodec.decodeNat data2
    let kind := r3.1
    let data3 := r3.2
    let r4 := StreamCodec.decodeNat data3
    let clen := r4.1
    let data4 := r4.2
    if hc : clen > data4.size ∨ data4.size ≥ data.size then
      none
    else
      let ocert := ProtocolDefinitions.decodeValueCertificate (data4.take clen)
      if ocert.isNone then
        none
      else
        let rest := decodeEntries (data4.drop clen)
        if rest.isNone then
          none
        else
          some
              ([{ slot := slot, epoch := epoch, kind := kind, cert :=
                   ocert.get! }] ++ rest.get!)
termination_by data.size
decreasing_by
  simp +zetaDelta only [ByteArray.size_drop] at hc ⊢
  omega

def encode (s : Summary) : Codec.BytesT :=
  StreamCodec.encodeNat s.ckpt ++ StreamCodec.encodeNat s.ckcert.size ++
    s.ckcert ++ encodeEntries s.entries

def decode (data : Codec.BytesT) : Option Summary :=
  let (ckpt, data1) := StreamCodec.decodeNat data
  let (clen, data2) := StreamCodec.decodeNat data1
  if clen > data2.size then
    none
  else
    let oes := decodeEntries (data2.drop clen)
    match oes with
    | none => none
    | some es => some { ckpt := ckpt, ckcert := data2.take clen, entries := es }

structure Merged where
  m : Dafny.Map SeqNum Entry
  hi : SeqNum
  low : SeqNum
  lowcert : Runtime.Message
  limit : SeqNum
  deriving DecidableEq, Repr, Inhabited

def mergeEntries (md : Merged) (s : List Entry) : Merged :=
  if h : s.length = 0 then
    md
  else
    let e := s[0]'(by omega)
    let m' := if e.slot ∈ md.m ∧ (md.m.get! e.slot).epoch ≥ e.epoch then md.m
      else md.m.insert e.slot e
    let hi' := if e.slot + 1 > md.hi then e.slot + 1 else md.hi
    mergeEntries { md with m := m', hi := hi' } (s.drop 1)
termination_by s.length
decreasing_by simp; omega

def mergeInto (md : Merged) (s : Summary) : Merged :=
  let md1 := if s.ckpt > md.low then { md with low := s.ckpt, lowcert := s.ckcert } else md
  mergeEntries md1 s.entries

def mergeAll (ss : List Summary) : Merged :=
  if h : ss.length = 0 then
    { m := Dafny.Map.empty, hi := 0, low := 0, lowcert :=
        ByteArray.empty, limit := 0 }
  else
    mergeInto (mergeAll (ss.drop 1)) (ss[0]'(by omega))
termination_by ss.length
decreasing_by simp; omega

def merge (ss : List Summary) : Merged :=
  let md := mergeAll ss
  { md with m := md.m.filter (fun n => decide (n ≥ md.low)) }

end SummaryCodec
