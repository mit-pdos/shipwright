import Lib4.Pbft3.ProtocolDefinitions
import Framework.Std.Program.RuntimeLibrary

open ProtocolDefinitions (ViewProof)

namespace EpochProofCodec

structure EpochProof where
  epoch : Nat
  cert : ViewProof
  request : Option ViewProof
  deriving DecidableEq, Repr, Inhabited

def encode (ep : EpochProof) : ViewProof :=
  let req : ViewProof := match ep.request with
    | some v => [1].toByteArray ++ v
    | none => [0].toByteArray
  [3].toByteArray ++ StreamCodec.encodeNat ep.epoch ++
      StreamCodec.encodeNat ep.cert.size ++ ep.cert ++ req

def decode (data : ViewProof) : Option EpochProof :=
  if data.size < 1 || data[0]! != 3 then
    none
  else
    let (epoch, data1) := StreamCodec.decodeNat (data.drop 1)
    let (clen, data2) := StreamCodec.decodeNat data1
    if clen > data2.size then
      none
    else
      let cert := data2.take clen
      let rest := data2.drop clen
      if h : rest.size < 1 then
        none
      else if rest[0]'(by omega) = 0 then
        some { epoch := epoch, cert := cert, request := none }
      else if rest[0]'(by omega) = 1 then
        some { epoch := epoch, cert := cert, request := some (rest.drop 1) }
      else
        none

def decodeImpl (data : ViewProof) : Option EpochProof :=
  if h : data.size < 1 then
    none
  else if data[0] != 3 then
    none
  else
    let r1 := StreamCodec.decodeNatAt data 1
    let r2 := StreamCodec.decodeNatAt data r1.2
    let k := r2.2 + r2.1
    if hk : k < data.size then
      if data[k] = 0 then
        some { epoch := r1.1, cert := data.extract r2.2 k, request := none }
      else if data[k] = 1 then
        some { epoch := r1.1, cert := data.extract r2.2 k,
               request := some (data.drop (k + 1)) }
      else
        none
    else
      none

@[csimp] theorem decode_eq_impl : @decode = @decodeImpl := by
  funext data
  unfold decode decodeImpl
  by_cases h0 : data.size < 1
  · simp [h0]
  · have h0' : 0 < data.size := by omega
    simp only [h0, decide_false, Bool.false_or, getElem!_pos data 0 h0',
      ↓reduceDIte]
    by_cases ht : data[0] = 3
    · simp only [ht, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [StreamCodec.decodeNatAt_spec data 1]
      simp only
      rw [StreamCodec.decodeNatAt_spec data (StreamCodec.decodeNatAt data 1).2]
      simp only
      generalize StreamCodec.decodeNatAt data 1 = r1
      generalize StreamCodec.decodeNatAt data r1.2 = r2
      obtain ⟨epoch, i1⟩ := r1
      obtain ⟨clen, j⟩ := r2
      simp only [ByteArray.size_drop, ByteArray.drop_drop, ByteArray.take_drop]
      by_cases hc : clen > data.size - j
      · have : ¬ j + clen < data.size := by omega
        simp [hc, this]
      · simp only [hc, ↓reduceIte]
        by_cases hk : j + clen < data.size
        · have hr : ¬ (data.size - (j + clen) < 1) := by omega
          simp only [hr, ↓reduceDIte, hk, ByteArray.getElem_drop, Nat.add_zero]
        · have hr : data.size - (j + clen) < 1 := by omega
          simp [hr, hk]
    · simp [ht]

def encodeImpl (ep : EpochProof) : ViewProof :=
  let rs := match ep.request with | some v => v.size | none => 0
  let b := StreamCodec.pushNat (StreamCodec.pushNat
    ((ByteArray.emptyWithCapacity (ep.cert.size + rs + 16)).push 3) ep.epoch)
    ep.cert.size ++ ep.cert
  match ep.request with
  | some v => b.push 1 ++ v
  | none => b.push 0

@[csimp] theorem encode_eq_impl : @encode = @encodeImpl := by
  funext ep
  obtain ⟨epoch, cert, request⟩ := ep
  cases request <;> exact ByteArray.ext_toList (by
    simp [encode, encodeImpl, StreamCodec.pushNat_eq, ByteArray.emptyWithCapacity]; rfl)

end EpochProofCodec
