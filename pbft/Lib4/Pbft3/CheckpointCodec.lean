import Framework.Dafny.Core
import Lib4.Pbft3.ProtocolDefinitions
import Framework.Quorum

open Runtime (NodeID Signature)

namespace CheckpointCodec

abbrev Counter := ProtocolDefinitions.Counter

structure State where
  cnts : List Counter
  snapshot : Runtime.Message
  deriving DecidableEq, Repr, Inhabited

def encodeCounters (cnts : List Counter) : Codec.BytesT :=
  if h : cnts.length = 0 then
    ByteArray.empty
  else
    StreamCodec.encodeNat (cnts[0]'(by omega)) ++ encodeCounters (cnts.drop 1)
termination_by cnts.length
decreasing_by simp; omega

def encodeCountersInto (buf : Codec.BytesT) : List Counter → Codec.BytesT
  | [] => buf
  | c :: cs => encodeCountersInto (StreamCodec.pushNat buf c) cs

theorem encodeCounters_cons (c : Counter) (cs : List Counter) :
    encodeCounters (c :: cs) = StreamCodec.encodeNat c ++ encodeCounters cs := by
  rw [encodeCounters]; simp

theorem encodeCountersInto_eq (buf : Codec.BytesT) (cnts : List Counter) :
    encodeCountersInto buf cnts = buf ++ encodeCounters cnts := by
  induction cnts generalizing buf with
  | nil => simp [encodeCountersInto, encodeCounters]
  | cons c cs ih =>
    rw [encodeCountersInto, ih, StreamCodec.pushNat_eq, encodeCounters_cons,
      ByteArray.append_assoc]

def encodeCountersImpl (cnts : List Counter) : Codec.BytesT :=
  encodeCountersInto ByteArray.empty cnts

@[csimp] theorem encodeCounters_eq_impl :
    @encodeCounters = @encodeCountersImpl := by
  funext cnts
  rw [encodeCountersImpl, encodeCountersInto_eq]
  simp

def decodeCounters (data : Codec.BytesT) (k : Nat) :
    List Counter × Codec.BytesT :=
  match k with
  | 0 => ([], data)
  | k + 1 =>
    let (c, rest) := StreamCodec.decodeNat data
    let (cs, rest') := decodeCounters rest k
    ([c] ++ cs, rest')

def decodeCountersAt (data : Codec.BytesT) (i : Nat) (k : Nat) :
    List Counter × Nat :=
  match k with
  | 0 => ([], i)
  | k + 1 =>
    let r := StreamCodec.decodeNatAt data i
    let rest := decodeCountersAt data r.2 k
    ([r.1] ++ rest.1, rest.2)

theorem decodeCounters_eq_at (data : Codec.BytesT) (i k : Nat) :
    decodeCounters (data.drop i) k =
      ((decodeCountersAt data i k).1,
        data.drop (decodeCountersAt data i k).2) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [decodeCounters, decodeCountersAt, StreamCodec.decodeNatAt_spec, ih]

def decodeCountersImpl (data : Codec.BytesT) (k : Nat) :
    List Counter × Codec.BytesT :=
  let r := decodeCountersAt data 0 k
  (r.1, data.drop r.2)

@[csimp] theorem decodeCounters_eq_impl :
    @decodeCounters = @decodeCountersImpl := by
  funext data k
  have h := decodeCounters_eq_at data 0 k
  simp only [ByteArray.drop_zero] at h
  rw [h, decodeCountersImpl]

def encodeState (s : State) : Runtime.Message :=
  StreamCodec.encodeNat s.cnts.length ++ encodeCounters s.cnts ++ s.snapshot

def decodeState (data : Runtime.Message) : State :=
  let (k, data1) := StreamCodec.decodeNat data
  let (cnts, snapshot) := decodeCounters data1 k
  { cnts := cnts, snapshot := snapshot }

@[reducible] def stateCnts (data : Runtime.Message) : List Counter :=
  (decodeState data).cnts

def stateCntsImpl (data : Runtime.Message) : List Counter :=
  let r := StreamCodec.decodeNatAt data 0
  (decodeCountersAt data r.2 r.1).1

@[csimp] theorem stateCnts_eq_impl : @stateCnts = @stateCntsImpl := by
  funext data
  have h0 := StreamCodec.decodeNatAt_spec data 0
  simp only [ByteArray.drop_zero] at h0
  simp only [stateCnts, decodeState, stateCntsImpl, h0, decodeCounters_eq_at]

structure Record where
  src : NodeID
  raw : Runtime.Message
  sig : Signature
  deriving DecidableEq, Repr, Inhabited

def encodeRecords (recs : List Record) : Runtime.Message :=
  if h : recs.length = 0 then
    [0].toByteArray
  else
    let r := recs[0]'(by omega)
    [1].toByteArray ++ StreamCodec.encodeNat r.src ++
      StreamCodec.encodeNat r.raw.size ++ r.raw ++
      StreamCodec.encodeNat r.sig.size ++ r.sig ++ encodeRecords (recs.drop 1)
termination_by recs.length
decreasing_by simp; omega

def decodeRecords (data : Runtime.Message) : Option (List Record) :=
  if h : data.size < 1 then
    none
  else if data[0]'(by omega) = 0 then
    some []
  else if data[0]'(by omega) ≠ 1 then
    none
  else
    let r1 := StreamCodec.decodeNat (data.drop 1)
    let src := r1.1
    let data1 := r1.2
    let r2 := StreamCodec.decodeNat data1
    let rawlen := r2.1
    let data2 := r2.2
    if rawlen > data2.size ∨ data2.size ≥ data.size then
      none
    else
      let raw := data2.take rawlen
      let r3 := StreamCodec.decodeNat (data2.drop rawlen)
      let siglen := r3.1
      let data3 := r3.2
      if hs : siglen > data3.size ∨ data3.size ≥ data.size then
        none
      else
        let rest := decodeRecords (data3.drop siglen)
        if rest.isNone then
          none
        else
          some ([{ src := src, raw := raw, sig := data3.take siglen }] ++
              rest.get!)
termination_by data.size
decreasing_by
  simp +zetaDelta only [ByteArray.size_drop] at *
  omega

def decodeRecordsFrom (data : Runtime.Message) (i : Nat) (acc : Array Record) :
    Option (List Record) :=
  if h : i < data.size then
    let tag := data[i]
    if tag = 0 then
      some acc.toList
    else if tag ≠ 1 then
      none
    else
      let r1 := StreamCodec.decodeNatAt data (i + 1)
      let r2 := StreamCodec.decodeNatAt data r1.2
      let j2 := r2.2
      let rawlen := r2.1
      if rawlen > data.size - j2 ∨ data.size - j2 ≥ data.size - i then
        none
      else
        let r3 := StreamCodec.decodeNatAt data (j2 + rawlen)
        let j3 := r3.2
        let siglen := r3.1
        if hs : siglen > data.size - j3 ∨ data.size - j3 ≥ data.size - i then
          none
        else
          decodeRecordsFrom data (j3 + siglen)
            (acc.push { src := r1.1, raw := data.extract j2 (j2 + rawlen),
                        sig := data.extract j3 (j3 + siglen) })
  else
    none
termination_by data.size - i
decreasing_by simp +zetaDelta only at *; omega

def decodeRecordsImpl (data : Runtime.Message) : Option (List Record) :=
  decodeRecordsFrom data 0 #[]

theorem decodeRecordsFrom_eq (data : Runtime.Message) (i : Nat)
    (acc : Array Record) :
    decodeRecordsFrom data i acc =
      (decodeRecords (data.drop i)).map (acc.toList ++ ·) := by
  induction h : data.size - i using Nat.strong_induction_on
      generalizing i acc with
  | _ n ih =>
    rw [decodeRecordsFrom, decodeRecords]
    by_cases hi : i < data.size
    · have hs : ¬ (data.drop i).size < 1 := by simp; omega
      simp only [hi, hs, ↓reduceDIte, ByteArray.getElem_drop, Nat.add_zero]
      split
      · simp
      split
      · simp
      simp only [ByteArray.drop_drop, StreamCodec.decodeNatAt_spec,
        ByteArray.size_drop, ByteArray.take_drop]
      split
      · simp
      split
      · simp
      rw [ih _ (by omega) _ _ rfl]
      cases decodeRecords (data.drop _) <;> simp
    · have hs : (data.drop i).size < 1 := by simp; omega
      simp only [hi, hs, ↓reduceDIte, Option.map_none]

@[csimp] theorem decodeRecords_eq_impl :
    @decodeRecords = @decodeRecordsImpl := by
  funext data
  rw [decodeRecordsImpl, decodeRecordsFrom_eq]
  simp

def voters (recs : List Record) : Finset NodeID :=
  Dafny.Set.ofFn recs.length (fun i => (recs[i]!).src)

def matchingVoters (recs : List Record) (raw : Runtime.Message) :
    Finset NodeID :=
  Dafny.Set.image_filter (Finset.range recs.length)
    (fun i => (recs[i]!).raw = raw) (fun i => (recs[i]!).src)

def matching (recs : List Record) (raw : Runtime.Message) : Nat :=
  (matchingVoters recs raw).card

def agreed (size : NodeID) (recs : List Record) (i : Nat) :
    Option Runtime.Message :=
  if h : i ≥ recs.length then
    none
  else if Quorum.superminority size
        (matching recs (recs[i]'(by omega)).raw) then
    some (recs[i]'(by omega)).raw
  else
    agreed size recs (i + 1)
termination_by recs.length - i

end CheckpointCodec
