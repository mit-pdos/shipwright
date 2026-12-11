import Lib4.Pbft3.ProtocolDefinitions

open Runtime (NodeID)
open ProtocolDefinitions (Counter)

namespace ClientValueCodec

structure ClientValue where
  src : NodeID
  cnt : Counter
  pay : Runtime.Message
  deriving DecidableEq, Repr, Inhabited

def encode (cv : ClientValue) : ProtocolDefinitions.Value :=
  StreamCodec.encodeNat cv.src ++ StreamCodec.encodeNat cv.cnt ++ cv.pay

def decode (data : ProtocolDefinitions.Value) : ClientValue :=
  let (src, data1) := StreamCodec.decodeNat data
  let (cnt, data2) := StreamCodec.decodeNat data1
  { src := src, cnt := cnt, pay := data2 }

def keyOf (cv : ClientValue) : NodeID × Counter :=
  (cv.src, cv.cnt)

theorem decode_encode (cv : ClientValue) : decode (encode cv) = cv := by
  simp [decode, encode]

def isBatch (v : ProtocolDefinitions.Value) : Bool :=
  v.data.toList.take 2 == [128, 0]

def isBatchImpl (v : ProtocolDefinitions.Value) : Bool :=
  decide (2 ≤ v.size) && v[0]! == 128 && v[1]! == 0

@[csimp] theorem isBatch_eq_impl : @isBatch = @isBatchImpl := by
  funext v
  unfold isBatch isBatchImpl
  rw [ByteArray.getElem!_toList, ByteArray.getElem!_toList,
      ← ByteArray.length_toList]
  generalize v.data.toList = l
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rfl
  · simp
  · simp only [List.take_succ_cons, List.take_zero, List.length_cons,
      List.getElem!_cons_zero, List.getElem!_cons_succ]
    by_cases ha : a = 128 <;> by_cases hb : b = 0 <;> simp [ha, hb]

def packEntries : List ByteArray → ByteArray
  | [] => ByteArray.empty
  | b :: bs => StreamCodec.encodeNat b.size ++ b ++ packEntries bs

def packList (bs : List ByteArray) : ByteArray :=
  [128, 0].toByteArray ++ packEntries bs

def unpackEntries (data : ByteArray) : List ByteArray :=
  if h : data.size = 0 then
    []
  else
    let r := StreamCodec.decodeNat data
    r.2.take r.1 :: unpackEntries (r.2.drop r.1)
termination_by data.size
decreasing_by
  have := StreamCodec.decodeNat_spec data (by omega)
  simp only [ByteArray.size_drop]
  omega

def unpackList (v : ByteArray) : List ByteArray :=
  unpackEntries (v.drop 2)

def decodeBatch (v : ProtocolDefinitions.Value) : List ClientValue :=
  if isBatch v then (unpackList v).map decode else [decode v]

def encodeBatch (vs : List ProtocolDefinitions.Value) :
    ProtocolDefinitions.Value :=
  packList vs

theorem unpackEntries_packEntries (bs : List ByteArray) :
    unpackEntries (packEntries bs) = bs := by
  induction bs with
  | nil => rw [unpackEntries]; simp [packEntries]
  | cons b bs ih =>
    have hpos : (packEntries (b :: bs)).size ≠ 0 := by
      have := StreamCodec.size_encodeNat_pos b.size
      simp only [packEntries, ByteArray.size_append]
      omega
    rw [unpackEntries]
    simp only [hpos, ↓reduceDIte]
    have hd : StreamCodec.decodeNat (packEntries (b :: bs)) =
        (b.size, b ++ packEntries bs) := by
      simp only [packEntries, ByteArray.append_assoc,
        StreamCodec.decodeNat_encodeNat_append]
    simp only [hd, ByteArray.take_append_of_size, ByteArray.drop_append_of_size,
      ih]

theorem unpackList_packList (bs : List ByteArray) :
    unpackList (packList bs) = bs := by
  unfold unpackList packList
  have : ([128, 0].toByteArray ++ packEntries bs).drop 2 = packEntries bs :=
    ByteArray.ext_toList (by simp)
  rw [this, unpackEntries_packEntries]

theorem isBatch_packList (bs : List ByteArray) :
    isBatch (packList bs) = true := by
  simp [isBatch, packList]

theorem encodeNat_toList (k : Nat) : (StreamCodec.encodeNat k).data.toList =
      if k < 128 then [UInt8.ofNat k]
      else (128 ||| UInt8.ofNat (k % 128)) ::
        (StreamCodec.encodeNat (k / 128)).data.toList := by
  by_cases h : k < 128
  · rw [StreamCodec.encodeNat_lt k h]; simp [h]
  · rw [StreamCodec.encodeNat_ge k h]; simp [h]

theorem encodeNat_head_ne_zero (k : Nat) (hk : 0 < k) :
    ∃ x rest, (StreamCodec.encodeNat k).data.toList = x :: rest ∧ x ≠ 0 := by
  rw [encodeNat_toList]
  by_cases h : k < 128
  · refine ⟨UInt8.ofNat k, [], by simp [h], ?_⟩
    intro h0
    have := congrArg UInt8.toNat h0
    simp only [UInt8.toNat_ofNat', UInt8.toNat_zero] at this
    omega
  · refine ⟨128 ||| UInt8.ofNat (k % 128),
      (StreamCodec.encodeNat (k / 128)).data.toList, by simp [h], ?_⟩
    intro h0
    have :=
        (StreamCodec.or_high_bit_toNat (k % 128) (Nat.mod_lt _ (by omega))).2
    rw [h0] at this
    simp at this

theorem isBatch_encodeNat_append (k : Nat) (rest : ByteArray) :
    isBatch (StreamCodec.encodeNat k ++ rest) = false := by
  unfold isBatch
  rw [ByteArray.toList_data_append, encodeNat_toList]
  by_cases h : k < 128
  · simp only [h, ↓reduceIte, List.cons_append, List.nil_append,
      List.take_succ_cons]
    have : UInt8.ofNat k ≠ 128 := by
      intro h0
      have := congrArg UInt8.toNat h0
      simp only [UInt8.toNat_ofNat'] at this
      have : (128 : UInt8).toNat = 128 := rfl
      omega
    simp [this]
  · obtain ⟨x, r, hx, hx0⟩ := encodeNat_head_ne_zero (k / 128) (by omega)
    simp only [h, ↓reduceIte, hx, List.cons_append, List.take_succ_cons,
      List.take_zero]
    simp [hx0]

theorem isBatch_encode (cv : ClientValue) : isBatch (encode cv) = false := by
  unfold encode
  rw [ByteArray.append_assoc]
  exact isBatch_encodeNat_append _ _

theorem decodeBatch_of_not (v : ProtocolDefinitions.Value)
    (h : isBatch v = false) : decodeBatch v = [decode v] := by
  simp [decodeBatch, h]

theorem decodeBatch_encode (cv : ClientValue) :
    decodeBatch (encode cv) = [cv] := by
  rw [decodeBatch_of_not _ (isBatch_encode cv), decode_encode]

theorem decodeBatch_encodeBatch (vs : List ProtocolDefinitions.Value) :
    decodeBatch (encodeBatch vs) = vs.map decode := by
  simp [decodeBatch, encodeBatch, isBatch_packList, unpackList_packList]

def batchValues (v : ProtocolDefinitions.Value) :
    List ProtocolDefinitions.Value :=
  if isBatch v then unpackList v else [v]

theorem decodeBatch_eq_map (v : ProtocolDefinitions.Value) :
    decodeBatch v = (batchValues v).map decode := by
  unfold decodeBatch batchValues
  split <;> simp

theorem batchValues_of_not (v : ProtocolDefinitions.Value)
    (h : isBatch v = false) : batchValues v = [v] := by
  simp [batchValues, h]

theorem batchValues_encodeBatch (vs : List ProtocolDefinitions.Value) :
    batchValues (encodeBatch vs) = vs := by
  simp [batchValues, encodeBatch, isBatch_packList, unpackList_packList]

theorem mem_decodeBatch_of_mem (v w : ProtocolDefinitions.Value)
    (h : w ∈ batchValues v) : decode w ∈ decodeBatch v := by
  rw [decodeBatch_eq_map]; exact List.mem_map_of_mem h

def encodeImpl (cv : ClientValue) : ProtocolDefinitions.Value :=
  StreamCodec.pushNat (StreamCodec.pushNat
    (ByteArray.emptyWithCapacity (cv.pay.size + 12)) cv.src) cv.cnt ++ cv.pay

@[csimp] theorem encode_eq_impl : @encode = @encodeImpl := by
  funext cv
  exact ByteArray.ext_toList (by
    simp [encode, encodeImpl, StreamCodec.pushNat_eq, ByteArray.emptyWithCapacity]; rfl)

def decodeImpl (data : ProtocolDefinitions.Value) : ClientValue :=
  let r1 := StreamCodec.decodeNatAt data 0
  let r2 := StreamCodec.decodeNatAt data r1.2
  { src := r1.1, cnt := r2.1, pay := data.extract r2.2 data.size }

@[csimp] theorem decode_eq_impl : @decode = @decodeImpl := by
  funext data
  have h0 := StreamCodec.decodeNatAt_spec data 0
  rw [ByteArray.drop_zero] at h0
  simp only [decode, decodeImpl, h0, StreamCodec.decodeNatAt_spec, ByteArray.extract_size]

def packEntriesInto (buf : ByteArray) : List ByteArray → ByteArray
  | [] => buf
  | b :: bs => packEntriesInto (StreamCodec.pushNat buf b.size ++ b) bs

theorem packEntriesInto_eq (buf : ByteArray) (bs : List ByteArray) :
    packEntriesInto buf bs = buf ++ packEntries bs := by
  induction bs generalizing buf with
  | nil => exact ByteArray.ext_toList (by simp [packEntriesInto, packEntries])
  | cons b bs ih =>
    rw [packEntriesInto, ih]
    exact ByteArray.ext_toList (by simp [packEntries, StreamCodec.pushNat_eq])

def packedSize (bs : List ByteArray) : Nat :=
  bs.foldl (fun a b => a + b.size + 3) 2

def packEntriesImpl (bs : List ByteArray) : ByteArray :=
  packEntriesInto (ByteArray.emptyWithCapacity (packedSize bs)) bs

@[csimp] theorem packEntries_eq_impl : @packEntries = @packEntriesImpl := by
  funext bs
  rw [packEntriesImpl, packEntriesInto_eq]
  exact ByteArray.ext_toList (by simp [ByteArray.emptyWithCapacity]; rfl)

def packListImpl (bs : List ByteArray) : ByteArray :=
  packEntriesInto (((ByteArray.emptyWithCapacity (packedSize bs)).push 128).push 0) bs

@[csimp] theorem packList_eq_impl : @packList = @packListImpl := by
  funext bs
  rw [packList, packListImpl, packEntriesInto_eq]
  exact ByteArray.ext_toList (by simp [ByteArray.emptyWithCapacity]; rfl)

@[inline] def entryAt (data : ByteArray) (i : Nat) : Nat × Nat :=
  let r := StreamCodec.decodeNatAt data i
  (r.2, max (min (r.2 + r.1) data.size) (i + 1))

theorem le_decodeNatAt (data : ByteArray) (i : Nat) :
    i ≤ (StreamCodec.decodeNatAt data i).2 := by
  rw [StreamCodec.decodeNatAt_eq_in, StreamCodec.decodeNatIn_eq_digits]
  exact StreamCodec.le_natEndIn _ _ _

theorem entryAt_bounds (data : ByteArray) (i : Nat) (h : i < data.size) :
    i + 1 ≤ (entryAt data i).1 ∧ (entryAt data i).1 ≤ (entryAt data i).2 ∧
      (entryAt data i).2 ≤ data.size ∧
      (entryAt data i).2 = min ((entryAt data i).1 +
        (StreamCodec.decodeNatAt data i).1) data.size := by
  have h1 : i + 1 ≤ (StreamCodec.decodeNatAt data i).2 := by
    rw [StreamCodec.decodeNatAt]
    simp only [h, ↓reduceDIte]
    split
    · exact Nat.le_refl _
    · exact le_decodeNatAt data (i + 1)
  have h2 : (StreamCodec.decodeNatAt data i).2 ≤ data.size := by
    rw [StreamCodec.decodeNatAt_eq_in]
    exact StreamCodec.decodeNatIn_le _ _ _ (by omega)
  simp only [entryAt]
  omega

theorem unpackEntries_drop (data : ByteArray) (i : Nat) (h : i < data.size) :
    unpackEntries (data.drop i) =
      data.extract (entryAt data i).1 (entryAt data i).2 ::
        unpackEntries (data.drop (entryAt data i).2) := by
  obtain ⟨h1, h2, h3, h4⟩ := entryAt_bounds data i h
  have hs : (data.drop i).size ≠ 0 := by simp; omega
  rw [unpackEntries]
  simp only [hs, ↓reduceDIte, StreamCodec.decodeNatAt_spec]
  generalize hp : (entryAt data i).1 = p at h1 h2 h4
  generalize hq : (entryAt data i).2 = q at h2 h3 h4
  have hp' : (StreamCodec.decodeNatAt data i).2 = p := hp
  rw [hp']
  generalize (StreamCodec.decodeNatAt data i).1 = n at h4
  congr 1
  · exact ByteArray.ext_toList (by
      simp only [ByteArray.toList_data_take, ByteArray.toList_data_drop,
        ByteArray.toList_data_extract, List.drop_take]
      rw [h4]
      apply List.ext_getElem
      · simp; omega
      · intro k _ _; simp)
  · congr 1
    exact ByteArray.ext_toList (by
      simp only [ByteArray.toList_data_drop, List.drop_drop]
      by_cases hn : p + n ≤ data.size
      · rw [h4, Nat.min_eq_left hn, Nat.add_comm]
      · rw [List.drop_eq_nil_of_le (by simp; omega),
          List.drop_eq_nil_of_le (by simp; omega)])

theorem unpackEntries_drop_end (data : ByteArray) (i : Nat) (h : ¬ i < data.size) :
    unpackEntries (data.drop i) = [] := by
  rw [unpackEntries]
  simp only [ByteArray.size_drop, show data.size - i = 0 by omega, ↓reduceDIte]

def unpackFrom (data : ByteArray) (i : Nat) (acc : Array ByteArray) :
    Array ByteArray :=
  if h : i < data.size then
    let e := entryAt data i
    unpackFrom data e.2 (acc.push (data.extract e.1 e.2))
  else acc
termination_by data.size - i
decreasing_by simp only [entryAt]; omega

theorem unpackFrom_eq (data : ByteArray) (i : Nat) (acc : Array ByteArray) :
    (unpackFrom data i acc).toList = acc.toList ++ unpackEntries (data.drop i) := by
  induction h : data.size - i using Nat.strong_induction_on generalizing i acc with
  | _ n ih =>
    rw [unpackFrom]
    by_cases hi : i < data.size
    · have hb := entryAt_bounds data i hi
      simp only [hi, ↓reduceDIte]
      rw [ih _ (by omega) _ _ rfl, unpackEntries_drop data i hi]
      simp
    · simp only [hi, ↓reduceDIte, unpackEntries_drop_end data i hi, List.append_nil]

def unpackEntriesImpl (data : ByteArray) : List ByteArray :=
  (unpackFrom data 0 #[]).toList

@[csimp] theorem unpackEntries_eq_impl : @unpackEntries = @unpackEntriesImpl := by
  funext data
  simp [unpackEntriesImpl, unpackFrom_eq]

def unpackListImpl (v : ByteArray) : List ByteArray :=
  (unpackFrom v 2 #[]).toList

@[csimp] theorem unpackList_eq_impl : @unpackList = @unpackListImpl := by
  funext v
  simp [unpackList, unpackListImpl, unpackFrom_eq]

@[csimp] theorem encodeBatch_eq_impl : @encodeBatch = @packListImpl := by
  funext vs
  rw [encodeBatch, packList_eq_impl]

def batchValuesImpl (v : ProtocolDefinitions.Value) :
    List ProtocolDefinitions.Value :=
  if isBatch v then unpackListImpl v else [v]

@[csimp] theorem batchValues_eq_impl : @batchValues = @batchValuesImpl := by
  funext v
  rw [batchValues, batchValuesImpl, unpackList_eq_impl]

theorem decode_extract (data : ByteArray) (p q : Nat) (hq : q ≤ data.size) :
    decode (data.extract p q) =
      { src := (StreamCodec.decodeNatIn data p q).1,
        cnt := (StreamCodec.decodeNatIn data (StreamCodec.decodeNatIn data p q).2 q).1,
        pay := data.extract
          (StreamCodec.decodeNatIn data (StreamCodec.decodeNatIn data p q).2 q).2 q } := by
  simp only [decode, StreamCodec.decodeNatIn_spec data _ _ hq]

def decodeFrom (data : ByteArray) (i : Nat) (acc : Array ClientValue) :
    Array ClientValue :=
  if h : i < data.size then
    let e := entryAt data i
    let a := StreamCodec.decodeNatIn data e.1 e.2
    let b := StreamCodec.decodeNatIn data a.2 e.2
    decodeFrom data e.2
      (acc.push { src := a.1, cnt := b.1, pay := data.extract b.2 e.2 })
  else acc
termination_by data.size - i
decreasing_by simp only [entryAt]; omega

theorem decodeFrom_eq (data : ByteArray) (i : Nat) (acc : Array ClientValue) :
    (decodeFrom data i acc).toList =
      acc.toList ++ (unpackEntries (data.drop i)).map decode := by
  induction h : data.size - i using Nat.strong_induction_on generalizing i acc with
  | _ n ih =>
    rw [decodeFrom]
    by_cases hi : i < data.size
    · have hb := entryAt_bounds data i hi
      simp only [hi, ↓reduceDIte]
      rw [ih _ (by omega) _ _ rfl, unpackEntries_drop data i hi,
        List.map_cons, decode_extract data _ _ hb.2.2.1]
      simp
    · simp only [hi, ↓reduceDIte, unpackEntries_drop_end data i hi, List.map_nil,
        List.append_nil]

def decodeBatchImpl (v : ProtocolDefinitions.Value) : List ClientValue :=
  if isBatch v then (decodeFrom v 2 #[]).toList else [decode v]

@[csimp] theorem decodeBatch_eq_impl : @decodeBatch = @decodeBatchImpl := by
  funext v
  simp [decodeBatch, decodeBatchImpl, decodeFrom_eq, unpackList]

def batchKeys (v : ProtocolDefinitions.Value) : List (NodeID × Counter) :=
  (decodeBatch v).map keyOf

def keysFrom (data : ByteArray) (i : Nat) (acc : Array (NodeID × Counter)) :
    Array (NodeID × Counter) :=
  if h : i < data.size then
    let e := entryAt data i
    let a := StreamCodec.decodeNatIn data e.1 e.2
    let b := StreamCodec.decodeNatIn data a.2 e.2
    keysFrom data e.2 (acc.push (a.1, b.1))
  else acc
termination_by data.size - i
decreasing_by simp only [entryAt]; omega

theorem keysFrom_eq (data : ByteArray) (i : Nat) (acc : Array (NodeID × Counter)) :
    (keysFrom data i acc).toList =
      acc.toList ++ (unpackEntries (data.drop i)).map (fun x => keyOf (decode x)) := by
  induction h : data.size - i using Nat.strong_induction_on generalizing i acc with
  | _ n ih =>
    rw [keysFrom]
    by_cases hi : i < data.size
    · have hb := entryAt_bounds data i hi
      simp only [hi, ↓reduceDIte]
      rw [ih _ (by omega) _ _ rfl, unpackEntries_drop data i hi,
        List.map_cons, decode_extract data _ _ hb.2.2.1]
      simp [keyOf]
    · simp only [hi, ↓reduceDIte, unpackEntries_drop_end data i hi, List.map_nil,
        List.append_nil]

def batchKeysImpl (v : ProtocolDefinitions.Value) : List (NodeID × Counter) :=
  if isBatch v then (keysFrom v 2 #[]).toList
  else
    let r1 := StreamCodec.decodeNatAt v 0
    [(r1.1, (StreamCodec.decodeNatAt v r1.2).1)]

@[csimp] theorem batchKeys_eq_impl : @batchKeys = @batchKeysImpl := by
  funext v
  by_cases hb : isBatch v
  · simp [batchKeys, batchKeysImpl, decodeBatch, hb, keysFrom_eq, unpackList]
  · simp [batchKeys, batchKeysImpl, decodeBatch, hb, decode_eq_impl, decodeImpl,
      keyOf]

end ClientValueCodec
