import Framework.Linkaux.Spec
import Framework.Linkaux.Spec2
import Framework.Std.Program.ProgramBuilder

namespace DecAt

abbrev Dec (M : Type) := ByteArray → Nat → Option M

def Spec {M : Type} (codec : Codec.Bytes M) (d : Dec M) : Prop :=
  ∀ (data : ByteArray) (i : Nat), d data i = codec.dec (data.drop i)

@[inline] def leaf {M : Type} (codec : Codec.Bytes M) : Dec M :=
  fun data i => codec.dec (data.drop i)

theorem leaf_spec {M : Type} (codec : Codec.Bytes M) :
    Spec codec (leaf codec) :=
  fun _ _ => rfl

theorem getElem_drop' (data : ByteArray) (i : Nat) (h : i < data.size) :
    (data.drop i)[0]'(by simp; omega) = data[i] := by
  rw [ByteArray.getElem_drop]; simp

@[specialize] def fold2 {M1 M2 : Type} (d1 : Dec M1) (d2 : Dec M2) :
    Dec (JoinProgram2Sum.U2 M1 M2) :=
  fun data i =>
    if h : i < data.size then
      if data[i] == 0 then
        match d1 data (i + 1) with
        | some v => some (.first v)
        | none => none
      else if data[i] == 1 then
        match d2 data (i + 1) with
        | some v => some (.second v)
        | none => none
      else none
    else none

theorem fold2_spec {M1 M2 : Type} {c1 : Codec.Bytes M1} {c2 : Codec.Bytes M2}
    {d1 : Dec M1} {d2 : Dec M2} (h1 : Spec c1 d1) (h2 : Spec c2 d2) :
    Spec (SumCodec2.fold2Codec c1 c2) (fold2 d1 d2) := by
  unfold Spec at h1 h2 ⊢
  intro data i
  simp only [SumCodec2.fold2Codec, SumCodec2.fold2Decoder, fold2,
    ByteArray.size_drop, ByteArray.drop_drop]
  by_cases hi : i < data.size
  · have hs : ¬ data.size - i < 1 := by omega
    simp only [hi, ↓reduceDIte, hs, getElem_drop' data i hi, h1, h2,
      Nat.add_comm i 1]
    rfl
  · have hs : data.size - i < 1 := by omega
    simp [hi, hs]

@[specialize] def fold3 {M1 M2 M3 : Type} (d1 : Dec M1) (d2 : Dec M2)
    (d3 : Dec M3) : Dec (JoinProgram3.U3 M1 M2 M3) :=
  fun data i =>
    if h : i < data.size then
      if data[i] == 0 then
        match d1 data (i + 1) with
        | some v => some (.preprepare v)
        | none => none
      else if data[i] == 1 then
        match d2 data (i + 1) with
        | some v => some (.prepare v)
        | none => none
      else if data[i] == 2 then
        match d3 data (i + 1) with
        | some v => some (.commit v)
        | none => none
      else none
    else none

theorem fold3_spec {M1 M2 M3 : Type} {c1 : Codec.Bytes M1}
    {c2 : Codec.Bytes M2} {c3 : Codec.Bytes M3} {d1 : Dec M1} {d2 : Dec M2}
    {d3 : Dec M3} (h1 : Spec c1 d1) (h2 : Spec c2 d2) (h3 : Spec c3 d3) :
    Spec (SumCodec3.fold3Codec c1 c2 c3) (fold3 d1 d2 d3) := by
  unfold Spec at h1 h2 h3 ⊢
  intro data i
  simp only [SumCodec3.fold3Codec, SumCodec3.fold3Decoder, fold3,
    ByteArray.size_drop, ByteArray.drop_drop]
  by_cases hi : i < data.size
  · have hs : ¬ data.size - i < 1 := by omega
    simp only [hi, ↓reduceDIte, hs, getElem_drop' data i hi, h1, h2, h3,
      Nat.add_comm i 1]
    rfl
  · have hs : data.size - i < 1 := by omega
    simp [hi, hs]

@[specialize] def nat {M : Type} (d : Dec M) : Dec (Nat × M) :=
  fun data i =>
    let r := StreamCodec.decodeNatAt data i
    match d data r.2 with
    | some v => some (r.1, v)
    | none => none

theorem nat_spec {M : Type} {c : Codec.Bytes M} {d : Dec M} (h : Spec c d) :
    Spec (ProgramBuilder.natCodec c) (nat d) := by
  unfold Spec at h ⊢
  intro data i
  simp only [ProgramBuilder.natCodec, ProgramBuilder.natDecoder, nat, h,
    StreamCodec.decodeNatAt_spec]
  rfl

abbrev Enc (M : Type) := ByteArray → M → ByteArray

def ESpec {M : Type} (codec : Codec.Bytes M) (e : Enc M) : Prop :=
  ∀ (buf : ByteArray) (m : M), e buf m = buf ++ codec.enc m

@[inline] def leafE {M : Type} (codec : Codec.Bytes M) : Enc M :=
  fun buf m => buf ++ codec.enc m

theorem leafE_spec {M : Type} (codec : Codec.Bytes M) :
    ESpec codec (leafE codec) :=
  fun _ _ => rfl

theorem push_append_eq (buf b : ByteArray) (x : UInt8) :
    buf.push x ++ b = buf ++ ([x].toByteArray ++ b) :=
  ByteArray.ext_toList (by simp)

@[specialize] def fold2E {M1 M2 : Type} (e1 : Enc M1) (e2 : Enc M2) :
    Enc (JoinProgram2Sum.U2 M1 M2) :=
  fun buf m => match m with
    | .first v => e1 (buf.push 0) v
    | .second v => e2 (buf.push 1) v

theorem fold2E_spec {M1 M2 : Type} {c1 : Codec.Bytes M1} {c2 : Codec.Bytes M2}
    {e1 : Enc M1} {e2 : Enc M2} (h1 : ESpec c1 e1) (h2 : ESpec c2 e2) :
    ESpec (SumCodec2.fold2Codec c1 c2) (fold2E e1 e2) := by
  unfold ESpec at h1 h2 ⊢
  intro buf m
  cases m <;> simp only [fold2E, SumCodec2.fold2Codec, SumCodec2.fold2Encoder,
    h1, h2, push_append_eq]

@[specialize] def fold3E {M1 M2 M3 : Type} (e1 : Enc M1) (e2 : Enc M2)
    (e3 : Enc M3) : Enc (JoinProgram3.U3 M1 M2 M3) :=
  fun buf m => match m with
    | .preprepare v => e1 (buf.push 0) v
    | .prepare v => e2 (buf.push 1) v
    | .commit v => e3 (buf.push 2) v

theorem fold3E_spec {M1 M2 M3 : Type} {c1 : Codec.Bytes M1}
    {c2 : Codec.Bytes M2} {c3 : Codec.Bytes M3} {e1 : Enc M1} {e2 : Enc M2}
    {e3 : Enc M3} (h1 : ESpec c1 e1) (h2 : ESpec c2 e2) (h3 : ESpec c3 e3) :
    ESpec (SumCodec3.fold3Codec c1 c2 c3) (fold3E e1 e2 e3) := by
  unfold ESpec at h1 h2 h3 ⊢
  intro buf m
  cases m <;> simp only [fold3E, SumCodec3.fold3Codec, SumCodec3.fold3Encoder,
    h1, h2, h3, push_append_eq]

@[specialize] def natE {M : Type} (e : Enc M) : Enc (Nat × M) :=
  fun buf m => e (StreamCodec.pushNat buf m.1) m.2

theorem natE_spec {M : Type} {c : Codec.Bytes M} {e : Enc M} (h : ESpec c e) :
    ESpec (ProgramBuilder.natCodec c) (natE e) := by
  unfold ESpec at h ⊢
  intro buf m
  simp only [natE, ProgramBuilder.natCodec, ProgramBuilder.natEncoder, h,
    StreamCodec.pushNat_eq, ByteArray.append_assoc]

def codecOfE {M : Type} (codec : Codec.Bytes M) (d : Dec M) (e : Enc M) :
    Codec.Bytes M :=
  { enc := fun m => e (ByteArray.emptyWithCapacity 64) m,
    dec := fun data => d data 0 }

theorem codecOfE_eq {M : Type} {codec : Codec.Bytes M} {d : Dec M} {e : Enc M}
    (hd : Spec codec d) (he : ESpec codec e) : codecOfE codec d e = codec := by
  cases codec with
  | mk enc dec =>
    simp only [codecOfE, Codec.Codec.mk.injEq]
    constructor
    · funext m
      rw [he]
      exact ByteArray.ext_toList (by simp [ByteArray.emptyWithCapacity]; rfl)
    · funext data
      rw [hd]; simp

end DecAt
