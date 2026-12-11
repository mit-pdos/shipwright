import Mathlib.Algebra.NeZero
import Framework.Runtime

namespace Codec

abbrev Encoder (V U : Type) := V → U

abbrev Decoder (V U : Type) := U → Option V

set_option linter.dupNamespace false in
structure Codec (V U : Type) where
  enc : Encoder V U
  dec : Decoder V U

def invertibleFor {V U : Type} [DecidableEq V] (codec : Codec V U) (x : V) :
    Bool :=
  codec.dec (codec.enc x) == some x

def Invertible {V U : Type} [DecidableEq V] (codec : Codec V U) : Prop :=
  ∀ x : V, invertibleFor codec x

abbrev BytesT := ByteArray

abbrev Bytes (V : Type) := Codec V BytesT

end Codec

namespace ProgramCodec

structure ProgramT (PP N E M C L : Type) where
  init : Runtime.Initializer PP N
  empty : PP → N → Bool
  handle : Codec.Bytes M → Runtime.Handler N E C L

def program {PP N E M C L : Type} (prog : ProgramT PP N E M C L)
    (codec : Codec.Bytes M) : Runtime.Program PP N E C L :=
  { init := prog.init, handle := prog.handle codec }

end ProgramCodec

namespace StreamCodec

abbrev Byte := Byte.T

abbrev Encoder (T : Type) := T → ByteArray

abbrev Decoder (T : Type) := ByteArray → T × ByteArray

def losslessFor {T : Type} [DecidableEq T] (enc : Encoder T)
    (dec : Decoder T) (x : T) (suffix : ByteArray) : Bool :=
  let stream := enc x
  dec (stream ++ suffix) == (x, suffix)

def encodeNat (k : Nat) : ByteArray :=
  let first : Byte := UInt8.ofNat (k % 128)
  let rest := if h : k < 128 then ByteArray.empty else encodeNat (k / 128)
  if rest = ByteArray.empty then
    [first].toByteArray
  else
    [128 ||| first].toByteArray ++ rest
termination_by k
decreasing_by omega

def pushNat (buf : ByteArray) (k : Nat) : ByteArray :=
  if k < 128 then
    buf.push (UInt8.ofNat k)
  else
    pushNat (buf.push (128 ||| UInt8.ofNat (k % 128))) (k / 128)
termination_by k
decreasing_by omega

def decodeNat (data : ByteArray) : Nat × ByteArray :=
  if h : data.size = 0 then
    (0, ByteArray.empty)
  else
    let first := data[0]'(by omega)
    if first.toNat < 128 then
      (first.toNat, data.drop 1)
    else
      let (rest, data') := decodeNat (data.drop 1)
      (rest * 128 + (first.toNat - 128), data')
termination_by data.size
decreasing_by simp; omega

def decodeNatAt (data : ByteArray) (i : Nat) : Nat × Nat :=
  if h : i < data.size then
    let first := data[i]
    if first.toNat < 128 then
      (first.toNat, i + 1)
    else
      let r := decodeNatAt data (i + 1)
      (r.1 * 128 + (first.toNat - 128), r.2)
  else
    (0, i)
termination_by data.size - i

@[simp] theorem decodeNat_empty : decodeNat ByteArray.empty =
    (0, ByteArray.empty) := by
  rw [decodeNat]; simp

theorem decodeNat_nil (data : ByteArray) (h : data.size = 0) :
    decodeNat data = (0, ByteArray.empty) := by
  rw [decodeNat]; simp [h]

theorem decodeNat_cons (x : Byte) (xs : ByteArray) :
    decodeNat ([x].toByteArray ++ xs) =
      if x.toNat < 128 then (x.toNat, xs)
      else ((decodeNat xs).1 * 128 + (x.toNat - 128), (decodeNat xs).2) := by
  rw [decodeNat]
  simp only [ByteArray.size_singleton_append, Nat.add_one_ne_zero, ↓reduceDIte,
    ByteArray.singleton_append_getElem_zero,
      ByteArray.singleton_append_drop_one]

theorem decodeNat_toByteArray_cons (x : Byte) (l : List Byte) :
    decodeNat (x :: l).toByteArray =
      if x.toNat < 128 then (x.toNat, l.toByteArray)
      else ((decodeNat l.toByteArray).1 * 128 + (x.toNat - 128),
        (decodeNat l.toByteArray).2) := by
  rw [ByteArray.toByteArray_singleton_append, decodeNat_cons]

theorem decodeNatAt_spec (data : ByteArray) (i : Nat) :
    decodeNat (data.drop i) =
      ((decodeNatAt data i).1, data.drop (decodeNatAt data i).2) := by
  induction h : data.size - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    by_cases hi : i < data.size
    · rw [decodeNatAt, ByteArray.drop_eq_cons data i hi, decodeNat_cons]
      simp only [hi, ↓reduceDIte]
      split
      · rfl
      · rw [ih (data.size - (i + 1)) (by omega) (i + 1) rfl]
    · rw [decodeNatAt, ByteArray.drop_eq_empty data i (by omega),
          decodeNat_empty]
      simp [hi, ByteArray.drop_eq_empty data i (by omega)]

def decodeNatIn (data : ByteArray) (i stop : Nat) : Nat × Nat :=
  if h : i < stop ∧ i < data.size then
    let first := data[i]'h.2
    if first.toNat < 128 then
      (first.toNat, i + 1)
    else
      let r := decodeNatIn data (i + 1) stop
      (r.1 * 128 + (first.toNat - 128), r.2)
  else
    (0, i)
termination_by stop - i

def natEndIn (data : ByteArray) (i stop : Nat) : Nat :=
  if h : i < stop ∧ i < data.size then
    if (data[i]'h.2).toNat < 128 then i + 1 else natEndIn data (i + 1) stop
  else i
termination_by stop - i

def digitsVal (data : ByteArray) (lo hi : Nat) : Nat :=
  if h : lo < hi ∧ lo < data.size then
    (data[lo]'h.2).toNat % 128 + 128 * digitsVal data (lo + 1) hi
  else 0
termination_by hi - lo

def digitsFast (data : ByteArray) (lo hi : Nat) : Nat :=
  if _h : hi ≤ lo + 8 then digitsVal data lo hi
  else
    let mid := lo + (hi - lo) / 2
    digitsFast data lo mid + (digitsFast data mid hi <<< (7 * (mid - lo)))
termination_by hi - lo

def smallDigits (data : ByteArray) (lo hi : Nat) : Nat :=
  go lo 0 0
where
  go (j : Nat) (acc : UInt64) (sh : UInt64) : Nat :=
    if h : j < hi ∧ j < data.size then
      go (j + 1) (acc ||| (((data[j]'h.2) &&& 127).toUInt64 <<< sh)) (sh + 7)
    else acc.toNat
  termination_by hi - j

@[inline] def decodeNatInFast (data : ByteArray) (i stop : Nat) : Nat × Nat :=
  let e := natEndIn data i stop
  if e ≤ i + 8 then (smallDigits data i e, e) else
  (digitsFast data i e, e)

theorem le_natEndIn (data : ByteArray) (i stop : Nat) : i ≤ natEndIn data i stop := by
  induction h : stop - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rw [natEndIn]
    split
    · split
      · omega
      · have := ih (stop - (i + 1)) (by omega) (i + 1) rfl
        omega
    · omega

theorem digitsVal_pos (data : ByteArray) (lo hi : Nat) (h1 : lo < hi)
    (h2 : lo < data.size) :
    digitsVal data lo hi =
      (data[lo]'h2).toNat % 128 + 128 * digitsVal data (lo + 1) hi := by
  rw [digitsVal, dite_eq_left ⟨h1, h2⟩]

theorem digitsVal_zero (data : ByteArray) (lo hi : Nat)
    (h : ¬ (lo < hi ∧ lo < data.size)) : digitsVal data lo hi = 0 := by
  rw [digitsVal, dite_eq_right h]

theorem decodeNatIn_eq_digits (data : ByteArray) (i stop : Nat) :
    decodeNatIn data i stop =
      (digitsVal data i (natEndIn data i stop), natEndIn data i stop) := by
  induction h : stop - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    by_cases hi : i < stop ∧ i < data.size
    · have hlt : (data[i]'hi.2).toNat < 256 := (data[i]'hi.2).toNat_lt
      by_cases hb : (data[i]'hi.2).toNat < 128
      · have he : natEndIn data i stop = i + 1 := by
          rw [natEndIn, dite_eq_left hi, ite_eq_left hb]
        rw [decodeNatIn, dite_eq_left hi, ite_eq_left hb, he,
          digitsVal_pos data i (i + 1) (by omega) hi.2,
          digitsVal_zero data (i + 1) (i + 1) (by omega)]
        simp only [Prod.mk.injEq, and_true]
        omega
      · have he : natEndIn data i stop = natEndIn data (i + 1) stop := by
          rw [natEndIn, dite_eq_left hi, ite_eq_right hb]
        have hle := le_natEndIn data (i + 1) stop
        rw [decodeNatIn, dite_eq_left hi, ite_eq_right hb,
          ih (stop - (i + 1)) (by omega) (i + 1) rfl, he,
          digitsVal_pos data i _ (by omega) hi.2]
        simp only [Prod.mk.injEq, and_true]
        omega
    · have he : natEndIn data i stop = i := by rw [natEndIn, dite_eq_right hi]
      rw [decodeNatIn, dite_eq_right hi, he, digitsVal_zero data i i (by omega)]

theorem digitsVal_split (data : ByteArray) (lo mid hi : Nat) (h1 : lo ≤ mid)
    (h2 : mid ≤ hi) :
    digitsVal data lo hi =
      digitsVal data lo mid + 128 ^ (mid - lo) * digitsVal data mid hi := by
  induction h : mid - lo using Nat.strong_induction_on generalizing lo with
  | _ n ih =>
    by_cases he : lo = mid
    · rw [← he, digitsVal_zero data lo lo (by omega), show n = 0 from by omega]
      simp
    · by_cases hs : lo < data.size
      · have ih' := ih (mid - (lo + 1)) (by omega) (lo + 1) (by omega) rfl
        rw [digitsVal_pos data lo hi (by omega) hs,
          digitsVal_pos data lo mid (by omega) hs, ih',
          show n = (mid - (lo + 1)) + 1 from by omega, Nat.pow_succ,
          Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 128 (128 ^ _)]
      · rw [digitsVal_zero data lo hi (by omega), digitsVal_zero data lo mid (by omega),
          digitsVal_zero data mid hi (by omega)]
        simp

theorem digitsFast_eq (data : ByteArray) (lo hi : Nat) :
    digitsFast data lo hi = digitsVal data lo hi := by
  induction h : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ n ih =>
    rw [digitsFast]
    split
    · rfl
    · simp only
      rw [ih _ (by omega) lo (lo + (hi - lo) / 2) rfl,
          ih _ (by omega) (lo + (hi - lo) / 2) hi rfl,
          digitsVal_split data lo (lo + (hi - lo) / 2) hi (by omega) (by omega),
          Nat.shiftLeft_eq, Nat.pow_mul, Nat.mul_comm (digitsVal data _ hi)]

theorem smallDigits_go (data : ByteArray) (hi : Nat) (j : Nat) (acc sh : UInt64)
    (m : Nat) (hsh : sh.toNat = 7 * m) (hacc : acc.toNat < 2 ^ (7 * m))
    (hm : m + (hi - j) ≤ 8) :
    smallDigits.go data hi j acc sh = acc.toNat + 2 ^ (7 * m) * digitsVal data j hi := by
  induction h : hi - j using Nat.strong_induction_on generalizing j acc sh m with
  | _ n ih =>
    rw [smallDigits.go]
    by_cases hj : j < hi ∧ j < data.size
    · rw [dite_eq_left hj, digitsVal_pos data j hi hj.1 hj.2]
      have hm7 : m ≤ 7 := by omega
      have hx : (((data[j]'hj.2) &&& 127).toUInt64).toNat =
          (data[j]'hj.2).toNat % 128 := by
        rw [UInt8.toNat_toUInt64, UInt8.toNat_and,
          show (127 : UInt8).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have hxl : (data[j]'hj.2).toNat % 128 < 128 := Nat.mod_lt _ (by omega)
      have hp : 2 ^ (7 * m) ≤ 2 ^ 49 := Nat.pow_le_pow_right (by omega) (by omega)
      have hP : 2 ^ (7 * (m + 1)) = 2 ^ (7 * m) * 128 := by
        rw [show 7 * (m + 1) = 7 * m + 7 by omega, Nat.pow_add]
      generalize (data[j]'hj.2).toNat % 128 = x at hx hxl
      generalize hq : (2 : Nat) ^ (7 * m) = P at hacc hp hP ⊢
      have hxP : x * P < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hxl hp (Nat.two_pow_pos 49))
          (by decide)
      have hs : ((((data[j]'hj.2) &&& 127).toUInt64) <<< sh).toNat = x * P := by
        rw [UInt64.toNat_shiftLeft, hx, hsh, Nat.mod_eq_of_lt (show 7 * m < 64 by omega),
          Nat.shiftLeft_eq, hq, Nat.mod_eq_of_lt hxP]
      have ho : (acc ||| (((data[j]'hj.2) &&& 127).toUInt64) <<< sh).toNat =
          acc.toNat + x * P := by
        rw [UInt64.toNat_or, hs, Nat.or_comm, ← hq, ← Nat.shiftLeft_eq,
          ← Nat.shiftLeft_add_eq_or_of_lt (by rw [hq]; exact hacc)]
        exact Nat.add_comm _ _
      rw [ih (hi - (j + 1)) (by omega) (j + 1) _ _ (m + 1) ?_ ?_ (by omega) rfl, ho, hP]
      · rw [Nat.mul_add]
        ac_rfl
      · rw [UInt64.toNat_add, hsh]
        simp only [UInt64.reduceToNat, Nat.reducePow]
        omega
      · rw [ho, hP]
        have := Nat.mul_le_mul_right P (Nat.le_of_lt_succ hxl)
        omega
    · rw [dite_eq_right hj, digitsVal_zero data j hi hj]
      simp

theorem smallDigits_eq (data : ByteArray) (lo hi : Nat) (h : hi ≤ lo + 8) :
    smallDigits data lo hi = digitsVal data lo hi := by
  rw [smallDigits, smallDigits_go data hi lo 0 0 0 rfl (by simp) (by omega)]
  simp

@[csimp] theorem decodeNatIn_eq_fast : @decodeNatIn = @decodeNatInFast := by
  funext data i stop
  rw [decodeNatIn_eq_digits, decodeNatInFast]
  split
  · rw [smallDigits_eq data i _ (by assumption)]
  · rw [digitsFast_eq]

theorem decodeNatAt_eq_in (data : ByteArray) (i : Nat) :
    decodeNatAt data i = decodeNatIn data i data.size := by
  induction h : data.size - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rw [decodeNatAt, decodeNatIn]
    by_cases hi : i < data.size
    · simp only [hi, and_self, ↓reduceDIte]
      split
      · rfl
      · rw [ih (data.size - (i + 1)) (by omega) (i + 1) rfl]
    · simp [hi]

@[inline] def decodeNatAtFast (data : ByteArray) (i : Nat) : Nat × Nat :=
  decodeNatInFast data i data.size

@[csimp] theorem decodeNatAt_eq_fast : @decodeNatAt = @decodeNatAtFast := by
  funext data i
  rw [decodeNatAt_eq_in, decodeNatAtFast, ← decodeNatIn_eq_fast]

theorem decodeNatIn_spec (data : ByteArray) (i stop : Nat)
    (hs : stop ≤ data.size) : decodeNat (data.extract i stop) =
      ((decodeNatIn data i stop).1,
          data.extract (decodeNatIn data i stop).2 stop) := by
  induction h : stop - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    by_cases hi : i < stop
    · have he : data.extract i stop =
          [data[i]'(by omega)].toByteArray ++ data.extract (i + 1) stop :=
        ByteArray.ext_toList (by
          simp
            only [ByteArray.toList_data_extract, ByteArray.toList_data_append,
            List.toList_data_toByteArray, List.singleton_append,
            ByteArray.getElem_toList]
          rw [List.drop_eq_getElem_cons (by simp; omega)]
          simp)
      rw [decodeNatIn, he, decodeNat_cons]
      simp only [hi, show i < data.size by omega, and_self, ↓reduceDIte]
      split
      · rfl
      · rw [ih (stop - (i + 1)) (by omega) (i + 1) rfl]
    · have he : data.extract i stop = ByteArray.empty :=
        ByteArray.ext_toList (by simp; omega)
      rw [decodeNatIn, he, decodeNat_empty]
      simp [hi, he]

theorem decodeNatIn_le (data : ByteArray) (i stop : Nat) (h : i ≤ stop) :
    (decodeNatIn data i stop).2 ≤ stop := by
  induction hn : stop - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    by_cases hi : i < stop ∧ i < data.size
    · rw [decodeNatIn]
      simp only [hi, and_self, ↓reduceDIte]
      by_cases hf : (data[i]'hi.2).toNat < 128
      · simp only [hf, ↓reduceIte]; omega
      · simp only [hf, ↓reduceIte]
        exact ih (stop - (i + 1)) (by omega) (i + 1) (by omega) rfl
    · rw [decodeNatIn]
      simp only [hi, ↓reduceDIte]
      exact h

def decodeNatImpl (data : ByteArray) : Nat × ByteArray :=
  let r := decodeNatAt data 0
  (r.1, data.drop r.2)

@[csimp] theorem decodeNat_eq_impl : @decodeNat = @decodeNatImpl := by
  funext data
  simpa [decodeNatImpl] using decodeNatAt_spec data 0

theorem decodeNat_spec (data : ByteArray) :
    data.size > 0 → (decodeNat data).2.size < data.size := by
  intro hpos
  rw [decodeNat_eq_impl, decodeNatImpl]
  simp only [ByteArray.size_drop]
  have : ∀ i, i < data.size → 0 < i + 1 → i + 1 ≤ (decodeNatAt data i).2 := by
    intro i
    induction h :
        data.size - i using Nat.strong_induction_on generalizing i with
    | _ n ih =>
      intro hi _
      rw [decodeNatAt]
      simp only [hi, ↓reduceDIte]
      split
      · exact Nat.le_refl _
      · by_cases hi' : i + 1 < data.size
        · have := ih (data.size - (i + 1)) (by omega) (i + 1) rfl hi' (by omega)
          omega
        · rw [decodeNatAt]; simp [hi']
  have := this 0 hpos (by omega)
  omega

theorem or_high_bit_toNat (m : Nat) (hm : m < 128) :
    (UInt8.ofNat m ||| 128).toNat = m + 128 ∧
      (128 ||| UInt8.ofNat m).toNat = m + 128 := by
  have key : ∀ i : Fin 128, (UInt8.ofNat i.val ||| 128).toNat = i.val + 128 ∧
      (128 ||| UInt8.ofNat i.val).toNat = i.val + 128 := by decide
  exact key ⟨m, hm⟩

theorem encodeNat_lt (k : Nat) (h : k < 128) :
    encodeNat k = [UInt8.ofNat k].toByteArray := by
  rw [encodeNat]; simp [h, Nat.mod_eq_of_lt h]

theorem encodeNat_ne_nil (k : Nat) : encodeNat k ≠ ByteArray.empty := by
  intro h
  have := congrArg ByteArray.size h
  rw [encodeNat] at this
  by_cases hc : (if h : k < 128 then ByteArray.empty else encodeNat (k / 128)) =
      ByteArray.empty
  · simp only [hc, ↓reduceIte] at this; simp at this
  · simp only [hc, ↓reduceIte] at this; simp at this

theorem size_encodeNat_pos (k : Nat) : 0 < (encodeNat k).size := by
  have := encodeNat_ne_nil k
  rcases h : (encodeNat k).size with _ | n
  · exact absurd (ByteArray.size_eq_zero_iff.mp h) this
  · omega

theorem encodeNat_ge (k : Nat) (h : ¬ k < 128) : encodeNat k =
      [128 ||| UInt8.ofNat (k % 128)].toByteArray ++ encodeNat (k / 128) := by
  rw [encodeNat]; simp only [h, ↓reduceDIte, encodeNat_ne_nil, ↓reduceIte]

theorem pushNat_eq (buf : ByteArray) (k : Nat) :
    pushNat buf k = buf ++ encodeNat k := by
  induction k using Nat.strong_induction_on generalizing buf with
  | _ k ih =>
    rw [pushNat]
    by_cases h : k < 128
    · simp only [h, ↓reduceIte, encodeNat_lt k h]
      exact ByteArray.ext_toList (by simp)
    · simp only [h, ↓reduceIte, encodeNat_ge k h, ih (k / 128) (by omega)]
      exact ByteArray.ext_toList (by simp)

def pushDigits (buf : ByteArray) (x : Nat) : Nat → ByteArray
  | 0 => buf
  | n + 1 => pushDigits (buf.push (128 ||| UInt8.ofNat (x % 128))) (x / 128) n

def pushDigitsFast (buf : ByteArray) (x n : Nat) : ByteArray :=
  if _h : n ≤ 8 then pushDigits buf x n
  else
    let a := n / 2
    let hi := x >>> (7 * a)
    let lo := x - (hi <<< (7 * a))
    pushDigitsFast (pushDigitsFast buf lo a) hi (n - a)
termination_by n

theorem pos_of_log2 (k : Nat) (h : ¬ k.log2 < 56) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; simp [Nat.log2_zero] at h
  · exact h0

theorem pushNatFast_lt (k : Nat) (h : ¬ k.log2 < 56) :
    k >>> (7 * (k.log2 / 7 / 2)) < k := by
  have hk := pos_of_log2 k h
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self hk (Nat.one_lt_two_pow (by omega))

def pushNatFast (buf : ByteArray) (k : Nat) : ByteArray :=
  if _h : k.log2 < 56 then pushNat buf k
  else
    let a := k.log2 / 7 / 2
    let hi := k >>> (7 * a)
    let lo := k - (hi <<< (7 * a))
    pushNatFast (pushDigitsFast buf lo a) hi
termination_by k
decreasing_by exact pushNatFast_lt k _h

theorem pushDigits_add (buf : ByteArray) (x a b : Nat) :
    pushDigits buf x (a + b) = pushDigits (pushDigits buf x a) (x / 128 ^ a) b := by
  induction a generalizing buf x with
  | zero => simp [pushDigits]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 from by omega, pushDigits, pushDigits, ih,
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 128]

theorem pushDigits_mod (buf : ByteArray) (x a : Nat) :
    pushDigits buf x a = pushDigits buf (x % 128 ^ a) a := by
  induction a generalizing buf x with
  | zero => simp [pushDigits]
  | succ a ih =>
    rw [pushDigits, pushDigits, ih, ih (x := x % 128 ^ (a + 1) / 128)]
    have hm : x % 128 ^ (a + 1) % 128 = x % 128 := by
      rw [Nat.pow_succ', Nat.mod_mul_right_mod]
    have hd : x % 128 ^ (a + 1) / 128 % 128 ^ a = x / 128 % 128 ^ a := by
      rw [Nat.pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod]
    rw [hm, hd]

theorem split_shift (x s : Nat) :
    x >>> s = x / 2 ^ s ∧ x - ((x >>> s) <<< s) = x % 2 ^ s := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  refine ⟨rfl, ?_⟩
  have := Nat.div_add_mod x (2 ^ s)
  rw [Nat.mul_comm] at this
  omega

theorem pow_seven (a : Nat) : (2 : Nat) ^ (7 * a) = 128 ^ a := by
  rw [Nat.pow_mul]

theorem pushDigitsFast_eq (buf : ByteArray) (x n : Nat) :
    pushDigitsFast buf x n = pushDigits buf x n := by
  induction n using Nat.strong_induction_on generalizing buf x with
  | _ n ih =>
    rw [pushDigitsFast]
    split
    · rfl
    · simp only
      obtain ⟨hd, hm⟩ := split_shift x (7 * (n / 2))
      rw [ih _ (by omega), ih _ (by omega), hm, hd, pow_seven,
        ← pushDigits_mod, ← pushDigits_add]
      congr 1; omega

theorem pushNat_split (buf : ByteArray) (k a : Nat) (hk : 128 ^ a ≤ k) :
    pushNat buf k = pushNat (pushDigits buf k a) (k / 128 ^ a) := by
  induction a generalizing buf k with
  | zero => simp [pushDigits]
  | succ a ih =>
    have hp : 0 < 128 ^ a := Nat.pow_pos (by omega)
    have h128 : 128 ≤ k := by
      have : 128 ≤ 128 ^ (a + 1) := by
        rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left 128 hp
      omega
    rw [pushNat, ite_eq_right (by omega), pushDigits,
      ih _ _ (by
        rw [Nat.pow_succ] at hk
        exact (Nat.le_div_iff_mul_le (by omega)).2 hk),
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 128]

theorem pushNatFast_eq (buf : ByteArray) (k : Nat) :
    pushNatFast buf k = pushNat buf k := by
  induction k using Nat.strong_induction_on generalizing buf with
  | _ k ih =>
    rw [pushNatFast]
    split
    · rfl
    · rename_i hk
      simp only
      obtain ⟨hd, hm⟩ := split_shift k (7 * (k.log2 / 7 / 2))
      have hpos := pos_of_log2 k hk
      have hlt := pushNatFast_lt k hk
      rw [ih _ hlt, pushDigitsFast_eq, hm, hd, pow_seven, ← pushDigits_mod,
        ← pushNat_split]
      rw [← pow_seven]
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega))
        (Nat.log2_self_le (by omega))

@[csimp] theorem pushNat_eq_fast : @pushNat = @pushNatFast := by
  funext buf k
  rw [pushNatFast_eq]

def encodeNatImpl (k : Nat) : ByteArray :=
  pushNat (ByteArray.emptyWithCapacity 2) k

@[csimp] theorem encodeNat_eq_impl : @encodeNat = @encodeNatImpl := by
  funext k
  rw [encodeNatImpl, pushNat_eq]
  exact ByteArray.ext_toList (by simp [ByteArray.emptyWithCapacity]; rfl)

theorem nat_losslessFor (k : Nat) (suffix : ByteArray) :
    losslessFor encodeNat decodeNat k suffix := by
  unfold losslessFor
  simp only [beq_iff_eq]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k < 128
    · rw [encodeNat_lt k h]
      have :
          (UInt8.ofNat k).toNat = k := by simp only [UInt8.toNat_ofNat']; omega
      simp [decodeNat_cons, this, h]
    · rw [encodeNat_ge k h]
      have hb := (or_high_bit_toNat (k % 128) (Nat.mod_lt _ (by omega))).2
      have ih' := ih (k / 128) (by omega)
      rw [ByteArray.append_assoc, decodeNat_cons, hb, ih']
      simp only [show ¬ k % 128 + 128 < 128 by omega, ↓reduceIte]
      ext <;> simp; omega

@[simp] theorem decodeNat_encodeNat_append (k : Nat) (rest : ByteArray) :
    decodeNat (encodeNat k ++ rest) = (k, rest) := by
  have := nat_losslessFor k rest
  simpa [losslessFor] using this

@[simp] theorem decodeNat_encodeNat (k : Nat) :
    decodeNat (encodeNat k) = (k, ByteArray.empty) := by
  simpa using decodeNat_encodeNat_append k ByteArray.empty

def bytesCat (streams : List ByteArray) : ByteArray :=
  if h : streams.length = 0 then
    ByteArray.empty
  else
    streams[0]'(by omega) ++ bytesCat (streams.drop 1)
termination_by streams.length
decreasing_by simp; omega

end StreamCodec
