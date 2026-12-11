import Framework.NoPanic
import Mathlib.Data.List.Basic

namespace ByteArray

@[irreducible] def drop (b : ByteArray) (n : Nat) : ByteArray :=
    b.extract n b.size

@[irreducible] def take (b : ByteArray) (n : Nat) : ByteArray := b.extract 0 n

instance : Repr ByteArray where
  reprPrec b p := reprPrec b.data.toList p

instance : LawfulBEq ByteArray where
  eq_of_beq h := ByteArray.ext (eq_of_beq (α := Array UInt8) h)
  rfl := beq_self_eq_true (α := Array UInt8) _

theorem ext_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) :
    a = b :=
  ByteArray.ext (Array.ext' h)

theorem ext_toList_iff {a b : ByteArray} :
    a = b ↔ a.data.toList = b.data.toList :=
  ⟨fun h => h ▸ rfl, ext_toList⟩

@[simp] theorem length_toList (b : ByteArray) :
    b.data.toList.length = b.size := by
  simp [← size_data]

@[simp] theorem toList_data_extract (b : ByteArray) (i j : Nat) :
    (b.extract i j).data.toList = (b.data.toList.take j).drop i := by
  rw [data_extract, Array.toList_extract, List.extract_eq_take_drop,
    List.drop_take]

@[simp] theorem toList_data_drop (b : ByteArray) (n : Nat) :
    (b.drop n).data.toList = b.data.toList.drop n := by
  simp [drop, List.take_of_length_le]

@[simp] theorem toList_data_take (b : ByteArray) (n : Nat) :
    (b.take n).data.toList = b.data.toList.take n := by
  simp [take]

@[simp] theorem toList_data_empty : ByteArray.empty.data.toList = [] := rfl

@[simp] theorem toList_data_push (b : ByteArray) (x : UInt8) :
    (b.push x).data.toList = b.data.toList ++ [x] := by
  simp [data_push]

@[simp] theorem toByteArray_toList (b : ByteArray) :
    b.data.toList.toByteArray = b :=
  ext_toList (by simp)

@[simp] theorem size_drop (b : ByteArray) (n : Nat) :
    (b.drop n).size = b.size - n := by
  simp [drop]

@[simp] theorem size_take (b : ByteArray) (n : Nat) :
    (b.take n).size = min n b.size := by
  simp [take]

theorem getElem_toList (b : ByteArray) (i : Nat) (h : i < b.size) :
    b[i] = b.data.toList[i]'(by simpa using h) := by
  simp [getElem_eq_getElem_data]

theorem getElem!_toList (b : ByteArray) (i : Nat) :
    b[i]! = b.data.toList[i]! := by
  by_cases h : i < b.size
  · rw [getElem!_pos b i h, getElem!_pos b.data.toList i (by simpa using h),
      getElem_toList]
  · rw [getElem!_neg b i h, getElem!_neg b.data.toList i (by simpa using h)]

@[simp] theorem drop_zero (b : ByteArray) : b.drop 0 = b := by
  simp [drop]

@[simp] theorem drop_drop (b : ByteArray) (m n : Nat) :
    (b.drop m).drop n = b.drop (m + n) :=
  ext_toList (by simp)

theorem drop_eq_empty (b : ByteArray) (n : Nat) (h : b.size ≤ n) :
    b.drop n = ByteArray.empty :=
  ext_toList (by simp [List.drop_eq_nil_of_le, h])

@[simp] theorem drop_append_of_size (a b : ByteArray) :
    (a ++ b).drop a.size = b :=
  ext_toList (by simp [List.drop_left' (length_toList a)])

@[simp] theorem take_append_of_size (a b : ByteArray) :
    (a ++ b).take a.size = a :=
  ext_toList (by simp [List.take_left' (length_toList a)])

@[simp] theorem singleton_append_getElem_zero (x : UInt8) (b : ByteArray) :
    ([x].toByteArray ++ b)[0]'(by simp; omega) = x := by
  simp [getElem_toList]

@[simp] theorem singleton_append_drop_one (x : UInt8) (b : ByteArray) :
    ([x].toByteArray ++ b).drop 1 = b :=
  ext_toList (by simp)

theorem size_singleton_append (x : UInt8) (b : ByteArray) :
    ([x].toByteArray ++ b).size = b.size + 1 := by
  simp [Nat.add_comm]

theorem toByteArray_singleton_append (x : UInt8) (l : List UInt8) :
    (x :: l).toByteArray = [x].toByteArray ++ l.toByteArray := by
  rw [← List.toByteArray_append]; rfl

theorem eq_cons (b : ByteArray) (h : 0 < b.size) :
    b = [b[0]].toByteArray ++ b.drop 1 :=
  ext_toList (by
    rcases hb : b.data.toList with _ | ⟨x, xs⟩
    · simp [← length_toList, hb] at h
    · simp [getElem_toList, hb])

theorem drop_eq_cons (b : ByteArray) (i : Nat) (h : i < b.size) :
    b.drop i = [b[i]].toByteArray ++ b.drop (i + 1) :=
  ext_toList (by
    simp only [toList_data_drop, toList_data_append,
      List.toList_data_toByteArray, List.singleton_append, getElem_toList]
    exact List.drop_eq_getElem_cons (by simpa using h))

theorem getElem_drop (b : ByteArray) (n i : Nat) (h : i < (b.drop n).size) :
    (b.drop n)[i] = b[n + i]'(by simp at h; omega) := by
  simp only [getElem_toList, toList_data_drop, List.getElem_drop]

theorem take_drop (b : ByteArray) (n m : Nat) :
    (b.drop n).take m = b.extract n (n + m) :=
  ext_toList (by simp [List.take_drop])

@[simp] theorem zero_lt_one_add (n : Nat) : 0 < 1 + n := by omega

@[simp] theorem add_lt_self_iff (a b : Nat) : a + b < a ↔ False :=
  iff_false_intro (by omega)

attribute [simp] append_assoc

@[simp] theorem singleton_append_getElem!_zero (x : UInt8) (b : ByteArray) :
    ([x].toByteArray ++ b)[0]! = x := by
  rw [getElem!_pos _ 0 (by simp)]
  simp [getElem_toList]

@[simp] theorem singleton_toByteArray_getElem!_zero (x : UInt8) :
    [x].toByteArray[0]! = x := by
  simp

@[simp] theorem push_toByteArray (l : List UInt8) (a : UInt8) :
    l.toByteArray.push a = (l ++ [a]).toByteArray :=
  ext_toList (by simp)

@[simp] theorem drop_toByteArray (l : List UInt8) (n : Nat) :
    l.toByteArray.drop n = (l.drop n).toByteArray :=
  ext_toList (by simp)

@[simp] theorem take_toByteArray (l : List UInt8) (n : Nat) :
    l.toByteArray.take n = (l.take n).toByteArray :=
  ext_toList (by simp)

@[simp] theorem getElem!_toByteArray (l : List UInt8) (i : Nat) :
    l.toByteArray[i]! = l[i]! := by
  simp [getElem!_toList]

@[simp] theorem getElem_append_size (a b : ByteArray)
    (h : a.size < (a ++ b).size) :
    (a ++ b)[a.size] = b[0]'(by simp at h; omega) := by
  rw [getElem_append_right (Nat.le_refl _)]; simp

@[simp] theorem drop_append_size_add (a b : ByteArray) (n : Nat) :
    (a ++ b).drop (a.size + n) = b.drop n :=
  ext_toList (by simp [List.drop_append, Nat.add_sub_cancel_left])

@[simp] theorem getElem_push_size (a : ByteArray) (x : UInt8)
    (h : a.size < (a.push x).size) : (a.push x)[a.size] = x := by
  simp [getElem_toList]

@[simp] theorem take_push_size (a : ByteArray) (x : UInt8) :
    (a.push x).take a.size = a :=
  ext_toList (by simp)

@[simp] theorem drop_push_size_succ (a : ByteArray) (x : UInt8) :
    (a.push x).drop (a.size + 1) = ByteArray.empty :=
  ext_toList (by simp)

@[simp] theorem drop_push_size (a : ByteArray) (x : UInt8) :
    (a.push x).drop a.size = [x].toByteArray :=
  ext_toList (by simp)

@[simp] theorem push_append (a b : ByteArray) (x : UInt8) :
    (a ++ b).push x = a ++ b.push x :=
  ext_toList (by simp)

@[simp] theorem getElem_singleton_append_succ (x : UInt8) (b : ByteArray)
    (i : Nat) (h : i + 1 < ([x].toByteArray ++ b).size) :
    ([x].toByteArray ++ b)[i + 1] = b[i]'(by simp at h; omega) := by
  simp [getElem_toList]

@[simp] theorem drop_singleton_append_succ (x : UInt8) (b : ByteArray)
    (n : Nat) : ([x].toByteArray ++ b).drop (n + 1) = b.drop n :=
  ext_toList (by simp)

@[simp] theorem singleton_append_eq_toByteArray (x : UInt8) (b : ByteArray)
    (l : List UInt8) :
    [x].toByteArray ++ b = l.toByteArray ↔ x :: b.data.toList = l := by
  rw [ext_toList_iff]; simp

@[simp] theorem take_size (b : ByteArray) : b.take b.size = b :=
  ext_toList
    (by simp only [toList_data_take]; exact List.take_of_length_le (by simp))

@[simp] theorem drop_size (b : ByteArray) : b.drop b.size = ByteArray.empty :=
  drop_eq_empty b b.size (Nat.le_refl _)

theorem drop_extract (b : ByteArray) (i j n : Nat) :
    (b.extract i j).drop n = b.extract (i + n) j :=
  ext_toList (by
    simp only [toList_data_drop, toList_data_extract, List.drop_drop])

theorem extract_size (b : ByteArray) (n : Nat) : b.extract n b.size = b.drop n :=
  ext_toList (by simp [List.take_of_length_le])

def eqBytesFrom (a b : ByteArray) (i : Nat) : Bool :=
  if h : i < a.size then
    if hb : i < b.size then
      a[i] == b[i] && eqBytesFrom a b (i + 1)
    else
      false
  else
    true
termination_by a.size - i

def eqBytes (a b : ByteArray) : Bool :=
  a.size == b.size && eqBytesFrom a b 0

theorem eqBytesFrom_iff (a b : ByteArray) (hs : a.size = b.size) (i : Nat) :
    eqBytesFrom a b i = true ↔
      ∀ j (_ : i ≤ j) (ha : j < a.size), a[j] = b[j]'(hs ▸ ha) := by
  induction hn : a.size - i using Nat.strongRecOn generalizing i with
  | _ n ih =>
    rw [eqBytesFrom]
    by_cases h : i < a.size
    · have hb : i < b.size := hs ▸ h
      simp only [h, hb, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq]
      rw [ih (a.size - (i + 1)) (by omega) (i + 1) rfl]
      constructor
      · rintro ⟨h1, h2⟩ j hj ha
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact h1
        · exact h2 j hlt ha
      · intro hall
        exact ⟨hall i (Nat.le_refl _) h, fun j hj ha => hall j (by omega) ha⟩
    · simp only [h, ↓reduceDIte, true_iff]
      intro j hj ha; omega

theorem eqBytes_iff (a b : ByteArray) : eqBytes a b = true ↔ a = b := by
  unfold eqBytes
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hs, he⟩
    exact ext_getElem hs (fun i hi _ =>
      (eqBytesFrom_iff a b hs 0).1 he i (Nat.zero_le _) hi)
  · rintro rfl
    exact ⟨rfl, (eqBytesFrom_iff a a rfl 0).2 (fun _ _ _ => rfl)⟩

end ByteArray
