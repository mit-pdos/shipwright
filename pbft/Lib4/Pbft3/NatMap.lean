import Framework.Dafny.Map

structure NatMap (V : Type) where
  arr : Array (Option V)
  canon : arr.back? ≠ some none

namespace NatMap

variable {V W : Type}

theorem arr_injective {m₁ m₂ : NatMap V} (h : m₁.arr = m₂.arr) : m₁ = m₂ := by
  cases m₁; cases m₂; cases h; rfl

instance [DecidableEq V] : DecidableEq (NatMap V) := fun m₁ m₂ =>
  if h : m₁.arr = m₂.arr then isTrue (arr_injective h)
  else isFalse (fun e => h (e ▸ rfl))

instance [Repr V] : Repr (NatMap V) := ⟨fun m n => reprPrec m.arr n⟩

def empty : NatMap V := ⟨#[], by simp⟩

instance : EmptyCollection (NatMap V) := ⟨empty⟩

instance : Inhabited (NatMap V) := ⟨empty⟩

@[inline] def get? (m : NatMap V) (k : Nat) : Option V :=
  match m.arr[k]? with
  | some o => o
  | none => none

@[inline] def contains (m : NatMap V) (k : Nat) : Bool := (m.get? k).isSome

instance : Membership Nat (NatMap V) := ⟨fun m k => (m.get? k).isSome = true⟩

instance (k : Nat) (m : NatMap V) : Decidable (k ∈ m) :=
  inferInstanceAs (Decidable ((m.get? k).isSome = true))

@[inline] def get (m : NatMap V) (k : Nat) (h : k ∈ m) : V := (m.get? k).get h

@[inline] def getD (m : NatMap V) (k : Nat) (d : V) : V := (m.get? k).getD d

@[inline] def get! [Inhabited V] (m : NatMap V) (k : Nat) : V := (m.get? k).get!

def pad (a : Array (Option V)) (k : Nat) : Array (Option V) :=
  if a.size < k then pad (a.push none) k else a
termination_by k - a.size
decreasing_by simp; omega

theorem size_pad (a : Array (Option V)) (k : Nat) :
    (pad a k).size = max a.size k := by
  induction a using pad.induct (k := k) with
  | case1 a h ih => rw [pad, ite_eq_left h, ih]; simp; omega
  | case2 a h => rw [pad, ite_eq_right h]; omega

theorem getElem?_pad (a : Array (Option V)) (k i : Nat) :
    (pad a k)[i]? = if i < a.size then a[i]? else if i < k then some none
      else none := by
  induction a using pad.induct (k := k) with
  | case1 a h ih =>
    rw [pad, ite_eq_left h, ih, Array.getElem?_push]
    simp only [Array.size_push]
    by_cases h1 : i < a.size
    · simp [h1, show i < a.size + 1 by omega, show i ≠ a.size by omega]
    · by_cases h2 : i = a.size
      · subst h2; simp [h]
      · simp [h1, show ¬ i < a.size + 1 by omega]
  | case2 a h =>
    rw [pad, ite_eq_right h]
    by_cases h1 : i < a.size
    · simp [h1]
    · simp [h1, show ¬ i < k by omega]

@[inline] def insert (m : NatMap V) (k : Nat) (v : V) : NatMap V :=
  let a := m.arr
  if h : k < a.size then ⟨a.set! k (some v), by
    have hc := m.canon
    intro hb
    rw [Array.back?_eq_getElem?] at hb hc
    simp only [Array.set!, Array.size_setIfInBounds,
      Array.getElem?_setIfInBounds] at hb
    split at hb
    · cases hb
    · exact hc hb⟩
  else ⟨(pad a k).push (some v), by simp⟩

def trim (a : Array (Option V)) : Array (Option V) :=
  if h : 0 < a.size then
    match a[a.size - 1] with
    | none => trim a.pop
    | some _ => a
  else a
termination_by a.size
decreasing_by simp only [Array.size_pop]; omega

theorem trim_canon (a : Array (Option V)) : (trim a).back? ≠ some none := by
  induction a using trim.induct with
  | case1 a h hl ih => rw [trim, dite_eq_left h]; simp only [hl]; exact ih
  | case2 a h v hl =>
    rw [trim, dite_eq_left h]; simp only [hl]
    rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem (by omega), hl]
    simp
  | case3 a h =>
    rw [trim, dite_eq_right h]
    have : a.size = 0 := by omega
    rw [Array.back?_eq_getElem?]
    simp [this]

theorem getElem?_trim_join (a : Array (Option V)) (i : Nat) :
    ((trim a)[i]?).join = (a[i]?).join := by
  induction a using trim.induct with
  | case1 a h hl ih =>
    rw [trim, dite_eq_left h]; simp only [hl]; rw [ih, Array.getElem?_pop]
    by_cases hi : i < a.size - 1
    · simp [hi]
    · simp only [hi, ↓reduceIte, Option.join_none]
      by_cases hi' : i = a.size - 1
      · subst hi'; rw [Array.getElem?_eq_getElem (by omega), hl]; rfl
      · rw [Array.getElem?_eq_none (by omega)]; rfl
  | case2 a h v hl => rw [trim, dite_eq_left h]; simp only [hl]
  | case3 a h => rw [trim, dite_eq_right h]

@[inline] def erase (m : NatMap V) (k : Nat) : NatMap V :=
  let a := m.arr
  if k < a.size then ⟨trim (a.set! k none), trim_canon _⟩ else m

def ofFn (n : Nat) (f : Nat → V) : NatMap V :=
  ⟨(Array.range n).map (fun i => some (f i)), by
    rw [Array.back?_eq_getElem?]
    cases n with
    | zero => simp
    | succ n => simp⟩

def toList (m : NatMap V) : List (Nat × V) :=
  (m.arr.toList.zipIdx).filterMap fun (o, i) => o.map (fun v => (i, v))

def size (m : NatMap V) : Nat :=
  m.arr.foldl (fun n o => if o.isSome then n + 1 else n) 0

theorem get?_eq_join (m : NatMap V) (k : Nat) : m.get? k = (m.arr[k]?).join := by
  unfold get?; cases m.arr[k]? <;> rfl

@[simp] theorem get?_empty (k : Nat) : (empty : NatMap V).get? k = none := by
  simp [get?_eq_join, empty]

@[simp] theorem get?_emptyc (k : Nat) : (∅ : NatMap V).get? k = none :=
  get?_empty k

theorem get?_eq_none_of_size_le (m : NatMap V) (k : Nat) (h : m.arr.size ≤ k) :
    m.get? k = none := by
  rw [get?_eq_join, Array.getElem?_eq_none h]; rfl

theorem mem_iff_get?_isSome (m : NatMap V) (k : Nat) :
    k ∈ m ↔ (m.get? k).isSome := Iff.rfl

theorem mem_iff_contains (m : NatMap V) (k : Nat) :
    k ∈ m ↔ m.contains k = true := Iff.rfl

theorem contains_eq_decide (m : NatMap V) (k : Nat) :
    m.contains k = decide (k ∈ m) := by
  simp [contains, mem_iff_get?_isSome]

@[simp] theorem not_mem_empty (k : Nat) : ¬ k ∈ (empty : NatMap V) := by
  simp [mem_iff_get?_isSome]

@[simp] theorem not_mem_emptyc (k : Nat) : ¬ k ∈ (∅ : NatMap V) :=
  not_mem_empty k

theorem get_eq_get? (m : NatMap V) (k : Nat) (h : k ∈ m) :
    m.get? k = some (m.get k h) := by
  simp [get]

theorem get?_eq_none_iff (m : NatMap V) (k : Nat) :
    m.get? k = none ↔ ¬ k ∈ m := by
  rw [mem_iff_get?_isSome]; cases m.get? k <;> simp

theorem getD_eq (m : NatMap V) (k : Nat) (d : V) :
    m.getD k d = (m.get? k).getD d := rfl

theorem get!_eq [Inhabited V] (m : NatMap V) (k : Nat) :
    m.get! k = (m.get? k).get! := rfl

theorem getD_of_mem (m : NatMap V) (k : Nat) (d : V) (h : k ∈ m) :
    m.getD k d = m.get k h := by
  rw [getD_eq, get_eq_get? m k h]; rfl

theorem getD_of_not_mem (m : NatMap V) (k : Nat) (d : V) (h : ¬ k ∈ m) :
    m.getD k d = d := by
  rw [getD_eq, (get?_eq_none_iff m k).2 h]; rfl

theorem dite_mem_get (m : NatMap V) (k : Nat) (d : V) :
    (if h : k ∈ m then m.get k h else d) = m.getD k d := by
  split
  · rw [getD_of_mem]
  · rw [getD_of_not_mem _ _ _ (by assumption)]

@[ext] theorem ext {m₁ m₂ : NatMap V} (h : ∀ k, m₁.get? k = m₂.get? k) :
    m₁ = m₂ := by
  have hsize : ∀ {a b : NatMap V}, (∀ k, a.get? k = b.get? k) →
      a.arr.size ≤ b.arr.size := by
    intro a b hab
    by_contra hlt
    have hpos : 0 < a.arr.size := by omega
    have hc := a.canon
    rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem (by omega)] at hc
    have hb := hab (a.arr.size - 1)
    rw [get?_eq_none_of_size_le b _ (by omega), get?_eq_join,
      Array.getElem?_eq_getElem (by omega)] at hb
    cases hx : a.arr[a.arr.size - 1] with
    | none => exact hc (by rw [hx])
    | some v => rw [hx] at hb; cases hb
  have hs : m₁.arr.size = m₂.arr.size :=
    Nat.le_antisymm (hsize h) (hsize (fun k => (h k).symm))
  apply arr_injective
  apply Array.ext hs
  intro i h1 h2
  have := h i
  rw [get?_eq_join, get?_eq_join, Array.getElem?_eq_getElem h1,
    Array.getElem?_eq_getElem h2] at this
  exact this

theorem get?_insert_eq (m : NatMap V) (k k' : Nat) (v : V) :
    (m.insert k v).get? k' = if k' = k then some v else m.get? k' := by
  unfold insert
  dsimp only
  split
  · rename_i hk
    rw [get?_eq_join, get?_eq_join]
    simp only [Array.set!, Array.getElem?_setIfInBounds]
    by_cases h : k = k'
    · subst h; simp [hk]
    · simp [h, Ne.symm h]
  · rename_i hk
    have hs : (pad m.arr k).size = k := by rw [size_pad]; omega
    rw [get?_eq_join, get?_eq_join, Array.getElem?_push, hs, getElem?_pad]
    by_cases h : k' = k
    · subst h; simp
    · simp only [h, ↓reduceIte]
      by_cases h2 : k' < m.arr.size
      · simp [h2]
      · rw [Array.getElem?_eq_none (by omega : m.arr.size ≤ k')]
        by_cases h3 : k' < k <;> simp [h2, h3]

@[simp] theorem get?_insert (m : NatMap V) (k : Nat) (v : V) :
    (m.insert k v).get? k = some v := by
  rw [get?_insert_eq]; simp

theorem get?_insert_of_ne (m : NatMap V) (k k' : Nat) (v : V) (h : k' ≠ k) :
    (m.insert k v).get? k' = m.get? k' := by
  rw [get?_insert_eq, ite_eq_right h]

@[simp] theorem mem_insert (m : NatMap V) (k k' : Nat) (v : V) :
    k' ∈ m.insert k v ↔ k' = k ∨ k' ∈ m := by
  rw [mem_iff_get?_isSome, mem_iff_get?_isSome, get?_insert_eq]
  split <;> simp_all

theorem getD_insert (m : NatMap V) (k k' : Nat) (v d : V) :
    (m.insert k v).getD k' d = if k' = k then v else m.getD k' d := by
  rw [getD_eq, get?_insert_eq]; split <;> rfl

@[noinline] def takeSlot (a : Array (Option V)) (k : Nat) (h : k < a.size) :
    Option V × Array (Option V) :=
  a.swapAt k none h

@[inline] def modifyArr (a : Array (Option V)) (k : Nat) (h : k < a.size) (d : V)
    (f : V → V) : Array (Option V) :=
  match takeSlot a k h with
  | (some v, b) => b.set! k (some (f v))
  | (none, b) => b.set! k (some (f d))

theorem modifyArr_eq (m : NatMap V) (k : Nat) (h : k < m.arr.size) (d : V)
    (f : V → V) :
    modifyArr m.arr k h d f = (m.insert k (f (m.getD k d))).arr := by
  have hg : m.getD k d = (m.arr[k]).getD d := by
    rw [getD_eq, get?_eq_join, Array.getElem?_eq_getElem h]; rfl
  rw [hg]
  unfold modifyArr takeSlot insert
  rw [Array.swapAt_def]
  simp only [h, ↓reduceDIte]
  have hs : ∀ x : Option V, (m.arr.set k none h).set! k x = m.arr.set! k x := by
    intro x
    simp only [Array.set!, Array.setIfInBounds_def, Array.size_set, h,
      ↓reduceDIte, Array.set_set]
  cases m.arr[k] <;> simp only [hs, Option.getD_none, Option.getD_some]

@[inline] def modifyD (m : NatMap V) (k : Nat) (d : V) (f : V → V) : NatMap V :=
  if h : k < m.arr.size then
    ⟨modifyArr m.arr k h d f, by
      rw [modifyArr_eq m k h d f]; exact (m.insert k (f (m.getD k d))).canon⟩
  else m.insert k (f d)

theorem modifyD_eq (m : NatMap V) (k : Nat) (d : V) (f : V → V) :
    m.modifyD k d f = m.insert k (f (m.getD k d)) := by
  unfold modifyD
  split
  · rename_i h
    exact arr_injective (modifyArr_eq m k h d f)
  · rename_i h
    rw [getD_of_not_mem m k d (by
      rw [mem_iff_get?_isSome, get?_eq_none_of_size_le m k (by omega)]; simp)]

@[inline] def takeAt (a : Array (Option V)) (k : Nat) (h : k < a.size) :
    Option V × Array (Option V) :=
  (a[k], a.set k none h)

theorem takeAt_eq (a : Array (Option V)) (k : Nat) (h : k < a.size) :
    takeAt a k h = takeSlot a k h := by
  simp [takeAt, takeSlot]

@[inline] def modifyArrI (a : Array (Option V)) (k : Nat) (h : k < a.size) (d : V)
    (f : V → V) : Array (Option V) :=
  match takeAt a k h with
  | (some v, b) => b.set! k (some (f v))
  | (none, b) => b.set! k (some (f d))

theorem modifyArrI_eq (a : Array (Option V)) (k : Nat) (h : k < a.size) (d : V)
    (f : V → V) : modifyArrI a k h d f = modifyArr a k h d f := by
  unfold modifyArrI modifyArr; rw [takeAt_eq]

@[inline] def modifyI (m : NatMap V) (k : Nat) (d : V) (f : V → V) : NatMap V :=
  if h : k < m.arr.size then
    ⟨modifyArrI m.arr k h d f, by
      rw [modifyArrI_eq, modifyArr_eq m k h d f]; exact (m.insert k (f (m.getD k d))).canon⟩
  else m.insert k (f d)

theorem modifyI_eq (m : NatMap V) (k : Nat) (d : V) (f : V → V) :
    m.modifyI k d f = m.insert k (f (m.getD k d)) := by
  rw [← modifyD_eq]
  unfold modifyI modifyD
  split
  · rename_i h; exact arr_injective (modifyArrI_eq m.arr k h d f)
  · rfl

theorem get?_erase_eq (m : NatMap V) (k k' : Nat) :
    (m.erase k).get? k' = if k' = k then none else m.get? k' := by
  unfold erase
  dsimp only
  split
  · rw [get?_eq_join, get?_eq_join]
    simp only [getElem?_trim_join, Array.set!, Array.getElem?_setIfInBounds]
    by_cases h : k = k'
    · subst h; simp_all
    · simp [h, Ne.symm h]
  · rename_i hk
    split
    · subst_vars; exact get?_eq_none_of_size_le m _ (by omega)
    · rfl

@[simp] theorem get?_erase (m : NatMap V) (k : Nat) : (m.erase k).get? k = none := by
  rw [get?_erase_eq]; simp

theorem get?_erase_of_ne (m : NatMap V) (k k' : Nat) (h : k' ≠ k) :
    (m.erase k).get? k' = m.get? k' := by
  rw [get?_erase_eq, ite_eq_right h]

@[simp] theorem mem_erase (m : NatMap V) (k k' : Nat) :
    k' ∈ m.erase k ↔ k' ≠ k ∧ k' ∈ m := by
  rw [mem_iff_get?_isSome, mem_iff_get?_isSome, get?_erase_eq]
  split <;> simp_all

theorem get?_ofFn (n : Nat) (f : Nat → V) (k : Nat) :
    (ofFn n f).get? k = if k < n then some (f k) else none := by
  rw [get?_eq_join]
  simp only [ofFn, Array.getElem?_map, Array.getElem?_range]
  split <;> simp

@[simp] theorem mem_ofFn (n : Nat) (f : Nat → V) (k : Nat) :
    k ∈ ofFn n f ↔ k < n := by
  rw [mem_iff_get?_isSome, get?_ofFn]
  split <;> simp_all

theorem mem_toList (m : NatMap V) (k : Nat) (v : V) :
    (k, v) ∈ m.toList ↔ m.get? k = some v := by
  rw [get?_eq_join]
  simp only [toList, List.mem_filterMap, List.mem_zipIdx_iff_getElem?,
    Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨o, i, hi, w, rfl, rfl, rfl⟩
    rw [← Array.getElem?_toList, hi]; rfl
  · intro h
    rw [← Array.getElem?_toList] at h
    cases hk : m.arr.toList[k]? with
    | none => rw [hk] at h; cases h
    | some o =>
      rw [hk] at h
      exact ⟨o, k, by simpa using hk, v, h, rfl, rfl⟩

def insertAll (m : NatMap V) (l : List Nat) (acc : Dafny.Map Nat V) :
    Dafny.Map Nat V :=
  l.foldl (fun acc i =>
    match m.get? i with
    | some v => acc.insert i v
    | none => acc) acc

theorem get?_insertAll (m : NatMap V) (l : List Nat) (acc : Dafny.Map Nat V)
    (k : Nat) :
    (m.insertAll l acc).get? k =
      if k ∈ l ∧ (m.get? k).isSome then m.get? k else acc.get? k := by
  induction l generalizing acc with
  | nil => simp [insertAll]
  | cons i l ih =>
    simp only [insertAll, List.foldl_cons] at ih ⊢
    rw [ih]
    cases hi : m.get? i with
    | none =>
      dsimp only
      by_cases hk : k = i
      · subst hk; simp [hi]
      · simp [hk]
    | some v =>
      dsimp only
      rw [Dafny.Map.get?_insert_eq]
      by_cases hk : k = i
      · subst hk; simp [hi]
      · simp [hk]

def toMap (m : NatMap V) : Dafny.Map Nat V :=
  m.insertAll (List.range m.arr.size) Dafny.Map.empty

@[simp] theorem get?_toMap (m : NatMap V) (k : Nat) :
    m.toMap.get? k = m.get? k := by
  rw [toMap, get?_insertAll]
  split
  · rfl
  · rename_i h
    simp only [List.mem_range, not_and] at h
    by_cases hk : k < m.arr.size
    · cases hg : m.get? k
      · simp [Dafny.Map.empty]
      · simp [hg] at h; omega
    · rw [get?_eq_none_of_size_le m k (by omega)]; simp [Dafny.Map.empty]

@[simp] theorem mem_toMap (m : NatMap V) (k : Nat) : k ∈ m.toMap ↔ k ∈ m := by
  rw [Dafny.Map.mem_iff_get?_isSome, get?_toMap, mem_iff_get?_isSome]

theorem toMap_injective {m₁ m₂ : NatMap V} (h : m₁.toMap = m₂.toMap) : m₁ = m₂ :=
  ext fun k => by rw [← get?_toMap, h, get?_toMap]

@[simp] theorem toMap_empty : (empty : NatMap V).toMap = Dafny.Map.empty := by
  apply Dafny.Map.ext; intro k; simp [Dafny.Map.empty]

theorem toMap_eq_empty_iff (m : NatMap V) :
    m.toMap = Dafny.Map.empty ↔ m = empty :=
  ⟨fun h => toMap_injective (by rw [h, toMap_empty]),
    fun h => by rw [h, toMap_empty]⟩

@[simp] theorem toMap_insert (m : NatMap V) (k : Nat) (v : V) :
    (m.insert k v).toMap = m.toMap.insert k v := by
  apply Dafny.Map.ext; intro k'; rw [get?_toMap, get?_insert_eq, Dafny.Map.get?_insert_eq, get?_toMap]

@[simp] theorem toMap_erase (m : NatMap V) (k : Nat) :
    (m.erase k).toMap = m.toMap.erase k := by
  apply Dafny.Map.ext; intro k'
  rw [get?_toMap, get?_erase_eq]
  split
  · subst_vars; simp
  · rw [Dafny.Map.get?_erase_of_ne _ _ _ (by assumption), get?_toMap]

@[simp] theorem toMap_ofFn (n : Nat) (f : Nat → V) :
    (ofFn n f).toMap = Dafny.Map.ofFn n f := by
  apply Dafny.Map.ext; intro k; rw [get?_toMap, get?_ofFn, Dafny.Map.get?_ofFn]

@[simp] theorem getD_toMap (m : NatMap V) (k : Nat) (d : V) :
    m.toMap.getD k d = m.getD k d := by
  simp [Dafny.Map.getD, getD_eq]

@[simp] theorem get!_toMap [Inhabited V] (m : NatMap V) (k : Nat) :
    m.toMap.get! k = m.get! k := by
  simp [Dafny.Map.get!, get!_eq]

@[simp] theorem contains_toMap (m : NatMap V) (k : Nat) :
    m.toMap.contains k = m.contains k := by
  simp [Dafny.Map.contains, contains]

theorem dite_mem_toMap (m : NatMap V) (k : Nat) (d : V) :
    (if h : k ∈ m.toMap then m.toMap.get k h else d) = m.getD k d := by
  split
  · rename_i h
    have := Dafny.Map.get_eq_get? m.toMap k h
    rw [get?_toMap] at this
    rw [getD_eq, this]; rfl
  · rename_i h
    rw [mem_toMap] at h
    rw [getD_of_not_mem _ _ _ h]

end NatMap

structure KeyMap (V : Type) where
  m : NatMap (List (Nat × V))
  inv : ∀ i l, m.get? i = some l → l ≠ [] ∧ (l.map Prod.fst).Nodup

namespace KeyMap

variable {V W : Type}

theorem m_injective {a b : KeyMap V} (h : a.m = b.m) : a = b := by
  cases a; cases b; cases h; rfl

instance [DecidableEq V] : DecidableEq (KeyMap V) := fun a b =>
  if h : a.m = b.m then isTrue (m_injective h)
  else isFalse (fun e => h (e ▸ rfl))

instance [Repr V] : Repr (KeyMap V) := ⟨fun a n => reprPrec a.m n⟩

def empty : KeyMap V := ⟨NatMap.empty, by simp⟩

instance : EmptyCollection (KeyMap V) := ⟨empty⟩

instance : Inhabited (KeyMap V) := ⟨empty⟩

def innerGet? (l : List (Nat × V)) (c : Nat) : Option V :=
  match l with
  | [] => none
  | (c', v) :: rest => if c' == c then some v else innerGet? rest c

def innerErase (l : List (Nat × V)) (c : Nat) : List (Nat × V) :=
  match l with
  | [] => []
  | (c', v) :: rest => if c' == c then rest else (c', v) :: innerErase rest c

@[inline] def get? (m : KeyMap V) (k : Nat × Nat) : Option V :=
  match m.m.get? k.1 with
  | some l => innerGet? l k.2
  | none => none

@[inline] def contains (m : KeyMap V) (k : Nat × Nat) : Bool := (m.get? k).isSome

instance : Membership (Nat × Nat) (KeyMap V) := ⟨fun m k => (m.get? k).isSome = true⟩

instance (k : Nat × Nat) (m : KeyMap V) : Decidable (k ∈ m) :=
  decidable_of_iff (m.contains k = true) Iff.rfl

@[inline] def get! [Inhabited V] (m : KeyMap V) (k : Nat × Nat) : V := (m.get? k).get!

theorem innerGet?_eq_lookup (l : List (Nat × V)) (c : Nat) :
    innerGet? l c = l.lookup c := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨c', v⟩
    by_cases h : c' = c
    · subst h; simp [innerGet?, List.lookup]
    · have h1 : (c' == c) = false := by simp [h]
      have h2 : (c == c') = false := by simp [Ne.symm h]
      simp only [innerGet?, List.lookup, h1, h2, ih, Bool.false_eq_true,
        ↓reduceIte]

theorem innerErase_map_sublist (l : List (Nat × V)) (c : Nat) :
    ((innerErase l c).map Prod.fst).Sublist (l.map Prod.fst) := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons e l ih =>
    rcases e with ⟨c', v⟩
    simp only [innerErase]
    split
    · exact List.Sublist.cons _ (List.Sublist.refl _)
    · exact List.Sublist.cons_cons _ ih

theorem innerGet?_innerErase (l : List (Nat × V)) (c c' : Nat)
    (nd : (l.map Prod.fst).Nodup) :
    innerGet? (innerErase l c) c' = if c' = c then none else innerGet? l c' := by
  induction l with
  | nil => simp [innerErase, innerGet?]
  | cons e l ih =>
    rcases e with ⟨c0, v⟩
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [innerErase]
    by_cases h0 : c0 = c
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, innerGet?]
      by_cases h1 : c' = c0
      · subst h1
        simp only [↓reduceIte]
        rw [innerGet?_eq_lookup, List.lookup_eq_none_iff]
        intro p hp
        simp only [bne_iff_ne, ne_eq]
        intro heq
        exact nd.1 (List.mem_map.2 ⟨p, hp, heq.symm⟩)
      · simp [h1, Ne.symm h1]
    · simp only [h0, beq_iff_eq, ↓reduceIte, innerGet?]
      rw [ih nd.2]
      by_cases h1 : c0 = c'
      · subst h1; simp [h0]
      · simp [h1]

theorem innerGet?_mem (l : List (Nat × V)) (c : Nat) (v : V)
    (nd : (l.map Prod.fst).Nodup) :
    innerGet? l c = some v ↔ (c, v) ∈ l := by
  rw [innerGet?_eq_lookup]
  induction l with
  | nil => simp
  | cons e l ih =>
    rcases e with ⟨c0, v0⟩
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [List.lookup, List.mem_cons, Prod.mk.injEq]
    by_cases h : c = c0
    · subst h
      simp only [beq_self_eq_true]
      constructor
      · intro h; cases h; simp
      · rintro (⟨-, rfl⟩ | hm)
        · rfl
        · exact absurd (List.mem_map.2 ⟨_, hm, rfl⟩) nd.1
    · have : (c == c0) = false := by simp [h]
      simp only [this, h, false_and, false_or]
      exact ih nd.2

theorem get?_def (m : KeyMap V) (k : Nat × Nat) :
    m.get? k = (m.m.get? k.1).bind (fun l => innerGet? l k.2) := by
  unfold get?; cases m.m.get? k.1 <;> rfl

@[simp] theorem get?_empty (k : Nat × Nat) : (empty : KeyMap V).get? k = none := by
  simp [get?_def, empty]

@[simp] theorem get?_emptyc (k : Nat × Nat) : (∅ : KeyMap V).get? k = none :=
  get?_empty k

theorem mem_iff_get?_isSome (m : KeyMap V) (k : Nat × Nat) :
    k ∈ m ↔ (m.get? k).isSome := Iff.rfl

theorem mem_iff_contains (m : KeyMap V) (k : Nat × Nat) :
    k ∈ m ↔ m.contains k = true := Iff.rfl

theorem contains_eq_decide (m : KeyMap V) (k : Nat × Nat) :
    m.contains k = decide (k ∈ m) := by
  simp [contains, mem_iff_get?_isSome]

theorem get!_eq [Inhabited V] (m : KeyMap V) (k : Nat × Nat) :
    m.get! k = (m.get? k).get! := rfl

theorem eq_empty_iff (m : KeyMap V) : m = empty ↔ ∀ k, m.get? k = none := by
  constructor
  · rintro rfl k; simp
  · intro h
    apply m_injective
    apply NatMap.ext
    intro i
    simp only [empty, NatMap.get?_empty]
    cases hi : m.m.get? i with
    | none => rfl
    | some l =>
      exfalso
      obtain ⟨hne, -⟩ := m.inv i l hi
      obtain ⟨⟨c, v⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
      have := h (i, c)
      rw [get?_def, hi] at this
      simp [innerGet?] at this

@[inline] def insert (m : KeyMap V) (k : Nat × Nat) (v : V) : KeyMap V :=
  let l := (m.m.get? k.1).getD []
  ⟨m.m.insert k.1 ((k.2, v) :: innerErase l k.2), by
    intro i l' h
    rw [NatMap.get?_insert_eq] at h
    split at h
    · cases h
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      have nd : (l.map Prod.fst).Nodup := by
        cases hl : m.m.get? k.1 with
        | none => simp [l, hl]
        | some l0 => simp only [l, hl, Option.getD_some]; exact (m.inv _ _ hl).2
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, (innerErase_map_sublist l k.2).nodup nd⟩
      intro hm
      obtain ⟨⟨c, v'⟩, hp, hc⟩ := List.mem_map.1 hm
      simp only at hc
      subst hc
      have := (innerGet?_mem _ _ _ ((innerErase_map_sublist l k.2).nodup nd)).2 hp
      rw [innerGet?_innerErase _ _ _ nd] at this
      simp at this
    · exact m.inv i l' h⟩

theorem get?_insert_eq (m : KeyMap V) (k k' : Nat × Nat) (v : V) :
    (m.insert k v).get? k' = if k' = k then some v else m.get? k' := by
  rw [get?_def, get?_def]
  simp only [insert, NatMap.get?_insert_eq]
  by_cases h1 : k'.1 = k.1
  · simp only [h1, ↓reduceIte, Option.bind_some, innerGet?]
    have nd : (((m.m.get? k.1).getD []).map Prod.fst).Nodup := by
      cases hl : m.m.get? k.1 with
      | none => simp
      | some l0 => exact (m.inv _ _ hl).2
    by_cases h2 : k.2 = k'.2
    · have : k' = k := Prod.ext h1 h2.symm
      simp [this]
    · have hne : k' ≠ k := fun e => h2 (by rw [e])
      simp only [show (k.2 == k'.2) = false by simp [h2], hne, ↓reduceIte,
        Bool.false_eq_true]
      rw [innerGet?_innerErase _ _ _ nd, ite_eq_right (Ne.symm h2)]
      cases m.m.get? k.1 <;> simp [innerGet?]
  · have hne : k' ≠ k := fun e => h1 (by rw [e])
    simp [h1, hne]

@[simp] theorem get?_insert (m : KeyMap V) (k : Nat × Nat) (v : V) :
    (m.insert k v).get? k = some v := by
  rw [get?_insert_eq]; simp

@[simp] theorem mem_insert (m : KeyMap V) (k k' : Nat × Nat) (v : V) :
    k' ∈ m.insert k v ↔ k' = k ∨ k' ∈ m := by
  rw [mem_iff_get?_isSome, mem_iff_get?_isSome, get?_insert_eq]
  split <;> simp_all

theorem get?_insert_of_ne (m : KeyMap V) (k k' : Nat × Nat) (v : V) (h : k' ≠ k) :
    (m.insert k v).get? k' = m.get? k' := by
  rw [get?_insert_eq, ite_eq_right h]

@[inline] def erase (m : KeyMap V) (k : Nat × Nat) : KeyMap V :=
  match h : m.m.get? k.1 with
  | none => m
  | some l =>
    match h' : innerErase l k.2 with
    | [] => ⟨m.m.erase k.1, by
        intro i l' hi
        rw [NatMap.get?_erase_eq] at hi
        split at hi
        · cases hi
        · exact m.inv i l' hi⟩
    | e :: rest => ⟨m.m.insert k.1 (e :: rest), by
        intro i l' hi
        rw [NatMap.get?_insert_eq] at hi
        split at hi
        · cases hi
          refine ⟨List.cons_ne_nil _ _, ?_⟩
          rw [← h']
          exact (innerErase_map_sublist l k.2).nodup (m.inv _ _ h).2
        · exact m.inv i l' hi⟩

theorem get?_erase_eq (m : KeyMap V) (k k' : Nat × Nat) :
    (m.erase k).get? k' = if k' = k then none else m.get? k' := by
  unfold erase
  split
  · rename_i h
    split
    · subst_vars; rw [get?_def, h]; rfl
    · rfl
  · rename_i l h
    have nd := (m.inv _ _ h).2
    have key : ∀ l', innerErase l k.2 = l' →
        (if k'.1 = k.1 then (some l').bind (fun l => innerGet? l k'.2)
          else (m.m.get? k'.1).bind (fun l => innerGet? l k'.2)) =
        if k' = k then none else m.get? k' := by
      intro l' hl'
      rw [get?_def]
      by_cases h1 : k'.1 = k.1
      · simp only [h1, ↓reduceIte, Option.bind_some, h]
        rw [← hl', innerGet?_innerErase _ _ _ nd]
        by_cases h2 : k'.2 = k.2
        · simp [show k' = k from Prod.ext h1 h2]
        · simp [h2, show k' ≠ k from fun e => h2 (by rw [e])]
      · simp [h1, show k' ≠ k from fun e => h1 (by rw [e])]
    split
    · rename_i h'
      rw [← key [] h', get?_def]
      simp only [NatMap.get?_erase_eq]
      by_cases h1 : k'.1 = k.1
      · simp [h1, innerGet?]
      · simp [h1]
    · rename_i e rest h'
      rw [← key _ h', get?_def]
      simp only [NatMap.get?_insert_eq]
      split <;> rfl

@[simp] theorem get?_erase (m : KeyMap V) (k : Nat × Nat) :
    (m.erase k).get? k = none := by
  rw [get?_erase_eq]; simp

@[simp] theorem mem_erase (m : KeyMap V) (k k' : Nat × Nat) :
    k' ∈ m.erase k ↔ k' ≠ k ∧ k' ∈ m := by
  rw [mem_iff_get?_isSome, mem_iff_get?_isSome, get?_erase_eq]
  split <;> simp_all

theorem get?_erase_of_ne (m : KeyMap V) (k k' : Nat × Nat) (h : k' ≠ k) :
    (m.erase k).get? k' = m.get? k' := by
  rw [get?_erase_eq, ite_eq_right h]

theorem get?_eq_none_iff (m : KeyMap V) (k : Nat × Nat) :
    m.get? k = none ↔ ¬ k ∈ m := by
  rw [mem_iff_get?_isSome]; cases m.get? k <;> simp

theorem get?_eq_some_get! [Inhabited V] (m : KeyMap V) (k : Nat × Nat)
    (h : k ∈ m) : m.get? k = some (m.get! k) := by
  rw [mem_iff_get?_isSome] at h
  rw [get!_eq]
  cases hk : m.get? k with
  | none => rw [hk] at h; cases h
  | some v => rfl

def innerHas (l : List (Nat × V)) (c : Nat) : Bool :=
  match l with
  | [] => false
  | (c', _) :: rest => c' == c || innerHas rest c

theorem innerHas_eq (l : List (Nat × V)) (c : Nat) :
    innerHas l c = (innerGet? l c).isSome := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨c', v⟩
    simp only [innerHas, innerGet?, ih]
    cases c' == c <;> simp

@[inline] def containsImpl (m : KeyMap V) (k : Nat × Nat) : Bool :=
  match m.m.get? k.1 with
  | some l => innerHas l k.2
  | none => false

@[csimp] theorem contains_eq_impl : @contains = @containsImpl := by
  funext V m k
  unfold contains containsImpl get?
  cases m.m.get? k.1 <;> simp [innerHas_eq]

def innerFrom : List (Nat × V) → Nat → List (Nat × V)
  | [], _ => []
  | l@(e :: rest), c => if e.1 == c then l else innerFrom rest c

theorem innerGet?_eq_from (l : List (Nat × V)) (c : Nat) :
    innerGet? l c = match innerFrom l c with
      | [] => none
      | e :: _ => some e.2 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨c', v⟩
    simp only [innerGet?, innerFrom]
    cases c' == c <;> simp [ih]

@[inline] def getFrom (m : KeyMap V) (k : Nat × Nat) : List (Nat × V) :=
  match m.m.get? k.1 with
  | some l => innerFrom l k.2
  | none => []

theorem get?_eq_from (m : KeyMap V) (k : Nat × Nat) :
    m.get? k = match m.getFrom k with
      | [] => none
      | e :: _ => some e.2 := by
  unfold get? getFrom
  cases m.m.get? k.1 with
  | none => rfl
  | some l => exact innerGet?_eq_from l k.2

@[inline] def eraseArr (a : Array (Option (List (Nat × V)))) (k : Nat × Nat) :
    Array (Option (List (Nat × V))) :=
  if h : k.1 < a.size then
    match NatMap.takeAt a k.1 h with
    | (some l, b) =>
      match innerErase l k.2 with
      | [] => NatMap.trim b
      | e :: rest => b.set! k.1 (some (e :: rest))
    | (none, b) => b
  else a

theorem erase_of_none (m : KeyMap V) (k : Nat × Nat) (h : m.m.get? k.1 = none) :
    m.erase k = m := by
  unfold erase
  split
  · rfl
  · rename_i l hn; rw [h] at hn; cases hn

theorem erase_m_of_some (m : KeyMap V) (k : Nat × Nat) (l : List (Nat × V))
    (h : m.m.get? k.1 = some l) :
    (m.erase k).m = match innerErase l k.2 with
      | [] => m.m.erase k.1
      | e :: rest => m.m.insert k.1 (e :: rest) := by
  unfold erase
  split
  · rename_i hn; rw [h] at hn; cases hn
  · rename_i l' hn
    rw [h] at hn; cases hn
    split
    · rename_i h'; simp only [h']
    · rename_i e rest h'; simp only [h']

theorem eraseArr_eq (m : KeyMap V) (k : Nat × Nat) :
    eraseArr m.m.arr k = (m.erase k).m.arr := by
  unfold eraseArr NatMap.takeAt
  split
  · rename_i hk
    have hg : m.m.get? k.1 = m.m.arr[k.1] := by
      rw [NatMap.get?_eq_join, Array.getElem?_eq_getElem hk]; rfl
    cases hs : m.m.arr[k.1] with
    | none =>
      rw [erase_of_none m k (by rw [hg, hs])]
      dsimp only
      rw [← hs, Array.set_getElem_self]
    | some l =>
      rw [erase_m_of_some m k l (by rw [hg, hs])]
      dsimp only
      cases innerErase l k.2 with
      | nil =>
        simp only [NatMap.erase, hk, ↓reduceIte, Array.set!,
          Array.setIfInBounds, ↓reduceDIte]
      | cons e rest =>
        simp only [NatMap.insert, hk, ↓reduceDIte, Array.set!,
          Array.setIfInBounds_def, Array.size_set, Array.set_set]
  · rename_i hk
    rw [erase_of_none m k (NatMap.get?_eq_none_of_size_le m.m k.1 (by omega))]

@[inline] def eraseImpl (m : KeyMap V) (k : Nat × Nat) : KeyMap V :=
  ⟨⟨eraseArr m.m.arr k, by rw [eraseArr_eq]; exact (m.erase k).m.canon⟩, by
    intro i l h
    rw [NatMap.get?_eq_join] at h
    dsimp only at h
    rw [eraseArr_eq] at h
    exact (m.erase k).inv i l (by rw [NatMap.get?_eq_join]; exact h)⟩

@[csimp] theorem erase_eq_impl : @erase = @eraseImpl := by
  funext V m k
  apply m_injective; apply NatMap.arr_injective
  exact (eraseArr_eq m k).symm

@[inline] def insertArr (a : Array (Option (List (Nat × V)))) (k : Nat × Nat)
    (v : V) : Array (Option (List (Nat × V))) :=
  if h : k.1 < a.size then
    match NatMap.takeAt a k.1 h with
    | (some l, b) => b.set! k.1 (some ((k.2, v) :: innerErase l k.2))
    | (none, b) => b.set! k.1 (some [(k.2, v)])
  else (NatMap.pad a k.1).push (some [(k.2, v)])

theorem insertArr_eq (m : KeyMap V) (k : Nat × Nat) (v : V) :
    insertArr m.m.arr k v = (m.insert k v).m.arr := by
  unfold insertArr NatMap.takeAt insert
  have hs : ∀ (hk : k.1 < m.m.arr.size) x,
      (m.m.arr.set k.1 none hk).set! k.1 x = m.m.arr.set! k.1 x := by
    intro hk x
    simp only [Array.set!, Array.setIfInBounds_def, Array.size_set, hk,
      ↓reduceDIte, Array.set_set]
  split
  · rename_i hk
    have hg : m.m.get? k.1 = m.m.arr[k.1] := by
      rw [NatMap.get?_eq_join, Array.getElem?_eq_getElem hk]; rfl
    simp only [NatMap.insert, hk, ↓reduceDIte, hg]
    cases m.m.arr[k.1] with
    | none => simp only [hs, Option.getD_none, innerErase]
    | some l => simp only [hs, Option.getD_some]
  · rename_i hk
    have hn := NatMap.get?_eq_none_of_size_le m.m k.1 (by omega)
    simp only [NatMap.insert, hk, ↓reduceDIte, hn, Option.getD_none, innerErase]

@[inline] def insertImpl (m : KeyMap V) (k : Nat × Nat) (v : V) : KeyMap V :=
  ⟨⟨insertArr m.m.arr k v, by rw [insertArr_eq]; exact (m.insert k v).m.canon⟩, by
    intro i l h
    rw [NatMap.get?_eq_join] at h
    dsimp only at h
    rw [insertArr_eq] at h
    exact (m.insert k v).inv i l (by rw [NatMap.get?_eq_join]; exact h)⟩

@[csimp] theorem insert_eq_impl : @insert = @insertImpl := by
  funext V m k v
  apply m_injective; apply NatMap.arr_injective
  exact (insertArr_eq m k v).symm

def innerFilter (P : Nat × Nat → Bool) (i : Nat) (l : List (Nat × V)) :
    Option (List (Nat × V)) :=
  let l' := l.filter (fun e => P (i, e.1))
  if l'.isEmpty then none else some l'

theorem innerGet?_filter (P : Nat × Nat → Bool) (i : Nat) (l : List (Nat × V))
    (c : Nat) :
    innerGet? (l.filter (fun e => P (i, e.1))) c =
      if P (i, c) then innerGet? l c else none := by
  induction l with
  | nil => simp [innerGet?]
  | cons e l ih =>
    rcases e with ⟨c0, v⟩
    simp only [List.filter_cons]
    by_cases hp : P (i, c0) = true
    · simp only [hp, ↓reduceIte, innerGet?, ih]
      by_cases hc : c0 = c
      · subst hc; simp [hp]
      · simp [hc]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, ih, innerGet?]
      by_cases hc : c0 = c
      · subst hc; simp [hp]
      · simp [hc]

def filter (m : KeyMap V) (P : Nat × Nat → Bool) : KeyMap V :=
  let a := m.m.arr.mapIdx fun i o => o.bind (innerFilter P i)
  ⟨⟨NatMap.trim a, NatMap.trim_canon a⟩, by
    intro i l h
    rw [NatMap.get?_eq_join] at h
    simp only [NatMap.getElem?_trim_join, a, Array.getElem?_mapIdx] at h
    cases hi : m.m.arr[i]? with
    | none => rw [hi] at h; cases h
    | some o =>
      rw [hi] at h
      cases o with
      | none => cases h
      | some l0 =>
        have hl0 : m.m.get? i = some l0 := by rw [NatMap.get?_eq_join, hi]; rfl
        have nd := (m.inv i l0 hl0).2
        simp only [Option.map_some, Option.join_some, Option.bind_some,
          innerFilter] at h
        split at h
        · cases h
        · rename_i hne
          cases h
          refine ⟨by simpa using hne, ?_⟩
          exact (List.filter_sublist.map Prod.fst).nodup nd⟩

theorem get?_filter (m : KeyMap V) (P : Nat × Nat → Bool) (k : Nat × Nat) :
    (m.filter P).get? k = if P k then m.get? k else none := by
  rw [get?_def, get?_def]
  simp only [filter]
  rw [NatMap.get?_eq_join]
  simp only [NatMap.getElem?_trim_join, Array.getElem?_mapIdx]
  rw [NatMap.get?_eq_join]
  cases m.m.arr[k.1]? with
  | none => split <;> rfl
  | some o =>
    cases o with
    | none => split <;> rfl
    | some l =>
      simp only [Option.map_some, Option.join_some, Option.bind_some,
        innerFilter]
      have := innerGet?_filter P k.1 l k.2
      split
      · rename_i hf
        rw [List.isEmpty_iff.1 hf] at this
        simp only [innerGet?] at this
        split <;> simp_all
      · simp only [Option.bind_some, this]

@[simp] theorem mem_filter (m : KeyMap V) (P : Nat × Nat → Bool) (k : Nat × Nat) :
    k ∈ m.filter P ↔ k ∈ m ∧ P k = true := by
  rw [mem_iff_get?_isSome, mem_iff_get?_isSome, get?_filter]
  split <;> simp_all

def mapValues (m : KeyMap V) (f : Nat × Nat → V → W) : KeyMap W :=
  ⟨⟨m.m.arr.mapIdx fun i o => o.map fun l => l.map fun (c, v) => (c, f (i, c) v),
    by
      have hc := m.m.canon
      rw [Array.back?_eq_getElem?] at hc ⊢
      simp only [Array.size_mapIdx, Array.getElem?_mapIdx]
      intro h
      cases hx : m.m.arr[m.m.arr.size - 1]? with
      | none => rw [hx] at h; cases h
      | some o =>
        rw [hx] at h hc
        cases o with
        | none => exact hc rfl
        | some l => cases h⟩, by
    intro i l h
    rw [NatMap.get?_eq_join] at h
    simp only [Array.getElem?_mapIdx] at h
    cases hi : m.m.arr[i]? with
    | none => rw [hi] at h; cases h
    | some o =>
      rw [hi] at h
      cases o with
      | none => cases h
      | some l0 =>
        have hl0 : m.m.get? i = some l0 := by rw [NatMap.get?_eq_join, hi]; rfl
        obtain ⟨hne, nd⟩ := m.inv i l0 hl0
        simp only [Option.map_some, Option.join_some, Option.some.injEq] at h
        subst h
        refine ⟨by simpa using hne, ?_⟩
        simpa [List.map_map, Function.comp_def] using nd⟩

theorem get?_mapValues (m : KeyMap V) (f : Nat × Nat → V → W) (k : Nat × Nat) :
    (m.mapValues f).get? k = (m.get? k).map (f k) := by
  rw [get?_def, get?_def]
  simp only [mapValues]
  rw [NatMap.get?_eq_join, NatMap.get?_eq_join]
  simp only [Array.getElem?_mapIdx]
  cases m.m.arr[k.1]? with
  | none => rfl
  | some o =>
    cases o with
    | none => rfl
    | some l =>
      simp only [Option.map_some, Option.join_some, Option.bind_some]
      induction l with
      | nil => rfl
      | cons e l ih =>
        rcases e with ⟨c, v⟩
        simp only [List.map_cons, innerGet?]
        by_cases hc : c = k.2
        · subst hc; simp
        · simp [hc, ih]

@[simp] theorem mem_mapValues (m : KeyMap V) (f : Nat × Nat → V → W)
    (k : Nat × Nat) : k ∈ m.mapValues f ↔ k ∈ m := by
  rw [mem_iff_get?_isSome, mem_iff_get?_isSome, get?_mapValues]
  cases m.get? k <;> simp

def toList (m : KeyMap V) : List ((Nat × Nat) × V) :=
  m.m.toList.flatMap fun (i, l) => l.map fun (c, v) => ((i, c), v)

theorem mem_toList (m : KeyMap V) (k : Nat × Nat) (v : V) :
    (k, v) ∈ m.toList ↔ m.get? k = some v := by
  rcases k with ⟨i, c⟩
  simp only [toList, List.mem_flatMap, List.mem_map, Prod.mk.injEq, Prod.exists]
  rw [get?_def]
  constructor
  · rintro ⟨i', l, hl, c', v', hm, ⟨rfl, rfl⟩, rfl⟩
    rw [NatMap.mem_toList] at hl
    simp only [hl, Option.bind_some]
    exact (innerGet?_mem _ _ _ (m.inv _ _ hl).2).2 hm
  · intro h
    cases hl : m.m.get? i with
    | none => rw [hl] at h; cases h
    | some l =>
      rw [hl] at h
      simp only [Option.bind_some] at h
      exact ⟨i, l, (NatMap.mem_toList _ _ _).2 hl, c, v,
        (innerGet?_mem _ _ _ (m.inv _ _ hl).2).1 h, ⟨rfl, rfl⟩, rfl⟩

theorem any_toList (m : KeyMap V) (p : (Nat × Nat) × V → Bool) :
    m.toList.any p = true ↔ ∃ k v, m.get? k = some v ∧ p (k, v) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨k, v⟩, hm, hp⟩
    exact ⟨k, v, (mem_toList m k v).1 hm, hp⟩
  · rintro ⟨k, v, hg, hp⟩
    exact ⟨(k, v), (mem_toList m k v).2 hg, hp⟩

def size (m : KeyMap V) : Nat :=
  m.m.arr.foldl (fun n o => n + (o.map List.length).getD 0) 0

theorem size_eq_zero_iff (m : KeyMap V) : m.size = 0 ↔ m = empty := by
  rw [eq_empty_iff]
  have hfold : ∀ (l : List (Option (List (Nat × V)))) (n : Nat),
      l.foldl (fun n o => n + (o.map List.length).getD 0) n = 0 ↔
        n = 0 ∧ ∀ o ∈ l, ∀ x, o = some x → x = [] := by
    intro l
    induction l with
    | nil => simp
    | cons o l ih =>
      intro n
      simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp]
      cases o with
      | none => simp
      | some x =>
        simp only [Option.map_some, Option.getD_some, Nat.add_eq_zero_iff,
          List.length_eq_zero_iff, Option.some.injEq, forall_eq']
        tauto
  rw [size, ← Array.foldl_toList, hfold]
  simp only [true_and]
  constructor
  · intro h k
    rw [get?_def]
    cases hi : m.m.get? k.1 with
    | none => rfl
    | some l =>
      have hmem : some l ∈ m.m.arr.toList := by
        rw [NatMap.get?_eq_join] at hi
        cases hx : m.m.arr[k.1]? with
        | none => rw [hx] at hi; cases hi
        | some o =>
          rw [hx] at hi
          cases hi
          exact Array.mem_toList_iff.2 (Array.mem_of_getElem? hx)
      have := h _ hmem l rfl
      subst this
      rfl
  · intro h o ho x hx
    subst hx
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem ho
    have hg : m.m.get? i = some x := by
      rw [NatMap.get?_eq_join, ← Array.getElem?_toList,
        List.getElem?_eq_getElem hi, hix]; rfl
    obtain ⟨hne, -⟩ := m.inv i x hg
    exfalso
    obtain ⟨⟨c, v⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    have := h (i, c)
    rw [get?_def, hg] at this
    simp [innerGet?] at this

def toMap (m : KeyMap V) : Dafny.Map (Nat × Nat) V :=
  m.toList.foldl (fun acc e => acc.insert e.1 e.2) Dafny.Map.empty

theorem get?_foldl_insert (l : List ((Nat × Nat) × V))
    (acc : Dafny.Map (Nat × Nat) V) (k : Nat × Nat)
    (hl : ∀ v v', (k, v) ∈ l → (k, v') ∈ l → v = v') :
    (l.foldl (fun acc e => acc.insert e.1 e.2) acc).get? k =
      match l.find? (fun e => e.1 == k) with
      | some e => some e.2
      | none => acc.get? k := by
  induction l generalizing acc with
  | nil => rfl
  | cons e l ih =>
    simp only [List.foldl_cons, List.find?_cons]
    rw [ih _ (fun v v' h h' => hl v v' (List.mem_cons_of_mem _ h)
      (List.mem_cons_of_mem _ h'))]
    by_cases he : e.1 = k
    · simp only [he, beq_self_eq_true]
      cases hf : l.find? (fun e => e.1 == k) with
      | none => simp
      | some e' =>
        have h1 := List.mem_of_find?_eq_some hf
        have h2 := List.find?_some hf
        simp only [beq_iff_eq] at h2
        rcases e with ⟨k0, v0⟩
        rcases e' with ⟨k1, v1⟩
        simp only at he h2
        subst he h2
        simp only [Option.some.injEq]
        exact (hl _ _ (List.mem_cons_self) (List.mem_cons_of_mem _ h1)).symm
    · have : (e.1 == k) = false := by simp [he]
      simp only [this]
      cases l.find? (fun e => e.1 == k) with
      | some e' => rfl
      | none => rw [Dafny.Map.get?_insert_of_ne _ _ _ _ (Ne.symm he)]

@[simp] theorem get?_toMap (m : KeyMap V) (k : Nat × Nat) :
    m.toMap.get? k = m.get? k := by
  rw [toMap, get?_foldl_insert _ _ _ (fun v v' h h' => by
    rw [mem_toList] at h h'; rw [h] at h'; exact Option.some.inj h')]
  cases hf : m.toList.find? (fun e => e.1 == k) with
  | some e =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    rcases e with ⟨k0, v0⟩
    simp only at h2
    subst h2
    exact ((mem_toList _ _ _).1 h1).symm
  | none =>
    simp only [Dafny.Map.empty, Dafny.Map.get?_empty]
    cases hg : m.get? k with
    | none => rfl
    | some v =>
      have := List.find?_eq_none.1 hf (k, v) ((mem_toList _ _ _).2 hg)
      simp at this

@[simp] theorem mem_toMap (m : KeyMap V) (k : Nat × Nat) : k ∈ m.toMap ↔ k ∈ m := by
  rw [Dafny.Map.mem_iff_get?_isSome, get?_toMap, mem_iff_get?_isSome]

@[simp] theorem toMap_empty : (empty : KeyMap V).toMap = Dafny.Map.empty := by
  apply Dafny.Map.ext; intro k; simp [Dafny.Map.empty]

@[simp] theorem toMap_insert (m : KeyMap V) (k : Nat × Nat) (v : V) :
    (m.insert k v).toMap = m.toMap.insert k v := by
  apply Dafny.Map.ext; intro k'; rw [get?_toMap, get?_insert_eq, Dafny.Map.get?_insert_eq, get?_toMap]

@[simp] theorem toMap_erase (m : KeyMap V) (k : Nat × Nat) :
    (m.erase k).toMap = m.toMap.erase k := by
  apply Dafny.Map.ext; intro k'
  rw [get?_toMap, get?_erase_eq]
  split
  · subst_vars; simp
  · rw [Dafny.Map.get?_erase_of_ne _ _ _ (by assumption), get?_toMap]

@[simp] theorem toMap_filter (m : KeyMap V) (P : Nat × Nat → Bool) :
    (m.filter P).toMap = m.toMap.filter P := by
  apply Dafny.Map.ext; intro k; rw [get?_toMap, get?_filter, Dafny.Map.get?_filter, get?_toMap]

@[simp] theorem toMap_mapValues (m : KeyMap V) (f : Nat × Nat → V → W) :
    (m.mapValues f).toMap = m.toMap.mapValues f := by
  apply Dafny.Map.ext; intro k; rw [get?_toMap, get?_mapValues, Dafny.Map.get?_mapValues, get?_toMap]

@[simp] theorem get!_toMap [Inhabited V] (m : KeyMap V) (k : Nat × Nat) :
    m.toMap.get! k = m.get! k := by
  simp [Dafny.Map.get!, get!_eq]

@[simp] theorem contains_toMap (m : KeyMap V) (k : Nat × Nat) :
    m.toMap.contains k = m.contains k := by
  simp [Dafny.Map.contains, contains]

theorem toMap_eq_empty_iff (m : KeyMap V) :
    m.toMap = Dafny.Map.empty ↔ m = empty := by
  rw [eq_empty_iff]
  constructor
  · intro h k; rw [← get?_toMap, h]; simp [Dafny.Map.empty]
  · intro h; apply Dafny.Map.ext; intro k; rw [get?_toMap, h]; simp [Dafny.Map.empty]

theorem size_eq_zero_iff_toMap (m : KeyMap V) :
    m.size = 0 ↔ m.toMap.size = 0 := by
  rw [size_eq_zero_iff, ← toMap_eq_empty_iff]
  constructor
  · intro h; rw [h]; rfl
  · intro h
    apply Dafny.Map.ext; intro k
    simp only [Dafny.Map.empty, Dafny.Map.get?_empty]
    rw [Dafny.Map.get?_eq_none_iff, ← Dafny.Map.mem_keys]
    rw [Dafny.Map.size_eq_card_keys, Finset.card_eq_zero] at h
    rw [h]; simp

@[simp] theorem not_mem_empty (k : Nat × Nat) : ¬ k ∈ (empty : KeyMap V) := by
  simp [mem_iff_get?_isSome]

theorem size_pos_iff_toMap (m : KeyMap V) :
    m.size > 0 ↔ m.toMap.size > 0 := by
  rw [gt_iff_lt, gt_iff_lt, Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, ne_eq,
    ne_eq, size_eq_zero_iff_toMap]

end KeyMap
