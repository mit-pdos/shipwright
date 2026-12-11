import Framework.Runtime
import Framework.NodeRuntime
import Framework.Codec
import Framework.Server.Bytes
import Framework.Server.Util

namespace Server

structure Application (Machine Op Res : Type) where
  init : Machine
  update : Runtime.Members → Machine → (src : Runtime.PublicKey) →
    (cnt : Nat) → Op → Machine × Res
  enc : Op → ByteArray
  dec : ByteArray → Option Op
  encM : Machine → ByteArray
  decM : ByteArray → Option Machine
  encR : Res → ByteArray
  decR : ByteArray → Option Res
  updateAt : Runtime.Members → Machine → (srcRank : Nat) →
    (src : Runtime.PublicKey) → (cnt : Nat) → Op → Machine × Res :=
    fun dir m _ src cnt op => update dir m src cnt op
  updateAt_eq : ∀ dir m r src cnt op,
      updateAt dir m r src cnt op = update dir m src cnt op := by intros; rfl

class MapKey (K : Type) [LT K] : Prop where
  lt_trans : ∀ {a b c : K}, a < b → b < c → a < c
  lt_of_not_lt : ∀ {a b : K}, ¬ a < b → a ≠ b → b < a

instance : MapKey UInt64 where
  lt_trans := UInt64.lt_trans
  lt_of_not_lt := fun h1 h2 => by
    simp only [UInt64.lt_iff_toNat_lt, ne_eq, ← UInt64.toNat_inj] at h1 h2 ⊢
    omega

instance : MapKey Runtime.PublicKey where
  lt_trans := _root_.lt_trans
  lt_of_not_lt := fun h1 h2 => lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)

structure AssocMap (K V : Type) [LT K] where
  arr : Array (K × V) := #[]
  sorted : arr.toList.Pairwise (·.1 < ·.1) := by simp
  small : arr.size < 2 ^ 64 := by simp
  deriving DecidableEq

namespace AssocMap

theorem sorted_set {K V : Type} [LT K] (a : Array (K × V)) (i : Nat)
    (hi : i < a.size) (k : K) (v : V) (hk : a[i].1 = k)
    (h : a.toList.Pairwise (·.1 < ·.1)) :
    (a.set i (k, v) hi).toList.Pairwise (·.1 < ·.1) := by
  have e : (a.set i (k, v) hi).toList.map (·.1) = a.toList.map (·.1) := by
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_map, Array.getElem_toList, Array.getElem_set]
    split <;> simp_all
  rw [← List.pairwise_map (R := (· < ·))] at h ⊢
  rwa [e]

variable {K V : Type} [LT K] [DecidableRel (α := K) (· < ·)] [DecidableEq K]
  [MapKey K]

def entries (m : AssocMap K V) : List (K × V) := m.arr.toList

instance : Inhabited (AssocMap K V) := ⟨{}⟩

def indexOf? (a : Array (K × V)) (k : K) (lo hi : Nat) : Option Nat :=
  if h : lo < hi then
    match a[(lo + hi) / 2]? with
    | none => none
    | some (k', _) =>
      if k < k' then indexOf? a k lo ((lo + hi) / 2)
      else if k' < k then indexOf? a k ((lo + hi) / 2 + 1) hi
      else if k = k' then some ((lo + hi) / 2)
      else none
  else none
termination_by hi - lo
decreasing_by all_goals omega

def get? (m : AssocMap K V) (k : K) : Option V :=
  match indexOf? m.arr k 0 m.arr.size with
  | some i => (m.arr[i]?).map (·.2)
  | none => none

def getD (m : AssocMap K V) (k : K) (d : V) : V := (m.get? k).getD d

def insertEntry (k : K) (v : V) : List (K × V) → List (K × V)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k < k' then (k, v) :: (k', v') :: rest
    else if k = k' then (k, v) :: rest
    else (k', v') :: insertEntry k v rest

omit [MapKey K] in
theorem mem_insertEntry (k : K) (v : V) (l : List (K × V))
    (p : K × V) (h : p ∈ insertEntry k v l) : p = (k, v) ∨ p ∈ l := by
  induction l with
  | nil => simp_all [insertEntry]
  | cons q rest ih =>
    simp only [insertEntry] at h
    split at h
    · simp at h; grind
    · split at h <;> simp at h <;> grind

theorem sorted_insertEntry (k : K) (v : V) (l : List (K × V))
    (h : l.Pairwise (·.1 < ·.1)) : (insertEntry k v l).Pairwise
      (·.1 < ·.1) := by
  induction l with
  | nil => simp [insertEntry]
  | cons q rest ih =>
    rw [List.pairwise_cons] at h
    simp only [insertEntry]
    by_cases h1 : k < q.1
    · simp only [h1, ↓reduceIte]
      refine List.Pairwise.cons ?_ (List.Pairwise.cons h.1 h.2)
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h1
      · exact MapKey.lt_trans h1 (h.1 p hp)
    simp only [h1, ↓reduceIte]
    by_cases h2 : k = q.1
    · simp only [h2, ↓reduceIte]
      exact List.Pairwise.cons (fun p hp => h2 ▸ h.1 p hp) h.2
    simp only [h2, ↓reduceIte]
    refine List.Pairwise.cons ?_ (ih h.2)
    intro p hp
    rcases mem_insertEntry k v rest p hp with rfl | hp
    · exact MapKey.lt_of_not_lt h1 h2
    · exact h.1 p hp

def insert (m : AssocMap K V) (k : K) (v : V) : AssocMap K V :=
  let slow : Unit → AssocMap K V := fun _ =>
    let l := insertEntry k v m.arr.toList
    if h : l.length < 2 ^ 64 then
      ⟨l.toArray, by simpa using sorted_insertEntry k v m.arr.toList m.sorted,
        by simpa using h⟩
    else m
  match indexOf? m.arr k 0 m.arr.size with
  | some i =>
    if hi : i < m.arr.size then
      if hk : m.arr[i].1 = k then
        ⟨m.arr.set i (k, v) hi, sorted_set m.arr i hi k v hk m.sorted,
          by simpa using m.small⟩
      else slow ()
    else slow ()
  | none => slow ()

def toList (m : AssocMap K V) : List (K × V) := m.entries

omit [MapKey K] in
theorem indexOf?_of_key (hirr : ∀ x : K, ¬ x < x)
    (htr : ∀ {a b c : K}, a < b → b < c → a < c)
    (a : Array (K × V)) (k : K) (i : Nat)
    (hs : a.toList.Pairwise (·.1 < ·.1)) (hi : i < a.size) (hk : a[i].1 = k) :
    ∀ n lo hi', hi' - lo ≤ n → lo ≤ i → i < hi' → hi' ≤ a.size →
      indexOf? a k lo hi' = some i := by
  have hlt : ∀ (p q : Nat) (hp : p < a.size) (hq : q < a.size), p < q →
      a[p].1 < a[q].1 := by
    intro p q hp hq hpq
    have := List.pairwise_iff_getElem.1 hs p q (by simpa using hp)
      (by simpa using hq) hpq
    simpa using this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro lo hi' hn hlo hih hhi
    rw [indexOf?]
    have hl : lo < hi' := by omega
    have hm : (lo + hi') / 2 < a.size := by omega
    rw [dite_eq_left hl, Array.getElem?_eq_getElem hm]
    simp only
    by_cases h1 : k < a[(lo + hi') / 2].1
    · rw [ite_eq_left h1]
      have : i < (lo + hi') / 2 := by
        rcases Nat.lt_trichotomy i ((lo + hi') / 2) with h | h | h
        · exact h
        · subst hk; simp only [h] at h1; exact absurd h1 (hirr _)
        · subst hk; exact absurd (htr h1 (hlt _ _ hm hi h)) (hirr _)
      exact ih ((lo + hi') / 2 - lo) (by omega) lo _ le_rfl hlo this (by omega)
    · rw [ite_eq_right h1]
      by_cases h2 : a[(lo + hi') / 2].1 < k
      · rw [ite_eq_left h2]
        have : (lo + hi') / 2 < i := by
          rcases Nat.lt_trichotomy i ((lo + hi') / 2) with h | h | h
          · subst hk; exact absurd (htr (hlt _ _ hi hm h) h2) (hirr _)
          · subst hk; simp only [h] at h2; exact absurd h2 (hirr _)
          · exact h
        exact ih (hi' - ((lo + hi') / 2 + 1)) (by omega) _ hi' le_rfl this hih
          hhi
      · rw [ite_eq_right h2]
        rcases Nat.lt_trichotomy i ((lo + hi') / 2) with h | h | h
        · subst hk; exact absurd (hlt _ _ hi hm h) h1
        · have : k = a[(lo + hi') / 2].1 := by subst hk; simp only [h]
          rw [ite_eq_left this, h]
        · subst hk; exact absurd (hlt _ _ hm hi h) h2

omit [MapKey K] in
theorem indexOf?_at (hirr : ∀ x : K, ¬ x < x)
    (htr : ∀ {a b c : K}, a < b → b < c → a < c)
    (m : AssocMap K V) (k : K) (i : Nat) (hi : i < m.arr.size)
    (hk : m.arr[i].1 = k) : indexOf? m.arr k 0 m.arr.size = some i :=
  indexOf?_of_key hirr htr m.arr k i m.sorted hi hk _ 0 _ le_rfl (Nat.zero_le _)
    hi le_rfl

@[inline] def lookupAt (m : AssocMap K V) (k : K) (i : Nat) (d : V) : V :=
  if h : i < m.arr.size then
    if m.arr[i].1 = k then m.arr[i].2 else m.getD k d
  else m.getD k d

@[inline] def insertAt (m : AssocMap K V) (k : K) (i : Nat) (v : V) :
    AssocMap K V :=
  if hi : i < m.arr.size then
    if hk : m.arr[i].1 = k then
      ⟨m.arr.set i (k, v) hi, sorted_set m.arr i hi k v hk m.sorted,
        by simpa using m.small⟩
    else m.insert k v
  else m.insert k v

omit [MapKey K] in
theorem lookupAt_eq (hirr : ∀ x : K, ¬ x < x)
    (htr : ∀ {a b c : K}, a < b → b < c → a < c)
    (m : AssocMap K V) (k : K) (i : Nat) (d : V) :
    m.lookupAt k i d = m.getD k d := by
  unfold lookupAt
  split
  · rename_i hi
    split
    · rename_i hk
      simp only [getD, get?, indexOf?_at hirr htr m k i hi hk,
        Array.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    · rfl
  · rfl

theorem insertAt_eq (hirr : ∀ x : K, ¬ x < x)
    (htr : ∀ {a b c : K}, a < b → b < c → a < c)
    (m : AssocMap K V) (k : K) (i : Nat) (v : V) :
    m.insertAt k i v = m.insert k v := by
  unfold insertAt
  split
  · rename_i hi
    split
    · rename_i hk
      simp only [insert, indexOf?_at hirr htr m k i hi hk, dite_eq_left hi,
        dite_eq_left hk]
    · rfl
  · rfl

def sortedKeys : List (K × V) → Bool
  | a :: b :: rest => if a.1 < b.1 then sortedKeys (b :: rest) else false
  | _ => true

omit [DecidableEq K] in
theorem pairwise_of_sortedKeys (l : List (K × V))
    (h : sortedKeys l = true) : l.Pairwise (·.1 < ·.1) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    match rest, h, ih with
    | [], _, _ => simp
    | b :: rest, h, ih =>
      simp only [sortedKeys] at h
      split at h
      case isFalse => simp at h
      rename_i hab
      have hr := ih h
      refine List.Pairwise.cons ?_ hr
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hab
      · exact MapKey.lt_trans hab ((List.pairwise_cons.1 hr).1 p hp)

def ofList? (l : List (K × V)) : Option (AssocMap K V) :=
  if h : sortedKeys l = true ∧ l.length < 2 ^ 64 then
    some ⟨l.toArray, by simpa using pairwise_of_sortedKeys l h.1,
      by simpa using h.2⟩
  else none

end AssocMap

def getU64 (data : ByteArray) (off : Nat) : UInt64 :=
    (getBE data off 8).toUInt64

def getU64Impl (data : ByteArray) (off : Nat) : UInt64 := go 0 0
where
  go (i : Nat) (acc : UInt64) : UInt64 :=
    if i < 8 then go (i + 1) (acc * 256 + (data.get! (off + i)).toUInt64)
    else acc
  termination_by 8 - i

theorem getU64Impl_go (data : ByteArray) (off i acc : Nat) :
    (getBEImpl.go data off 8 i acc).toUInt64 =
      getU64Impl.go data off i acc.toUInt64 := by
  induction h : 8 - i generalizing i acc with
  | zero =>
    unfold getBEImpl.go getU64Impl.go; simp [show ¬ i < 8 by omega]
  | succ n ih =>
    unfold getBEImpl.go getU64Impl.go
    simp only [show i < 8 by omega, ite_true]
    rw [ih (i + 1) _ (by omega)]
    congr 1
    simp only [Nat.toUInt64_eq, UInt64.ofNat_add, UInt64.ofNat_mul]
    congr 1
    simp

@[csimp] theorem getU64_eq_impl : @getU64 = @getU64Impl := by
  funext data off
  rw [getU64, getBE_eq_impl, getBEImpl, getU64Impl_go]
  rfl

abbrev Balances := AssocMap Runtime.PublicKey UInt64

inductive Transaction where
  | read
  | pay (dest : Runtime.PublicKey) (amt : UInt64)
  deriving DecidableEq, Repr

inductive Receipt where
  | status (amt : UInt64)
  | processed (ok : Bool)
  deriving DecidableEq, Repr

instance : ToString Receipt where
  toString
    | .status amt => s!"Status({amt})"
    | .processed ok => s!"Processed({ok})"

def lookup (bal : Balances) (k : Runtime.PublicKey) : UInt64 := bal.getD k 0

def executePayment (_dir : Runtime.Members) (bal : Balances)
    (src : Runtime.PublicKey) (_cnt : Nat) : Transaction → Balances × Receipt
  | .read => (bal, .status (lookup bal src))
  | .pay dest amt =>
    let sbal := lookup bal src
    if amt > sbal then (bal, .processed false)
    else
      let bal1 := bal.insert src (sbal - amt)
      let bal1 := bal1.insert dest (lookup bal1 dest + amt)
      (bal1, .processed true)

def indexKey? (a : Array (Runtime.PublicKey × UInt64)) (k : Runtime.PublicKey)
    (lo hi : Nat) : Option Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    match a[mid]? with
    | none => none
    | some (k', _) =>
      match Runtime.PublicKey.cmp k k' with
      | .lt => indexKey? a k lo mid
      | .gt => indexKey? a k (mid + 1) hi
      | .eq => some mid
  else none
termination_by hi - lo
decreasing_by all_goals omega

def executePaymentAt (_dir : Runtime.Members) (bal : Balances) (srcRank : Nat)
    (src : Runtime.PublicKey) (_cnt : Nat) : Transaction → Balances × Receipt
  | .read => (bal, .status (bal.lookupAt src srcRank 0))
  | .pay dest amt =>
    let sbal := bal.lookupAt src srcRank 0
    if amt > sbal then (bal, .processed false)
    else
      let bal1 := bal.insertAt src srcRank (sbal - amt)
      let j := (indexKey? bal1.arr dest 0 bal1.arr.size).getD bal1.arr.size
      let bal1 := bal1.insertAt dest j (bal1.lookupAt dest j 0 + amt)
      (bal1, .processed true)

theorem executePaymentAt_eq (dir : Runtime.Members) (bal : Balances)
    (r : Nat) (src : Runtime.PublicKey) (cnt : Nat) (op : Transaction) :
    executePaymentAt dir bal r src cnt op = executePayment dir bal src cnt op := by
  have hirr : ∀ x : Runtime.PublicKey, ¬ x < x := fun x => lt_irrefl x
  have htr : ∀ {a b c : Runtime.PublicKey}, a < b → b < c → a < c :=
    fun h1 h2 => lt_trans h1 h2
  cases op
  · simp only [executePaymentAt, executePayment, lookup,
      AssocMap.lookupAt_eq hirr htr]
  · simp only [executePaymentAt, executePayment, lookup,
      AssocMap.lookupAt_eq hirr htr, AssocMap.insertAt_eq hirr htr]
    rfl

def cmpPos (a b : ByteArray) (i : Nat) : Nat :=
  if h : i < a.size then
    if h' : i < b.size then
      if a[i] < b[i] then 4 * i
      else if b[i] < a[i] then 4 * i + 2
      else cmpPos a b (i + 1)
    else 4 * i + 2
  else if i < b.size then 4 * i else 4 * i + 1
termination_by a.size - i

def indexKeyL (a : Array (Runtime.PublicKey × UInt64)) (k : ByteArray)
    (lo hi llo lhi : Nat) : Option Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if hm : mid < a.size then
      let r := cmpPos k a[mid].1.bytes (min llo lhi)
      let c := r % 4
      if c == 0 then indexKeyL a k lo mid llo (r / 4)
      else if c == 2 then indexKeyL a k (mid + 1) hi (r / 4) lhi
      else some mid
    else none
  else none
termination_by hi - lo
decreasing_by all_goals omega

def executePaymentAtL (_dir : Runtime.Members) (bal : Balances) (srcRank : Nat)
    (src : Runtime.PublicKey) (_cnt : Nat) : Transaction → Balances × Receipt
  | .read => (bal, .status (bal.lookupAt src srcRank 0))
  | .pay dest amt =>
    let sbal := bal.lookupAt src srcRank 0
    if amt > sbal then (bal, .processed false)
    else
      let bal1 := bal.insertAt src srcRank (sbal - amt)
      let j := (indexKeyL bal1.arr dest.bytes 0 bal1.arr.size 0 0).getD
        bal1.arr.size
      let bal1 := bal1.insertAt dest j (bal1.lookupAt dest j 0 + amt)
      (bal1, .processed true)

theorem executePaymentAtL_eq (dir : Runtime.Members) (bal : Balances)
    (r : Nat) (src : Runtime.PublicKey) (cnt : Nat) (op : Transaction) :
    executePaymentAtL dir bal r src cnt op =
      executePayment dir bal src cnt op := by
  have hirr : ∀ x : Runtime.PublicKey, ¬ x < x := fun x => lt_irrefl x
  have htr : ∀ {a b c : Runtime.PublicKey}, a < b → b < c → a < c :=
    fun h1 h2 => lt_trans h1 h2
  cases op
  · simp only [executePaymentAtL, executePayment, lookup,
      AssocMap.lookupAt_eq hirr htr]
  · simp only [executePaymentAtL, executePayment, lookup,
      AssocMap.lookupAt_eq hirr htr, AssocMap.insertAt_eq hirr htr]
    rfl

@[csimp] theorem executePaymentAt_eq_L :
    @executePaymentAt = @executePaymentAtL := by
  funext dir bal r src cnt op
  rw [executePaymentAt_eq, executePaymentAtL_eq]

def encodeTransaction : Transaction → ByteArray
  | .read => ByteArray.mk #[0]
  | .pay dest amt => putU64 (ByteArray.mk #[1]) amt.toNat ++ dest.bytes

def decodeTransaction (data : ByteArray) : Option Transaction :=
  if data.size == 1 && data.get! 0 == 0 then some .read
  else if data.size ≥ 9 && data.get! 0 == 1 then
    some (.pay ⟨data.extract 9 data.size⟩ (getU64 data 1))
  else none

def putKey (buf : ByteArray) (k : Runtime.PublicKey) : ByteArray :=
  buf ++ StreamCodec.encodeNat k.bytes.size ++ k.bytes

def getKey? (data : ByteArray) : Option (Runtime.PublicKey × ByteArray) :=
  let (n, rest) := StreamCodec.decodeNat data
  if n ≤ rest.size then some (⟨rest.extract 0 n⟩, rest.extract n rest.size)
  else none

def encodeBalances (bal : Balances) : ByteArray :=
  bal.toList.foldl (fun buf (k, a) => putKey (putU64 buf a.toNat) k)
    (putU64 .empty bal.toList.length)

def getBalEntries (acc : List (Runtime.PublicKey × UInt64)) :
    Nat → ByteArray → Option (List (Runtime.PublicKey × UInt64))
  | 0, data => if data.size = 0 then some acc.reverse else none
  | n + 1, data =>
    if data.size < 8 then none
    else
      match getKey? (data.extract 8 data.size) with
      | none => none
      | some (k, rest) => getBalEntries ((k, getU64 data 0) :: acc) n rest

def decodeBalances (data : ByteArray) : Option Balances :=
  if data.size < 8 then none
  else
    match getBalEntries [] (getBE data 0 8) (data.extract 8 data.size) with
    | some l => AssocMap.ofList? l
    | none => none

def encodeReceipt : Receipt → ByteArray
  | .status amt => putU64 (ByteArray.mk #[0]) amt.toNat
  | .processed true => ByteArray.mk #[1, 1]
  | .processed false => ByteArray.mk #[1, 0]

def decodeReceipt (data : ByteArray) : Option Receipt :=
  if data.size == 9 && data.get! 0 == 0 then some (.status (getU64 data 1))
  else if data.size == 2 && data.get! 0 == 1 && data.get! 1 ≤ 1 then
    some (.processed (data.get! 1 == 1))
  else none

def paymentsApplication (init : Balances) :
    Application Balances Transaction Receipt where
  init := init
  update := executePayment
  updateAt := executePaymentAt
  updateAt_eq := executePaymentAt_eq
  enc := encodeTransaction
  dec := decodeTransaction
  encM := encodeBalances
  decM := decodeBalances
  encR := encodeReceipt
  decR := decodeReceipt

def generateBalances (g : StdGen) (keys : List Runtime.PublicKey)
    (maxamt : Nat) : Balances × StdGen :=
  keys.foldl (fun (bal, g) k =>
    let (a, g) := intn g maxamt
    (bal.insert k a.toUInt64, g)) ({}, g)

def generatePayment (g : StdGen) (maxamt : Nat)
    (payees : Array Runtime.PublicKey) :
    (Runtime.PublicKey × UInt64) × StdGen :=
  let (i, g) := intn g payees.size
  let (amt, g) := intn g maxamt
  ((payees[i]!, amt.toUInt64), g)

def showBalances (bal : Balances) : String :=
  "map[" ++ " ".intercalate (bal.toList.map fun (k, v) =>
    s!"{showKey k}:{v}") ++ "]"

structure Blob where
  bytes : ByteArray := .empty
  small : bytes.size < 2 ^ 64 := by simp
  deriving DecidableEq

def Blob.ofBytes? (b : ByteArray) : Option Blob :=
  if h : b.size < 2 ^ 64 then some ⟨b, h⟩ else none

structure KVEntry where
  cnt : UInt64 := 0
  val : Blob := {}
  deriving DecidableEq

abbrev KVStore := AssocMap UInt64 KVEntry

inductive KVOp where
  | read (key : UInt64)
  | write (val : Blob)
  deriving DecidableEq

inductive KVResult where
  | read (ok : Bool) (entry : KVEntry)
  | write (ok : Bool) (cnt : UInt64)
  deriving DecidableEq

def executeKV (dir : Runtime.Members) (store : KVStore)
    (src : Runtime.PublicKey) (cnt : Nat) : KVOp → KVStore × KVResult
  | .read key =>
    match store.get? key with
    | some cur => (store, .read true cur)
    | none => (store, .read false {})
  | .write val =>
    match dir.rank? src with
    | none => (store, .write false 0)
    | some rank =>
      let rank := rank.toUInt64
      let cnt := cnt.toUInt64
      match store.get? rank with
      | some cur =>
        if cnt ≤ cur.cnt then (store, .write false cur.cnt)
        else (store.insert rank { cnt, val }, .write true cnt)
      | none => (store.insert rank { cnt, val }, .write true cnt)

def encodeKVOp : KVOp → ByteArray
  | .read key => putU64 (ByteArray.mk #[0]) key.toNat
  | .write val => ByteArray.mk #[1] ++ val.bytes

def decodeKVOp (data : ByteArray) : Option KVOp :=
  if data.size == 9 && data.get! 0 == 0 then some (.read (getU64 data 1))
  else if data.size ≥ 1 && data.get! 0 == 1 then
    (Blob.ofBytes? (data.extract 1 data.size)).map .write
  else none

def putEntry (buf : ByteArray) (e : KVEntry) : ByteArray :=
  putBytes (putU64 buf e.cnt.toNat) e.val.bytes

def getEntryAt (data : ByteArray) (off : Nat) : Option (KVEntry × Nat) :=
  if data.size < off + 16 then none
  else
    let n := getBE data (off + 8) 8
    if data.size - (off + 16) < n then none
    else (Blob.ofBytes? (data.extract (off + 16) (off + 16 + n))).map
      fun val => ({ cnt := getU64 data off, val }, off + 16 + n)

def encodeKVStore (store : KVStore) : ByteArray :=
  store.toList.foldl (fun buf (k, e) => putEntry (putU64 buf k.toNat) e)
    (putU64 .empty store.toList.length)

def getKVEntries (data : ByteArray) (acc : List (UInt64 × KVEntry)) :
    Nat → Nat → Option (List (UInt64 × KVEntry) × Nat)
  | 0, off => some (acc.reverse, off)
  | n + 1, off =>
    if data.size < off + 8 then none
    else
      match getEntryAt data (off + 8) with
      | none => none
      | some (e, off') => getKVEntries data ((getU64 data off, e) :: acc) n off'

def decodeKVStore (data : ByteArray) : Option KVStore :=
  if data.size < 8 then none
  else
    let n := getBE data 0 8
    if n > (data.size - 8) / 8 then none
    else
      match getKVEntries data [] n 8 with
      | some (l, off) => if off != data.size then none else AssocMap.ofList? l
      | none => none

def encodeKVResult : KVResult → ByteArray
  | .read ok e => putEntry (ByteArray.mk #[if ok then 1 else 0]) e
  | .write ok cnt => putU64 (ByteArray.mk #[if ok then 3 else 2]) cnt.toNat

def decodeKVResult (data : ByteArray) : Option KVResult :=
  if data.size ≥ 1 && data.get! 0 ≤ 1 then
    match getEntryAt data 1 with
    | some (e, off) =>
        if off != data.size then none else some (.read (data.get! 0 == 1) e)
    | none => none
  else if data.size == 9 && (data.get! 0 == 2 || data.get! 0 == 3) then
    some (.write (data.get! 0 == 3) (getU64 data 1))
  else none

def kvApplication : Application KVStore KVOp KVResult where
  init := {}
  update := executeKV
  enc := encodeKVOp
  dec := decodeKVOp
  encM := encodeKVStore
  decM := decodeKVStore
  encR := encodeKVResult
  decR := decodeKVResult

def nullReply (repSize : Nat) : Blob :=
  (Blob.ofBytes? (zeroBytes repSize)).getD {}

def nullApplication (repSize : Nat) : Application Unit Blob Blob :=
  let reply := nullReply repSize
  { init := ()
    update := fun _ m _ _ _ => (m, reply)
    enc := (·.bytes)
    dec := Blob.ofBytes?
    encM := fun _ => .empty
    decM := fun b => if b.size == 0 then some () else none
    encR := (·.bytes)
    decR := Blob.ofBytes? }

end Server
