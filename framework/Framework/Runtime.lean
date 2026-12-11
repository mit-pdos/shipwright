import Framework.Std.Type
import Framework.Dafny.Bytes
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Logic.Embedding.Basic
import Mathlib.Order.Basic

namespace Runtime

abbrev Time := Nat

structure PublicKey where
  bytes : ByteArray
  deriving DecidableEq, Hashable, Repr, Inhabited

namespace PublicKey

def toNats (k : PublicKey) : List Nat :=
  k.bytes.data.toList.map UInt8.toNat

theorem toNats_injective : Function.Injective toNats := by
  intro a b h
  have hl :=
    List.map_injective_iff.mpr (fun x y hxy => UInt8.toNat_inj.mp hxy) h
  exact congrArg PublicKey.mk (ByteArray.ext_toList hl)

instance : LinearOrder PublicKey :=
  { LinearOrder.lift' toNats toNats_injective with
    toDecidableEq := inferInstance
    compare_eq_compareOfLessAndEq := fun a b =>
      ((LinearOrder.lift' toNats toNats_injective).compare_eq_compareOfLessAndEq
        a b).trans (by congr) }

def cmpNats : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x < y then .lt else if y < x then .gt else cmpNats xs ys

theorem cmpNats_lt_iff : ∀ l m : List Nat, cmpNats l m = .lt ↔ l < m
  | [], [] => by simp [cmpNats]
  | [], _ :: _ => by simp [cmpNats, List.nil_lt_cons]
  | _ :: _, [] => by simp [cmpNats, List.not_lt_nil]
  | x :: xs, y :: ys => by
    rw [List.cons_lt_cons_iff, cmpNats]
    by_cases h : x < y
    · simp [h]
    · by_cases h' : y < x
      · simp [h, h']; omega
      · obtain rfl : x = y := by omega
        simp [cmpNats_lt_iff xs ys]

theorem cmpNats_eq_iff : ∀ l m : List Nat, cmpNats l m = .eq ↔ l = m
  | [], [] => by simp [cmpNats]
  | [], _ :: _ => by simp [cmpNats]
  | _ :: _, [] => by simp [cmpNats]
  | x :: xs, y :: ys => by
    rw [cmpNats]
    by_cases h : x < y
    · simp [h]; omega
    · by_cases h' : y < x
      · simp [h, h']; omega
      · obtain rfl : x = y := by omega
        simp [cmpNats_eq_iff xs ys]

def cmpBytesFrom (a b : ByteArray) (i : Nat) : Ordering :=
  if h : i < a.size then
    if h' : i < b.size then
      if a[i] < b[i] then .lt
      else if b[i] < a[i] then .gt
      else cmpBytesFrom a b (i + 1)
    else .gt
  else if i < b.size then .lt else .eq
termination_by a.size - i

theorem drop_map_toNat (a : ByteArray) (i : Nat) :
    (a.data.toList.map UInt8.toNat).drop i =
      if h : i < a.size then
        a[i].toNat :: (a.data.toList.map UInt8.toNat).drop (i + 1)
      else [] := by
  split
  · rename_i h
    rw [List.drop_eq_getElem_cons (by simpa using h)]
    simp [ByteArray.getElem_eq_getElem_data]
  · rename_i h
    exact List.drop_eq_nil_of_le (by simp; simpa using h)

theorem cmpBytesFrom_eq (a b : ByteArray) (i : Nat) :
    cmpBytesFrom a b i = cmpNats ((a.data.toList.map UInt8.toNat).drop i)
      ((b.data.toList.map UInt8.toNat).drop i) := by
  rw [cmpBytesFrom, drop_map_toNat a i, drop_map_toNat b i]
  by_cases ha : i < a.size
  · by_cases hb : i < b.size
    · simp only [ha, hb, dite_true, cmpNats, UInt8.lt_iff_toNat_lt]
      rw [← cmpBytesFrom_eq a b (i + 1)]
    · simp only [ha, hb, dite_true, dite_false, cmpNats]
  · by_cases hb : i < b.size
    · simp [ha, hb, cmpNats]
    · simp [ha, hb, cmpNats]
termination_by a.size - i

def cmp (a b : PublicKey) : Ordering :=
  cmpBytesFrom a.bytes b.bytes 0

theorem cmp_eq (a b : PublicKey) : cmp a b = cmpNats a.toNats b.toNats := by
  simp [cmp, cmpBytesFrom_eq, toNats]

theorem cmp_lt_iff (a b : PublicKey) :
    cmp a b = .lt ↔ a.toNats < b.toNats := by
  rw [cmp_eq, cmpNats_lt_iff]

theorem cmp_eq_iff (a b : PublicKey) : cmp a b = .eq ↔ a = b := by
  rw [cmp_eq, cmpNats_eq_iff]; exact toNats_injective.eq_iff

@[instance_reducible] def fastLinearOrder : LinearOrder PublicKey :=
  have hlt : ∀ a b : PublicKey, cmp a b = .lt ↔ a < b := cmp_lt_iff
  have hle : ∀ a b : PublicKey, cmp b a ≠ .lt ↔ a ≤ b := fun a b =>
    (not_congr (hlt b a)).trans not_lt
  letI dlt : DecidableRel (α := PublicKey) (· < ·) := fun a b =>
    decidable_of_iff _ (hlt a b)
  letI dle : DecidableRel (α := PublicKey) (· ≤ ·) := fun a b =>
    decidable_of_iff _ (hle a b)
  { le := (· ≤ ·), lt := (· < ·), le_refl := le_refl, le_trans := fun _ _ _ =>
      le_trans, lt_iff_le_not_ge := fun _ _ => lt_iff_le_not_ge,
    le_antisymm := fun _ _ => le_antisymm, le_total := le_total
    toDecidableEq := inferInstance
    toDecidableLE := dle
    toDecidableLT := dlt
    min := fun a b => if a ≤ b then a else b
    max := fun a b => if a ≤ b then b else a
    min_def := fun _ _ => rfl
    max_def := fun _ _ => rfl
    compare := cmp
    compare_eq_compareOfLessAndEq := fun a b => by
      unfold compareOfLessAndEq
      by_cases h1 : cmp a b = .lt
      · simp only [(hlt a b).mp h1, ite_true]; exact h1
      · simp only [mt (hlt a b).mpr h1, ite_false]
        by_cases h2 : a = b
        · simp only [h2, ite_true]; exact (cmp_eq_iff b b).mpr rfl
        · simp only [h2, ite_false]
          cases h : cmp a b
          · exact absurd h h1
          · exact absurd ((cmp_eq_iff a b).mp h) h2
          · rfl }

@[csimp] theorem instLinearOrder_eq : @instLinearOrder = @fastLinearOrder :=
  LinearOrder.ext fun _ _ => Iff.rfl

theorem lt_iff_toNats (a b : PublicKey) : a < b ↔ a.toNats < b.toNats :=
  Iff.rfl

theorem le_iff_toNats (a b : PublicKey) : a ≤ b ↔ a.toNats ≤ b.toNats :=
  Iff.rfl

end PublicKey

abbrev Address := String

abbrev Message := ByteArray

abbrev Signature := ByteArray

abbrev Initializer (Parameters Node : Type) := Parameters → Node

inductive Event where
  | interrupt
  | timeout (time : Time)
  | message (msg : Message) (sigs : List Signature)
  deriving DecidableEq, Repr, Inhabited

structure Future where
  force : Unit → Bool
  tag : Bool := true
  tag_eq : tag = true := by rfl

@[ext] theorem Future.ext {f g : Future} (h : f.force = g.force) : f = g := by
  cases f with
  | mk ff ft fe =>
    cases g with
    | mk gf gt ge =>
      subst fe ge
      simp only at h
      subst h
      rfl

@[inline] def Future.of (f : Unit → Bool) : Future := { force := f }

instance : CoeFun Future (fun _ => Unit → Bool) := ⟨Future.force⟩

instance : Inhabited Future := ⟨{ force := fun _ => false }⟩

instance : Coe (Unit → Bool) Future := ⟨fun f => { force := f }⟩

@[simp] theorem Future.force_of (f : Unit → Bool) (u : Unit) :
    (Future.of f).force u = f u := rfl

theorem Future.force_ite (c : Prop) [Decidable c] (f g : Future) (u : Unit) :
    (if c then f else g).force u = if c then f.force u else g.force u := by
  split <;> rfl

theorem Future.of_force (f : Future) : Future.of f.force = f :=
  Future.ext rfl

def Future.const (b : Bool) : Future := Future.of fun _ => b

@[simp] theorem Future.force_const (b : Bool) (u : Unit) :
    (Future.const b).force u = b := rfl

@[noinline] def Future.map (g : Bool → Bool) (f : Future) : Future :=
  Future.of fun u => g (f.force u)

@[simp] theorem Future.force_map (g : Bool → Bool) (f : Future) (u : Unit) :
    (Future.map g f).force u = g (f.force u) := rfl

@[noinline] def Future.and (f g : Future) : Future :=
  Future.of fun u => f.force u && g.force u

@[simp] theorem Future.force_and (f g : Future) (u : Unit) :
    (Future.and f g).force u = (f.force u && g.force u) := rfl

abbrev Signer (LazySignature : Type) :=
  Message → LazySignature

abbrev Verifier :=
  PublicKey → Message → Signature → Future

abbrev Transmitter (Environment LazySignature : Type) :=
  Environment → Address → Message → List LazySignature → Environment

abbrev Hasher := Message → Message

structure Procedures (Environment LazySignature : Type) where
  sign : Signer LazySignature
  verify : Verifier
  hash : Hasher
  transmit : Transmitter Environment LazySignature
  clock : Unit → Time

structure Input (Environment Context LazySignature : Type) where
  sys : Procedures Environment LazySignature
  env : Environment
  ctx : Context
  evt : Event

abbrev Handler (Node Environment Context LazySignature : Type) :=
  Node → Input Environment Context LazySignature → Node × Environment

structure Program (Parameters Node Environment Context LazySignature : Type)
    where
  init : Initializer Parameters Node
  handle : Handler Node Environment Context LazySignature

structure QueryProcedures (LazySignature : Type) where
  sign : Signer LazySignature
  verify : Verifier
  hash : Hasher

structure QueryInput (LazySignature : Type) where
  sys : QueryProcedures LazySignature
  evt : Event

abbrev QueryHandler (Node LazySignature Query : Type) :=
  Node → QueryInput LazySignature → Query

end Runtime
