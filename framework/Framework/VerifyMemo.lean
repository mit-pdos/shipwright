import Framework.NoPanic
import Std.Data.HashMap

namespace VerifyMemo

open Std

def memoGeneration : Nat := 8192

structure Memo (K V : Type) [BEq K] [Hashable K] where
  young : HashMap K V := {}
  old : HashMap K V := {}

def Memo.insert {K V} [BEq K] [Hashable K] (m : Memo K V) (k : K) (v : V) :
    Memo K V :=
  match m with
  | ⟨young, old⟩ =>
    if young.size ≥ memoGeneration then ⟨({} : HashMap K V).insert k v, young⟩
    else ⟨young.insert k v, old⟩

def Memo.get? {K V} [BEq K] [Hashable K] (m : Memo K V) (k : K) :
    Option V × Memo K V :=
  match m.young[k]? with
  | some v => (some v, m)
  | none =>
    match m.old[k]? with
    | some v =>
      match m with
      | ⟨young, old⟩ => (some v, Memo.insert ⟨young, old.erase k⟩ k v)
    | none => (none, m)

@[inline] def fnvStep (h : UInt64) (x : UInt8) : UInt64 :=
  (h ^^^ x.toUInt64) * 1099511628211

def fnvOffset : UInt64 := 14695981039346656037

def hashBytes (b : ByteArray) : UInt64 := b.foldl fnvStep fnvOffset

structure Key where
  id : Nat
  sig : UInt64
  deriving BEq, Hashable

abbrev Check := Nat → ByteArray → ByteArray → Bool

structure Entry (V : Type) (val : V → Bool) (f : Check) where
  signer : Nat
  msg : ByteArray
  sig : ByteArray
  res : V
  sound : val res = f signer msg sig

theorem bytes_eq_of_beq {a b : ByteArray} (h : (a == b) = true) : a = b :=
  ByteArray.ext (eq_of_beq (α := Array UInt8) h)

namespace Entry

variable {V : Type} {val : V → Bool} {f : Check}

@[inline] def key (e : Entry V val f) : Key := ⟨e.signer, hashBytes e.sig⟩

@[inline] def answer? (e : Entry V val f) (signer : Nat) (msg sig : ByteArray) :
    Option V :=
  if e.signer == signer && e.sig == sig && e.msg == msg then some e.res
  else none

theorem answer?_eq {e : Entry V val f} {signer : Nat} {msg sig : ByteArray}
    {v : V} (h : e.answer? signer msg sig = some v) :
    e.signer = signer ∧ e.msg = msg ∧ e.sig = sig ∧ v = e.res := by
  unfold answer? at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hs, hg⟩, hm⟩ := hc
    exact ⟨hs, bytes_eq_of_beq hm, bytes_eq_of_beq hg, (Option.some.inj h).symm⟩
  · cases h

theorem answer?_sound {e : Entry V val f} {signer : Nat} {msg sig : ByteArray}
    {v : V} (h : e.answer? signer msg sig = some v) :
    val v = f signer msg sig := by
  obtain ⟨hs, hm, hg, hv⟩ := answer?_eq h
  subst hs hm hg hv
  exact e.sound

end Entry

structure Cache (V : Type) (val : V → Bool) (f : Check) where
  memo : Memo Key (Entry V val f) := {}

namespace Cache

variable {V : Type} {val : V → Bool} {f : Check}

instance : Inhabited (Cache V val f) := ⟨{}⟩

@[inline] def lookup (c : Cache V val f) (signer : Nat) (msg sig : ByteArray) :
    Option V × Cache V val f :=
  match c.memo.get? ⟨signer, hashBytes sig⟩ with
  | (some e, m) => (e.answer? signer msg sig, ⟨m⟩)
  | (none, m) => (none, ⟨m⟩)

@[inline] def insert (c : Cache V val f) (e : Entry V val f) : Cache V val f :=
  ⟨c.memo.insert e.key e⟩

theorem lookup_sound (c : Cache V val f) {signer : Nat} {msg sig : ByteArray}
    {v : V} (h : (c.lookup signer msg sig).1 = some v) :
    val v = f signer msg sig := by
  unfold lookup at h
  split at h
  · exact Entry.answer?_sound h
  · cases h

theorem entries_sound (c : Cache V val f) (k : Key) (e : Entry V val f)
    (_ : c.memo.young[k]? = some e ∨ c.memo.old[k]? = some e) :
    val e.res = f e.signer e.msg e.sig :=
  e.sound

end Cache

end VerifyMemo
