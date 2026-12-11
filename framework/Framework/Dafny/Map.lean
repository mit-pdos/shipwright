import Framework.NoPanic
import Mathlib.Data.Finmap
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image

namespace Dafny

def Map (K V : Type) : Type := Finmap (fun _ : K => V)

namespace Map

variable {K V W : Type} [DecidableEq K]

instance : EmptyCollection (Map K V) := ⟨(∅ : Finmap (fun _ : K => V))⟩

instance : Membership K (Map K V) :=
  ⟨fun m k => @Membership.mem K (Finmap (fun _ : K => V)) _ m k⟩

instance [DecidableEq V] : DecidableEq (Map K V) :=
  inferInstanceAs (DecidableEq (Finmap (fun _ : K => V)))

instance : Inhabited (Map K V) := ⟨∅⟩

def empty : Map K V := ∅

def get? (m : Map K V) (k : K) : Option V := Finmap.lookup k m

def contains (m : Map K V) (k : K) : Bool := (m.get? k).isSome

instance (m : Map K V) (k : K) : Decidable (k ∈ m) :=
  decidable_of_iff ((Finmap.lookup (β := fun _ : K => V) k m).isSome)
    Finmap.lookup_isSome

theorem mem_iff_get?_isSome (m : Map K V) (k : K) : k ∈ m ↔ (m.get? k).isSome :=
  (Finmap.lookup_isSome (β := fun _ : K => V)).symm

theorem mem_iff_contains (m : Map K V) (k : K) : k ∈ m ↔
    m.contains k = true := by
  simp [contains, mem_iff_get?_isSome]

def decMemImpl (m : Map K V) (k : K) : Decidable (k ∈ m) :=
  decidable_of_iff (m.contains k = true) (mem_iff_contains m k).symm

@[csimp] theorem instDecidableMem_eq_impl :
    @instDecidableMem = @decMemImpl := by
  funext K V _ m k
  exact Subsingleton.elim _ _

def get (m : Map K V) (k : K) (h : k ∈ m) : V :=
  (m.get? k).get ((mem_iff_get?_isSome m k).1 h)

def get! [Inhabited V] (m : Map K V) (k : K) : V := (m.get? k).get!

def getD (m : Map K V) (k : K) (d : V) : V := (m.get? k).getD d

def insert (m : Map K V) (k : K) (v : V) : Map K V := Finmap.insert k v m

def erase (m : Map K V) (k : K) : Map K V := Finmap.erase k m

def keys (m : Map K V) : Finset K := Finmap.keys m

def size (m : Map K V) : Nat := (Finmap.keys m).card

def sizeImpl (m : Map K V) : Nat := Multiset.card (Finmap.entries m)

@[csimp] theorem size_eq_impl : @size = @sizeImpl := by
  funext K V m
  simp [size, sizeImpl, Finmap.keys, Multiset.keys]

noncomputable def ofFinset (s : Finset K) (f : K → V) : Map K V :=
  ⟨s.val.map (fun k => (⟨k, f k⟩ : Σ _ : K, V)), Multiset.nodup_keys.1 (by
    simpa [Multiset.keys, Multiset.map_map, Function.comp_def] using s.nodup)⟩

def mapValues (m : Map K V) (f : K → V → W) : Map K W :=
  ⟨m.entries.map (Sigma.map id f), Multiset.nodup_keys.1 (by
    simpa [Multiset.keys, Multiset.map_map, Function.comp_def, Sigma.map] using
      Multiset.nodup_keys.2 m.nodupKeys)⟩

@[simp] theorem get?_empty (k : K) : (∅ : Map K V).get? k = none := by
  simp [get?]; rfl

@[simp] theorem not_mem_empty (k : K) : ¬ k ∈ (∅ : Map K V) := by
  simp [mem_iff_get?_isSome]

@[simp] theorem get?_insert (m : Map K V) (k : K) (v : V) :
    (m.insert k v).get? k = some v :=
  Finmap.lookup_insert (β := fun _ : K => V) _

theorem get?_insert_of_ne (m : Map K V) (k k' : K) (v : V) (h : k' ≠ k) :
    (m.insert k v).get? k' = m.get? k' :=
  Finmap.lookup_insert_of_ne (β := fun _ : K => V) _ h

theorem get?_insert_eq (m : Map K V) (k k' : K) (v : V) :
    (m.insert k v).get? k' = if k' = k then some v else m.get? k' := by
  split
  · subst_vars; simp
  · rw [get?_insert_of_ne _ _ _ _ (by assumption)]

@[simp] theorem get?_erase (m : Map K V) (k : K) : (m.erase k).get? k = none :=
  Finmap.lookup_erase (β := fun _ : K => V) _ _

theorem get?_erase_of_ne (m : Map K V) (k k' : K) (h : k' ≠ k) :
    (m.erase k).get? k' = m.get? k' :=
  Finmap.lookup_erase_ne (β := fun _ : K => V) h

@[simp] theorem mem_insert (m : Map K V) (k k' : K) (v : V) :
    k' ∈ m.insert k v ↔ k' = k ∨ k' ∈ m := by
  show k' ∈ (Finmap.insert k v m) ↔ k' = k ∨ k' ∈ (m : Finmap _)
  exact Finmap.mem_insert

@[simp] theorem mem_erase (m : Map K V) (k k' : K) :
    k' ∈ m.erase k ↔ k' ≠ k ∧ k' ∈ m := by
  show k' ∈ (Finmap.erase k m) ↔ k' ≠ k ∧ k' ∈ (m : Finmap _)
  exact Finmap.mem_erase

omit [DecidableEq K] in
@[simp] theorem mem_keys (m : Map K V) (k : K) : k ∈ m.keys ↔ k ∈ m := by
  show k ∈ Finmap.keys m ↔ k ∈ (m : Finmap _)
  exact Finmap.mem_keys

@[ext] theorem ext {m₁ m₂ : Map K V} (h : ∀ k, m₁.get? k = m₂.get? k) :
    m₁ = m₂ :=
  Finmap.ext_lookup h

theorem get_eq_get? (m : Map K V) (k : K) (h : k ∈ m) :
    m.get? k = some (m.get k h) := by
  simp [get]

theorem get?_eq_none_iff (m : Map K V) (k : K) : m.get? k = none ↔ ¬ k ∈ m := by
  show Finmap.lookup k m = none ↔ ¬ k ∈ (m : Finmap _)
  exact Finmap.lookup_eq_none

theorem get?_mapValues (m : Map K V) (f : K → V → W) (k : K) :
    (m.mapValues f).get? k = (m.get? k).map (f k) := by
  rcases m with ⟨⟨l⟩, nd⟩
  exact List.dlookup_map₂ (l := l) k

@[simp] theorem mem_mapValues (m : Map K V) (f : K → V → W) (k : K) :
    k ∈ m.mapValues f ↔ k ∈ m := by
  rw [mem_iff_get?_isSome, mem_iff_get?_isSome, get?_mapValues]
  cases m.get? k <;> simp

theorem get?_ofFinset (s : Finset K) (f : K → V) (k : K) :
    (ofFinset s f).get? k = if k ∈ s then some (f k) else none := by
  rcases s with ⟨⟨l⟩, nd⟩
  show List.dlookup k (l.map (fun k => (⟨k, f k⟩ : Σ _ : K, V))) =
      if k ∈ l then some (f k) else none
  clear nd
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : k = a
    · subst h; simp
    · simp [List.dlookup_cons_ne _ (⟨a, f a⟩ : Σ _ : K, V) h, ih, h]

@[simp] theorem mem_ofFinset (s : Finset K) (f : K → V) (k : K) :
    k ∈ ofFinset s f ↔ k ∈ s := by
  rw [mem_iff_get?_isSome, get?_ofFinset]; split <;> simp_all

omit [DecidableEq K] in
theorem size_eq_card_keys (m : Map K V) : m.size = m.keys.card := rfl

theorem keys_insert (m : Map K V) (k : K) (v : V) :
    (m.insert k v).keys = Insert.insert k m.keys := by
  ext x; simp

theorem keys_erase (m : Map K V) (k : K) :
    (m.erase k).keys = m.keys.erase k := by
  ext x; simp

theorem size_insert_of_not_mem (m : Map K V) (k : K) (v : V) (h : ¬ k ∈ m) :
    (m.insert k v).size = m.size + 1 := by
  show (m.insert k v).keys.card = m.keys.card + 1
  rw [keys_insert, Finset.card_insert_of_notMem]
  simpa using h

instance {K V : Type} : Repr (Map K V) :=
  ⟨fun m _ => Std.Format.text s!"<map of size {m.size}>"⟩

def filter (m : Map K V) (P : K → Bool) : Map K V :=
  ⟨m.entries.filter (fun e => P e.1 = true), by
    rcases m with ⟨⟨l⟩, nd⟩
    exact List.NodupKeys.sublist List.filter_sublist nd⟩

theorem get?_filter (m : Map K V) (P : K → Bool) (k : K) :
    (m.filter P).get? k = if P k then m.get? k else none := by
  rcases m with ⟨⟨l⟩, nd⟩
  show List.dlookup k (l.filter (fun e => decide (P e.1 = true))) =
    if P k then List.dlookup k l else none
  clear nd
  induction l with
  | nil => split <;> simp
  | cons a l ih =>
    rcases a with ⟨a, b⟩
    simp only [Bool.decide_eq_true] at ih ⊢
    by_cases h : k = a
    · subst h
      by_cases hp : P k <;> (simp [hp, List.dlookup_cons_eq]; try simp_all)
    · have hne : ∀ l' : List ((_ : K) × V), List.dlookup k (⟨a, b⟩ :: l') =
          List.dlookup k l' := fun l' => List.dlookup_cons_ne l' ⟨a, b⟩ h
      by_cases hp : P a <;> simp [hp, hne, ih]

@[simp] theorem mem_filter (m : Map K V) (P : K → Bool) (k : K) :
    k ∈ m.filter P ↔ k ∈ m ∧ P k = true := by
  rw [mem_iff_get?_isSome, mem_iff_get?_isSome, get?_filter]
  split <;> simp_all

def values [DecidableEq V] (m : Map K V) : Finset V :=
  (m.entries.map Sigma.snd).toFinset

theorem mem_values [DecidableEq V] (m : Map K V) (v : V) :
    v ∈ m.values ↔ ∃ k, m.get? k = some v := by
  rcases m with ⟨⟨l⟩, nd⟩
  show v ∈ (Multiset.map Sigma.snd (l : Multiset ((_ : K) × V))).toFinset ↔
    ∃ k, List.dlookup k l = some v
  simp only [Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_coe]
  constructor
  · rintro ⟨⟨k, w⟩, hm, rfl⟩
    exact ⟨k, (List.mem_dlookup_iff nd).2 hm⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨k, v⟩, (List.mem_dlookup_iff nd).1 hk, rfl⟩

def ofFn (n : Nat) (f : Nat → V) : Map Nat V :=
  (List.range n).foldl (fun m i => m.insert i (f i)) empty

theorem get?_ofFn (n : Nat) (f : Nat → V) (k : Nat) :
    (ofFn n f).get? k = if k < n then some (f k) else none := by
  induction n with
  | zero => simp [ofFn, empty]
  | succ n ih =>
    unfold ofFn at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      get?_insert_eq, ih]
    by_cases hk : k = n
    · subst hk; simp
    · simp only [hk, ite_false]
      by_cases hlt : k < n
      · simp [hlt, show k < n + 1 by omega]
      · simp [hlt, show ¬ k < n + 1 by omega]

@[simp] theorem mem_ofFn (n : Nat) (f : Nat → V) (k : Nat) :
    k ∈ ofFn n f ↔ k < n := by
  rw [mem_iff_get?_isSome, get?_ofFn]
  split <;> simp_all

end Map
end Dafny
