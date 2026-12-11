import Framework.Runtime
import Mathlib.Data.Multiset.Sort

namespace Runtime

structure Members where
  keys : Finset PublicKey

structure Directory extends Members where
  addr : {k // k ∈ keys} ↪ Address

instance : Coe Directory Members := ⟨Directory.toMembers⟩

namespace Members

def size (d : Members) : Nat :=
  d.keys.card

def ranked (d : Members) : List PublicKey :=
  d.keys.sort (· ≤ ·)

def sortedKeys : List PublicKey → Bool
  | a :: b :: rest => decide (a ≤ b) && sortedKeys (b :: rest)
  | _ => true

theorem pairwise_of_sortedKeys :
    ∀ {l : List PublicKey}, sortedKeys l = true → l.Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [sortedKeys, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_sortedKeys h.2
    refine List.Pairwise.cons (fun y hy => ?_) ih
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact le_trans h.1 (List.rel_of_pairwise_cons ih hy)

def sortKeysList (l : List PublicKey) : List PublicKey :=
  if sortedKeys l then l else l.mergeSort fun a b => decide (a ≤ b)

theorem sortKeysList_eq (l : List PublicKey) :
    sortKeysList l = l.mergeSort fun a b => decide (a ≤ b) := by
  unfold sortKeysList
  split
  · rename_i h
    exact (List.mergeSort_eq_self (· ≤ ·) (pairwise_of_sortedKeys h)).symm
  · rfl

def sortKeys (s : Multiset PublicKey) : List PublicKey :=
  Quot.liftOn s sortKeysList fun l l' h => by
    rw [sortKeysList_eq, sortKeysList_eq, ← Multiset.coe_sort,
      ← Multiset.coe_sort, Multiset.coe_eq_coe.mpr h]

theorem sortKeys_eq (s : Multiset PublicKey) : sortKeys s = s.sort (· ≤ ·) := by
  induction s using Quot.ind with
  | mk l => exact (sortKeysList_eq l).trans (Multiset.coe_sort l _).symm

def rankedImpl (d : Members) : List PublicKey :=
  sortKeys d.keys.val

@[csimp] theorem ranked_eq : @ranked = @rankedImpl := by
  funext d
  exact (sortKeys_eq d.keys.val).symm

def rank? (d : Members) (pk : PublicKey) : Option Nat :=
  d.ranked.idxOf? pk

def key? (d : Members) (i : Nat) : Option PublicKey :=
  d.ranked[i]?

def empty : Members :=
  ⟨∅⟩

instance : Inhabited Members := ⟨empty⟩

@[simp] theorem length_ranked (d : Members) : d.ranked.length = d.size :=
  Finset.length_sort _

theorem ranked_nodup (d : Members) : d.ranked.Nodup :=
  Finset.sort_nodup _ _

@[simp] theorem mem_ranked {d : Members} {pk : PublicKey} :
    pk ∈ d.ranked ↔ pk ∈ d.keys :=
  Finset.mem_sort _

theorem rank?_getElem (d : Members) (i : Nat) (h : i < d.ranked.length) :
    d.rank? d.ranked[i] = some i := by
  unfold rank?
  rw [List.idxOf?_eq_some_iff]
  exact ⟨h, rfl, fun j hj he => by
    have := (d.ranked_nodup.getElem_inj_iff).mp he
    omega⟩

theorem rank?_key? {d : Members} {i : Nat} {pk : PublicKey}
    (h : d.key? i = some pk) : d.rank? pk = some i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact d.rank?_getElem i hi

theorem key?_rank? {d : Members} {pk : PublicKey} {i : Nat}
    (h : d.rank? pk = some i) : d.key? i = some pk := by
  obtain ⟨hi, he, -⟩ := List.idxOf?_eq_some_iff.mp h
  exact he ▸ List.getElem?_eq_getElem hi

end Members

namespace Directory

def address? (d : Directory) (pk : PublicKey) : Option Address :=
  if h : pk ∈ d.keys then some (d.addr ⟨pk, h⟩) else none

def keyOfAddress? (d : Directory) (addr : Address) : Option PublicKey :=
  d.ranked.find? fun k => d.address? k == some addr

def empty : Directory :=
  { keys := ∅, addr := ⟨fun k => absurd k.2 (Finset.notMem_empty k.1),
    fun k => absurd k.2 (Finset.notMem_empty k.1)⟩ }

instance : Inhabited Directory := ⟨empty⟩

@[simp] theorem address?_of_mem {d : Directory} {pk : PublicKey}
    (h : pk ∈ d.keys) : d.address? pk = some (d.addr ⟨pk, h⟩) := by
  simp [address?, h]

@[simp] theorem address?_of_notMem {d : Directory} {pk : PublicKey}
    (h : pk ∉ d.keys) : d.address? pk = none := by
  simp [address?, h]

theorem mem_of_address?_eq_some {d : Directory} {pk : PublicKey} {a : Address}
    (h : d.address? pk = some a) : pk ∈ d.keys := by
  by_contra hn
  simp [hn] at h

theorem address?_inj {d : Directory} {pk pk' : PublicKey} {a : Address}
    (h : d.address? pk = some a) (h' : d.address? pk' = some a) : pk = pk' := by
  have hm := mem_of_address?_eq_some h
  have hm' := mem_of_address?_eq_some h'
  rw [address?_of_mem hm] at h
  rw [address?_of_mem hm'] at h'
  have := d.addr.injective (Option.some_injective _ (h.trans h'.symm))
  exact congrArg Subtype.val this

theorem keyOfAddress?_address? {d : Directory} {pk : PublicKey} {a : Address}
    (h : d.address? pk = some a) : d.keyOfAddress? a = some pk := by
  unfold keyOfAddress?
  match hf : d.ranked.find? (fun k => d.address? k == some a) with
  | none =>
    exact absurd (by simpa using h)
      (List.find?_eq_none.mp hf pk (Members.mem_ranked.mpr (mem_of_address?_eq_some h)))
  | some k =>
    have hk : d.address? k = some a := by simpa using List.find?_some hf
    exact congrArg some (address?_inj hk h)

theorem ext {a b : Directory} (hk : a.keys = b.keys)
    (ha : ∀ pk, a.address? pk = b.address? pk) : a = b := by
  obtain ⟨⟨ka⟩, fa⟩ := a
  obtain ⟨⟨kb⟩, fb⟩ := b
  simp only at hk
  subst hk
  congr 1
  apply Function.Embedding.ext
  intro ⟨pk, h⟩
  have := ha pk
  simpa [address?, h] using this

end Directory

end Runtime
