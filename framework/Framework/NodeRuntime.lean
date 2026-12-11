import Framework.Progop.ProgramQuery
import Framework.Rank
import Framework.Directory

open Runtime (NodeID Time Message Signature Future Event Signer Directory
  PublicKey Address)

namespace NodeRuntime

abbrev Verifier :=
  NodeID → Message → Signature → Future

abbrev Transmitter (Environment LazySignature : Type) :=
  Environment → NodeID → Message → List LazySignature → Environment

structure Procedures (Environment LazySignature : Type) where
  sign : Signer LazySignature
  verify : Verifier
  hash : Runtime.Hasher
  transmit : Transmitter Environment LazySignature
  clock : Unit → Time

structure Input (Environment Context LazySignature : Type) where
  sys : Procedures Environment LazySignature
  env : Environment
  ctx : Context
  evt : Event

structure Cryptography (LazySig : Type) where
  sign : Signer LazySig
  verify : Verifier
  hash : Runtime.Hasher

structure QueryInput (LazySignature : Type) where
  sys : Cryptography LazySignature
  evt : Event

end NodeRuntime

namespace Runtime.PublicKey

def toHex (k : PublicKey) : String :=
  k.bytes.foldl (init := "") fun s x =>
    let d := "0123456789abcdef".toList
    s.push (d[x.toNat / 16]!) |>.push (d[x.toNat % 16]!)

end Runtime.PublicKey

namespace Runtime.Directory

structure Indexed where
  dir : Directory
  entries : Array (PublicKey × Address)
  keys_ok : entries.toList.map Prod.fst = dir.ranked
  addr_ok : ∀ e ∈ entries.toList, dir.address? e.1 = some e.2

namespace Indexed

def size (d : Indexed) : Nat :=
  d.entries.size

theorem length_ranked (d : Indexed) : d.dir.ranked.length = d.entries.size := by
  rw [← d.keys_ok, List.length_map, Array.length_toList]

theorem size_eq (d : Indexed) : d.size = d.dir.size := by
  rw [size, ← d.length_ranked, Members.length_ranked]

def key! (d : Indexed) (i : NodeID) : PublicKey :=
  (d.entries[i]!).1

def address! (d : Indexed) (i : NodeID) : Address :=
  (d.entries[i]!).2

def binSearch (es : Array (PublicKey × Address)) (pk : PublicKey) (lo hi : Nat) :
    Option NodeID :=
  if lo < hi then
    let mid := (lo + hi) / 2
    match PublicKey.cmp es[mid]!.1 pk with
    | .lt => binSearch es pk (mid + 1) hi
    | .gt => binSearch es pk lo mid
    | .eq => some mid
  else none
termination_by hi - lo

def idOfKeyBin (d : Indexed) (pk : PublicKey) : Option NodeID :=
  binSearch d.entries pk 0 d.entries.size

def idOfKey? (d : Indexed) (pk : PublicKey) : Option NodeID :=
  d.entries.findIdx? (·.1 == pk)

def idOfAddress? (d : Indexed) (addr : Address) : Option NodeID :=
  d.entries.findIdx? (·.2 == addr)

theorem getElem_ranked (d : Indexed) (i : Nat) (h : i < d.entries.size) :
    d.dir.ranked[i]'(d.length_ranked ▸ h) = (d.entries[i]'h).1 := by
  rw [List.getElem_of_eq d.keys_ok.symm, List.getElem_map, Array.getElem_toList]

theorem entries_lt (d : Indexed) {i j : Nat} (hi : i < d.entries.size)
    (hj : j < d.entries.size) (hij : i < j) :
    (d.entries[i]'hi).1 < (d.entries[j]'hj).1 := by
  have hs : d.dir.ranked.Pairwise (· < ·) := by
    have hle : d.dir.ranked.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    exact (hle.and d.dir.ranked_nodup).imp fun h => lt_of_le_of_ne h.1 h.2
  rw [← d.getElem_ranked i hi, ← d.getElem_ranked j hj]
  exact List.pairwise_iff_getElem.mp hs i j _ _ hij

theorem binSearch_eq (d : Indexed) (pk : PublicKey) :
    ∀ (lo hi : Nat), hi ≤ d.entries.size →
      (∀ j (h : j < d.entries.size), j < lo → (d.entries[j]'h).1 < pk) →
      (∀ j (h : j < d.entries.size), hi ≤ j → pk < (d.entries[j]'h).1) →
      binSearch d.entries pk lo hi = d.entries.findIdx? (·.1 == pk) := by
  intro lo hi
  induction lo, hi using binSearch.induct (es := d.entries) (pk := pk) with
  | case1 lo hi hlt mid hc ih =>
    intro hs hlo hhi
    rw [binSearch]
    simp only [hlt, ↓reduceIte]
    rw [hc]
    have hm : mid < d.entries.size := by omega
    rw [getElem!_pos d.entries mid hm, PublicKey.cmp_lt_iff,
      ← PublicKey.lt_iff_toNats] at hc
    refine ih hs (fun j h hj => ?_) hhi
    rcases Nat.lt_or_ge j mid with hj' | hj'
    · exact (entries_lt d h hm hj').trans hc
    · rcases Nat.lt_or_ge j lo with hj'' | hj''
      · exact hlo j h hj''
      · have : j = mid := by omega
        subst this; exact hc
  | case2 lo hi hlt mid hc ih =>
    intro hs hlo hhi
    rw [binSearch]
    simp only [hlt, ↓reduceIte]
    rw [hc]
    have hm : mid < d.entries.size := by omega
    rw [getElem!_pos d.entries mid hm] at hc
    have hgt : pk < (d.entries[mid]'hm).1 := by
      rcases lt_trichotomy (d.entries[mid]'hm).1 pk with h | h | h
      · rw [PublicKey.lt_iff_toNats, ← PublicKey.cmp_lt_iff] at h
        rw [h] at hc; cases hc
      · rw [← PublicKey.cmp_eq_iff] at h
        rw [h] at hc; cases hc
      · exact h
    refine ih (by omega) hlo (fun j h hj => ?_)
    rcases Nat.lt_or_ge mid j with hj' | hj'
    · exact hgt.trans (entries_lt d hm h hj')
    · have : j = mid := by omega
      subst this; exact hgt
  | case3 lo hi hlt mid hc =>
    intro hs hlo hhi
    rw [binSearch]
    simp only [hlt, ↓reduceIte]
    rw [hc]
    have hm : mid < d.entries.size := by omega
    rw [getElem!_pos d.entries mid hm, PublicKey.cmp_eq_iff] at hc
    symm
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨hm, by simpa using hc, fun j hj => ?_⟩
    have := entries_lt d (by omega) hm hj
    rw [hc] at this
    simpa using this.ne
  | case4 lo hi hlt =>
    intro hs hlo hhi
    rw [binSearch]
    simp only [hlt, ↓reduceIte]
    symm
    rw [Array.findIdx?_eq_none_iff]
    intro e he
    obtain ⟨j, h, rfl⟩ := Array.mem_iff_getElem.mp he
    rcases Nat.lt_or_ge j lo with hj | hj
    · simpa using (hlo j h hj).ne
    · simpa using (hhi j h (by omega)).ne'

theorem idOfKeyBin_eq (d : Indexed) (pk : PublicKey) :
    idOfKeyBin d pk = idOfKey? d pk :=
  binSearch_eq d pk 0 _ (Nat.le_refl _) (fun _ _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h h' => absurd h (Nat.not_lt.mpr h'))

@[csimp] theorem idOfKey?_eq_bin : @idOfKey? = @idOfKeyBin := by
  funext d pk; exact (idOfKeyBin_eq d pk).symm

theorem eq_of_fst_eq (d : Indexed) {i j : Nat} (hi : i < d.entries.size)
    (hj : j < d.entries.size) (h : (d.entries[i]'hi).1 = (d.entries[j]'hj).1) :
    i = j := by
  rw [← d.getElem_ranked i hi, ← d.getElem_ranked j hj] at h
  exact d.dir.ranked_nodup.getElem_inj_iff.mp h

theorem idOfKey?_getElem (d : Indexed) (i : Nat) (h : i < d.entries.size) :
    d.idOfKey? (d.entries[i]'h).1 = some i := by
  unfold idOfKey?
  rw [Array.findIdx?_eq_some_iff_getElem]
  refine ⟨h, by simp, fun j hj he => ?_⟩
  simp only [beq_iff_eq] at he
  have := d.eq_of_fst_eq (by omega) h he
  omega

theorem rank?_fst (d : Indexed) (i : Nat) (h : i < d.entries.size) :
    d.dir.rank? (d.entries[i]'h).1 = some i := by
  rw [← d.getElem_ranked i h]
  exact d.dir.rank?_getElem i _

theorem keyOfAddress?_snd (d : Indexed) (i : Nat) (h : i < d.entries.size) :
    d.dir.keyOfAddress? (d.entries[i]'h).2 = some (d.entries[i]'h).1 :=
  Directory.keyOfAddress?_address? (d.addr_ok _ (Array.getElem_mem_toList h))

theorem rank?_keyOfAddress?_snd (d : Indexed) (i : Nat)
    (h : i < d.entries.size) :
    (d.dir.keyOfAddress? (d.entries[i]'h).2).bind d.dir.rank? = some i := by
  rw [d.keyOfAddress?_snd i h, Option.bind_some, d.rank?_fst i h]

theorem ext_entries {a b : Indexed} (h : a.entries = b.entries) : a = b := by
  obtain ⟨da, ea, ka, aa⟩ := a
  obtain ⟨db, eb, kb, ab⟩ := b
  simp only at h
  subst h
  have hr : da.ranked = db.ranked := ka.symm.trans kb
  have hk : da.keys = db.keys :=
    calc da.keys = da.ranked.toFinset := (Finset.sort_toFinset _ _).symm
      _ = db.ranked.toFinset := by rw [hr]
      _ = db.keys := Finset.sort_toFinset _ _
  have hd : da = db := by
    refine Directory.ext hk fun pk => ?_
    by_cases hm : pk ∈ da.keys
    · obtain ⟨e, he, rfl⟩ :=
        List.mem_map.mp (ka ▸ Members.mem_ranked.mpr hm)
      rw [aa e he, ab e he]
    · rw [Directory.address?_of_notMem hm,
        Directory.address?_of_notMem (hk ▸ hm)]
  subst hd
  rfl

theorem ext_dir {a b : Indexed} (h : a.dir = b.dir) : a = b := by
  have hk : a.entries.toList.map Prod.fst = b.entries.toList.map Prod.fst :=
    a.keys_ok.trans (h ▸ b.keys_ok.symm)
  have hl : a.entries.toList.length = b.entries.toList.length := by
    simpa using congrArg List.length hk
  refine ext_entries
    (Array.toList_inj.mp (List.ext_getElem hl fun i ha hb => ?_))
  have h1 : (a.entries.toList[i]).1 = (b.entries.toList[i]).1 := by
    have := List.getElem_of_eq hk (by simpa using ha)
    simpa using this
  have h2 := a.addr_ok _ (List.getElem_mem ha)
  have h3 := b.addr_ok _ (List.getElem_mem hb)
  rw [h, h1, h3] at h2
  exact Prod.ext h1 (Option.some.inj h2).symm

def entriesEq (a b : Array (PublicKey × Address)) : Bool :=
  withPtrEq a b (fun _ => decide (a = b)) (fun h => by simp [h])

theorem entriesEq_iff (a b : Array (PublicKey × Address)) :
    entriesEq a b = true ↔ a = b := by
  simp [entriesEq, withPtrEq]

instance : DecidableEq Indexed := fun a b =>
  if h : entriesEq a.entries b.entries = true then
    isTrue (ext_entries ((entriesEq_iff _ _).mp h))
  else
    isFalse (fun e => h ((entriesEq_iff _ _).mpr (e ▸ rfl)))

def empty : Indexed :=
  ⟨Directory.empty, #[], by simp [Members.ranked, Directory.empty], by simp⟩

instance : Inhabited Indexed := ⟨empty⟩

instance : Repr Indexed where
  reprPrec d n := reprPrec (d.entries.map fun e => (e.1.toHex, e.2)) n

@[inline] def verifier (d : Indexed) (v : Runtime.Verifier) :
    NodeRuntime.Verifier :=
  fun i msg sig =>
    if h : i < d.entries.size then v (d.entries[i]'h).1 msg sig
    else { force := fun () => false }

@[inline] def transmitter {E L : Type} (d : Indexed)
    (t : Runtime.Transmitter E L) : NodeRuntime.Transmitter E L :=
  fun env i msg sigs =>
    if h : i < d.entries.size then t env (d.entries[i]'h).2 msg sigs else env

theorem find?_fst_ne_none (s : Array (PublicKey × Address))
    (k : {k // k ∈ (s.toList.map Prod.fst).toFinset}) :
    s.toList.find? (·.1 == k.1) ≠ none := fun h => by
  obtain ⟨e, he, hk⟩ := List.mem_map.mp (List.mem_toFinset.mp k.2)
  exact List.find?_eq_none.mp h e he (by simp [hk])

def lookup (s : Array (PublicKey × Address))
    (k : {k // k ∈ (s.toList.map Prod.fst).toFinset}) : Address :=
  match h : s.toList.find? (·.1 == k.1) with
  | some e => e.2
  | none => absurd h (find?_fst_ne_none s k)

theorem lookup_spec (s : Array (PublicKey × Address))
    (k : {k // k ∈ (s.toList.map Prod.fst).toFinset}) :
    ∃ e ∈ s.toList, e.1 = k.1 ∧ lookup s k = e.2 := by
  unfold lookup
  split
  · rename_i e h
    exact ⟨e, List.mem_of_find?_eq_some h,
      by simpa using List.find?_some h, rfl⟩
  · rename_i h
    exact absurd h (find?_fst_ne_none s k)

theorem lookup_injective (s : Array (PublicKey × Address))
    (hn : (s.toList.map Prod.snd).Nodup) : Function.Injective (lookup s) := by
  intro k k' h
  obtain ⟨e, he, hk, hl⟩ := lookup_spec s k
  obtain ⟨e', he', hk', hl'⟩ := lookup_spec s k'
  have := List.inj_on_of_nodup_map hn he he' (hl ▸ hl' ▸ h)
  exact Subtype.ext (hk ▸ hk' ▸ congrArg Prod.fst this)

theorem lookup_of_mem (s : Array (PublicKey × Address))
    (hs : (s.toList.map Prod.fst).Nodup) {e : PublicKey × Address}
    (he : e ∈ s.toList) (hm : e.1 ∈ (s.toList.map Prod.fst).toFinset) :
    lookup s ⟨e.1, hm⟩ = e.2 := by
  obtain ⟨e', he', hk, hl⟩ := lookup_spec s ⟨e.1, hm⟩
  rw [hl, List.inj_on_of_nodup_map hs he' he hk]

def ofSorted (s : Array (PublicKey × Address))
    (hs : (s.toList.map Prod.fst).Pairwise (· < ·))
    (hn : (s.toList.map Prod.snd).Nodup) : Indexed where
  dir := { keys := (s.toList.map Prod.fst).toFinset,
           addr := ⟨lookup s, lookup_injective s hn⟩ }
  entries := s
  keys_ok := ((List.toFinset_sort _ hs.nodup).mpr (hs.imp le_of_lt)).symm
  addr_ok := fun e he => by
    have hm : e.1 ∈ (s.toList.map Prod.fst).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
    rw [Directory.address?_of_mem hm]
    exact congrArg some (lookup_of_mem s hs.nodup he hm)

def ofEntries? (entries : Array (PublicKey × Address)) : Option Indexed :=
  let sorted := entries.qsort (fun a b => a.1 < b.1)
  if h : (sorted.toList.map Prod.fst).Pairwise (· < ·) ∧
      (sorted.toList.map Prod.snd).Nodup then
    some (ofSorted sorted h.1 h.2)
  else
    none

end Indexed

end Runtime.Directory

namespace Runtime.Procedures

open Runtime.Directory (Indexed)

@[inline] def atNodes {E L : Type} (d : Indexed)
    (sys : Runtime.Procedures E L) : NodeRuntime.Procedures E L :=
  { sign := sys.sign, verify := d.verifier sys.verify, hash := sys.hash,
    transmit := d.transmitter sys.transmit, clock := sys.clock }

@[simp] theorem atNodes_sign {E L : Type} (d : Indexed)
    (sys : Runtime.Procedures E L) : (sys.atNodes d).sign = sys.sign := rfl

@[simp] theorem atNodes_verify {E L : Type} (d : Indexed)
    (sys : Runtime.Procedures E L) :
    (sys.atNodes d).verify = d.verifier sys.verify := rfl

@[simp] theorem atNodes_hash {E L : Type} (d : Indexed)
    (sys : Runtime.Procedures E L) : (sys.atNodes d).hash = sys.hash := rfl

@[simp] theorem atNodes_transmit {E L : Type} (d : Indexed)
    (sys : Runtime.Procedures E L) :
    (sys.atNodes d).transmit = d.transmitter sys.transmit := rfl

@[simp] theorem atNodes_clock {E L : Type} (d : Indexed)
    (sys : Runtime.Procedures E L) : (sys.atNodes d).clock = sys.clock := rfl

end Runtime.Procedures

namespace Runtime.Input

open Runtime.Directory (Indexed)

@[inline] def atNodes {E C L : Type} (d : Indexed)
    (input : Runtime.Input E C L) : NodeRuntime.Input E C L :=
  { sys := input.sys.atNodes d, env := input.env, ctx := input.ctx,
    evt := input.evt }

end Runtime.Input

namespace ProgramQuery.Cryptography

open Runtime.Directory (Indexed)

@[inline] def atNodes {L : Type} (d : Indexed)
    (sys : ProgramQuery.Cryptography L) : NodeRuntime.Cryptography L :=
  { sign := sys.sign, verify := d.verifier sys.verify, hash := sys.hash }

end ProgramQuery.Cryptography

namespace ProgramQuery.Input

open Runtime.Directory (Indexed)

@[inline] def atNodes {L : Type} (d : Indexed)
    (input : ProgramQuery.Input L) : NodeRuntime.QueryInput L :=
  { sys := input.sys.atNodes d, evt := input.evt }

end ProgramQuery.Input
