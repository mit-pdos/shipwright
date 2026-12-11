import Lib4.Pbft3.CoreReqAPI
import Lib4.Pbft3.DirWrapBase
import Lib4.Pbft3.CoreSplitCodec
import Lib4.Pbft3.NatMap
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeMap

open Runtime (NodeID Time Event Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open CoreImplementation (keyEq keyEq_iff containsKey containsKey_eq getKey
  getKey_eq eraseKey eraseKey_eq remove removeKey removeKey_eq keyIn keyIn_eq
  keepFlight memNatFinset memNatFinset_iff slotsGt_raise slotsGt_union
  slotsGt_cons slotsGt_filter slotsGt_empty)

namespace CoreReqImplementation

abbrev Key := CoreAPI.Key
abbrev Counter := CoreAPI.Counter
abbrev Message := CoreReqAPI.Message

structure DescMarks where
  list : List SeqNum
  desc : list.Pairwise (· > ·)

namespace DescMarks

theorem nodup (m : DescMarks) : m.list.Nodup :=
  m.desc.imp (fun h => Nat.ne_of_gt h)

def toFinset (m : DescMarks) : Finset SeqNum :=
  ⟨(m.list : Multiset SeqNum), Multiset.coe_nodup.mpr m.nodup⟩

@[simp] theorem mem_toFinset (m : DescMarks) (x : SeqNum) :
    x ∈ m.toFinset ↔ x ∈ m.list := Multiset.mem_coe

theorem card_toFinset (m : DescMarks) : m.toFinset.card = m.list.length :=
  Multiset.coe_card _

def empty : DescMarks := ⟨[], List.Pairwise.nil⟩

@[simp] theorem toFinset_empty : empty.toFinset = ∅ := rfl

theorem toFinset_eq_empty (m : DescMarks) : m.toFinset = ∅ ↔ m = empty := by
  rcases m with ⟨l, hl⟩
  constructor
  · intro h
    have : l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      have : x ∈ (⟨l, hl⟩ : DescMarks).toFinset := (mem_toFinset _ x).mpr hx
      rw [h] at this; simp at this
    subst this; rfl
  · rintro h; rw [h]; rfl

def insertDesc (a : Nat) : List Nat → List Nat
  | [] => [a]
  | x :: t => if x < a then a :: x :: t else x :: insertDesc a t

theorem mem_insertDesc (a x : Nat) : ∀ l : List Nat,
    x ∈ insertDesc a l ↔ x = a ∨ x ∈ l
  | [] => by simp [insertDesc]
  | y :: t => by
    rw [insertDesc]
    split
    · simp
    · rw [List.mem_cons, mem_insertDesc a x t, List.mem_cons]
      tauto

theorem length_insertDesc (a : Nat) : ∀ l : List Nat,
    (insertDesc a l).length = l.length + 1
  | [] => rfl
  | y :: t => by
    rw [insertDesc]
    split
    · rfl
    · simp [length_insertDesc a t]

theorem pairwise_insertDesc (a : Nat) : ∀ (l : List Nat),
    l.Pairwise (· > ·) → a ∉ l → (insertDesc a l).Pairwise (· > ·)
  | [], _, _ => by simp [insertDesc]
  | y :: t, h, ha => by
    rw [insertDesc]
    rw [List.pairwise_cons] at h
    split
    · next hy =>
      refine List.Pairwise.cons ?_ (List.Pairwise.cons h.1 h.2)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact Nat.lt_trans (h.1 z hz) hy
    · next hy =>
      have hne : y ≠ a := fun e => ha (e ▸ List.mem_cons_self)
      have ht : a ∉ t := fun hm => ha (List.mem_cons_of_mem _ hm)
      refine List.Pairwise.cons ?_ (pairwise_insertDesc a t h.2 ht)
      intro z hz
      rcases (mem_insertDesc a z t).mp hz with rfl | hz
      · omega
      · exact h.1 z hz

def insertFresh (a : Nat) (m : DescMarks) (h : a ∉ m.list) : DescMarks :=
  ⟨insertDesc a m.list, pairwise_insertDesc a m.list m.desc h⟩

def insert (a : Nat) (m : DescMarks) : DescMarks :=
  if h : a ∈ m.list then m else insertFresh a m h

@[simp] theorem toFinset_insert (a : Nat) (m : DescMarks) :
    (m.insert a).toFinset = m.toFinset ∪ {a} := by
  ext x
  unfold insert
  split
  · next h =>
    simp only [mem_toFinset, Finset.mem_union, Finset.mem_singleton]
    constructor
    · exact Or.inl
    · rintro (hx | rfl) <;> assumption
  · simp only [insertFresh, mem_toFinset, mem_insertDesc, Finset.mem_union,
      Finset.mem_singleton]
    tauto

def filterGe (num : Nat) (m : DescMarks) : DescMarks :=
  ⟨m.list.filter (fun n => decide (n ≥ num)), m.desc.filter _⟩

@[simp] theorem toFinset_filterGe (num : Nat) (m : DescMarks) :
    (m.filterGe num).toFinset = m.toFinset.filter (fun n => n ≥ num) := by
  ext x
  simp [filterGe]

def memNatDesc (a : Nat) : List Nat → Bool
  | [] => false
  | x :: t => if x == a then true else if x < a then false else memNatDesc a t

theorem memNatDesc_eq (a : Nat) : ∀ (l : List Nat),
    l.Pairwise (· > ·) → memNatDesc a l = decide (a ∈ l)
  | [], _ => rfl
  | x :: t, h => by
    rw [List.pairwise_cons] at h
    rw [memNatDesc]
    by_cases hx : x = a
    · subst hx; simp
    · have hx' : (x == a) = false := by simpa using hx
      rw [hx']
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      split
      · next hlt =>
        have : a ∉ t := fun hm => by have := h.1 a hm; omega
        simp [this, Ne.symm hx]
      · rw [memNatDesc_eq a t h.2]
        simp [Ne.symm hx]

end DescMarks

structure Node where
  params : CoreAPI.Parameters
  time : Time
  sent : Time
  held : KeyMap (ProtocolDefinitions.Value × ViewProof)
  rarrivals : List Key
  inflight : KeyMap SeqNum
  load : Nat
  allocation : NatMap Nat
  since : KeyMap Time
  pmarks : DescMarks
  pcount : Nat
  pcount_eq : pcount = pmarks.toFinset.card
  epoch : Nat
  ecert : ViewProof
  suspected : Nat
  top : Nat
  slots : SeqNum
  slots_gt : ∀ s ∈ pmarks.toFinset, s < slots
  awake : Bool
  wm : SeqNum
  wmcert : Runtime.Message
  runs : List SlotRuns.Run
  runs_ok : SlotRuns.Covered (· ∈ pmarks.toFinset) runs

noncomputable instance : DecidableEq Node := Classical.decEq _

def Node.proposed (n : Node) : Finset SeqNum := n.pmarks.toFinset

@[simp] theorem Node.proposed_eq (n : Node) :
    n.proposed = n.pmarks.toFinset := rfl

def Node.arrivals (n : Node) : List Key := n.rarrivals.reverse

instance : Repr Node :=
  ⟨fun n _ => s!"<core requests {n.params.id}: epoch {n.epoch}, " ++
    s!"held {n.held.size}>"⟩

theorem Node.arrivals_eq (n : Node) :
    n.arrivals = n.rarrivals.reverse := rfl

theorem apiRemove_filter (xs : List Key) (key : Key) :
    CoreAPI.remove xs key = xs.filter (fun x => !decide (x = key)) := by
  induction xs with
  | nil => rw [CoreAPI.remove]; rfl
  | cons x t ih =>
    rw [CoreAPI.remove]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero, ih]
    by_cases h : x = key <;> simp [h]

theorem implRemove_filter (xs : List Key) (key : Key) :
    remove xs key = xs.filter (fun x => !decide (x = key)) := by
  induction xs with
  | nil => rw [remove]; rfl
  | cons x t ih =>
    rw [remove]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero, ih]
    by_cases h : x = key <;> simp [h]

@[simp] theorem apiRemove_reverse (xs : List Key) (key : Key) :
    (CoreAPI.remove xs key).reverse = CoreAPI.remove xs.reverse key := by
  simp [apiRemove_filter, List.filter_reverse]

@[simp] theorem implRemove_reverse (xs : List Key) (key : Key) :
    (remove xs key).reverse = remove xs.reverse key := by
  simp [implRemove_filter, List.filter_reverse]

def init (params : CoreAPI.Parameters) : Node :=
  { params := params,
    time := 0,
    sent := 0,
    held := KeyMap.empty,
    rarrivals := [],
    inflight := KeyMap.empty,
    load := 0,
    allocation := NatMap.empty,
    since := KeyMap.empty,
    pmarks := DescMarks.empty,
    pcount := 0, pcount_eq := rfl,
    epoch := 0,
    ecert := ByteArray.empty,
    suspected := 0,
    top := 0,
    slots := 0,
    slots_gt := slotsGt_empty 0,
    awake := false,
    wm := 0,
    wmcert := ByteArray.empty,
    runs := [], runs_ok := SlotRuns.covered_nil _ }

instance : Inhabited Node := ⟨init default⟩

def initLike (node : Node) : Bool :=
  let i := init node.params
  node.time == i.time && node.sent == i.sent && node.held == i.held &&
    node.rarrivals == i.rarrivals && node.inflight == i.inflight &&
    node.load == i.load && node.allocation == i.allocation &&
    node.since == i.since && node.proposed == i.proposed &&
    node.epoch == i.epoch &&
    node.ecert == i.ecert && node.suspected == i.suspected &&
    node.top == i.top && node.slots == i.slots &&
    node.wm == 0 && node.wmcert.size == 0

def empty (_params : CoreAPI.Parameters) (_node : Node) : Bool :=
  false

def allocation (node : Node) (src : NodeID) : Nat :=
  node.allocation.getD src 0

def releaseKey (node : Node) (key : Key) : Node :=
  if key ∈ node.held then
    { node with
      held := node.held.erase key,
      rarrivals := remove node.rarrivals key,
      inflight := node.inflight.erase key,
      since := node.since.erase key,
      load := if node.load > 0 then node.load - 1 else 0,
      allocation := node.allocation.insert key.1
        (if CoreReqImplementation.allocation node key.1 >
            0 then CoreReqImplementation.allocation node key.1 - 1 else 0) }
  else
    node

def releaseKeyImpl (node : Node) (key : Key) : Node :=
  if node.held.contains key then
    { node with
      held := node.held.erase key,
      rarrivals := removeKey node.rarrivals key,
      inflight := node.inflight.erase key,
      since := node.since.erase key,
      load := if node.load > 0 then node.load - 1 else 0,
      allocation := node.allocation.insert key.1
        (if CoreReqImplementation.allocation node key.1 >
            0 then CoreReqImplementation.allocation node key.1 - 1 else 0) }
  else
    node

@[csimp] theorem releaseKey_eq_impl : @releaseKey = @releaseKeyImpl := by
  funext node key
  unfold releaseKey releaseKeyImpl
  simp only [removeKey_eq, KeyMap.contains_eq_decide, decide_eq_true_eq]

def release (node : Node) (keys : List Key) : Node :=
  if h : keys.length = 0 then
    node
  else
    release (releaseKey node (keys[0]'(by omega))) (keys.drop 1)
termination_by keys.length
decreasing_by simp; omega

def unflight (node : Node) (slot : SeqNum) (keys : List Key) : Node :=
  { node with
    inflight := node.inflight.filter
      (fun k => !(node.inflight.get! k == slot && !keys.contains k)) }

def keepKeys (p : Key → Bool) : List Key → List Key
  | [] => []
  | x :: t => if p x then x :: keepKeys p t else keepKeys p t

theorem keepKeys_eq (p : Key → Bool) (l : List Key) :
    keepKeys p l = l.filter p := by
  induction l with
  | nil => rfl
  | cons x t ih => by_cases h : p x <;> simp [keepKeys, List.filter, h, ih]

@[inline] def relStep (node : Node) (k : Key) : Node :=
  let a := CoreReqImplementation.allocation node k.1
  { node with
    held := node.held.erase k,
    inflight := node.inflight.erase k,
    since := node.since.erase k,
    load := if node.load > 0 then node.load - 1 else 0,
    allocation := node.allocation.insert k.1 (if a > 0 then a - 1 else 0) }

def releaseNA (node : Node) : List Key → Node
  | [] => node
  | k :: ks =>
    if node.held.contains k then releaseNA (relStep node k) ks
    else releaseNA node ks

def relMaps (h : KeyMap (ProtocolDefinitions.Value × ViewProof))
    (i : KeyMap SeqNum) (s : KeyMap Time) (a : NatMap Nat) (ld : Nat) :
    List Key → KeyMap (ProtocolDefinitions.Value × ViewProof) × KeyMap SeqNum ×
      KeyMap Time × NatMap Nat × Nat
  | [] => (h, i, s, a, ld)
  | k :: ks =>
    if h.contains k then
      relMaps (h.erase k) (i.erase k) (s.erase k)
        (a.modifyI k.1 0 (fun x => if x > 0 then x - 1 else 0))
        (if ld > 0 then ld - 1 else 0) ks
    else relMaps h i s a ld ks

theorem releaseNA_eq_maps (node : Node) (ks : List Key) :
    releaseNA node ks =
      let r := relMaps node.held node.inflight node.since node.allocation node.load ks
      { node with held := r.1, inflight := r.2.1, since := r.2.2.1,
                  allocation := r.2.2.2.1, load := r.2.2.2.2 } := by
  induction ks generalizing node with
  | nil => rfl
  | cons k ks ih =>
    simp only [releaseNA, relMaps]
    split
    · rw [ih]
      simp only [relStep, NatMap.modifyI_eq, CoreReqImplementation.allocation]
      rfl
    · rw [ih]

def releaseNAImpl (node : Node) (ks : List Key) : Node :=
  match node with
  | { params, time, sent, held, rarrivals, inflight, load, allocation, since,
      pmarks, pcount, pcount_eq, epoch, ecert, suspected, top, slots, slots_gt,
      awake, wm, wmcert, runs, runs_ok } =>
    match relMaps held inflight since allocation load ks with
    | (held, inflight, since, allocation, load) =>
      { params, time, sent, held, rarrivals, inflight, load, allocation, since,
        pmarks, pcount, pcount_eq, epoch, ecert, suspected, top, slots, slots_gt,
        awake, wm, wmcert, runs, runs_ok }

@[csimp] theorem releaseNA_eq_impl : @releaseNA = @releaseNAImpl := by
  funext node ks
  rw [releaseNA_eq_maps]
  cases node
  rfl

def releaseFast (node : Node) (keys : List Key) : Node :=
  match keys with
  | [] => node
  | _ :: _ =>
    let held0 := node.held
    let arr := node.rarrivals
    let n1 := releaseNA { node with rarrivals := [] } keys
    { n1 with rarrivals :=
        keepKeys (fun a => !(held0.contains a && !n1.held.contains a)) arr }

theorem removeKey_filter (xs : List Key) (key : Key) :
    removeKey xs key = xs.filter (fun x => !keyEq x key) := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    by_cases h : keyEq x key <;> simp [removeKey, List.filter, h, ih]

theorem releaseNA_with (n : Node) (x : List Key) (ks : List Key) :
    releaseNA { n with rarrivals := x } ks = { (releaseNA n ks) with rarrivals := x } := by
  induction ks generalizing n with
  | nil => rfl
  | cons k ks ih =>
    simp only [releaseNA]
    split
    · exact ih (relStep n k)
    · exact ih n

theorem releaseNA_held_sub (n : Node) (ks : List Key) (a : Key)
    (h : (releaseNA n ks).held.contains a = true) : n.held.contains a = true := by
  induction ks generalizing n with
  | nil => exact h
  | cons k ks ih =>
    simp only [releaseNA] at h
    split at h
    · have := ih _ h
      simp only [relStep, KeyMap.contains, KeyMap.get?_erase_eq] at this
      split at this
      · simp at this
      · simpa [KeyMap.contains] using this
    · exact ih _ h

theorem release_cons (node : Node) (k : Key) (ks : List Key) :
    release node (k :: ks) = release (releaseKey node k) ks := by
  rw [release]; simp

theorem release_nil (node : Node) : release node [] = node := by
  rw [release]; simp

theorem release_filter (node : Node) (keys : List Key) :
    release node keys =
      { (releaseNA node keys) with rarrivals := (node.rarrivals.filter
          (fun a => !(node.held.contains a && !(releaseNA node keys).held.contains a))) } := by
  induction keys generalizing node with
  | nil =>
    rw [release_nil]
    simp only [releaseNA, Bool.and_not_self, Bool.not_false, List.filter_true]
  | cons k ks ih =>
    rw [release_cons]
    by_cases hk : node.held.contains k = true
    · have hrk : releaseKey node k =
          { relStep node k with rarrivals := remove node.rarrivals k } := by
        unfold releaseKey
        have hm : k ∈ node.held := by simpa [KeyMap.mem_iff_contains] using hk
        simp only [hm, ↓reduceIte]
        rfl
      rw [hrk, ih, releaseNA_with]
      simp only [releaseNA, hk, ↓reduceIte]
      congr 1
      rw [← removeKey_eq, removeKey_filter, List.filter_filter]
      apply List.filter_congr
      intro a _
      by_cases hak : a = k
      · subst hak
        have hn : (releaseNA (relStep node a) ks).held.contains a = false := by
          cases hc : (releaseNA (relStep node a) ks).held.contains a
          · rfl
          · have := releaseNA_held_sub _ _ _ hc
            simp [relStep, KeyMap.contains] at this
        simp [hk, hn, keyEq]
      · have hke : keyEq a k = false := by
          cases hq : keyEq a k
          · rfl
          · exact absurd ((keyEq_iff _ _).1 hq) hak
        have hc : (relStep node k).held.contains a = node.held.contains a := by
          simp only [relStep, KeyMap.contains, KeyMap.get?_erase_of_ne _ _ _ hak]
        simp [hke, hc]
    · have hrk : releaseKey node k = node := by
        unfold releaseKey
        have hm : k ∉ node.held := by simpa [KeyMap.mem_iff_contains] using hk
        simp only [hm, ↓reduceIte]
      rw [hrk, ih]
      simp only [releaseNA, hk, Bool.false_eq_true, ↓reduceIte]

@[csimp] theorem release_eq_fast : @release = @releaseFast := by
  funext node keys
  cases keys with
  | nil => rw [release_nil]; rfl
  | cons k ks =>
    rw [release_filter]
    simp only [releaseFast, releaseNA_with, keepKeys_eq]

def anyEntry {V : Type} (a : Array (Option (List (Nat × V))))
    (p : Key → V → Bool) (i : Nat) : Bool :=
  if h : i < a.size then
    match a[i] with
    | some l => l.any (fun e => p (i, e.1) e.2) || anyEntry a p (i + 1)
    | none => anyEntry a p (i + 1)
  else false
termination_by a.size - i

def keySet : List Key → KeyMap Unit → KeyMap Unit
  | [], s => s
  | k :: ks, s => keySet ks (s.insert k ())

def unflightSet (node : Node) (slot : SeqNum) (keys : List Key) : Node :=
  let ks := keySet keys KeyMap.empty
  let drop := fun (k : Key) (v : SeqNum) => v == slot && !ks.contains k
  if anyEntry node.inflight.m.arr drop 0 then
    { node with
      inflight := node.inflight.filter
        (fun k => !(node.inflight.get! k == slot && !ks.contains k)) }
  else node

def unflightFast (node : Node) (slot : SeqNum) (keys : List Key) : Node :=
  if anyEntry node.inflight.m.arr (fun _ v => v == slot) 0 then
    unflightSet node slot keys
  else node

theorem trim_self {V : Type} (a : Array (Option V)) (h : a.back? ≠ some none) :
    NatMap.trim a = a := by
  unfold NatMap.trim
  split
  · next hs =>
    split
    · next hl =>
      exfalso; apply h
      rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem (by omega), hl]
    · rfl
  · rfl

theorem keyMap_filter_self {V : Type} (m : KeyMap V) (P : Nat × Nat → Bool)
    (h : ∀ k, k ∈ m → P k = true) : m.filter P = m := by
  apply KeyMap.m_injective; apply NatMap.arr_injective
  show NatMap.trim (m.m.arr.mapIdx fun i o => o.bind (KeyMap.innerFilter P i)) = m.m.arr
  have hmap : (m.m.arr.mapIdx fun i o => o.bind (KeyMap.innerFilter P i)) = m.m.arr := by
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.getElem_mapIdx]
      cases ho : m.m.arr[i] with
      | none => rfl
      | some l =>
        have hl : m.m.get? i = some l := by
          rw [NatMap.get?_eq_join, Array.getElem?_eq_getElem h2, ho]; rfl
        have nd := m.inv i l hl
        have hf : l.filter (fun e => P (i, e.1)) = l := by
          apply List.filter_eq_self.2
          intro e he
          apply h
          show (m.get? (i, e.1)).isSome = true
          rw [KeyMap.get?_def, hl]
          simp only [Option.bind_some]
          rw [(KeyMap.innerGet?_mem l e.1 e.2 nd.2).2 he]
          rfl
        simp only [Option.bind_some, KeyMap.innerFilter, hf]
        simp [nd.1]
  rw [hmap]; exact trim_self _ m.m.canon

theorem keySet_contains (ks : List Key) (s : KeyMap Unit) (k : Key) :
    (keySet ks s).contains k = (s.contains k || ks.contains k) := by
  induction ks generalizing s with
  | nil => simp [keySet]
  | cons x xs ih =>
    simp only [keySet, ih, List.contains_cons]
    simp only [KeyMap.contains, KeyMap.get?_insert_eq]
    by_cases hx : k = x
    · subst hx; simp
    · have : (k == x) = false := by simp [hx]
      simp [hx, this]

theorem anyEntry_false {V : Type} (a : Array (Option (List (Nat × V))))
    (p : Key → V → Bool) (i : Nat) (h : anyEntry a p i = false) :
    ∀ j (hj : j < a.size) l, i ≤ j → a[j] = some l → ∀ e ∈ l, p (j, e.1) e.2 = false := by
  induction hn : a.size - i generalizing i with
  | zero => intro j hj l hij; omega
  | succ n ih =>
    intro j hj l hij hl e he
    have hi : i < a.size := by omega
    rw [anyEntry, dite_eq_left hi] at h
    by_cases hji : j = i
    · subst hji
      rw [hl] at h
      simp only [Bool.or_eq_false_iff, List.any_eq_false] at h
      have := h.1 e he
      simpa using this
    · have h' : anyEntry a p (i + 1) = false := by
        split at h
        · simp only [Bool.or_eq_false_iff] at h; exact h.2
        · exact h
      exact ih (i + 1) h' (by omega) j hj l (by omega) hl e he

theorem unflight_eq_set (node : Node) (slot : SeqNum) (keys : List Key) :
    unflight node slot keys = unflightSet node slot keys := by
  unfold unflight unflightSet
  simp only
  have hks : ∀ k, (keySet keys KeyMap.empty).contains k = keys.contains k := by
    intro k; rw [keySet_contains]; simp [KeyMap.contains]
  simp only [hks]
  split
  · rfl
  · next hany =>
    have hany' : anyEntry node.inflight.m.arr
        (fun k v => v == slot && !keys.contains k) 0 = false := by
      simpa [hks] using hany
    rw [keyMap_filter_self]
    intro k hk
    have hk' : (node.inflight.get? k).isSome = true := hk
    cases hg : node.inflight.get? k with
    | none => rw [hg] at hk'; cases hk'
    | some v =>
      have hget : node.inflight.get! k = v := by simp [KeyMap.get!, hg]
      rw [hget]
      rw [KeyMap.get?_def] at hg
      cases hl : node.inflight.m.get? k.1 with
      | none => rw [hl] at hg; cases hg
      | some l =>
        rw [hl] at hg
        simp only [Option.bind_some] at hg
        have nd := node.inflight.inv k.1 l hl
        have hmem := (KeyMap.innerGet?_mem l k.2 v nd.2).1 hg
        rw [NatMap.get?_eq_join] at hl
        cases ha : node.inflight.m.arr[k.1]? with
        | none => rw [ha] at hl; cases hl
        | some o =>
          rw [ha] at hl
          have hsz : k.1 < node.inflight.m.arr.size := by
            rcases Array.getElem?_eq_some_iff.1 ha with ⟨h, _⟩; exact h
          have ho : node.inflight.m.arr[k.1] = some l := by
            rw [Array.getElem?_eq_getElem hsz] at ha
            cases o with
            | none => cases hl
            | some l' => cases hl; exact Option.some.inj ha ▸ rfl
          have := anyEntry_false _ _ 0 hany' k.1 hsz l (Nat.zero_le _) ho (k.2, v) hmem
          by_cases hv : v = slot <;> simp_all

theorem anyEntry_mono {V : Type} (a : Array (Option (List (Nat × V))))
    (p q : Key → V → Bool) (hpq : ∀ k v, p k v = true → q k v = true) (i : Nat)
    (h : anyEntry a q i = false) : anyEntry a p i = false := by
  induction hn : a.size - i generalizing i with
  | zero => rw [anyEntry, dite_eq_right (by omega)]
  | succ n ih =>
    have hi : i < a.size := by omega
    rw [anyEntry, dite_eq_left hi] at h
    rw [anyEntry, dite_eq_left hi]
    cases ha : a[i] with
    | none => rw [ha] at h; exact ih (i + 1) h (by omega)
    | some l =>
      rw [ha] at h
      simp only [Bool.or_eq_false_iff, List.any_eq_false] at h ⊢
      exact ⟨fun e he hp => h.1 e he (hpq _ _ hp), ih (i + 1) h.2 (by omega)⟩

@[csimp] theorem unflight_eq_fast : @unflight = @unflightFast := by
  funext node slot keys
  unfold unflightFast
  split
  · exact unflight_eq_set node slot keys
  · next hany =>
    rw [unflight_eq_set]
    unfold unflightSet
    have hf : anyEntry node.inflight.m.arr
        (fun k v => v == slot && !(keySet keys KeyMap.empty).contains k) 0 = false :=
      anyEntry_mono _ _ _ (fun k v h => by
        simp only [Bool.and_eq_true] at h; exact h.1) 0 (by simpa using hany)
    simp only [hf, Bool.false_eq_true, ↓reduceIte]

def memProposed (node : Node) (slot : Nat) : Bool :=
  if node.slots ≤ slot then false else DescMarks.memNatDesc slot node.pmarks.list

theorem memProposed_iff (node : Node) (slot : Nat) :
    memProposed node slot = decide (slot ∈ node.proposed) := by
  unfold memProposed
  split
  · next h =>
    have : slot ∉ node.proposed := fun hm => by
      exact absurd (node.slots_gt _ hm) (Nat.not_lt.mpr h)
    simp only [Node.proposed_eq] at this
    simp [this]
  · rw [DescMarks.memNatDesc_eq _ _ node.pmarks.desc]
    simp

theorem runsOk_insert {P Q : Finset SeqNum} {runs : List SlotRuns.Run}
    (h : SlotRuns.Covered (· ∈ P) runs) (hsub : ∀ s ∈ P, s ∈ Q) (a : SeqNum)
    (ha : a ∈ Q) : SlotRuns.Covered (· ∈ Q) (SlotRuns.insertCap a runs) :=
  SlotRuns.covered_insertCap a ha (SlotRuns.covered_mono hsub h)

theorem runsOk_clip {P : Finset SeqNum} {runs : List SlotRuns.Run}
    (h : SlotRuns.Covered (· ∈ P) runs) (num : SeqNum) :
    SlotRuns.Covered (· ∈ P.filter (fun n => n ≥ num))
      (SlotRuns.clip num runs) :=
  SlotRuns.covered_mono (fun _ hs => Finset.mem_filter.mpr hs)
    (SlotRuns.covered_clip num h)

def mark (node : Node) (marks : List (SeqNum × Option Key)) : Node :=
  if h : marks.length = 0 then
    node
  else
    let (slot, okey) := marks[0]'(by omega)
    let node1 := { node with
      pmarks := node.pmarks.insert slot,
      pcount := _, pcount_eq := rfl,
      slots := if slot + 1 > node.slots then slot + 1 else node.slots,
      slots_gt := by
        rw [DescMarks.toFinset_insert]; exact slotsGt_union node.slots_gt slot,
      runs := SlotRuns.insertCap slot node.runs,
      runs_ok := by
        rw [DescMarks.toFinset_insert]
        exact runsOk_insert node.runs_ok
          (fun _ hs => Finset.mem_union_left _ hs) slot
          (Finset.mem_union_right _ (Finset.mem_singleton_self _)) }
    let node2 := if okey.isSome && node1.held.contains okey.get! then
        { node1 with inflight := node1.inflight.insert okey.get! slot }
      else
        node1
    mark node2 (marks.drop 1)
termination_by marks.length
decreasing_by simp; omega

theorem not_mem_of_memProposed {node : Node} {slot : SeqNum}
    (h : ¬memProposed node slot = true) : slot ∉ node.pmarks.list := by
  rw [memProposed_iff] at h; simpa using h

theorem toFinset_insertFresh (a : Nat) (m : DescMarks) (h : a ∉ m.list) :
    (m.insertFresh a h).toFinset = m.toFinset ∪ {a} := by
  have := DescMarks.toFinset_insert a m
  unfold DescMarks.insert at this
  simpa only [h, ↓reduceDIte] using this

theorem card_insertFresh (a : Nat) (m : DescMarks) (h : a ∉ m.list) :
    (m.insertFresh a h).toFinset.card = m.toFinset.card + 1 := by
  simp only [DescMarks.card_toFinset, DescMarks.insertFresh,
    DescMarks.length_insertDesc]

def markImpl (node : Node) : List (SeqNum × Option Key) → Node
  | [] => node
  | (slot, okey) :: rest =>
    let slots := if slot + 1 > node.slots then slot + 1 else node.slots
    let node1 :=
      if h : memProposed node slot = true then
        { node with slots := slots,
                    slots_gt := slotsGt_raise node.slots_gt slot,
                    runs := SlotRuns.insertCap slot node.runs,
                    runs_ok := runsOk_insert node.runs_ok (fun _ hs => hs) slot
                      (by rw [memProposed_iff] at h; simpa using h) }
      else
        { node with
          pmarks := node.pmarks.insertFresh slot (not_mem_of_memProposed h),
          pcount := node.pcount + 1,
          pcount_eq := by rw [card_insertFresh, node.pcount_eq],
          slots := slots,
          slots_gt := by
            rw [toFinset_insertFresh]; exact slotsGt_union node.slots_gt slot,
          runs := SlotRuns.insertCap slot node.runs,
          runs_ok := by
            rw [toFinset_insertFresh]
            exact runsOk_insert node.runs_ok
              (fun _ hs => Finset.mem_union_left _ hs) slot
              (Finset.mem_union_right _ (Finset.mem_singleton_self _)) }
    let node2 := if okey.isSome && node1.held.contains okey.get! then
        { node1 with inflight := node1.inflight.insert okey.get! slot }
      else
        node1
    markImpl node2 rest

theorem with_pmarks_eq (n : Node) (P Q : DescMarks) (c d : Nat)
    (sl : SeqNum) (hc : c = P.toFinset.card) (hd : d = Q.toFinset.card)
    (hp : ∀ s ∈ P.toFinset, s < sl) (hq : ∀ s ∈ Q.toFinset, s < sl)
    (R : List SlotRuns.Run)
    (hrp : SlotRuns.Covered (· ∈ P.toFinset) R)
    (hrq : SlotRuns.Covered (· ∈ Q.toFinset) R)
    (h : P = Q) :
    ({ n with pmarks := P, pcount := c, pcount_eq := hc, slots := sl,
              slots_gt := hp, runs := R, runs_ok := hrp } : Node) =
      { n with pmarks := Q, pcount := d, pcount_eq := hd, slots := sl,
               slots_gt := hq, runs := R, runs_ok := hrq } := by
  subst h; subst hc; subst hd; rfl

theorem mark_step_eq (node : Node) (slot : SeqNum) (sl : SeqNum)
    (hl : ∀ s ∈ (node.pmarks.insert slot).toFinset, s < sl)
    (hr : SlotRuns.Covered (· ∈ (node.pmarks.insert slot).toFinset)
      (SlotRuns.insertCap slot node.runs)) :
    ({ node with
        pmarks := node.pmarks.insert slot, pcount := _, pcount_eq := rfl,
        slots := sl, slots_gt := hl, runs := SlotRuns.insertCap slot node.runs,
        runs_ok := hr } : Node) =
      if h : memProposed node slot = true then
        { node with slots := sl,
                    slots_gt := fun s hs => hl s (by
                      rw [DescMarks.toFinset_insert]
                      exact Finset.mem_union_left _ hs),
                    runs := SlotRuns.insertCap slot node.runs,
                    runs_ok := runsOk_insert node.runs_ok (fun _ hs => hs) slot
                      (by rw [memProposed_iff] at h; simpa using h) }
      else
        { node with
          pmarks := node.pmarks.insertFresh slot (not_mem_of_memProposed h),
          pcount := node.pcount + 1,
          pcount_eq := by rw [card_insertFresh, node.pcount_eq],
          slots := sl,
          slots_gt := fun s hs => hl s (by
            rw [DescMarks.toFinset_insert, ← toFinset_insertFresh]; exact hs),
          runs := SlotRuns.insertCap slot node.runs,
          runs_ok := by
            rw [toFinset_insertFresh]
            exact runsOk_insert node.runs_ok
              (fun _ hs => Finset.mem_union_left _ hs) slot
              (Finset.mem_union_right _ (Finset.mem_singleton_self _)) } := by
  split
  · next h =>
    have hm : slot ∈ node.pmarks.list := by
      rw [memProposed_iff] at h; simpa using h
    have hu : node.pmarks.insert slot = node.pmarks := by
      unfold DescMarks.insert; simp only [hm, ↓reduceDIte]
    exact with_pmarks_eq node _ _ _ _ _ _ node.pcount_eq _ _ _ _ _ hu
  · next h =>
    have hu : node.pmarks.insert slot =
        node.pmarks.insertFresh slot (not_mem_of_memProposed h) := by
      unfold DescMarks.insert; simp only [not_mem_of_memProposed h, ↓reduceDIte]
    exact with_pmarks_eq node _ _ _ _ _ _ _ _ _ _ _ _ hu

@[csimp] theorem mark_eq_impl : @mark = @markImpl := by
  funext node marks
  induction marks generalizing node with
  | nil => rw [mark]; rfl
  | cons m rest ih =>
    obtain ⟨slot, okey⟩ := m
    rw [mark]
    simp (config := { zeta := false }) only [List.length_cons,
      Nat.add_one_ne_zero, ↓reduceDIte, List.getElem_cons_zero,
      List.drop_succ_cons, List.drop_zero, markImpl, mark_step_eq]
    exact ih _

def offered (codec : Codec.Bytes Message) (evt : Event)
    (incoming : Unit → Option CoreAPI.Candidate)
    (readRequest : ViewProof → Option CoreAPI.Candidate) :
    Option CoreAPI.Candidate :=
  match evt with
  | .interrupt => incoming ()
  | .message emsg _ =>
    match codec.dec emsg with
    | some (.relay proof) => readRequest proof
    | _ => none
  | _ => none

def admits (node : Node) (expected : CoreAPI.ExpectedQ)
    (wellformed : Runtime.Message → Bool) (c : CoreAPI.Candidate) :
    Option (Key × ProtocolDefinitions.Value × ViewProof) :=
  let src := c.key.1
  let cnt := c.key.2
  if src ≥ node.params.issuers then
    none
  else if c.key ∈ node.held then
    none
  else if cnt < expected src then
    none
  else if !wellformed (ClientValueCodec.decode c.val).pay then
    none
  else if node.load ≥ node.params.capacity then
    none
  else if allocation node src ≥ node.params.allotment then
    none
  else if !c.ok () then
    none
  else
    some (c.key, c.val, c.proof)

def candidate (codec : Codec.Bytes Message) (node : Node) (evt : Event)
    (incoming : Unit → Option CoreAPI.Candidate)
    (readRequest : ViewProof → Option CoreAPI.Candidate)
    (expected : CoreAPI.ExpectedQ) (wellformed : Runtime.Message → Bool) :
    Option (Key × ProtocolDefinitions.Value × ViewProof) :=
  match offered codec evt incoming readRequest with
  | some c => admits node expected wellformed c
  | none => none

@[inline]
def admit_ {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (rt : NodeRuntime.Input Env CoreReqAPI.Context LazySig) : Node :=
  let c := candidate codec node rt.evt rt.ctx.incoming rt.ctx.readRequest
    rt.ctx.expected rt.ctx.wellformed
  match c with
  | none => node
  | some (key, val, proof) =>
    let now :=
        if rt.sys.clock () > node.time then rt.sys.clock () else node.time
    { node with
      held := node.held.insert key (val, proof),
      rarrivals := key :: node.rarrivals,
      since := node.since.insert key now,
      load := node.load + 1,
      allocation := node.allocation.insert key.1
          (CoreReqImplementation.allocation node key.1 + 1) }

def bound (node : Node) : Time :=
  ProtocolDefinitions.duration (duration0 := node.params.vduration)
    (size := node.params.size) (view := node.epoch)

def overdue (node : Node) (expected : CoreAPI.ExpectedQ)
    (time : Time) : Bool :=
  node.held.toList.any fun (key, _) => node.since.contains key &&
    key.2 == expected key.1 &&
    decide (node.since.get! key + CoreReqImplementation.bound node < time)

def suspect (node : Node) (expected : CoreAPI.ExpectedQ)
    (time : Time) : Node :=
  if CoreReqImplementation.overdue node expected time &&
    decide (node.epoch + 1 > node.suspected) then
    { node with suspected := node.epoch + 1 }
  else
    node

def adopt (node : Node) (cert : Option (Nat × ViewProof)) (now : Time) : Node :=
  if cert.isSome && decide (cert.get!.1 > node.epoch) then
    { node with
      epoch := cert.get!.1,
      ecert := cert.get!.2,
      top := if cert.get!.1 > node.top then cert.get!.1 else node.top,
      pmarks := DescMarks.empty,
      pcount := 0, pcount_eq := rfl,
      slots_gt := slotsGt_empty node.slots,
      runs := [], runs_ok := SlotRuns.covered_nil _,
      inflight := KeyMap.empty,
      since := node.since.mapValues (fun _ _ => now) }
  else
    node

@[inline]
def learn {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (rt : NodeRuntime.Input Env CoreReqAPI.Context LazySig)
    (now : Time) : Node :=
  match rt.evt with
  | .message emsg _ =>
    let omsg := codec.dec emsg
    match omsg with
    | some (.epochCert epoch cert) =>
      if decide (epoch > node.epoch) && rt.ctx.checkEpoch epoch cert () then
        adopt node (some (epoch, cert)) now
      else
        node
    | _ => node
  | _ => node

def track (node : Node) (entered : Option (SeqNum × Nat))
    (voting : Option Nat) : Node :=
  let node1 :=
    if entered.isSome then
      { node with
        top := if entered.get!.2 > node.top then entered.get!.2 else node.top,
        slots :=
            if entered.get!.1 +
            1 > node.slots then entered.get!.1 + 1 else node.slots,
        slots_gt := slotsGt_raise node.slots_gt entered.get!.1 }
    else
      node
  if voting.isSome && decide (voting.get! > node1.top) then
    { node1 with top := voting.get! }
  else
    node1

def raise (node : Node) (c : Option (SeqNum × Runtime.Message)) : Node :=
  match c with
  | some (k, cert) => if k > node.wm then { node with wm := k, wmcert := cert } else node
  | none => node

def gossip {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (sys : NodeRuntime.Procedures Env LazySig) (env : Env) : Env :=
  let msg := codec.enc (.epochCert (epoch := node.epoch) (cert := node.ecert))
  RuntimeLibrary.transmitAll sys.transmit env msg [] node.params.size

def relayHeld {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (sys : NodeRuntime.Procedures Env LazySig) (env : Env)
    (expected : CoreAPI.ExpectedQ) (i : Nat) : Env :=
  if h : i ≥ node.arrivals.length then
    env
  else
    let key := node.arrivals[i]'(by omega)
    let leader := ProtocolDefinitions.leader (leader0 := node.params.leader0)
      (size := node.params.size) (view := node.epoch)
    let env' :=
      if node.held.contains key && key.2 == expected key.1 &&
        leader != node.params.id then
        sys.transmit env leader
            (codec.enc (.relay (proof := (node.held.get! key).2))) []
      else
        env
    relayHeld codec node sys env' expected (i + 1)
termination_by node.arrivals.length - i
decreasing_by omega

def relayHeldGo {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (sys : NodeRuntime.Procedures Env LazySig) (expected : CoreAPI.ExpectedQ)
    (leader : NodeID) : Env → List Key → Env
  | env, [] => env
  | env, key :: rest =>
    let env' :=
      if node.held.contains key && key.2 == expected key.1 &&
        leader != node.params.id then
        sys.transmit env leader
            (codec.enc (.relay (proof := (node.held.get! key).2))) []
      else
        env
    relayHeldGo codec node sys expected leader env' rest

def relayHeldImpl {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (sys : NodeRuntime.Procedures Env LazySig) (env : Env)
    (expected : CoreAPI.ExpectedQ) (i : Nat) : Env :=
  let leader := ProtocolDefinitions.leader (leader0 := node.params.leader0)
    (size := node.params.size) (view := node.epoch)
  relayHeldGo codec node sys expected leader env (node.arrivals.drop i)

theorem relayHeld_drop {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (sys : NodeRuntime.Procedures Env LazySig) (env : Env)
    (expected : CoreAPI.ExpectedQ) (i : Nat) :
    relayHeld codec node sys env expected i =
      relayHeldGo codec node sys expected
        (ProtocolDefinitions.leader (leader0 := node.params.leader0)
          (size := node.params.size) (view := node.epoch))
        env (node.arrivals.drop i) := by
  induction h : node.arrivals.length - i generalizing i env with
  | zero =>
    rw [relayHeld, dite_eq_left (by omega),
      List.drop_eq_nil_of_le (by omega : node.arrivals.length ≤ i)]
    rfl
  | succ n ih =>
    have hi : i < node.arrivals.length := by omega
    rw [relayHeld, dite_eq_right (by omega), ih _ (i + 1) (by omega),
      List.drop_eq_getElem_cons hi]
    rfl

@[csimp] theorem relayHeld_eq_impl : @relayHeld = @relayHeldImpl := by
  funext Env LazySig codec node sys env expected i
  rw [relayHeld_drop]; rfl

def staleKeys (keys : List Key) (expected : CoreAPI.ExpectedQ) : List Key :=
  if h : keys.length = 0 then
    []
  else
    (if (keys[0]'(by omega)).2 < expected (keys[0]'(by omega)).1 then
      [keys[0]'(by omega)] else []) ++ staleKeys (keys.drop 1) expected
termination_by keys.length
decreasing_by simp; omega

def staleKeysImpl (keys : List Key) (expected : CoreAPI.ExpectedQ) : List Key :=
  keys.filter (fun k => decide (k.2 < expected k.1))

theorem staleKeys_eq_filter (keys : List Key) (expected : CoreAPI.ExpectedQ) :
    staleKeys keys expected = staleKeysImpl keys expected := by
  induction keys with
  | nil => simp [staleKeys, staleKeysImpl]
  | cons k ks ih =>
    rw [staleKeys]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero, ih,
      staleKeysImpl, List.filter_cons]
    by_cases h : k.2 < expected k.1 <;> simp [h]

@[csimp] theorem staleKeys_eq_impl : @staleKeys = @staleKeysImpl := by
  funext keys expected
  exact staleKeys_eq_filter keys expected

def install (node : Node) (installed : Option (SeqNum × CoreAPI.ExpectedQ)) :
    Node :=
  match installed with
  | some (num, expected) =>
    let node1 :=
      { node with
        pmarks := node.pmarks.filterGe num,
        pcount := _, pcount_eq := rfl,
        slots_gt := by
          rw [DescMarks.toFinset_filterGe]; exact slotsGt_filter node.slots_gt _,
        runs := SlotRuns.clip num node.runs,
        runs_ok := by
          rw [DescMarks.toFinset_filterGe]; exact runsOk_clip node.runs_ok num,
        inflight := node.inflight.filter
            (fun k => decide (node.inflight.get! k ≥ num)) }
    release node1 (staleKeys node.arrivals expected)
  | none => node

def dueAt (node : Node) (etime : Time) : Bool :=
  let time := if etime > node.time then etime else node.time
  decide (node.sent + node.params.duration < time)

def idle (node : Node) (peerQuiet peerInitial behind : Bool) : Bool :=
  node.held.size == 0 && peerQuiet
    && (!behind || (initLike node && peerInitial))

@[inline]
def handleHelper {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.Input Env CoreReqAPI.Context LazySig) :
    Node × Env :=
  match rt.evt with
  | .timeout etime =>
    if !node.awake || idle node (rt.ctx.peerQuiet ()) (rt.ctx.peerInitial ())
        (rt.ctx.behind) then
      (node, rt.env)
    else
      let time := if etime > node.time then etime else node.time
      let node1 := suspect node rt.ctx.expected time
      let due := decide (node.sent + node.params.duration < time)
      let env1 := rt.env
      let env2 := if due && decide (node1.epoch > 0) &&
          decide (node1.held.size > 0) then
          CoreReqImplementation.gossip codec node1 rt.sys env1
        else env1
      let env4 :=
          if due then relayHeld codec node1 rt.sys env2
                       rt.ctx.expected 0 else env2
      ({ node1 with time := time, sent := if due then time else node.sent },
          env4)
  | _ =>
    let node := { node with awake := true }
    let now :=
        if rt.sys.clock () > node.time then rt.sys.clock () else node.time
    let node0 := adopt node (rt.ctx.newCertificate) now
    let node1 := release node0 (rt.ctx.executed)
    let d := rt.ctx.decided
    let node2 := if d.isSome then unflight node1 d.get!.1 d.get!.2 else node1
    let node3 :=
      match rt.evt with
      | .interrupt => admit_ codec node2 rt
      | _ => learn codec (admit_ codec node2 rt) rt now
    let node4 := raise (track (mark node3 (rt.ctx.proposed)) (rt.ctx.entered)
        (rt.ctx.voting)) (rt.ctx.certified)
    let env1 :=
        if node4.epoch >
        node.epoch then CoreReqImplementation.gossip codec node4
                         rt.sys rt.env else rt.env
    let node7 := install node4 (rt.ctx.installed ())
    (node7, env1)

@[inline]
def handle {Env LazySig : Type} (codec : Codec.Bytes Message) :
    Runtime.Handler Node Env CoreReqAPI.Context LazySig :=
  fun (node : Node) (rt : Runtime.Input Env CoreReqAPI.Context LazySig) =>
    handleHelper codec node (rt.atNodes node.params.dir)

theorem handleHelper_asleep {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.Input Env CoreReqAPI.Context LazySig)
    (ha : node.awake = false) (t : Time) (he : rt.evt = .timeout t) :
    handleHelper codec node rt = (node, rt.env) := by
  unfold handleHelper
  rw [he]
  simp only [ha, Bool.not_false, Bool.true_or, ↓reduceIte]

def epoch (node : Node) (_ : Unit) : Nat :=
  node.epoch

def eCert (node : Node) (_ : Unit) : ViewProof :=
  node.ecert

def suspected (node : Node) (_ : Unit) : Nat :=
  node.suspected

def top (node : Node) (_ : Unit) : Nat :=
  node.top

def slots (node : Node) (_ : Unit) : SeqNum :=
  node.slots

def leads (node : Node) (epoch : Nat) : Bool :=
  ProtocolDefinitions.leader (leader0 := node.params.leader0)
    (size := node.params.size) (view := epoch) == node.params.id

def wokenAt (node : Node) (slot : SeqNum) : Bool :=
  decide (slot ∈ node.proposed)

def wokenAtImpl (node : Node) (slot : SeqNum) : Bool :=
  memProposed node slot

@[csimp] theorem wokenAt_eq_impl : @wokenAt = @wokenAtImpl := by
  funext node slot
  unfold wokenAt wokenAtImpl
  exact (memProposed_iff node slot).symm

def woken (node : Node) (slot : SeqNum) : Bool :=
  wokenAt node slot

theorem runsOk_woken (node : Node) :
    SlotRuns.Covered (fun s => woken node s = true) node.runs :=
  SlotRuns.covered_mono (fun s hs => by simp [woken, wokenAt, hs]) node.runs_ok

def pending (node : Node) (_ : Unit) : Nat :=
  node.proposed.card

def pendingImpl (node : Node) : Unit → Nat :=
  fun () => node.pcount

@[csimp] theorem pending_eq_impl : @pending = @pendingImpl := by
  funext node u
  exact node.pcount_eq.symm

def proposables (node : Node) (expected : CoreAPI.ExpectedQ)
    (i : Nat) : List (ProtocolDefinitions.Value × ViewProof × Key) :=
  if h : i ≥ node.arrivals.length then
    []
  else
    let key := node.arrivals[i]'(by omega)
    if node.held.contains key && !node.inflight.contains key &&
        key.2 == expected key.1 then
      ((node.held.get! key).1, (node.held.get! key).2, key) ::
        proposables node expected (i+1)
    else
      proposables node expected (i+1)
termination_by node.arrivals.length - i
decreasing_by all_goals omega

def proposablesGo (node : Node) (expected : CoreAPI.ExpectedQ)
    (seen : List (NodeID × Counter)) : List Key →
      List (ProtocolDefinitions.Value × ViewProof × Key)
  | [] => []
  | key :: rest =>
    if node.inflight.contains key then
      proposablesGo node expected seen rest
    else
    match seen.lookup key.1 with
    | some next =>
      if key.2 == next then
        match node.held.get? key with
        | some hv => (hv.1, hv.2, key) :: proposablesGo node expected seen rest
        | none => proposablesGo node expected seen rest
      else proposablesGo node expected seen rest
    | none =>
      let next := expected key.1
      let seen' := (key.1, next) :: seen
      if key.2 == next then
        match node.held.get? key with
        | some hv => (hv.1, hv.2, key) :: proposablesGo node expected seen' rest
        | none => proposablesGo node expected seen' rest
      else proposablesGo node expected seen' rest

def proposablesImpl (node : Node) (expected : CoreAPI.ExpectedQ)
    (i : Nat) : List (ProtocolDefinitions.Value × ViewProof × Key) :=
  proposablesGo node expected [] (node.arrivals.drop i)

def proposablesGoN (node : Node) (expected : CoreAPI.ExpectedQ)
    (seen : NatMap Counter) : List Key →
      List (ProtocolDefinitions.Value × ViewProof × Key)
  | [] => []
  | key :: rest =>
    if node.inflight.contains key then
      proposablesGoN node expected seen rest
    else
    match seen.get? key.1 with
    | some next =>
      if key.2 == next then
        match node.held.get? key with
        | some hv => (hv.1, hv.2, key) :: proposablesGoN node expected seen rest
        | none => proposablesGoN node expected seen rest
      else proposablesGoN node expected seen rest
    | none =>
      let next := expected key.1
      let seen' := seen.insert key.1 next
      if key.2 == next then
        match node.held.get? key with
        | some hv => (hv.1, hv.2, key) :: proposablesGoN node expected seen' rest
        | none => proposablesGoN node expected seen' rest
      else proposablesGoN node expected seen' rest

def proposablesFast (node : Node) (expected : CoreAPI.ExpectedQ)
    (i : Nat) : List (ProtocolDefinitions.Value × ViewProof × Key) :=
  proposablesGoN node expected NatMap.empty (node.arrivals.drop i)

theorem proposables_drop (node : Node) (expected : CoreAPI.ExpectedQ)
    (i : Nat) : proposables node expected i =
      (node.arrivals.drop i).filterMap fun key =>
        if node.held.contains key && !node.inflight.contains key &&
            key.2 == expected key.1
        then some ((node.held.get! key).1, (node.held.get! key).2,
              key) else none := by
  induction h : node.arrivals.length - i generalizing i with
  | zero =>
    rw [proposables]
    simp
        [show i ≥ node.arrivals.length by
          omega, List.drop_eq_nil_of_le (by omega : node.arrivals.length ≤ i)]
  | succ n ih =>
    have hi : i < node.arrivals.length := by omega
    rw [proposables, dite_eq_right (by omega), ih (i + 1) (by omega),
      List.drop_eq_getElem_cons hi]
    simp only [List.filterMap_cons]
    split <;> simp_all

theorem proposablesGo_eq (node : Node) (expected : CoreAPI.ExpectedQ)
    (seen : List (NodeID × Counter))
    (hseen : ∀ src n, seen.lookup src = some n → n = expected src)
    (l : List Key) : proposablesGo node expected seen l = l.filterMap fun key =>
        if node.held.contains key && !node.inflight.contains key &&
            key.2 == expected key.1
        then some ((node.held.get! key).1, (node.held.get! key).2,
              key) else none := by
  induction l generalizing seen with
  | nil => simp [proposablesGo]
  | cons key rest ih =>
    simp only [proposablesGo, List.filterMap_cons]
    by_cases hin0 : node.inflight.contains key
    · simp only [hin0, ↓reduceIte, Bool.not_true, Bool.and_false,
        Bool.false_and, Bool.false_eq_true]
      exact ih seen hseen
    simp only [hin0, Bool.false_eq_true, ↓reduceIte]
    cases hl : seen.lookup key.1 with
    | some next =>
      have := hseen _ _ hl
      subst this
      rw [ih seen hseen]
      cases hg : node.held.get? key with
      | none =>
        have hc : node.held.contains key = false := by
          simp [KeyMap.contains, hg]
        by_cases hk : key.2 = expected key.1 <;> simp [hk, hc]
      | some hv =>
        have hc : node.held.contains key = true := by
          simp [KeyMap.contains, hg]
        have hgv : node.held.get! key = hv := by simp [KeyMap.get!, hg]
        by_cases hk : key.2 = expected key.1 <;> simp [hk, hc, hgv]
    | none =>
      have hseen' :
          ∀ src n, ((key.1, expected key.1) :: seen).lookup src = some n →
          n = expected src := by
        intro src n h
        by_cases hs : src = key.1
        · subst hs; simp at h; exact h.symm
        · have hb : (src == key.1) = false := by simp [hs]
          simp only [List.lookup, hb] at h
          exact hseen _ _ h
      simp only
      rw [ih _ hseen']
      cases hg : node.held.get? key with
      | none =>
        have hc : node.held.contains key = false := by
          simp [KeyMap.contains, hg]
        by_cases hk : key.2 = expected key.1 <;> simp [hk, hc]
      | some hv =>
        have hc : node.held.contains key = true := by
          simp [KeyMap.contains, hg]
        have hgv : node.held.get! key = hv := by simp [KeyMap.get!, hg]
        by_cases hk : key.2 = expected key.1 <;> simp [hk, hc, hgv]

theorem proposables_eq_impl : @proposables = @proposablesImpl := by
  funext node expected i
  rw [proposables_drop, proposablesImpl,
    proposablesGo_eq node expected [] (by simp)]

theorem proposablesGoN_eq (node : Node) (expected : CoreAPI.ExpectedQ)
    (seen : NatMap Counter)
    (hseen : ∀ src n, seen.get? src = some n → n = expected src)
    (l : List Key) : proposablesGoN node expected seen l = l.filterMap fun key =>
        if node.held.contains key && !node.inflight.contains key &&
            key.2 == expected key.1
        then some ((node.held.get! key).1, (node.held.get! key).2,
              key) else none := by
  induction l generalizing seen with
  | nil => simp [proposablesGoN]
  | cons key rest ih =>
    simp only [proposablesGoN, List.filterMap_cons]
    by_cases hin0 : node.inflight.contains key
    · simp only [hin0, ↓reduceIte, Bool.not_true, Bool.and_false,
        Bool.false_and, Bool.false_eq_true]
      exact ih seen hseen
    simp only [hin0, Bool.false_eq_true, ↓reduceIte]
    cases hl : seen.get? key.1 with
    | some next =>
      have := hseen _ _ hl
      subst this
      rw [ih seen hseen]
      cases hg : node.held.get? key with
      | none =>
        have hc : node.held.contains key = false := by
          simp [KeyMap.contains, hg]
        by_cases hk : key.2 = expected key.1 <;> simp [hk, hc]
      | some hv =>
        have hc : node.held.contains key = true := by
          simp [KeyMap.contains, hg]
        have hgv : node.held.get! key = hv := by simp [KeyMap.get!, hg]
        by_cases hk : key.2 = expected key.1 <;> simp [hk, hc, hgv]
    | none =>
      have hseen' :
          ∀ src n, (seen.insert key.1 (expected key.1)).get? src = some n →
          n = expected src := by
        intro src n h
        by_cases hs : src = key.1
        · subst hs; simp at h; exact h.symm
        · rw [NatMap.get?_insert_of_ne _ _ _ _ hs] at h
          exact hseen _ _ h
      simp only
      rw [ih _ hseen']
      cases hg : node.held.get? key with
      | none =>
        have hc : node.held.contains key = false := by
          simp [KeyMap.contains, hg]
        by_cases hk : key.2 = expected key.1 <;> simp [hk, hc]
      | some hv =>
        have hc : node.held.contains key = true := by
          simp [KeyMap.contains, hg]
        have hgv : node.held.get! key = hv := by simp [KeyMap.get!, hg]
        by_cases hk : key.2 = expected key.1 <;> simp [hk, hc, hgv]

theorem proposables_eq_fast : @proposables = @proposablesFast := by
  funext node expected i
  rw [proposables_drop, proposablesFast,
    proposablesGoN_eq node expected NatMap.empty (by simp)]

def proposablesRev (node : Node) (expected : CoreAPI.ExpectedQ)
    (seen : NatMap Counter) (acc : List (ProtocolDefinitions.Value × ViewProof × Key)) :
    List Key → List (ProtocolDefinitions.Value × ViewProof × Key)
  | [] => acc
  | key :: rest =>
    if node.inflight.contains key then
      proposablesRev node expected seen acc rest
    else
    match seen.get? key.1 with
    | some next =>
      if key.2 == next then
        match node.held.getFrom key with
        | e :: _ => proposablesRev node expected seen ((e.2.1, e.2.2, key) :: acc) rest
        | [] => proposablesRev node expected seen acc rest
      else proposablesRev node expected seen acc rest
    | none =>
      let next := expected key.1
      let seen' := seen.insert key.1 next
      if key.2 == next then
        match node.held.getFrom key with
        | e :: _ => proposablesRev node expected seen' ((e.2.1, e.2.2, key) :: acc) rest
        | [] => proposablesRev node expected seen' acc rest
      else proposablesRev node expected seen' acc rest

theorem proposablesRev_eq (node : Node) (expected : CoreAPI.ExpectedQ)
    (seen : NatMap Counter)
    (hseen : ∀ src n, seen.get? src = some n → n = expected src)
    (acc : List (ProtocolDefinitions.Value × ViewProof × Key))
    (l : List Key) : proposablesRev node expected seen acc l =
      (l.filterMap fun key =>
        if node.held.contains key && !node.inflight.contains key &&
            key.2 == expected key.1
        then some ((node.held.get! key).1, (node.held.get! key).2,
              key) else none).reverse ++ acc := by
  induction l generalizing seen acc with
  | nil => simp [proposablesRev]
  | cons key rest ih =>
    simp only [proposablesRev, List.filterMap_cons]
    by_cases hin0 : node.inflight.contains key
    · simp only [hin0, ↓reduceIte, Bool.not_true, Bool.and_false,
        Bool.false_and, Bool.false_eq_true]
      exact ih seen hseen acc
    simp only [hin0, Bool.false_eq_true, ↓reduceIte]
    have hfrom := KeyMap.get?_eq_from node.held key
    cases hl : seen.get? key.1 with
    | some next =>
      have := hseen _ _ hl
      subst this
      cases hg : node.held.getFrom key with
      | nil =>
        rw [hg] at hfrom
        have hc : node.held.contains key = false := by
          simp [KeyMap.contains, hfrom]
        by_cases hk : key.2 = expected key.1 <;> simp [hk, hc, ih seen hseen]
      | cons e t =>
        rw [hg] at hfrom
        have hc : node.held.contains key = true := by
          simp [KeyMap.contains, hfrom]
        have hgv : node.held.get! key = e.2 := by simp [KeyMap.get!, hfrom]
        by_cases hk : key.2 = expected key.1 <;> simp [hk, hc, hgv, ih seen hseen]
    | none =>
      have hseen' :
          ∀ src n, (seen.insert key.1 (expected key.1)).get? src = some n →
          n = expected src := by
        intro src n h
        by_cases hs : src = key.1
        · subst hs; simp at h; exact h.symm
        · rw [NatMap.get?_insert_of_ne _ _ _ _ hs] at h
          exact hseen _ _ h
      simp only
      cases hg : node.held.getFrom key with
      | nil =>
        rw [hg] at hfrom
        have hc : node.held.contains key = false := by
          simp [KeyMap.contains, hfrom]
        by_cases hk : key.2 = expected key.1 <;> simp [hk, hc, ih _ hseen']
      | cons e t =>
        rw [hg] at hfrom
        have hc : node.held.contains key = true := by
          simp [KeyMap.contains, hfrom]
        have hgv : node.held.get! key = e.2 := by simp [KeyMap.get!, hfrom]
        by_cases hk : key.2 = expected key.1 <;> simp [hk, hc, hgv, ih _ hseen']

def proposablesFastR (node : Node) (expected : CoreAPI.ExpectedQ)
    (i : Nat) : List (ProtocolDefinitions.Value × ViewProof × Key) :=
  if i = 0 then proposablesRev node expected NatMap.empty [] node.rarrivals
  else proposablesFast node expected i

@[csimp] theorem proposables_eq_fastR : @proposables = @proposablesFastR := by
  funext node expected i
  unfold proposablesFastR
  split
  · rename_i hi
    subst hi
    rw [proposables_drop, proposablesRev_eq node expected NatMap.empty (by simp)]
    simp [Node.arrivals, List.filterMap_reverse]
  · rw [proposables_eq_fast]

def holds (node : Node) (k : Key) : Bool :=
  node.held.contains k

def relayed (codec : Codec.Bytes Message) (evt : Event) (_ : Unit) :
    Option ViewProof :=
  match evt with
  | .message emsg _ =>
    match codec.dec emsg with
    | some (.relay proof) => some proof
    | _ => none
  | _ => none

def heldBatch (node : Node) (expected : CoreAPI.ExpectedQ) :
    List (ProtocolDefinitions.Value × ViewProof × Key) :=
  proposables node expected 0

def admitting (node : Node) (expected : CoreAPI.ExpectedQ)
    (wellformed : (Runtime.Message → Bool))
    (oc : Option CoreAPI.Candidate) :
    Option (ProtocolDefinitions.Value × ViewProof × Key) :=
  match oc with
  | none => none
  | some c =>
    match admits node expected wellformed c with
    | some (key, val, proof) =>
        if key.2 == expected key.1 then some (val, proof, key) else none
    | none => none

def self (node : Node) (_ : Unit) : NodeID :=
  node.params.id

def ppspeculate (node : Node) (_ : Unit) : Nat :=
  node.params.ppspeculate

def maxBatch (node : Node) (_ : Unit) : Nat :=
  node.params.maxBatch

def holding (node : Node) (_ : Unit) : Bool :=
  decide (node.held.size > 0)

def initial (node : Node) (_ : Unit) : Bool :=
  initLike node

def wm (node : Node) (_ : Unit) : SeqNum :=
  node.wm

def wmCert (node : Node) (_ : Unit) : Runtime.Message :=
  node.wmcert

@[inline]
def interfaceHelper {LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig) : CoreReqAPI.Query :=
  { epoch := CoreReqImplementation.epoch node,
    ecert := eCert node,
    suspected := CoreReqImplementation.suspected node,
    top := CoreReqImplementation.top node,
    slots := CoreReqImplementation.slots node,
    leads := CoreReqImplementation.leads node,
    woken := CoreReqImplementation.woken node,
    pending := CoreReqImplementation.pending node,
    heldBatch := CoreReqImplementation.heldBatch node,
    holds := CoreReqImplementation.holds node,
    relayed := CoreReqImplementation.relayed codec input.evt,
    admitting := CoreReqImplementation.admitting node,
    self := CoreReqImplementation.self node,
    ppspeculate := CoreReqImplementation.ppspeculate node,
    maxBatch := CoreReqImplementation.maxBatch node,
    holding := CoreReqImplementation.holding node,
    initial := CoreReqImplementation.initial node,
    wm := CoreReqImplementation.wm node,
    wmCert := CoreReqImplementation.wmCert node,
    runs := fun _ => node.runs,
    runs_ok := runsOk_woken node }

@[inline]
def interface {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (input : ProgramQuery.Input LazySig) : CoreReqAPI.Query :=
  interfaceHelper codec node (input.atNodes node.params.dir)

abbrev ProgramT (Env LazySig : Type) :=
  ProgramCodec.ProgramT CoreAPI.Parameters Node Env Message
    CoreReqAPI.Context LazySig

def program {Env LazySig : Type} : ProgramT Env LazySig :=
  { init := CoreReqImplementation.init, empty :=
      CoreReqImplementation.empty, handle :=
      CoreReqImplementation.handle }

abbrev ProgramX (Env LazySig : Type) :=
  ProgramBuilder.Leaf CoreAPI.Parameters Node Env Message
    CoreReqAPI.Context LazySig CoreReqAPI.Query

def leafCodec : Codec.Bytes Message :=
  { enc := fun m => CoreImplementation.encodeMessage (CoreSplitCodec.reqToOld m),
    dec := fun data =>
      (CoreImplementation.decodeMessage data).bind CoreSplitCodec.reqOfOld }

structure Pending where
  key : Key
  val : ProtocolDefinitions.Value
  proof : ViewProof
  since : Time
  ok : Future

instance : Inhabited Pending := ⟨⟨(0, 0), ByteArray.empty, ByteArray.empty, 0, default⟩⟩

def keyCmp (a b : Key) : Ordering := (compare a.1 b.1).then (compare a.2 b.2)

theorem keyCmp_eq_lex :
    keyCmp = compareLex (compareOn (fun k : Key => k.1)) (compareOn (fun k : Key => k.2)) :=
  rfl

instance : Std.TransCmp keyCmp := by rw [keyCmp_eq_lex]; infer_instance

theorem keyCmp_eq_eq {a b : Key} : keyCmp a b = .eq ↔ a = b := by
  rw [keyCmp_eq_lex, compareLex_eq_eq]
  simp only [compareOn, Nat.compare_eq_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
  · rintro rfl; exact ⟨rfl, rfl⟩

structure PendIdx where
  bySrc : Std.TreeMap NodeID (List Counter) := {}
  len : Nat := 0

instance : Inhabited PendIdx := ⟨{}⟩

@[inline] def PendIdx.at (ix : PendIdx) (src : NodeID) : List Counter :=
  ix.bySrc.getD src []

@[inline] def PendIdx.has (ix : PendIdx) (k : Key) : Bool :=
  (ix.at k.1).contains k.2

def PendIdx.add (ix : PendIdx) (k : Key) : PendIdx :=
  { bySrc := ix.bySrc.insert k.1 (k.2 :: ix.bySrc.getD k.1 []),
    len := ix.len + 1 }

theorem PendIdx.at_add (ix : PendIdx) (k : Key) (src : NodeID) :
    (ix.add k).at src = if k.1 = src then k.2 :: ix.at src else ix.at src := by
  simp only [PendIdx.at, PendIdx.add, Std.TreeMap.getD_insert, Nat.compare_eq_eq]
  split
  · next h => subst h; rfl
  · rfl

def pendHas (ps : List Pending) (key : Key) : Bool :=
  ps.any fun p => p.key == key

def pendOf (ps : List Pending) (src : NodeID) : Nat :=
  ps.countP fun p => p.key.1 == src

structure PendIdx.Agrees (ix : PendIdx) (ps : List Pending) : Prop where
  keys : ∀ k, ix.has k = pendHas ps k
  srcs : ∀ src, (ix.at src).length = pendOf ps src
  len : ix.len = ps.length

theorem PendIdx.agrees_nil : PendIdx.Agrees {} [] :=
  ⟨fun _ => by simp [PendIdx.has, PendIdx.at, pendHas],
   fun _ => by simp [PendIdx.at, pendOf], rfl⟩

theorem PendIdx.agrees_cons {ix : PendIdx} {ps : List Pending}
    (h : ix.Agrees ps) (p : Pending) : (ix.add p.key).Agrees (p :: ps) := by
  refine ⟨fun k => ?_, fun src => ?_, ?_⟩
  · have hk := h.keys k
    simp only [PendIdx.has] at hk ⊢
    rw [PendIdx.at_add]
    simp only [pendHas, List.any_cons] at hk ⊢
    rw [← hk]
    obtain ⟨a, b⟩ := p.key
    obtain ⟨c, d⟩ := k
    by_cases h1 : a = c
    · subst h1
      have e : ((a, b) == (a, d)) = decide (b = d) := by
        by_cases hbd : b = d <;> simp [hbd]
      rw [e]
      cases decide (d ∈ ix.at a) <;> by_cases hbd : b = d <;> simp [hbd, eq_comm]
    · simp [h1]
  · rw [PendIdx.at_add]
    have hs := h.srcs src
    simp only [pendOf, List.countP_cons] at hs ⊢
    by_cases hsrc : p.key.1 = src
    · simp [hsrc, hs]
    · simp [hsrc, hs]
  · simp [PendIdx.add, h.len]

structure NodeD where
  core : Node
  rpend : List Pending := []
  pidx : PendIdx := {}
  pidx_ok : pidx.Agrees rpend := by exact PendIdx.agrees_nil

def NodeD.pend (d : NodeD) : List Pending := d.rpend.reverse

theorem NodeD.pend_eq (d : NodeD) : d.pend = d.rpend.reverse := rfl

@[simp] theorem NodeD.pend_mk (c : Node) (r : List Pending) (ix : PendIdx)
    (h : ix.Agrees r) : (NodeD.mk c r ix h).pend = r.reverse := rfl

instance : Inhabited NodeD := ⟨⟨default, [], {}, PendIdx.agrees_nil⟩⟩

noncomputable instance : DecidableEq NodeD := Classical.decEq _

instance : Repr NodeD :=
  ⟨fun d _ => s!"<core requests {d.core.params.id}: epoch {d.core.epoch}, " ++
    s!"held {d.core.held.size}, pending {d.pend.length}>"⟩

def initD (params : CoreAPI.Parameters) : NodeD :=
  ⟨init params, [], {}, PendIdx.agrees_nil⟩

def emptyD (_params : CoreAPI.Parameters) (_node : NodeD) : Bool :=
  false

def insertP (node : Node) (p : Pending) : Node :=
  { node with
    held := node.held.insert p.key (p.val, p.proof),
    rarrivals := p.key :: node.rarrivals,
    since := node.since.insert p.key p.since,
    load := node.load + 1,
    allocation := node.allocation.insert p.key.1
        (CoreReqImplementation.allocation node p.key.1 + 1) }

@[inline] def insertPImpl (node : Node) (p : Pending) : Node :=
  match node with
  | { params, time, sent, held, rarrivals, inflight, load, allocation, since,
      pmarks, pcount, pcount_eq, epoch, ecert, suspected, top, slots, slots_gt,
      awake, wm, wmcert, runs, runs_ok } =>
    { params, time, sent, held := held.insert p.key (p.val, p.proof),
      rarrivals := p.key :: rarrivals, inflight, load := load + 1,
      allocation := allocation.modifyI p.key.1 0 (· + 1),
      since := since.insert p.key p.since, pmarks, pcount, pcount_eq, epoch,
      ecert, suspected, top, slots, slots_gt, awake, wm, wmcert, runs, runs_ok }

@[csimp] theorem insertP_eq_impl : @insertP = @insertPImpl := by
  funext node p
  cases node
  simp only [insertP, insertPImpl, NatMap.modifyI_eq, CoreReqImplementation.allocation]

def applyP (node : Node) (p : Pending) : Node :=
  if p.ok.force () then insertP node p else node

def applyAll (ps : List Pending) (node : Node) : Node :=
  ps.foldl applyP node

def settle (d : NodeD) : Node :=
  applyAll d.pend d.core

def settled (d : NodeD) : NodeD :=
  ⟨settle d, [], {}, PendIdx.agrees_nil⟩

inductive Adm where
  | reject
  | defer
  | slow

def pendScanGo (key : Key) (src : NodeID) :
    List Pending → Bool → Nat → Nat → Bool × Nat × Nat
  | [], h, c, n => (h, c, n)
  | p :: ps, h, c, n =>
    pendScanGo key src ps (h || p.key == key)
      (if p.key.1 == src then c + 1 else c) (n + 1)

def pendScan (ps : List Pending) (key : Key) (src : NodeID) : Bool × Nat × Nat :=
  pendScanGo key src ps false 0 0

def classifyImpl (node : Node) (ps : List Pending) (expected : CoreAPI.ExpectedQ)
    (wellformed : Runtime.Message → Bool) (c : CoreAPI.Candidate) : Adm :=
  let src := c.key.1
  let cnt := c.key.2
  if src ≥ node.params.issuers then
    .reject
  else if c.key ∈ node.held then
    .reject
  else if cnt < expected src then
    .reject
  else if !wellformed (ClientValueCodec.decode c.val).pay then
    .reject
  else if node.load ≥ node.params.capacity then
    .reject
  else if allocation node src ≥ node.params.allotment then
    .reject
  else
    let r := pendScan ps c.key src
    if r.1 || decide (node.load + r.2.2 ≥ node.params.capacity) ||
        decide (allocation node src + r.2.1 ≥ node.params.allotment) then
      .slow
    else
      .defer

def classify (node : Node) (ps : List Pending) (expected : CoreAPI.ExpectedQ)
    (wellformed : Runtime.Message → Bool) (c : CoreAPI.Candidate) : Adm :=
  let src := c.key.1
  let cnt := c.key.2
  if src ≥ node.params.issuers then
    .reject
  else if c.key ∈ node.held then
    .reject
  else if cnt < expected src then
    .reject
  else if !wellformed (ClientValueCodec.decode c.val).pay then
    .reject
  else if node.load ≥ node.params.capacity then
    .reject
  else if allocation node src ≥ node.params.allotment then
    .reject
  else if pendHas ps c.key || decide (node.load + ps.length ≥ node.params.capacity) ||
      decide (allocation node src + pendOf ps src ≥ node.params.allotment) then
    .slow
  else
    .defer

theorem pendScanGo_eq (key : Key) (src : NodeID) :
    ∀ (ps : List Pending) (h : Bool) (c n : Nat),
      pendScanGo key src ps h c n =
        (h || pendHas ps key, c + pendOf ps src, n + ps.length)
  | [], h, c, n => by simp [pendScanGo, pendHas, pendOf]
  | p :: ps, h, c, n => by
    rw [pendScanGo, pendScanGo_eq key src ps]
    simp only [pendHas, pendOf, List.any_cons, List.countP_cons, List.length_cons,
      Bool.or_assoc]
    split <;> simp_all <;> omega

theorem pendScan_eq (ps : List Pending) (key : Key) (src : NodeID) :
    pendScan ps key src = (pendHas ps key, pendOf ps src, ps.length) := by
  simp [pendScan, pendScanGo_eq]

@[csimp] theorem classify_eq_impl : @classify = @classifyImpl := by
  funext node ps expected wellformed c
  simp only [classify, classifyImpl, pendScan_eq]

def classifyIdx (node : Node) (_ps : List Pending) (ix : PendIdx)
    (expected : CoreAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (c : CoreAPI.Candidate) : Adm :=
  let src := c.key.1
  let cnt := c.key.2
  if src ≥ node.params.issuers then
    .reject
  else if c.key ∈ node.held then
    .reject
  else if cnt < expected src then
    .reject
  else if !wellformed (ClientValueCodec.decode c.val).pay then
    .reject
  else if node.load ≥ node.params.capacity then
    .reject
  else if allocation node src ≥ node.params.allotment then
    .reject
  else
    let pa := ix.at src
    if pa.contains cnt || decide (node.load + ix.len ≥ node.params.capacity) ||
        decide (allocation node src + pa.length ≥ node.params.allotment) then
      .slow
    else
      .defer

theorem classifyIdx_eq {node : Node} {ps : List Pending} {ix : PendIdx}
    (h : ix.Agrees ps) (expected : CoreAPI.ExpectedQ)
    (wellformed : Runtime.Message → Bool) (c : CoreAPI.Candidate) :
    classifyIdx node ps ix expected wellformed c =
      classify node ps expected wellformed c := by
  have hk := h.keys c.key
  simp only [PendIdx.has] at hk
  simp only [classifyIdx, classify, hk, h.len, h.srcs]

@[inline]
def admitD {Env LazySig : Type} (codec : Codec.Bytes Message) (d : NodeD)
    (rt : NodeRuntime.Input Env CoreReqAPI.Context LazySig) : NodeD :=
  match offered codec rt.evt rt.ctx.incoming rt.ctx.readRequest with
  | none => d
  | some c =>
    match classifyIdx d.core d.rpend d.pidx rt.ctx.expected rt.ctx.wellformed c with
    | .reject => d
    | .defer =>
      let now :=
          if rt.sys.clock () > d.core.time then rt.sys.clock () else d.core.time
      { d with rpend := ⟨c.key, c.val, c.proof, now, c.ok⟩ :: d.rpend,
               pidx := d.pidx.add c.key,
               pidx_ok := PendIdx.agrees_cons d.pidx_ok ⟨c.key, c.val, c.proof, now, c.ok⟩ }
    | .slow => ⟨admit_ codec (settle d) rt, [], {}, PendIdx.agrees_nil⟩

def isEpochCert (codec : Codec.Bytes Message) (evt : Event) : Bool :=
  match evt with
  | .message emsg _ =>
    match codec.dec emsg with
    | some (.epochCert _ _) => true
    | _ => false
  | _ => false

@[inline]
def learnD {Env LazySig : Type} (codec : Codec.Bytes Message) (d : NodeD)
    (rt : NodeRuntime.Input Env CoreReqAPI.Context LazySig)
    (now : Time) : NodeD :=
  if isEpochCert codec rt.evt then ⟨learn codec (settle d) rt now, [], {}, PendIdx.agrees_nil⟩ else d

def marksPendingImpl (ps : List Pending) (marks : List (SeqNum × Option Key)) :
    Bool :=
  if ps.isEmpty then false else
  if marks.length * ps.length ≤ 64 then
    marks.any fun m => match m.2 with
      | some k => pendHas ps k
      | none => false
  else
    let set : Std.HashSet Key := ps.foldl (fun s p => s.insert p.key) {}
    marks.any fun m => match m.2 with
      | some k => set.contains k
      | none => false

def marksPending (ps : List Pending) (marks : List (SeqNum × Option Key)) :
    Bool :=
  if ps.isEmpty then false else
  marks.any fun m => match m.2 with
    | some k => pendHas ps k
    | none => false

theorem contains_foldl_insert (ps : List Pending) (s : Std.HashSet Key) (k : Key) :
    (ps.foldl (fun s p => s.insert p.key) s).contains k =
      (s.contains k || pendHas ps k) := by
  induction ps generalizing s with
  | nil => simp [pendHas]
  | cons p ps ih =>
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert]
    simp only [pendHas, List.any_cons]
    cases s.contains k <;> cases p.key == k <;> simp

@[csimp] theorem marksPending_eq_impl : @marksPending = @marksPendingImpl := by
  funext ps marks
  unfold marksPending marksPendingImpl
  split
  · rfl
  · split
    · rfl
    · simp only [contains_foldl_insert, Std.HashSet.contains_empty, Bool.false_or]

def marksPendingIdx (ps : List Pending) (ix : PendIdx)
    (marks : List (SeqNum × Option Key)) : Bool :=
  if ps.isEmpty then false else
  marks.any fun m => match m.2 with
    | some k => ix.has k
    | none => false

theorem marksPendingIdx_eq {ps : List Pending} {ix : PendIdx} (h : ix.Agrees ps)
    (marks : List (SeqNum × Option Key)) :
    marksPendingIdx ps ix marks = marksPending ps marks := by
  simp only [marksPendingIdx, marksPending, h.keys]

theorem pendHas_reverse (ps : List Pending) (k : Key) :
    pendHas ps.reverse k = pendHas ps k := by
  simp [pendHas, List.any_reverse]

theorem pendOf_reverse (ps : List Pending) (src : NodeID) :
    pendOf ps.reverse src = pendOf ps src := by
  simp [pendOf, List.countP_reverse]

theorem classify_reverse (node : Node) (ps : List Pending)
    (expected : CoreAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (c : CoreAPI.Candidate) :
    classify node ps.reverse expected wellformed c =
      classify node ps expected wellformed c := by
  simp only [classify, pendHas_reverse, pendOf_reverse, List.length_reverse]

theorem marksPending_reverse (ps : List Pending)
    (marks : List (SeqNum × Option Key)) :
    marksPending ps.reverse marks = marksPending ps marks := by
  simp only [marksPending, pendHas_reverse, List.isEmpty_reverse]

def markD (d : NodeD) (marks : List (SeqNum × Option Key)) : NodeD :=
  if marksPendingIdx d.rpend d.pidx marks then ⟨mark (settle d) marks, [], {}, PendIdx.agrees_nil⟩
  else { d with core := mark d.core marks }

def awakeD (d : NodeD) : NodeD :=
  ⟨{ d.core with awake := true }, d.rpend, d.pidx, d.pidx_ok⟩

def adoptD (d : NodeD) (cert : Option (Nat × ViewProof)) (now : Time) : NodeD :=
  if cert.isSome then ⟨adopt (settle d) cert now, [], {}, PendIdx.agrees_nil⟩ else d

def releaseD (d : NodeD) (keys : List Key) : NodeD :=
  if keys.isEmpty then d else ⟨release (settle d) keys, [], {}, PendIdx.agrees_nil⟩

def unflightD (d : NodeD) (dc : Option (SeqNum × List Key)) : NodeD :=
  if dc.isSome then ⟨unflight (settle d) dc.get!.1 dc.get!.2, [], {}, PendIdx.agrees_nil⟩ else d

def trackD (d : NodeD) (entered : Option (SeqNum × Nat))
    (voting : Option Nat) : NodeD :=
  ⟨track d.core entered voting, d.rpend, d.pidx, d.pidx_ok⟩

def raiseD (d : NodeD) (c : Option (SeqNum × Runtime.Message)) : NodeD :=
  ⟨raise d.core c, d.rpend, d.pidx, d.pidx_ok⟩

def installD (d : NodeD) (installed : Option (SeqNum × CoreAPI.ExpectedQ)) :
    NodeD :=
  if installed.isSome then ⟨install (settle d) installed, [], {}, PendIdx.agrees_nil⟩ else d

@[inline]
def handleHelperD {Env LazySig : Type} (codec : Codec.Bytes Message)
    (d : NodeD) (rt : NodeRuntime.Input Env CoreReqAPI.Context LazySig) :
    NodeD × Env :=
  match rt.evt with
  | .timeout _ =>
    let r := handleHelper codec (settle d) rt
    (⟨r.1, [], {}, PendIdx.agrees_nil⟩, r.2)
  | _ =>
    let d := awakeD d
    let now :=
        if rt.sys.clock () > d.core.time then rt.sys.clock () else d.core.time
    let d0 := adoptD d (rt.ctx.newCertificate) now
    let d1 := releaseD d0 (rt.ctx.executed)
    let d2 := unflightD d1 (rt.ctx.decided)
    let d3 :=
      match rt.evt with
      | .interrupt => admitD codec d2 rt
      | _ => learnD codec (admitD codec d2 rt) rt now
    let d4 := raiseD (trackD (markD d3 (rt.ctx.proposed)) (rt.ctx.entered)
        (rt.ctx.voting)) (rt.ctx.certified)
    let env1 :=
        if d4.core.epoch > d.core.epoch then
          CoreReqImplementation.gossip codec d4.core rt.sys rt.env
        else rt.env
    let d7 := installD d4 (rt.ctx.installed ())
    (d7, env1)

@[inline]
def handleD {Env LazySig : Type} (codec : Codec.Bytes Message) :
    Runtime.Handler NodeD Env CoreReqAPI.Context LazySig :=
  fun (d : NodeD) (rt : Runtime.Input Env CoreReqAPI.Context LazySig) =>
    handleHelperD codec d (rt.atNodes d.core.params.dir)

@[inline] def admit_R {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (rt : Runtime.Input Env CoreReqAPI.Context LazySig) (dir : Runtime.Directory.Indexed) :
    Node :=
  admit_ codec node (rt.atNodes dir)

theorem admit__atNodes {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (rt : Runtime.Input Env CoreReqAPI.Context LazySig) (dir : Runtime.Directory.Indexed) :
    admit_ codec node (rt.atNodes dir) = admit_R codec node rt dir := rfl

@[inline] def learnR {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (rt : Runtime.Input Env CoreReqAPI.Context LazySig) (dir : Runtime.Directory.Indexed)
    (now : Time) : Node :=
  learn codec node (rt.atNodes dir) now

theorem learn_atNodes {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (rt : Runtime.Input Env CoreReqAPI.Context LazySig) (dir : Runtime.Directory.Indexed)
    (now : Time) : learn codec node (rt.atNodes dir) now = learnR codec node rt dir now := rfl

@[noinline] def gossipR {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (sys : Runtime.Procedures Env LazySig) (dir : Runtime.Directory.Indexed) (env : Env) :
    Env :=
  gossip codec node (sys.atNodes dir) env

theorem gossip_atNodes {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (sys : Runtime.Procedures Env LazySig) (dir : Runtime.Directory.Indexed) (env : Env) :
    gossip codec node (sys.atNodes dir) env = gossipR codec node sys dir env := rfl

@[inline] def handleHelperR {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Runtime.Input Env CoreReqAPI.Context LazySig)
    (dir : Runtime.Directory.Indexed) : Node × Env :=
  handleHelper codec node (rt.atNodes dir)

theorem handleHelper_atNodes {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Runtime.Input Env CoreReqAPI.Context LazySig)
    (dir : Runtime.Directory.Indexed) :
    handleHelper codec node (rt.atNodes dir) = handleHelperR codec node rt dir := rfl

derive_route handleDRx {Env LazySig : Type} (codec : Codec.Bytes Message) (d : NodeD)
    (rt : Runtime.Input Env CoreReqAPI.Context LazySig) (dir : Runtime.Directory.Indexed) :
    handleHelperD codec d (rt.atNodes dir)
  using [handleHelperD, admitD, learnD, Runtime.Input.atNodes_evt,
    Runtime.Input.atNodes_env, Runtime.Input.atNodes_ctx, Runtime.Input.atNodes_sys,
    Runtime.Procedures.atNodes_clock, admit__atNodes, learn_atNodes, gossip_atNodes,
    handleHelper_atNodes]
  absent [Runtime.Input.atNodes] inline

@[inline] def handleDR {Env LazySig : Type} (codec : Codec.Bytes Message) (d : NodeD)
    (rt : Runtime.Input Env CoreReqAPI.Context LazySig) : NodeD × Env :=
  let dir := d.core.params.dir
  handleDRx codec d rt dir

@[csimp] theorem handleD_eq_R : @handleD = @handleDR := by
  funext Env LazySig codec d rt
  exact handleDRx.eq ..

def holdsD (d : NodeD) (k : Key) : Bool :=
  d.core.held.contains k ||
    (d.pidx.has k && d.rpend.any (fun p => p.key == k && p.ok.force ()))

theorem holdsD_eq (d : NodeD) (k : Key) :
    holdsD d k =
      (d.core.held.contains k || d.rpend.any (fun p => p.key == k && p.ok.force ())) := by
  unfold holdsD
  rw [d.pidx_ok.keys k]
  cases hk : pendHas d.rpend k
  · have : d.rpend.any (fun p => p.key == k && p.ok.force ()) = false := by
      simp only [pendHas, List.any_eq_false] at hk ⊢
      intro p hp hpk
      simp only [Bool.and_eq_true] at hpk
      exact hk p hp hpk.1
    simp [this]
  · simp

@[inline]
def interfaceHelperD {LazySig : Type} (codec : Codec.Bytes Message) (d : NodeD)
    (input : NodeRuntime.QueryInput LazySig) : CoreReqAPI.Query :=
  { epoch := CoreReqImplementation.epoch d.core,
    ecert := eCert d.core,
    suspected := CoreReqImplementation.suspected d.core,
    top := CoreReqImplementation.top d.core,
    slots := CoreReqImplementation.slots d.core,
    leads := CoreReqImplementation.leads d.core,
    woken := CoreReqImplementation.woken d.core,
    pending := CoreReqImplementation.pending d.core,
    heldBatch := fun e => CoreReqImplementation.heldBatch (settle d) e,
    holds := holdsD d,
    relayed := CoreReqImplementation.relayed codec input.evt,
    admitting := fun e wf oc => CoreReqImplementation.admitting (settle d) e wf oc,
    self := CoreReqImplementation.self d.core,
    ppspeculate := CoreReqImplementation.ppspeculate d.core,
    maxBatch := CoreReqImplementation.maxBatch d.core,
    holding := fun u => CoreReqImplementation.holding (settle d) u,
    initial := fun u => CoreReqImplementation.initial (settle d) u,
    wm := CoreReqImplementation.wm d.core,
    wmCert := CoreReqImplementation.wmCert d.core,
    runs := fun _ => d.core.runs,
    runs_ok := runsOk_woken d.core }

@[inline]
def interfaceD {LazySig : Type} (codec : Codec.Bytes Message)
    (d : NodeD) (input : ProgramQuery.Input LazySig) : CoreReqAPI.Query :=
  interfaceHelperD codec d (input.atNodes d.core.params.dir)

abbrev ProgramXD (Env LazySig : Type) :=
  ProgramBuilder.Leaf CoreAPI.Parameters NodeD Env Message
    CoreReqAPI.Context LazySig CoreReqAPI.Query

@[inline]
def leaf {Env LazySig : Type} : ProgramXD Env LazySig :=
  { pp0 := CoreImplementation.pp0, init :=
      CoreReqImplementation.initD, empty := CoreReqImplementation.emptyD,
      handle := CoreReqImplementation.handleD, iface := interfaceD,
    codec := leafCodec }

end CoreReqImplementation
