import Lib4.Pbft3.ParamsQuorum
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.CheckpointCodec
import Lib4.Pbft3.CoreAPI
import Lib4.Pbft3.ClientValueCodec
import Mathlib.Data.Erased

open Runtime (NodeID Time Event Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)

namespace CoreImplementation

noncomputable instance instDecidableEqErased {α : Type} :
    DecidableEq (Erased α) :=
  Classical.decEq _

instance instReprErased {α : Type} : Repr (Erased α) := ⟨fun _ _ => "<ghost>"⟩

def implParamsOk (params : List (Option CoreAPI.Parameters)) : Prop :=
  ProofBuilder.Params.Identities CoreAPI.Parameters.size
      CoreAPI.Parameters.id params ∧
    ProofBuilder.Params.HonestQuorum params

def implParamsOkAt (dir : Runtime.Directory)
    (params : List (Option CoreAPI.Parameters)) : Prop :=
  implParamsOk params ∧
    ProofBuilder.Params.DirectoryAt CoreAPI.Parameters.dir dir params

abbrev Key := CoreAPI.Key

theorem slotsGt_raise {P : Finset Nat} {sl : Nat} (h : ∀ s ∈ P, s < sl)
    (a : Nat) : ∀ s ∈ P, s < (if a + 1 > sl then a + 1 else sl) := by
  intro s hs; have := h s hs; split <;> omega

theorem slotsGt_union {P : Finset Nat} {sl : Nat} (h : ∀ s ∈ P, s < sl)
    (a : Nat) : ∀ s ∈ P ∪ {a}, s < (if a + 1 > sl then a + 1 else sl) := by
  intro s hs
  rcases Finset.mem_union.mp hs with hs | hs
  · exact slotsGt_raise h a s hs
  · rw [Finset.mem_singleton.mp hs]; split <;> omega

theorem slotsGt_cons {P : Finset Nat} {sl : Nat} (h : ∀ s ∈ P, s < sl)
    (a : Nat) (ha : a ∉ P) :
    ∀ s ∈ P.cons a ha, s < (if a + 1 > sl then a + 1 else sl) := by
  intro s hs
  rw [Finset.cons_eq_insert] at hs
  rcases Finset.mem_insert.mp hs with hs | hs
  · rw [hs]; split <;> omega
  · exact slotsGt_raise h a s hs

theorem slotsGt_filter {P : Finset Nat} {sl : Nat} (h : ∀ s ∈ P, s < sl)
    (p : Nat → Prop) [DecidablePred p] : ∀ s ∈ P.filter p, s < sl :=
  fun s hs => h s (Finset.mem_of_mem_filter s hs)

theorem slotsGt_empty (sl : Nat) : ∀ s ∈ (∅ : Finset Nat), s < sl := by
  simp

def encodeMessage (msg : CoreAPI.Message) : Codec.BytesT :=
  match msg with
  | .epochCert epoch cert => [2].toByteArray ++ StreamCodec.encodeNat epoch ++
      cert
  | .fetch asker num =>
    [3].toByteArray ++ StreamCodec.encodeNat asker ++ StreamCodec.encodeNat num
  | .decision num depoch dcert =>
    [4].toByteArray ++ StreamCodec.encodeNat num ++
        StreamCodec.encodeNat depoch ++ dcert
  | .relay proof => [5].toByteArray ++ proof
  | .checkpoint voter craw => [6].toByteArray ++ StreamCodec.encodeNat voter ++
      craw
  | .rawCheckpoint cnum state => [7].toByteArray ++
      StreamCodec.encodeNat cnum ++ state
  | .stable snum scert => [8].toByteArray ++ StreamCodec.encodeNat snum ++ scert

def decodeMessage (data : Codec.BytesT) : Option CoreAPI.Message :=
  if h : data.size < 1 then
    none
  else if data[0]'(by omega) = 2 then
    let (epoch, rest) := StreamCodec.decodeNat (data.drop 1)
    some (.epochCert epoch rest)
  else if data[0]'(by omega) = 3 then
    let (asker, rest) := StreamCodec.decodeNat (data.drop 1)
    let (num, _rest2) := StreamCodec.decodeNat rest
    some (.fetch asker num)
  else if data[0]'(by omega) = 4 then
    let (num, rest) := StreamCodec.decodeNat (data.drop 1)
    let (depoch, rest2) := StreamCodec.decodeNat rest
    some (.decision num depoch rest2)
  else if data[0]'(by omega) = 5 then
    some (.relay (data.drop 1))
  else if data[0]'(by omega) = 6 then
    let (voter, rest) := StreamCodec.decodeNat (data.drop 1)
    some (.checkpoint voter rest)
  else if data[0]'(by omega) = 7 then
    let (cnum, rest) := StreamCodec.decodeNat (data.drop 1)
    some (.rawCheckpoint cnum rest)
  else if data[0]'(by omega) = 8 then
    let (snum, rest) := StreamCodec.decodeNat (data.drop 1)
    some (.stable snum rest)
  else
    none

def decodeMessageImpl (data : Codec.BytesT) : Option CoreAPI.Message :=
  if h : data.size < 1 then
    none
  else
    let b := data[0]'(by omega)
    let r := StreamCodec.decodeNatAt data 1
    if b = 2 then
      some (.epochCert r.1 (data.drop r.2))
    else if b = 3 then
      some (.fetch r.1 (StreamCodec.decodeNatAt data r.2).1)
    else if b = 4 then
      let r2 := StreamCodec.decodeNatAt data r.2
      some (.decision r.1 r2.1 (data.drop r2.2))
    else if b = 5 then
      some (.relay (data.drop 1))
    else if b = 6 then
      some (.checkpoint r.1 (data.drop r.2))
    else if b = 7 then
      some (.rawCheckpoint r.1 (data.drop r.2))
    else if b = 8 then
      some (.stable r.1 (data.drop r.2))
    else
      none

@[csimp] theorem decodeMessage_eq_impl :
    @decodeMessage = @decodeMessageImpl := by
  funext data
  unfold decodeMessage decodeMessageImpl
  by_cases h : data.size < 1
  · simp [h]
  · simp only [h, ↓reduceDIte, StreamCodec.decodeNatAt_spec]

def messageCodec : Codec.Bytes CoreAPI.Message :=
  { enc := encodeMessage, dec := decodeMessage }

@[inline] def keyEq (a b : Key) : Bool := a.1 == b.1 && a.2 == b.2

theorem keyEq_iff (a b : Key) : keyEq a b = true ↔ a = b := by
  unfold keyEq
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp [Prod.mk.injEq]

def lookupKey {V : Type} (k : Key) : List (Sigma fun _ : Key => V) → Option V
  | [] => none
  | e :: t => if keyEq e.1 k then some e.2 else lookupKey k t

theorem lookupKey_eq {V : Type} (k : Key) (l : List (Sigma fun _ : Key => V)) :
    lookupKey k l = l.dlookup k := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨k', v⟩
    by_cases h : k' = k
    · subst h; simp [lookupKey, keyEq, List.dlookup_cons_eq]
    · have : keyEq k' k = false := by
        cases hk : keyEq k' k
        · rfl
        · exact absurd ((keyEq_iff _ _).1 hk) h
      simp only [lookupKey, this, Bool.false_eq_true, ↓reduceIte, ih]
      exact (List.dlookup_cons_ne t ⟨k', v⟩ (Ne.symm h)).symm

def getKey {V : Type} (m : Dafny.Map Key V) (k : Key) : Option V :=
  Finmap.liftOn m (fun a => lookupKey k a.entries) (fun a b hp => by
    simp only [lookupKey_eq]
    exact AList.perm_lookup hp)

theorem getKey_eq {V : Type} (m : Dafny.Map Key V) (k : Key) :
    getKey m k = m.get? k := by
  unfold getKey Dafny.Map.get?
  induction m using Finmap.induction_on with
  | H a => simp [lookupKey_eq, Finmap.lookup, AList.lookup]

def memKey {V : Type} (k : Key) : List (Sigma fun _ : Key => V) → Bool
  | [] => false
  | e :: t => keyEq e.1 k || memKey k t

theorem memKey_eq {V : Type} (k : Key) (l : List (Sigma fun _ : Key => V)) :
    memKey k l = (lookupKey k l).isSome := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    simp only [memKey, lookupKey, ih]
    cases keyEq e.1 k <;> simp

def containsKey {V : Type} (m : Dafny.Map Key V) (k : Key) : Bool :=
  Finmap.liftOn m (fun a => memKey k a.entries) (fun a b hp => by
    simp only [memKey_eq, lookupKey_eq]
    exact congrArg Option.isSome (AList.perm_lookup hp))

theorem containsKey_eq {V : Type} (m : Dafny.Map Key V) (k : Key) :
    containsKey m k = m.contains k := by
  unfold containsKey Dafny.Map.contains Dafny.Map.get?
  induction m using Finmap.induction_on with
  | H a => simp [memKey_eq, lookupKey_eq, Finmap.lookup, AList.lookup]

def remove (xs : List Key) (key : Key) : List Key :=
  if h : xs.length = 0 then
    []
  else
    (if xs[0]'(by omega) = key then [] else [xs[0]'(by omega)]) ++
        remove (xs.drop 1) key
termination_by xs.length
decreasing_by simp; omega

def keraseKey {V : Type} (k : Key) :
    List (Sigma fun _ : Key => V) → List (Sigma fun _ : Key => V)
  | [] => []
  | e :: l => if keyEq e.1 k then l else e :: keraseKey k l

theorem keraseKey_eq {V : Type} (k : Key) (l : List (Sigma fun _ : Key => V)) :
    keraseKey k l = l.kerase k := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    by_cases h : a = k
    · subst h
      have : keyEq a a = true := (keyEq_iff a a).2 rfl
      simp [keraseKey, this]
    · have hf : keyEq a k = false := by
        cases hk : keyEq a k
        · rfl
        · exact absurd ((keyEq_iff _ _).1 hk) h
      have hk := List.kerase_cons_ne (s := (⟨a, b⟩ : Sigma fun _ : Key => V))
        (l := l) (Ne.symm h)
      simp [keraseKey, hf, ih, hk]

def eraseKey {V : Type} (m : Dafny.Map Key V) (k : Key) : Dafny.Map Key V :=
  Finmap.liftOn (β := fun _ : Key => V) m
    (fun t => AList.toFinmap ⟨keraseKey k t.entries, by
      rw [keraseKey_eq]; exact t.nodupKeys.kerase k⟩)
    (fun a b p => by
      apply AList.toFinmap_eq.2
      simp only [keraseKey_eq]
      exact List.Perm.kerase a.nodupKeys p)

theorem eraseKey_eq {V : Type} (m : Dafny.Map Key V) (k : Key) :
    eraseKey m k = m.erase k := by
  induction (m : Finmap (fun _ : Key => V)) using Finmap.induction_on with
  | H t =>
    simp only [eraseKey, Dafny.Map.erase, Finmap.erase_toFinmap]
    apply AList.toFinmap_eq.2
    simp [AList.erase, keraseKey_eq]

def removeKey (xs : List Key) (key : Key) : List Key :=
  match xs with
  | [] => []
  | x :: t => if keyEq x key then removeKey t key else x :: removeKey t key

theorem removeKey_eq (xs : List Key) (key : Key) :
    removeKey xs key = remove xs key := by
  induction xs with
  | nil => rw [remove]; rfl
  | cons x t ih =>
    rw [remove]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    by_cases h : x = key
    · subst h
      have : keyEq x x = true := (keyEq_iff x x).2 rfl
      simp [removeKey, this, ih]
    · have hf : keyEq x key = false := by
        cases hk : keyEq x key
        · rfl
        · exact absurd ((keyEq_iff _ _).1 hk) h
      simp [removeKey, hf, h, ih]

def keyIn (k : Key) : List Key → Bool
  | [] => false
  | x :: xs => keyEq x k || keyIn k xs

theorem keyIn_eq (k : Key) (l : List Key) : keyIn k l = l.contains k := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [keyIn, ih, List.contains_cons]
    by_cases h : x = k
    · subst h; simp [keyEq]
    · have hf : keyEq x k = false := by
        cases hk : keyEq x k
        · rfl
        · exact absurd ((keyEq_iff _ _).1 hk) h
      have hb : (k == x) = false := by simp [Ne.symm h]
      simp [hf, hb]

@[inline] def keepFlight (slot : SeqNum) (keys : List Key)
    (e : Sigma fun _ : Key => SeqNum) : Bool :=
  !(e.2 == slot && !keyIn e.1 keys)

def memNatList (a : Nat) : List Nat → Bool
  | [] => false
  | x :: t => x == a || memNatList a t

theorem memNatList_iff (a : Nat) (l : List Nat) :
    memNatList a l = decide (a ∈ l) := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [memNatList, ih, List.mem_cons]
    by_cases h : x = a
    · subst h; simp
    · simp [h, Ne.symm h]

def memNatFinset (a : Nat) (s : Finset Nat) : Bool :=
  Quot.liftOn s.val (fun l => memNatList a l)
    (fun l1 l2 h => by
      simp only [memNatList_iff]
      exact decide_eq_decide.mpr (List.Perm.mem_iff h))

theorem memNatFinset_iff (a : Nat) (s : Finset Nat) :
    memNatFinset a s = decide (a ∈ s) := by
  rcases s with ⟨v, hv⟩
  induction v using Quot.ind with
  | mk l =>
    simp only [memNatFinset, Quot.liftOn, memNatList_iff]
    rfl

def allHold (fs : List Future) : Future :=
  fun () => decide (∀ i (h : i < fs.length), fs[i] () = true)

def pp0 : CoreAPI.Parameters :=
  { dir := default, duration := 0, capacity := 0, allotment := 0, vduration :=
      0, leader0 := 0,
    id := 0, period := 0, window := 0, issuers := 0, ppspeculate := 0 }

instance instIds : ProofBuilder.Params.Ids CoreAPI.Parameters :=
  ⟨CoreAPI.Parameters.dir, CoreAPI.Parameters.id⟩

theorem implParamsOk_of_ui {dir : Runtime.Directory}
    {params : List (Option CoreAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) : implParamsOkAt dir params :=
  h

end CoreImplementation
