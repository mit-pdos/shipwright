import Server.Rsm
import Framework.Dafny.Bytes
import Lib4.Top.Proof

namespace Server

def be8 (x : Nat) : List UInt8 :=
  (List.range 8).map fun i => ((x >>> (8 * (7 - i))) % 256).toUInt8

@[simp] theorem length_be8 (x : Nat) : (be8 x).length = 8 := by simp [be8]

theorem toList_putU64 (b : ByteArray) (x : Nat) :
    (putU64 b x).data.toList = b.data.toList ++ be8 x := by
  simp [putU64, be8, List.range_succ]

theorem get!_toList (b : ByteArray) (i : Nat) :
    b.get! i = (b.data.toList[i]?).getD 0 := by
  cases b; simp [ByteArray.get!, getElem!_def]; rfl

theorem getBE_eq (b : ByteArray) (pre post : List UInt8) (x : Nat)
    (h : b.data.toList = pre ++ be8 x ++ post) :
    getBE b pre.length 8 = x % 2 ^ 64 := by
  have hb : ∀ i < 8, b.get! (pre.length + i) =
      ((x >>> (8 * (7 - i))) % 256).toUInt8 := by
    intro i hi
    rw [get!_toList, h, List.append_assoc,
        List.getElem?_append_right (by omega)]
    rw [List.getElem?_append_left (by simp; omega)]
    simp [be8, hi]
  have h0 := hb 0 (by omega)
  simp only [Nat.add_zero] at h0
  simp [getBE, List.range_succ, hb, h0, Nat.shiftRight_eq_div_pow]
  omega

theorem getU64_eq (b : ByteArray) (pre post : List UInt8) (x : UInt64)
    (h : b.data.toList = pre ++ be8 x.toNat ++ post) :
    getU64 b pre.length = x := by
  simp [getU64, getBE_eq b pre post x.toNat h]

theorem size_eq (b : ByteArray) (l : List UInt8) (h : b.data.toList = l) :
    b.size = l.length := by
  rw [← ByteArray.length_toList, h]

theorem get!_eq (b : ByteArray) (x : UInt8) (l : List UInt8)
    (h : b.data.toList = x :: l) : b.get! 0 = x := by
  simp [get!_toList, h]

theorem invertible_of {V U : Type} {_ : DecidableEq V} (c : Codec.Codec V U)
    (h : ∀ x, c.dec (c.enc x) = some x) : Codec.Invertible c := by
  intro x; simp [Codec.invertibleFor, h]

theorem decodeTransaction_encode (tx : Transaction) :
    decodeTransaction (encodeTransaction tx) = some tx := by
  cases tx with
  | read => decide
  | pay d a =>
    have hl : (encodeTransaction (.pay d a)).data.toList =
        [1] ++ be8 a.toNat ++ d.bytes.data.toList := by
      simp [encodeTransaction, toList_putU64]
    have hs := size_eq _ _ hl
    have h0 := get!_eq _ 1 _ hl
    have ha := getU64_eq _ [1] d.bytes.data.toList a hl
    simp at hs ha
    have hx : (encodeTransaction (.pay d a)).extract 9
        (8 + d.bytes.size + 1) = d.bytes :=
      ByteArray.ext_toList (by simp [hl])
    simp [decodeTransaction, hs, h0, ha, hx]

theorem decodeReceipt_encode (r : Receipt) :
    decodeReceipt (encodeReceipt r) = some r := by
  cases r with
  | processed ok => cases ok <;> decide
  | status a =>
    have hl : (encodeReceipt (.status a)).data.toList = [0] ++ be8 a.toNat := by
      simp [encodeReceipt, toList_putU64]
    have hs := size_eq _ _ hl
    have h0 := get!_eq _ 0 _ hl
    have ha := getU64_eq _ [0] [] a (by simpa using hl)
    simp at hs ha
    simp [decodeReceipt, hs, h0, ha]

def keyBytes (k : Runtime.PublicKey) : List UInt8 :=
  (StreamCodec.encodeNat k.bytes.size).data.toList ++ k.bytes.data.toList

theorem toList_putKey (b : ByteArray) (k : Runtime.PublicKey) :
    (putKey b k).data.toList = b.data.toList ++ keyBytes k := by
  simp [putKey, keyBytes]

theorem getKey?_eq (b : ByteArray) (k : Runtime.PublicKey) (post : List UInt8)
    (h : b.data.toList = keyBytes k ++ post) :
    getKey? b = some (k, post.toByteArray) := by
  have hb : b = StreamCodec.encodeNat k.bytes.size ++
      (k.bytes ++ post.toByteArray) :=
    ByteArray.ext_toList (by simp [h, keyBytes])
  rw [hb, getKey?, StreamCodec.decodeNat_encodeNat_append]
  have hk : (k.bytes ++ post.toByteArray).extract 0 k.bytes.size = k.bytes :=
    ByteArray.ext_toList (by simp)
  have hr : (k.bytes ++ post.toByteArray).extract k.bytes.size
      (k.bytes.size + post.length) = post.toByteArray :=
    ByteArray.ext_toList (by simp)
  simp [hk, hr]

def balBytes (l : List (Runtime.PublicKey × UInt64)) : List UInt8 :=
  l.flatMap fun (k, a) => be8 a.toNat ++ keyBytes k

theorem toList_foldl_bal (l : List (Runtime.PublicKey × UInt64))
    (b : ByteArray) :
    (l.foldl (fun buf (k, a) => putKey (putU64 buf a.toNat) k)
      b).data.toList = b.data.toList ++ balBytes l := by
  induction l generalizing b with
  | nil => simp [balBytes]
  | cons p l ih => simp [ih, toList_putKey, toList_putU64, balBytes]

theorem getBalEntries_eq (l : List (Runtime.PublicKey × UInt64))
    (acc : List (Runtime.PublicKey × UInt64)) (b : ByteArray)
    (h : b.data.toList = balBytes l) :
    getBalEntries acc l.length b = some (acc.reverse ++ l) := by
  induction l generalizing acc b with
  | nil =>
    have hs := size_eq _ _ h
    simp [balBytes] at hs
    simp [getBalEntries, hs]
  | cons p l ih =>
    have hl : b.data.toList = [] ++ be8 p.2.toNat ++ (keyBytes p.1 ++
        balBytes l) := by simp [h, balBytes]
    have hs := size_eq _ _ hl
    have ha := getU64_eq _ [] _ p.2 hl
    simp at hs ha
    have hk := getKey?_eq (b.extract 8 b.size) p.1 (balBytes l)
      (by simp [hl]; omega)
    have hr := ih ((p.1, p.2) :: acc) (balBytes l).toByteArray (by simp)
    simp only [List.length_cons, getBalEntries,
      show ¬ b.size < 8 by omega, ↓reduceIte, hk, ha, hr]
    simp

theorem sortedKeys_of_pairwise {K V} [LT K] [DecidableRel (α := K) (· < ·)]
    [DecidableEq K] [MapKey K]
    (l : List (K × V)) (h : l.Pairwise (·.1 < ·.1)) :
    AssocMap.sortedKeys l = true := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    match rest, h, ih with
    | [], _, _ => rfl
    | b :: rest, h, ih =>
      rw [List.pairwise_cons] at h
      simp [AssocMap.sortedKeys, h.1 b (by simp), ih h.2]

theorem ofList?_entries {K V} [LT K] [DecidableRel (α := K) (· < ·)]
    [DecidableEq K] [MapKey K]
    (m : AssocMap K V) : AssocMap.ofList? m.entries = some m := by
  have h : AssocMap.sortedKeys m.entries = true ∧ m.entries.length < 2 ^ 64 :=
    ⟨sortedKeys_of_pairwise _ m.sorted, m.small⟩
  rw [AssocMap.ofList?, dite_eq_left_of_eq_true (eq_true h)]
  simp [AssocMap.entries]

theorem decodeBalances_encode (m : Balances) :
    decodeBalances (encodeBalances m) = some m := by
  have hl : (encodeBalances m).data.toList =
      [] ++ be8 m.entries.length ++ balBytes m.entries := by
    simp [encodeBalances, AssocMap.toList, toList_foldl_bal, toList_putU64,
      -Array.foldl_toList]
  have hs := size_eq _ _ hl
  have hn := getBE_eq _ [] _ _ hl
  simp at hs hn
  have hp := getBalEntries_eq m.entries [] ((encodeBalances m).extract 8
    (encodeBalances m).size) (by simp [hl]; omega)
  have hlen : m.entries.length % 18446744073709551616 = m.entries.length :=
    Nat.mod_eq_of_lt m.small
  simp only [decodeBalances, show ¬ (encodeBalances m).size < 8 by omega,
    ↓reduceIte, hn, hlen, hp]
  exact ofList?_entries m

theorem ofBytes?_bytes (v : Blob) : Blob.ofBytes? v.bytes = some v := by
  simp [Blob.ofBytes?, show v.bytes.size < 18446744073709551616 from v.small]

theorem decodeKVOp_encode (op : KVOp) :
    decodeKVOp (encodeKVOp op) = some op := by
  cases op with
  | read k =>
    have hl : (encodeKVOp (.read k)).data.toList = [0] ++ be8 k.toNat := by
      simp [encodeKVOp, toList_putU64]
    have hs := size_eq _ _ hl
    have h0 := get!_eq _ 0 _ hl
    have hk := getU64_eq _ [0] [] k (by simpa using hl)
    simp at hs hk
    simp [decodeKVOp, hs, h0, hk]
  | write v =>
    have hl : (encodeKVOp (.write v)).data.toList =
        1 :: v.bytes.data.toList := by simp [encodeKVOp]
    have hs := size_eq _ _ hl
    have h0 := get!_eq _ 1 _ hl
    simp at hs
    have hx : (encodeKVOp (.write v)).extract 1 (encodeKVOp (.write v)).size =
        v.bytes := ByteArray.ext_toList (by simp [hl, hs])
    have hne : encodeKVOp (.write v) ≠ ByteArray.empty := fun e => by
      simp [e] at hs
    simp [decodeKVOp, h0, hx, hne, ofBytes?_bytes]

def entryBytes (e : KVEntry) : List UInt8 :=
  be8 e.cnt.toNat ++ be8 e.val.bytes.size ++ e.val.bytes.data.toList

theorem toList_putEntry (b : ByteArray) (e : KVEntry) :
    (putEntry b e).data.toList = b.data.toList ++ entryBytes e := by
  simp [putEntry, putBytes, toList_putU64, entryBytes]

theorem getEntryAt_eq (b : ByteArray) (e : KVEntry) (pre post : List UInt8)
    (h : b.data.toList = pre ++ entryBytes e ++ post) :
    getEntryAt b pre.length = some (e, pre.length + (entryBytes e).length) := by
  have hs := size_eq _ _ h
  have hc := getU64_eq b pre (be8 e.val.bytes.size ++ e.val.bytes.data.toList ++
    post) e.cnt (by simp [h, entryBytes])
  have hn :=
    getBE_eq b (pre ++ be8 e.cnt.toNat) (e.val.bytes.data.toList ++ post)
    e.val.bytes.size (by simp [h, entryBytes])
  rw [Nat.mod_eq_of_lt e.val.small] at hn
  simp only [List.length_append, length_be8] at hn
  have hx : b.extract (pre.length + 16) (pre.length + 16 + e.val.bytes.size) =
      e.val.bytes := by
    apply ByteArray.ext_toList
    let A := pre ++ be8 e.cnt.toNat ++ be8 e.val.bytes.size
    have h' : b.data.toList = A ++ (e.val.bytes.data.toList ++ post) := by
      simp [A, h, entryBytes]
    have hA : pre.length + 16 = A.length := by simp [A]
    rw [ByteArray.toList_data_extract, h', hA,
      ← ByteArray.length_toList e.val.bytes,
      List.take_length_add_append, List.drop_left, List.take_left]
  simp [entryBytes] at hs
  have h1 : ¬ b.size < pre.length + 16 := by omega
  have h2 : ¬ b.size - (pre.length + 16) < e.val.bytes.size := by omega
  simp only [getEntryAt, hn, h1, h2, ↓reduceIte, hx, ofBytes?_bytes,
    Option.map_some, hc]
  simp [entryBytes]
  omega

def storeBytes (l : List (UInt64 × KVEntry)) : List UInt8 :=
  l.flatMap fun (k, e) => be8 k.toNat ++ entryBytes e

theorem toList_foldl_store (l : List (UInt64 × KVEntry)) (b : ByteArray) :
    (l.foldl (fun buf (k, e) => putEntry (putU64 buf k.toNat) e)
      b).data.toList = b.data.toList ++ storeBytes l := by
  induction l generalizing b with
  | nil => simp [storeBytes]
  | cons p l ih => simp [ih, toList_putU64, toList_putEntry, storeBytes]

theorem length_storeBytes (l : List (UInt64 × KVEntry)) :
    24 * l.length ≤ (storeBytes l).length := by
  induction l with
  | nil => simp [storeBytes]
  | cons p l ih => simp_all [storeBytes, entryBytes]; omega

theorem getKVEntries_eq (b : ByteArray) (l acc : List (UInt64 × KVEntry))
    (pre post : List UInt8) (h : b.data.toList = pre ++ storeBytes l ++ post) :
    getKVEntries b acc l.length pre.length =
      some (acc.reverse ++ l, pre.length + (storeBytes l).length) := by
  induction l generalizing acc pre with
  | nil => simp [getKVEntries, storeBytes]
  | cons p l ih =>
    have hs := size_eq _ _ h
    have hk := getU64_eq b pre (entryBytes p.2 ++ storeBytes l ++ post) p.1
      (by simp [h, storeBytes])
    have he := getEntryAt_eq b p.2 (pre ++ be8 p.1.toNat) (storeBytes l ++ post)
      (by simp [h, storeBytes])
    have hr := ih (p :: acc) (pre ++ be8 p.1.toNat ++ entryBytes p.2)
      (by simp [h, storeBytes])
    simp only [List.length_append, length_be8] at he hr
    have h1 : ¬ b.size < pre.length + 8 := by
      simp [storeBytes, entryBytes] at hs; omega
    simp only [List.length_cons, getKVEntries, h1, ↓reduceIte, he, hk]
    rw [hr]
    simp [storeBytes]
    omega

theorem decodeKVStore_encode (m : KVStore) :
    decodeKVStore (encodeKVStore m) = some m := by
  have hl : (encodeKVStore m).data.toList =
      [] ++ be8 m.entries.length ++ storeBytes m.entries := by
    simp [encodeKVStore, AssocMap.toList, toList_foldl_store, toList_putU64,
      -Array.foldl_toList]
  have hs := size_eq _ _ hl
  have hn := getBE_eq _ [] _ _ hl
  have hp := getKVEntries_eq _ m.entries [] ([] ++ be8 m.entries.length) []
    (by simpa using hl)
  have hlen := length_storeBytes m.entries
  have hsm : m.entries.length < 18446744073709551616 := m.small
  simp at hs hn hp
  simp [decodeKVStore, hs, hn, Nat.mod_eq_of_lt hsm, hp, ofList?_entries]
  omega

theorem decodeKVResult_encode (r : KVResult) :
    decodeKVResult (encodeKVResult r) = some r := by
  cases r with
  | read ok e =>
    have hl : (encodeKVResult (.read ok e)).data.toList =
        [if ok then 1 else 0] ++ entryBytes e ++ [] := by
      simp [encodeKVResult, toList_putEntry]
    have hs := size_eq _ _ hl
    have h0 := get!_eq _ _ _ hl
    have he := getEntryAt_eq _ e _ _ hl
    simp at hs he
    cases ok <;> simp [decodeKVResult, hs, h0, he] <;> omega
  | write ok c =>
    have hl : (encodeKVResult (.write ok c)).data.toList =
        [if ok then 3 else 2] ++ be8 c.toNat ++ [] := by
      simp [encodeKVResult, toList_putU64]
    have hs := size_eq _ _ hl
    have h0 := get!_eq _ _ _ hl
    have hc := getU64_eq _ _ _ c hl
    simp at hs hc
    cases ok <;> simp [decodeKVResult, hs, h0, hc]

theorem kv_topLevel_proof (Nonce : Type) [Nonempty Nonce] :
    ∃ (P M : Type) (t : ProofBuilderImplementation.TopLevel _
      Nonce (RSMMain.Config (Rsm.toApp kvApplication).Machine RSMMain.Priv)
      (AbstractReplicationService.sig (PrivParams := RSMImplementation.Private) _
        P (Rsm.toApp kvApplication).toServiceType M)),
      t.cond.toDeploymentConditions = RSMMain.conditions ∧
      t.vx = AbstractReplicationService.behavior
        (Rsm.toApp kvApplication).toService ∧
      ProofBuilderImplementation.TopLevelStatement t ∧
      t.cond.checkParams = RSMMain.checkParameters ∧
      t.cond.makeRecord = RSMMain.makeRecord ∧
      t.prog.build = @RSMMain.build _ _ (Rsm.toApp kvApplication)
          (fun _ _ => Classical.propDecidable _)
          (fun _ _ => Classical.propDecidable _) kvApplication.init :=
  TopLevel.rsm_topLevel_proof Nonce _ _ (invertible_of _ decodeKVOp_encode)
    ⟨invertible_of _ decodeKVStore_encode,
        invertible_of _ decodeKVResult_encode⟩

theorem payments_topLevel_proof (Nonce : Type) [Nonempty Nonce]
    (init : Balances) :
    ∃ (P M : Type) (t : ProofBuilderImplementation.TopLevel _
      Nonce (RSMMain.Config (Rsm.toApp (paymentsApplication init)).Machine RSMMain.Priv)
      (AbstractReplicationService.sig (PrivParams := RSMImplementation.Private) _
        P (Rsm.toApp (paymentsApplication init)).toServiceType M)),
      t.cond.toDeploymentConditions = RSMMain.conditions ∧
      t.vx = AbstractReplicationService.behavior
        (Rsm.toApp (paymentsApplication init)).toService ∧
      ProofBuilderImplementation.TopLevelStatement t ∧
      t.cond.checkParams = RSMMain.checkParameters ∧
      t.cond.makeRecord = RSMMain.makeRecord ∧
      t.prog.build = @RSMMain.build _ _ (Rsm.toApp (paymentsApplication init))
          (fun _ _ => Classical.propDecidable _)
          (fun _ _ => Classical.propDecidable _) init :=
  TopLevel.rsm_topLevel_proof Nonce _ _
    (invertible_of _ decodeTransaction_encode)
    ⟨invertible_of _ decodeBalances_encode,
        invertible_of _ decodeReceipt_encode⟩

theorem decodeNullOp_encode (op : Blob) :
    Blob.ofBytes? ((nullApplication 0).enc op) = some op :=
  ofBytes?_bytes op

theorem decodeNullMachine_encode (m : Unit) :
    (nullApplication 0).decM ((nullApplication 0).encM m) = some m :=
  rfl

theorem decodeNullResult_encode (n : Nat) (r : Blob) :
    (nullApplication n).decR ((nullApplication n).encR r) = some r :=
  ofBytes?_bytes r

end Server
