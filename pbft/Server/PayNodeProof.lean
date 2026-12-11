import Server.PayCodec
import Server.Proof

namespace Server.PayCodec

open StreamCodec

theorem size_one (x : UInt8) : (ByteArray.mk #[x]).size = 1 := rfl

theorem extract_one (x : UInt8) (b : ByteArray) :
    (ByteArray.mk #[x] ++ b).extract 1 (ByteArray.mk #[x] ++ b).size = b :=
  ByteArray.ext_toList (by simp [size_one])

theorem decTx_encTx (tx : Transaction) : decTx (encTx tx) = some tx := by
  cases tx with
  | read_ => rfl
  | pay dest amt =>
    have hb : encTx (.pay dest amt) =
        ByteArray.mk #[1] ++ (encodeNat amt ++ dest.bytes) := by
      simp [encTx, ByteArray.append_assoc]
    have hs : (encTx (.pay dest amt)).size ≥ 1 := by
      rw [hb]; simp [size_one]
    have h0 : (encTx (.pay dest amt)).get! 0 = 1 := by
      rw [hb, get!_toList]; simp
    simp only [decTx, h0, hs]
    rw [hb, extract_one, decodeNat_encodeNat_append]
    simp

theorem decReceipt_encReceipt (r : Receipt) :
    decReceipt (encReceipt r) = some r := by
  cases r with
  | status amt =>
    have hb : encReceipt (.status amt) = ByteArray.mk #[0] ++ encodeNat amt := rfl
    have h0 : (encReceipt (.status amt)).get! 0 = 0 := by
      rw [hb, get!_toList]; simp
    have hs : (encReceipt (.status amt)).size ≥ 1 := by
      rw [hb]; simp [size_one]
    simp only [decReceipt, h0, hs]
    rw [hb, extract_one, decodeNat_encodeNat]
    simp
  | processed ok => cases ok <;> rfl

def entryBytes (l : List (Runtime.PublicKey × Nat)) : List UInt8 :=
  l.flatMap fun (k, a) => (encodeNat a).data.toList ++ keyBytes k

theorem toList_foldl_entries (l : List (Runtime.PublicKey × Nat))
    (b : ByteArray) :
    (l.foldl (fun buf (k, a) => putKey (buf ++ encodeNat a) k)
      b).data.toList = b.data.toList ++ entryBytes l := by
  induction l generalizing b with
  | nil => simp [entryBytes]
  | cons p l ih => simp [ih, toList_putKey, entryBytes]

theorem getEntries_eq (l : List (Runtime.PublicKey × Nat))
    (acc : List (Runtime.PublicKey × Nat)) (b : ByteArray)
    (h : b.data.toList = entryBytes l) :
    getEntries acc l.length b = some (acc.reverse ++ l) := by
  induction l generalizing acc b with
  | nil =>
    have hs := size_eq _ _ h
    simp [entryBytes] at hs
    simp [getEntries, hs]
  | cons p l ih =>
    have hb : b = encodeNat p.2 ++
        (keyBytes p.1 ++ entryBytes l).toByteArray :=
      ByteArray.ext_toList (by simp [h, entryBytes])
    have hk := getKey?_eq (keyBytes p.1 ++ entryBytes l).toByteArray p.1
      (entryBytes l) (by simp)
    have hr := ih ((p.1, p.2) :: acc) (entryBytes l).toByteArray (by simp)
    simp only [List.length_cons, getEntries]
    rw [hb, decodeNat_encodeNat_append]
    simp only [hk, hr]
    simp

theorem get?_foldl_insert (m : Balances) (l : List (Runtime.PublicKey × Nat))
    (hl : ∀ p ∈ l, p.2 = PaymentsAPI.lookup m p.1) (m0 : Balances)
    (k : Runtime.PublicKey) :
    (l.foldl (fun m (k, a) => Dafny.Map.insert m k a) m0).get? k =
      if k ∈ l.map Prod.fst then some (PaymentsAPI.lookup m k)
      else m0.get? k := by
  induction l generalizing m0 with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons]
    rw [ih (fun q hq => hl q (by simp [hq]))]
    have hp := hl p (by simp)
    by_cases hk : k ∈ l.map Prod.fst
    · simp [hk]
    · by_cases he : k = p.1
      · subst he; simp [hk, hp]
      · simp only [hk, he, ite_false, List.map_cons, List.mem_cons, false_or]
        rw [Dafny.Map.get?_insert_eq]; simp [he]

theorem ofEntries_entries (m : Balances) : ofEntries (entries m) = m := by
  apply Dafny.Map.ext; intro k
  rw [ofEntries, get?_foldl_insert m (entries m) (by simp [entries])]
  simp only [entries, List.map_map, Function.comp_def, List.map_id',
    Finset.mem_sort, Dafny.Map.mem_keys]
  split
  · rename_i hk
    rw [Dafny.Map.get_eq_get? m k hk]
    simp [PaymentsAPI.lookup, hk]
  · rename_i hk
    rw [(Dafny.Map.get?_eq_none_iff m k).2 hk]
    rfl

theorem decBal_encBal (m : Balances) : decBal (encBal m) = some m := by
  have hb : encBal m = encodeNat (entries m).length ++
      (entryBytes (entries m)).toByteArray :=
    ByteArray.ext_toList (by simp [encBal, toList_foldl_entries])
  rw [decBal, hb, decodeNat_encodeNat_append]
  simp only
  rw [getEntries_eq (entries m) [] _ (by simp)]
  simp [ofEntries_entries]

end Server.PayCodec

namespace Server

open PayCodec in
theorem simplePayNode_topLevel_proof (Nonce : Type) [Nonempty Nonce]
    (init : PaymentsAPI.Balances) :
    ∃ (P M : Type) (t : ProofBuilderImplementation.TopLevel _ Nonce
        (PaymentsMain.Config RSMMain.Priv)
        (AbstractSimplePayments.sig (PrivParams := RSMImplementation.Private)
          _ P M)),
      t.cond.toDeploymentConditions = PaymentsMain.conditions ∧
      t.vx = AbstractSimplePayments.behavior ∧
      ProofBuilderImplementation.TopLevelStatement t ∧
      t.cond.checkParams = PaymentsMain.checkParameters ∧
      t.cond.makeRecord = PaymentsMain.makeRecord ∧
      t.prog.build = PaymentsMain.build opcodec mcodec rcodec init :=
  TopLevel.simplePayments_topLevel_proof Nonce init opcodec mcodec rcodec
    (invertible_of _ decTx_encTx)
    ⟨invertible_of _ decBal_encBal, invertible_of _ decReceipt_encReceipt⟩

end Server
