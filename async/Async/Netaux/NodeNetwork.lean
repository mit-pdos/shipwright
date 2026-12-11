import Async.Network
import Async.NodeRuntime
import Framework.Netaux.NodeNetwork

open Runtime (NodeID Message Signature)
open EnumeratedNetwork (Envelope)

namespace Dafny.Map

variable {K K' V : Type} [DecidableEq K] [DecidableEq K']

theorem get?_rekey_eq_some (m : Dafny.Map K V) (f : K → Option K')
    (hf : ∀ a b k, f a = some k → f b = some k → a = b) (k' : K') (v : V) :
    (m.rekey f hf).get? k' = some v ↔ ∃ k, f k = some k' ∧
      m.get? k = some v := by
  have hl : ∀ (mm : Dafny.Map K V) k w, mm.get? k = some w ↔
      (⟨k, w⟩ : Σ _ : K, V) ∈ mm.entries := fun mm k w => by
    rw [← Option.mem_def]; exact Finmap.mem_lookup_iff
  have hl' : (m.rekey f hf).get? k' = some v ↔
      (⟨k', v⟩ : Σ _ : K', V) ∈ (m.rekey f hf).entries := by
    rw [← Option.mem_def]; exact Finmap.mem_lookup_iff
  rw [hl']
  show (⟨k', v⟩ : Σ _ : K', V) ∈ Multiset.filterMap _ m.entries ↔ _
  rw [Multiset.mem_filterMap]
  constructor
  · rintro ⟨e, he, hfe⟩
    cases h : f e.1 with
    | none => rw [h] at hfe; cases hfe
    | some k =>
      rw [h] at hfe
      simp only [Option.map_some, Option.some.injEq, Sigma.mk.injEq] at hfe
      obtain ⟨rfl, hv⟩ := hfe
      refine ⟨e.1, h, ?_⟩
      rw [heq_iff_eq] at hv
      subst hv
      exact (hl m e.1 e.2).2 he
  · rintro ⟨k, hk, hm⟩
    exact ⟨⟨k, v⟩, (hl m k v).1 hm, by simp [hk]⟩

theorem get?_rekey_of (m : Dafny.Map K V) (f : K → Option K')
    (hf : ∀ a b k, f a = some k → f b = some k → a = b) {k : K} {k' : K'}
    (hk : f k = some k') : (m.rekey f hf).get? k' = m.get? k := by
  apply Option.ext
  intro v
  rw [get?_rekey_eq_some]
  constructor
  · rintro ⟨k₀, hk₀, hv⟩
    rw [hf k₀ k k' hk₀ hk] at hv
    exact hv
  · intro hv
    exact ⟨k, hk, hv⟩

theorem get?_rekey_none (m : Dafny.Map K V) (f : K → Option K')
    (hf : ∀ a b k, f a = some k → f b = some k → a = b) {k' : K'}
    (hk : ∀ k, f k ≠ some k') : (m.rekey f hf).get? k' = none := by
  cases h : (m.rekey f hf).get? k' with
  | none => rfl
  | some v =>
    obtain ⟨k, hk', -⟩ := (get?_rekey_eq_some m f hf k' v).1 h
    exact absurd hk' (hk k)

end Dafny.Map

namespace Async.Network

open Runtime.Directory (Indexed)

noncomputable def nodeVerifyShare {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (shared : Finset Envelope) : NodeRuntime.Verifier :=
  fun src msg s =>
    if src < honest.length then verifyShare crypto honest shared src msg s
    else { force := fun () => false }

noncomputable def nodeProcedures {Nonce : Type} (crypto : Cryptosystem Nonce)
    (d : Indexed) (honest : List Bool) (signed shared : Finset Envelope) :
    NodeRuntime.Procedures Buffer LazySignature :=
  { sign := Async.Network.sign,
    verify := EnumeratedNetwork.nodeVerify crypto.toCryptosystem honest signed,
    hash := crypto.hash,
    transmit := d.transmitter Async.Network.transmit,
    threshold :=
      { signShare := Async.Network.signShare,
        verifyShare := nodeVerifyShare crypto honest shared,
        combine := combine crypto honest shared,
        verifyThreshold := verifyThreshold crypto honest shared } }

theorem verifier_verifyShareKey {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Addresses crypto.members} (honest : List Bool)
    (shared : Finset Envelope) (d : Indexed)
    (hd : crypto.directory addr = d.dir) (hn : d.size = honest.length) :
    d.verifier (verifyShareKey crypto honest shared) =
      nodeVerifyShare crypto honest shared := by
  have hm := EnumeratedNetwork.Cryptosystem.members_eq_of_directory hd
  funext src msg s
  simp only [Indexed.verifier, nodeVerifyShare]
  by_cases h : src < d.entries.size
  · have h' : src < honest.length := by rw [← hn]; exact h
    simp only [h, ↓reduceDIte, h', ↓reduceIte, verifyShareKey, hm,
      Indexed.rank?_fst]
  · have h' : ¬ src < honest.length := by rw [← hn]; exact h
    simp only [h, ↓reduceDIte, h', ↓reduceIte]

theorem get?_rekey_keyAt {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Addresses crypto.members} (d : Indexed)
    (hd : crypto.directory addr = d.dir)
    (shares : Dafny.Map NodeID Signature) (i : NodeID) :
    ((shares.rekey (NodeRuntime.keyAt d) (NodeRuntime.keyAt_inj d)).rekey
        crypto.members.rank? (rank?_inj crypto.members)).get? i =
      if i < d.size then shares.get? i else none := by
  have hm := EnumeratedNetwork.Cryptosystem.members_eq_of_directory hd
  split
  · rename_i h
    have hk : NodeRuntime.keyAt d i = some (d.entries[i]'h).1 := by
      simp only [NodeRuntime.keyAt, Indexed.size] at h ⊢; simp [h]
    have hr : crypto.members.rank? (d.entries[i]'h).1 = some i := by
      rw [hm]; exact d.rank?_fst i h
    rw [Dafny.Map.get?_rekey_of _ _ _ hr, Dafny.Map.get?_rekey_of _ _ _ hk]
  · rename_i h
    apply Dafny.Map.get?_rekey_none
    intro k hk
    have hk' := Runtime.Members.key?_rank? hk
    rw [hm] at hk'
    have hl : i < d.dir.ranked.length := by
      have := List.getElem?_eq_some_iff.1 hk'
      exact this.1
    rw [d.length_ranked] at hl
    exact h hl

theorem combiner_combineKey {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Addresses crypto.members} (honest : List Bool)
    (shared : Finset Envelope) (d : Indexed)
    (hd : crypto.directory addr = d.dir) (hn : d.size = honest.length) :
    NodeRuntime.combiner d (combineKey crypto honest shared) =
      combine crypto honest shared := by
  funext msg shares
  simp only [NodeRuntime.combiner, combineKey, combine]
  have hg := get?_rekey_keyAt crypto d hd shares
  congr 3
  ext i
  simp only [Finset.mem_filter, Dafny.Map.mem_keys,
    Dafny.Map.mem_iff_get?_isSome, hg]
  constructor
  · rintro ⟨-, hi, s, hs, hv⟩
    have hi' : i < d.size := by rw [hn]; exact hi
    simp only [hi', ↓reduceIte] at hs
    exact ⟨by rw [hs]; rfl, hi, s, hs, hv⟩
  · rintro ⟨-, hi, s, hs, hv⟩
    have hi' : i < d.size := by rw [hn]; exact hi
    simp only [hi', ↓reduceIte]
    exact ⟨by rw [hs]; rfl, hi, s, hs, hv⟩

theorem procedures_atNodes {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : Addresses crypto.members} (honest : List Bool)
    (signed shared : Finset Envelope) (d : Indexed)
    (hd : crypto.directory addr = d.dir) (hn : d.size = honest.length) :
    (procedures crypto honest signed shared).atNodes d =
      nodeProcedures crypto d honest signed shared := by
  simp only [Async.Runtime.Procedures.atNodes, Async.Runtime.Threshold.atNodes,
    procedures, nodeProcedures,
    EnumeratedNetwork.verifier_verifyKey crypto.toCryptosystem honest signed d
      hd hn,
    verifier_verifyShareKey crypto honest shared d hd hn,
    combiner_combineKey crypto honest shared d hd hn]

theorem transmitMessages_address! {Nonce : Type} (crypto : Cryptosystem Nonce)
    (addr : Addresses crypto.members) (d : Indexed)
    (hd : crypto.directory addr = d.dir) {i : NodeID} (h : i < d.size)
    (msg : Message) (sigs : List LazySignature) (src : Nat) :
    transmitMessages crypto addr {⟨d.address! i, msg, sigs⟩} src =
      {⟨i, src, msg, sigs⟩} := by
  simp only [transmitMessages, Finset.singleton_biUnion,
    EnumeratedNetwork.resolve_address! crypto.toCryptosystem addr d hd h]

theorem verifyShareKey_congr {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (s1 s2 : Finset Envelope) (pk : Runtime.PublicKey)
    (msg : Message) (s : Signature)
    (h : ∀ src, verifyShare crypto honest s1 src msg s () =
      verifyShare crypto honest s2 src msg s ()) :
    verifyShareKey crypto honest s1 pk msg s () =
      verifyShareKey crypto honest s2 pk msg s () := by
  unfold verifyShareKey
  cases crypto.members.rank? pk with
  | some src => exact h src
  | none => rfl

theorem atNodes_verifyShare_congr {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (s1 s2 : Finset Envelope) (d : Indexed)
    (i : NodeID) (msg : Message) (s : Signature)
    (h : ∀ src, verifyShare crypto honest s1 src msg s () =
      verifyShare crypto honest s2 src msg s ()) :
    d.verifier (verifyShareKey crypto honest s1) i msg s () =
      d.verifier (verifyShareKey crypto honest s2) i msg s () := by
  simp only [Indexed.verifier]
  split
  · exact verifyShareKey_congr crypto honest s1 s2 _ msg s h
  · rfl

end Async.Network
