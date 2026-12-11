import Async.Link.Abstract
import Async.Netaux.NodeNetwork

open Runtime (NodeID)
open Async.Network (Cryptosystem LazySignature)
open EnumeratedNetwork (Envelope)

namespace Async.PBLemmas

theorem verifyThreshold_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) {shared shared' : Finset Envelope}
    (hsub : shared ⊆ shared') (msg ts : Network.Message)
    (h : Network.verifyThreshold crypto honest shared msg ts () = true) :
    Network.verifyThreshold crypto honest shared' msg ts () = true := by
  unfold Network.verifyThreshold at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  obtain ⟨hts, S, hcard, hS⟩ := h
  exact ⟨hts, S, hcard, fun i hi =>
    ⟨(hS i hi).1, fun hh => hsub ((hS i hi).2 hh)⟩⟩

theorem mem_signedFilter {M : Type} (codec : Codec.Bytes M)
    (signed : Finset Envelope) (e : Envelope) :
    e ∈ ProofBuilder.signedFilter codec signed ↔
      e ∈ signed ∧ (codec.dec e.msg).isSome = true := by
  unfold _root_.ProofBuilder.signedFilter
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro h
    exact ⟨e, h, rfl⟩

theorem verify_signedFilter {M Nonce : Type} (codec : Codec.Bytes M)
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (signed : Finset Envelope) (src : NodeID) (msg : Network.Message)
    (hdec : (codec.dec msg).isSome = true) :
    Network.verify crypto honest (ProofBuilder.signedFilter codec signed) src
      msg = Network.verify crypto honest signed src msg := by
  funext s
  ext u
  simp only [Network.verify, EnumeratedNetwork.verify]
  rw [decide_eq_decide]
  simp only [mem_signedFilter, hdec, and_true]

theorem verifyShare_signedFilter {M Nonce : Type} (codec : Codec.Bytes M)
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (shared : Finset Envelope) (src : NodeID) (msg : Network.Message)
    (hdec : (codec.dec msg).isSome = true) :
    Network.verifyShare crypto honest (ProofBuilder.signedFilter codec shared)
      src msg = Network.verifyShare crypto honest shared src msg := by
  funext s
  ext u
  simp only [Network.verifyShare]
  rw [decide_eq_decide]
  simp only [mem_signedFilter, hdec, and_true]

theorem combine_signedFilter {M Nonce : Type} (codec : Codec.Bytes M)
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (shared : Finset Envelope) (msg : Network.Message)
    (hdec : (codec.dec msg).isSome = true) :
    Network.combine crypto honest (ProofBuilder.signedFilter codec shared)
      msg = Network.combine crypto honest shared msg := by
  funext shares
  unfold Network.combine
  simp only [verifyShare_signedFilter codec crypto honest shared _ msg hdec]

theorem verifyThreshold_signedFilter {M Nonce : Type} (codec : Codec.Bytes M)
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (shared : Finset Envelope) (msg : Network.Message)
    (hdec : (codec.dec msg).isSome = true) :
    Network.verifyThreshold crypto honest
      (ProofBuilder.signedFilter codec shared) msg =
      Network.verifyThreshold crypto honest shared msg := by
  funext ts
  ext u
  simp only [Network.verifyThreshold]
  rw [decide_eq_decide]
  simp only [mem_signedFilter, hdec, and_true]

theorem verifyKey_signedFilter {M Nonce : Type} (codec : Codec.Bytes M)
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (signed : Finset Envelope) (pk : Runtime.PublicKey) (msg : Network.Message)
    (hdec : (codec.dec msg).isSome = true) :
    Network.verifyKey crypto honest (ProofBuilder.signedFilter codec signed) pk
      msg = Network.verifyKey crypto honest signed pk msg := by
  funext s
  simp only [Network.verifyKey, EnumeratedNetwork.verifyKey]
  split
  · exact congrFun (verify_signedFilter codec crypto honest signed _ msg hdec) s
  · rfl

theorem verifyShareKey_signedFilter {M Nonce : Type} (codec : Codec.Bytes M)
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (shared : Finset Envelope) (pk : Runtime.PublicKey) (msg : Network.Message)
    (hdec : (codec.dec msg).isSome = true) :
    Network.verifyShareKey crypto honest
      (ProofBuilder.signedFilter codec shared)
      pk msg = Network.verifyShareKey crypto honest shared pk msg := by
  funext s
  simp only [Network.verifyShareKey]
  split
  · exact congrFun (verifyShare_signedFilter codec crypto honest shared _ msg
      hdec) s
  · rfl

theorem combineKey_signedFilter {M Nonce : Type} (codec : Codec.Bytes M)
    (crypto : Cryptosystem Nonce) (honest : List Bool)
    (shared : Finset Envelope) (msg : Network.Message)
    (hdec : (codec.dec msg).isSome = true) :
    Network.combineKey crypto honest (ProofBuilder.signedFilter codec shared)
      msg = Network.combineKey crypto honest shared msg := by
  funext shares
  simp only [Network.combineKey,
    combine_signedFilter codec crypto honest shared msg hdec]

theorem verifier_verifyKey_signedFilter {M Nonce : Type}
    (codec : Codec.Bytes M) (crypto : Cryptosystem Nonce) (honest : List Bool)
    (signed : Finset Envelope) (d : Runtime.Directory.Indexed) (i : NodeID)
    (msg : Network.Message) (hdec : (codec.dec msg).isSome = true) :
    d.verifier (Network.verifyKey crypto honest
      (ProofBuilder.signedFilter codec signed)) i msg =
      d.verifier (Network.verifyKey crypto honest signed) i msg := by
  funext s
  simp only [Runtime.Directory.Indexed.verifier]
  split
  · rw [verifyKey_signedFilter codec crypto honest signed _ msg hdec]
  · rfl

theorem verifier_verifyShareKey_signedFilter {M Nonce : Type}
    (codec : Codec.Bytes M) (crypto : Cryptosystem Nonce) (honest : List Bool)
    (shared : Finset Envelope) (d : Runtime.Directory.Indexed) (i : NodeID)
    (msg : Network.Message) (hdec : (codec.dec msg).isSome = true) :
    d.verifier (Network.verifyShareKey crypto honest
      (ProofBuilder.signedFilter codec shared)) i msg =
      d.verifier (Network.verifyShareKey crypto honest shared) i msg := by
  funext s
  simp only [Runtime.Directory.Indexed.verifier]
  split
  · rw [verifyShareKey_signedFilter codec crypto honest shared _ msg hdec]
  · rfl

theorem combiner_combineKey_signedFilter {M Nonce : Type}
    (codec : Codec.Bytes M) (crypto : Cryptosystem Nonce) (honest : List Bool)
    (shared : Finset Envelope) (d : Runtime.Directory.Indexed)
    (msg : Network.Message) (hdec : (codec.dec msg).isSome = true) :
    Async.NodeRuntime.combiner d (Network.combineKey crypto honest
      (ProofBuilder.signedFilter codec shared)) msg =
      Async.NodeRuntime.combiner d (Network.combineKey crypto honest shared)
        msg := by
  funext shares
  simp only [Async.NodeRuntime.combiner,
    combineKey_signedFilter codec crypto honest shared msg hdec]

end Async.PBLemmas
