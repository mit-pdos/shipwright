import Async.Network
import Framework.Std.Program.RuntimeLibrary
import Framework.NodeRuntime

open Runtime (NodeID)
open Async.Network (Buffer LazySignature)

namespace Async.LibraryFacts

theorem transmitter_union (d : Runtime.Directory.Indexed) (buf : Buffer)
    (i : NodeID) (msg : Runtime.Message) (sigs : List LazySignature) :
    d.transmitter Network.transmit buf i msg sigs =
      buf ∪ d.transmitter Network.transmit ∅ i msg sigs := by
  simp only [Runtime.Directory.Indexed.transmitter]
  split
  · simp [Network.transmit]
  · simp

theorem transmitter_mem (d : Runtime.Directory.Indexed) (i : NodeID)
    (msg : Runtime.Message) (sigs : List LazySignature)
    (tx : Network.Transmission)
    (h : tx ∈ d.transmitter Network.transmit ∅ i msg sigs) :
    tx.msg = msg ∧ tx.sigs = sigs := by
  simp only [Runtime.Directory.Indexed.transmitter] at h
  split at h
  · simp only [Network.transmit, Finset.empty_union, Finset.mem_singleton] at h
    subst h; exact ⟨rfl, rfl⟩
  · simp at h

theorem transmitAll_node (d : Runtime.Directory.Indexed) (buf : Buffer)
    (msg : Runtime.Message) (sigs : List LazySignature) (num : NodeID)
    (h : num ≤ d.size) :
    RuntimeLibrary.transmitAll (d.transmitter Network.transmit) buf msg sigs
        num = buf ∪ Dafny.Set.ofFn num
        (fun id => ({ dest := d.address! id, msg := msg, sigs := sigs } :
        Network.Transmission)) := by
  revert h
  induction num generalizing buf with
  | zero => intro _; unfold RuntimeLibrary.transmitAll; simp [Dafny.Set.ofFn]
  | succ k ih =>
    intro h
    unfold RuntimeLibrary.transmitAll
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.succ_sub_one]
    have hk : k < d.size := by unfold Runtime.NodeID at *; omega
    have ht : d.transmitter Network.transmit buf k msg sigs =
        Network.transmit buf (d.address! k) msg sigs := by
      simp only [Runtime.Directory.Indexed.transmitter,
        Runtime.Directory.Indexed.size, Runtime.Directory.Indexed.address!]
          at hk ⊢
      simp only [hk, ↓reduceDIte, getElem!_pos d.entries k hk]
    rw [ht, ih _ (Nat.le_of_lt hk)]
    simp [Network.transmit, Dafny.Set.ofFn, Finset.range_add_one,
        Finset.image_insert]

theorem transmitAll_transmitter_union (d : Runtime.Directory.Indexed)
    (buf : Buffer) (msg : Runtime.Message) (sigs : List LazySignature)
    (num : NodeID) : RuntimeLibrary.transmitAll (d.transmitter Network.transmit)
        buf msg sigs num = buf ∪ RuntimeLibrary.transmitAll
        (d.transmitter Network.transmit) ∅ msg sigs num := by
  induction num generalizing buf with
  | zero => unfold RuntimeLibrary.transmitAll; simp
  | succ k ih =>
    unfold RuntimeLibrary.transmitAll
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.succ_sub_one]
    rw [ih, ih (d.transmitter Network.transmit ∅ k msg sigs),
      transmitter_union, Finset.union_assoc]

theorem transmitAll_transmitter_mem (d : Runtime.Directory.Indexed)
    (msg : Runtime.Message) (sigs : List LazySignature) (num : NodeID)
    (tx : Network.Transmission) (h : tx ∈ RuntimeLibrary.transmitAll
        (d.transmitter Network.transmit) ∅ msg sigs num) :
    tx.msg = msg ∧ tx.sigs = sigs := by
  induction num with
  | zero => unfold RuntimeLibrary.transmitAll at h; simp at h
  | succ k ih =>
    unfold RuntimeLibrary.transmitAll at h
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.succ_sub_one] at h
    rw [transmitAll_transmitter_union, Finset.mem_union] at h
    rcases h with h | h
    · exact transmitter_mem d k msg sigs tx h
    · exact ih h

end Async.LibraryFacts
