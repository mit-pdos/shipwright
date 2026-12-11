import Framework.EnumeratedNetwork
import Framework.Std.Program.RuntimeLibrary
import Framework.Netaux.NodeNetwork

open Runtime (NodeID Future)
open EnumeratedNetwork (Buffer)

namespace LibraryFacts

theorem transmitAll_node (d : Runtime.Directory.Indexed) (buf : Buffer)
    (msg : Runtime.Message) (sigs : List Runtime.Message) (num : NodeID)
    (h : num ≤ d.size) :
    RuntimeLibrary.transmitAll (EnumeratedNetwork.nodeTransmit d) buf msg sigs num =
      buf ∪ Dafny.Set.ofFn num
        (fun id => ({ dest := d.address! id, msg := msg, sigs := sigs } :
        EnumeratedNetwork.Transmission)) := by
  revert h
  induction num generalizing buf with
  | zero => intro _; unfold RuntimeLibrary.transmitAll; simp [Dafny.Set.ofFn]
  | succ k ih =>
    intro h
    unfold RuntimeLibrary.transmitAll
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.succ_sub_one]
    have hk : k < d.size := by unfold Runtime.NodeID at *; omega
    rw [EnumeratedNetwork.nodeTransmit_of_lt hk, ih _ (Nat.le_of_lt hk)]
    simp [EnumeratedNetwork.transmit, Dafny.Set.ofFn, Finset.range_add_one,
        Finset.image_insert]

theorem transmitAll_transmitter_union (d : Runtime.Directory.Indexed)
    (buf : Buffer)
    (msg : Runtime.Message) (sigs : List Runtime.Message) (num : NodeID) :
    RuntimeLibrary.transmitAll (d.transmitter EnumeratedNetwork.transmit)
        buf msg sigs num = buf ∪ RuntimeLibrary.transmitAll
        (d.transmitter EnumeratedNetwork.transmit) ∅ msg sigs num := by
  induction num generalizing buf with
  | zero => unfold RuntimeLibrary.transmitAll; simp
  | succ k ih =>
    unfold RuntimeLibrary.transmitAll
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.succ_sub_one]
    rw [ih, ih (d.transmitter EnumeratedNetwork.transmit ∅ k msg sigs),
      EnumeratedNetwork.transmitter_union, Finset.union_assoc]

theorem transmitAll_transmitter_mem (d : Runtime.Directory.Indexed)
    (msg : Runtime.Message) (sigs : List Runtime.Message) (num : NodeID)
    (tx : EnumeratedNetwork.Transmission) (h : tx ∈ RuntimeLibrary.transmitAll
        (d.transmitter EnumeratedNetwork.transmit) ∅ msg sigs num) :
    tx.msg = msg ∧ tx.sigs = sigs := by
  induction num with
  | zero => unfold RuntimeLibrary.transmitAll at h; simp at h
  | succ k ih =>
    unfold RuntimeLibrary.transmitAll at h
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.succ_sub_one] at h
    rw [transmitAll_transmitter_union, Finset.mem_union] at h
    rcases h with h | h
    · exact EnumeratedNetwork.transmitter_mem d k msg sigs tx h

    · exact ih h

end LibraryFacts
