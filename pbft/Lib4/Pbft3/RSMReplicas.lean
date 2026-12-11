import Lib4.Pbft3.RSMImplementation
import Framework.Linkaux.ZeroExtensionRanks

open Runtime (NodeID PublicKey)
open ZeroExtensionRanks

namespace RSMReplicas

theorem key?_key! (d : Runtime.Directory.Indexed) {i : Nat} (h : i < d.size) :
    d.dir.key? i = some (d.key! i) := by
  have h' : i < d.entries.size := h
  have hr : i < d.dir.ranked.length := d.length_ranked ▸ h'
  unfold Runtime.Members.key? Runtime.Directory.Indexed.key!
  rw [List.getElem?_eq_getElem hr, d.getElem_ranked i h', getElem!_pos d.entries i h']

theorem idOfKey?_eq_rank? (d : Runtime.Directory.Indexed)
    (k : Runtime.PublicKey) : d.idOfKey? k = d.dir.rank? k := by
  cases hr : d.dir.rank? k with
  | some i =>
    obtain ⟨hi, he⟩ :=
      List.getElem?_eq_some_iff.mp (Runtime.Members.key?_rank? hr)
    have hi' : i < d.entries.size := d.length_ranked ▸ hi
    rw [← he, d.getElem_ranked i hi']
    exact d.idOfKey?_getElem i hi'
  | none =>
    cases hj : d.idOfKey? k with
    | none => rfl
    | some j =>
      unfold Runtime.Directory.Indexed.idOfKey? at hj
      obtain ⟨hj', hjk, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hj
      simp only [beq_iff_eq] at hjk
      have := d.rank?_fst j hj'
      rw [hjk, hr] at this
      cases this

theorem idOfKey?_key! (dir R : Runtime.Directory.Indexed) {j : Nat}
    (hj : j < dir.size) :
    R.idOfKey? (dir.key! j) = toMember dir.dir R.dir j := by
  unfold toMember
  rw [key?_key! dir hj, Option.bind_some, idOfKey?_eq_rank?]

section
variable {Machine : Type}

theorem memberRank?_eq (p : RSMImplementation.ImplParameters Machine)
    (h : p.id < p.size) :
    RSMImplementation.memberRank? p =
      toMember p.dir.dir p.priv.replicas.dir p.id :=
  idOfKey?_key! p.dir p.priv.replicas h

theorem replicaIds_eq (p : RSMImplementation.ImplParameters Machine) :
    RSMImplementation.replicaIds p =
      (List.range p.size).filter
        (fun j => (toMember p.dir.dir p.priv.replicas.dir j).isSome) := by
  unfold RSMImplementation.replicaIds
  apply List.filter_congr
  intro j hj
  rw [idOfKey?_key! p.dir p.priv.replicas (List.mem_range.mp hj)]

@[simp] theorem pp_fe_replicas (p : RSMImplementation.ImplParameters Machine) :
    (RSMImplementation.pp p).1.replicas = RSMImplementation.replicaIds p := rfl

@[simp] theorem pp_members (p : RSMImplementation.ImplParameters Machine) :
    (RSMImplementation.pp p).2.members = p.priv.replicas.dir := rfl

theorem pp_member? (p : RSMImplementation.ImplParameters Machine) :
    (RSMImplementation.pp p).2.member? =
      (RSMImplementation.memberRank? p).map (RSMImplementation.stackAt p) := by
  unfold RSMImplementation.pp ZeroExtensionProgram.Record.member?
  cases RSMImplementation.memberRank? p <;> rfl

theorem pp_role_inl_iff (p : RSMImplementation.ImplParameters Machine)
    (h : p.id < p.size) :
    (∃ s, (RSMImplementation.pp p).2.role = .inl s) ↔
      (toMember p.dir.dir p.priv.replicas.dir p.id).isSome := by
  rw [← memberRank?_eq p h]
  unfold RSMImplementation.pp
  cases RSMImplementation.memberRank? p <;> simp

end

end RSMReplicas
