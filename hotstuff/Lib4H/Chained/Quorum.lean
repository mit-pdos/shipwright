import Lib4H.Chained.Safety
import Lib4.Pbft3.ParamsQuorum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open ProtocolDefinitions (View)

namespace ChainedHotStuff

open AbstractChain (ChainWellFormed CommitsExtended CommitChain)

def honestC {APP : Type} (params : List (Option APP)) (i : Nat) : Prop :=
  ∃ p, HonestNode params i p

def quorumC {APP : Type} (params : List (Option APP)) (Q : Nat → Prop) : Prop :=
  ∃ S : Finset Nat, (∀ i ∈ S, Q i ∧ i < params.length) ∧
    Quorum.supermajority params.length S.card = true

theorem count_honestNodes {APP : Type} (l : List (Option APP)) :
    Partition.count (EnumeratedNetwork.honestNodes l) =
      ((Finset.range l.length).filter (fun i => l[i]!.isSome = true)).card := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have he : EnumeratedNetwork.honestNodes (a :: l) =
        a.isSome :: EnumeratedNetwork.honestNodes l := rfl
    rw [he, Partition.count_cons, ih, Finset.card_filter, Finset.card_filter,
      List.length_cons, Finset.sum_range_succ']
    simp [Nat.add_comm]

theorem card_add_card_le_inter {n : Nat} {A B : Finset Nat}
    (hA : A ⊆ Finset.range n) (hB : B ⊆ Finset.range n) :
    A.card + B.card ≤ (A ∩ B).card + n := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 : (A ∪ B).card ≤ n := by
    simpa using Finset.card_le_card (Finset.union_subset hA hB)
  omega

theorem quorumIntersect_concrete {APP : Type} {params : List (Option APP)}
    (h : ProofBuilder.Params.HonestQuorum params) :
    QuorumIntersect (honestC params) (quorumC params) := by
  intro Q₁ Q₂ ⟨S₁, hS₁, hc₁⟩ ⟨S₂, hS₂, hc₂⟩
  obtain ⟨H, hHd⟩ : ∃ H : Finset Nat,
      H = (Finset.range params.length).filter (fun i => params[i]!.isSome = true) :=
    ⟨_, rfl⟩
  have hH : Partition.count (EnumeratedNetwork.honestNodes params) = H.card := by
    rw [hHd]; exact count_honestNodes params
  have hHsub : H ⊆ Finset.range params.length := hHd ▸ Finset.filter_subset _ _
  unfold ProofBuilder.Params.HonestQuorum at h
  rw [hH] at h
  have hlen : (EnumeratedNetwork.honestNodes params).length = params.length := by
    simp [EnumeratedNetwork.honestNodes]
  rw [hlen] at h
  simp only [Quorum.supermajority, decide_eq_true_eq] at h hc₁ hc₂
  have sub : ∀ (S : Finset Nat) (Q : Nat → Prop), (∀ i ∈ S, Q i ∧ i < params.length) →
      S ⊆ Finset.range params.length :=
    fun S Q hS i hi => Finset.mem_range.2 (hS i hi).2
  have k1 := card_add_card_le_inter (sub S₁ Q₁ hS₁) (sub S₂ Q₂ hS₂)
  have k2 := card_add_card_le_inter
    ((Finset.inter_subset_left : S₁ ∩ S₂ ⊆ S₁).trans (sub S₁ Q₁ hS₁)) hHsub
  have hpos : 0 < (S₁ ∩ S₂ ∩ H).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
  rw [hHd] at hi
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨⟨h1, h2⟩, hl, hs⟩ := hi
  exact ⟨i, honestNode_iff_guard.2 ⟨hl, hs⟩, (hS₁ i h1).1,
    (hS₂ i h2).1⟩

theorem commitsExtended_chained_concrete {APP : Type} {params : List (Option APP)}
    (h : ProofBuilder.Params.HonestQuorum params) {s : State Nat}
    (hr : Reach (honestC params) (quorumC params) s) :
    CommitsExtended s.certified (committedB s.certified) :=
  commitsExtended_chained (quorumIntersect_concrete h) hr

theorem commitChain_chained_concrete {APP : Type} {params : List (Option APP)}
    (h : ProofBuilder.Params.HonestQuorum params) {s : State Nat}
    (hr : Reach (honestC params) (quorumC params) s) :
    CommitChain s.certified (committedB s.certified) :=
  commitChain_chained (quorumIntersect_concrete h) hr

theorem chainWellFormed_chained_concrete {APP : Type} {params : List (Option APP)}
    (h : ProofBuilder.Params.HonestQuorum params) {s : State Nat}
    (hr : Reach (honestC params) (quorumC params) s) :
    ChainWellFormed s.certified :=
  chainWellFormed_chained (quorumIntersect_concrete h) hr

end ChainedHotStuff
