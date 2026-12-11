import Lib4.Epochs.Spec
import Framework.HonestNodeProof

open Runtime (NodeID)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractEpochs

variable {Private Message Nonce : Type}

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get! = initNode := by
  simp only [InitNodes, forall_honestNode_iff_get!]

theorem allVoted_iff (nodes : List (Option Node)) (epoch : Nat) :
    AllVoted nodes epoch ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
        epoch ∈ nodes[id]!.get!.voted := by
  simp only [AllVoted, forall_honestNode_iff_get!]

theorem recordsAuthentic_iff (st : State Private) (epoch : Nat)
    (recs : Records) :
    RecordsAuthentic st epoch recs ↔
        ∀ i : Nat, i < recs.length ∧ recs[i]!.1 < st.nodes.length ∧
            st.nodes[recs[i]!.1]!.isSome = true →
          recs[i]!.1 ∈ st.extra.cast epoch ∧
          (st.extra.cast epoch).get! recs[i]!.1 = recs[i]!.2 := by
  unfold RecordsAuthentic
  refine forall_congr' fun i => ?_
  rw [honestNode_iff_guard]

theorem honestCastAt_iff (st : State Private) (e : Nat) : HonestCastAt st e ↔
        ∃ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
          h ∈ st.extra.cast e := by
  unfold HonestCastAt
  refine exists_congr fun h => ?_
  rw [exists_and_right, honestNode_iff_guard, and_assoc]

theorem nextBase_old (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) :
    nextBase pcall crypto codec st tr = (match tr.base with
      | .global _ => st.extra
      | .local_ dest _ _ =>
        if ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) then
          st.extra
        else
          nextExtra pcall crypto codec st tr) := by
  unfold nextBase
  cases h : tr.base with
  | global g => rfl
  | local_ dest ctx l =>
    simp only [ifHonest_eq_ite_get!]
    by_cases hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · rw [ite_eq_left hg, ite_eq_right (not_not.2 hg)]
    · rw [ite_eq_right hg, ite_eq_left hg]

theorem nextCast_old (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) : nextCast pcall crypto codec st tr =
      (match tr.base with
        | .local_ dest ctx _ =>
          if ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) then
            st.extra.cast
          else
            let node := st.nodes[dest]!.get!
            let voted := nextVoted pcall crypto codec st.extra.priv node tr
            fun (e : Nat) =>
              if e ∈ voted ∧ e ∉ node.voted then
                (st.extra.cast e).insert dest (ctx.summary e)
              else st.extra.cast e
        | .global _ =>
          st.extra.cast) := by
  unfold nextCast
  cases h : tr.base with
  | global g => rfl
  | local_ dest ctx l =>
    simp only [ifHonest_eq_ite_get!]
    by_cases hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · rw [ite_eq_left hg, ite_eq_right (not_not.2 hg)]
    · rw [ite_eq_right hg, ite_eq_left hg]

end AbstractEpochs
