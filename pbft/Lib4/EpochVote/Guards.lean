import Lib4.EpochVote.Spec
import Framework.HonestNodeProof

open Runtime (NodeID Signature)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractEpochVote

variable {Private Message : Type}

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get! = initNode := by
  simp only [InitNodes, forall_honestNode_iff_get!]

theorem castOf_get? (nodes : List (Option Node)) (k : Nat) :
    (castOf nodes).get? k = if k < nodes.length ∧ nodes[k]!.isSome = true ∧
      nodes[k]!.get!.voted.isSome = true then some nodes[k]!.get!.voted.get!
    else none := by
  simp only [castOf, Dafny.Map.get?_ofFinset, Finset.mem_filter, Finset.mem_range]

theorem castOf_init (nodes : List (Option Node)) (h : InitNodes nodes) :
    castOf nodes = Dafny.Map.empty := by
  ext k
  rw [castOf_get?, ite_eq_right_iff.2]
  · rfl
  · intro ⟨hk, hs, hv⟩
    rw [(initNodes_iff nodes).1 h k ⟨hk, hs⟩] at hv; simp [initNode] at hv

theorem castOf_step (nodes nodes' : List (Option Node)) (dest : Nat)
    (n n' : Node) (hl : nodes'.length = nodes.length) (hd : dest < nodes.length)
    (hn : nodes[dest]! = some n) (hn' : nodes'[dest]! = some n')
    (ho : ∀ k, k < nodes.length → k ≠ dest → nodes'[k]! = nodes[k]!)
    (hv : n.voted.isSome = true → n'.voted = n.voted) :
    castOf nodes' = if n.voted.isNone = true ∧ n'.voted.isSome = true then
        (castOf nodes).insert dest n'.voted.get! else castOf nodes := by
  ext k
  by_cases hk : k = dest
  · subst hk
    split_ifs with hc
    · rw [Dafny.Map.get?_insert, castOf_get?, hl, hn']; simp [hd, hc.2]
    · rw [castOf_get?, castOf_get?, hl, hn, hn']
      by_cases hv0 : n.voted.isSome = true
      · simp [hv hv0, hd]
      · have : ¬ n'.voted.isSome = true := fun h => hc ⟨by simpa using hv0, h⟩
        simp [hv0, this]
  · have : (if n.voted.isNone = true ∧ n'.voted.isSome = true then
        (castOf nodes).insert dest n'.voted.get! else castOf nodes).get? k =
          (castOf nodes).get? k := by
      split_ifs <;> simp [Dafny.Map.get?_insert_of_ne _ _ _ _ hk]
    rw [this, castOf_get?, castOf_get?, hl]
    by_cases hk' : k < nodes.length
    · rw [ho k hk' hk]
    · simp only [hk', false_and, ite_false]

theorem nodeTickOk_iff (st : State Private) (id : NodeID) :
    NodeTickOk st id ↔ (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
        st.nodes[id]!.get!.voted.isSome = true →
      st.time ≤ st.nodes[id]!.get!.time + st.delay) := by
  unfold NodeTickOk
  rw [forall_honestNode_iff_get! st.nodes id (fun n => n.voted.isSome = true →
    st.time ≤ n.time + st.delay)]
  constructor
  · intro h ⟨a, b, c⟩; exact h ⟨a, b⟩ c
  · intro h ⟨a, b⟩ c; exact h ⟨a, b, c⟩

theorem allVoted_iff (nodes : List (Option Node)) : AllVoted nodes ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get!.voted.isSome = true := by
  simp only [AllVoted, forall_honestNode_iff_get!]

theorem someCertificate_iff (nodes : List (Option Node)) :
    SomeCertificate nodes ↔
      ∃ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true ∧
        nodes[id]!.get!.cert nodes.length = true := by
  simp only [SomeCertificate, exists_honestNode_iff_get!]

theorem recordsAuthentic_iff (st : State Private)
    (recs : List (NodeID × Runtime.Message)) : RecordsAuthentic st recs ↔
      ∀ i : Nat, i < recs.length ∧ recs[i]!.1 < st.nodes.length ∧
          st.nodes[recs[i]!.1]!.isSome = true → recs[i]!.1 ∈ castOf st.nodes ∧
          (castOf st.nodes).get! recs[i]!.1 = recs[i]!.2 :=
  forall_congr' fun _ =>
    ⟨fun h ⟨hi, hg⟩ => h hi _ (honestNode_of_guard hg),
      fun h hi _ hn => h ⟨hi, hn.guard⟩⟩

theorem voteAuthentic_iff (pcall : PrivateCall Private) (st : State Private) :
    VoteAuthentic pcall st ↔
      ∀ (msg : Runtime.Message) (sigs : List Signature),
        (pcall.vote st.extra.priv msg sigs).isSome = true →
        let v := (pcall.vote st.extra.priv msg sigs).get!
        v.1 < st.nodes.length ∧ st.nodes[v.1]!.isSome = true →
          v.1 ∈ castOf st.nodes ∧ (castOf st.nodes).get! v.1 = v.2 :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    ⟨fun h hg => h _ (honestNode_of_guard hg), fun h _ hn => h hn.guard⟩

theorem votesAuthentic_iff (st : State Private) (node : Node) :
    VotesAuthentic st node ↔
      ∀ v, v ∈ node.votes ∧ v < st.nodes.length ∧ st.nodes[v]!.isSome = true →
        v ∈ castOf st.nodes ∧ (castOf st.nodes).get! v = node.votes.get! v :=
  forall_congr' fun _ =>
    ⟨fun h ⟨hv, hg⟩ => h hv _ (honestNode_of_guard hg),
      fun h hv _ hn => h ⟨hv, hn.guard⟩⟩

theorem certifyEnabled_iff (st : State Private) : CertifyEnabled st ↔
      (∀ id : NodeID, id < st.nodes.length ∧
        st.nodes[id]!.isSome = true → st.nodes[id]!.get!.voted.isSome = true) ∧
      ¬ (∃ id : NodeID, id < st.nodes.length ∧
        st.nodes[id]!.isSome = true ∧ st.nodes[id]!.get!.cert st.nodes.length = true) ∧
      st.stable = true := by
  simp only [CertifyEnabled, allVoted_iff, someCertificate_iff]

variable {Nonce : Type}

theorem nextBase_old (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) : nextBase pcall crypto codec st tr =
      match tr.base with
      | .global _ => st.extra
      | .local_ dest _ _ =>
        if ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) then
          st.extra
        else
          nextExtra pcall crypto codec st tr := by
  unfold nextBase
  cases h : tr.base with
  | global _ => rfl
  | local_ dest ctx l =>
    simp only [ifHonest_eq_ite_get!]
    by_cases hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · rw [ite_eq_left hg, ite_eq_right (not_not.2 hg)]
    · rw [ite_eq_right hg, ite_eq_left hg]

theorem fairHelper_old (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : FairHelper pcall crypto codec task st tr ↔
      (CertifyEnabled st →
        match tr.base with
        | .local_ dest _ (.message _ _ _ _) =>
          dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true ∧
          (nextNodeLocal pcall crypto codec st.nodes.length st tr
            st.nodes[dest]!.get!).cert st.nodes.length = true
        | _ => False) := by
  unfold FairHelper
  cases h : tr.base with
  | global _ => simp
  | local_ dest ctx l => cases l <;> simp only [exists_honestNode_iff_get!]

end AbstractEpochVote
