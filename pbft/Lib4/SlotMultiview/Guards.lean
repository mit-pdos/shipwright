import Lib4.SlotMultiview.Spec
import Framework.HonestNodeProof

open Runtime (NodeID)
open ProtocolDefinitions (ViewValue ViewProof)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractSlotMultiview

variable {Private Message Nonce : Type}

theorem retireOk_iff (st : State Private) (tr : Transition Private Nonce) :
    RetireOk st tr ↔ (match tr.base with
      | .local_ dest ctx _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
            st.nodes[dest]!.get!.retired = true →
          ctx.retire = true
      | .global _ => True) := by
  unfold RetireOk
  cases tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l =>
    dsimp only
    rw [forall_honestNode_iff_get! st.nodes dest
        (fun n => n.retired = true → ctx.retire = true)]
    constructor
    · intro h ⟨a, b, c⟩; exact h ⟨a, b⟩ c
    · intro h ⟨a, b⟩ c; exact h ⟨a, b, c⟩

theorem noneRetired_iff (st : State Private) : NoneRetired st ↔
      ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
        ¬ st.nodes[h]!.get!.retired = true := by
  simp only [NoneRetired, forall_honestNode_iff_get!]

theorem leaderRetired_iff (st : State Private) (e : Nat) : LeaderRetired st e ↔
      (let l := AbstractSlotMultiview.leader st.extra.params st.nodes.length e
       l < st.nodes.length ∧ st.nodes[l]!.isSome = true ∧
         st.nodes[l]!.get!.retired = true) :=
  exists_honestNode_iff_get! st.nodes _ (fun n => n.retired = true)

theorem leaderHonest_iff (st : State Private) (e : Nat) : LeaderHonest st e ↔
      (let l := leader st.extra.params st.nodes.length e
       l < st.nodes.length ∧ st.nodes[l]!.isSome = true) := by
  unfold LeaderHonest
  dsimp only
  simpa using exists_honestNode_iff_get! st.nodes
    (leader st.extra.params st.nodes.length e) (fun _ => True)

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get! = initNode := by
  simp only [InitNodes, forall_honestNode_iff_get!]

theorem honestContextStep_iff (pcall : PrivateCall Private)
    (st : State Private) (tr : Transition Private Nonce) :
    HonestContextStep pcall st tr ↔ (match tr.base with
      | .local_ dest _ _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
            ContextStep pcall st tr
      | .global _ => True) := by
  unfold HonestContextStep
  cases tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l => dsimp only; rw [honestNode_iff_guard]

theorem allCommittedAfter_iff
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) :
    AllCommittedAfter pcall crypto codec st tr ↔
      ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
        (ccertAfter pcall crypto codec st tr id st.nodes[id]!.get!).isSome =
          true := by
  unfold AllCommittedAfter
  refine forall_congr' fun id => ?_
  exact forall_honestNode_iff_get! st.nodes id
    (fun n => (ccertAfter pcall crypto codec st tr id n).isSome = true)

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

theorem certificateIsDecision_iff (st : State Private) (id : NodeID) :
    CertificateIsDecision st id ↔
      (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
          st.nodes[id]!.get!.ccert.isSome = true →
        st.extra.decided.isSome = true ∧
        st.nodes[id]!.get!.ccert.get! = st.extra.decided.get!) := by
  unfold CertificateIsDecision
  rw [forall_honestNode_iff_get! st.nodes id (fun n => n.ccert.isSome = true →
    st.extra.decided.isSome = true ∧ n.ccert.get! = st.extra.decided.get!)]
  constructor
  · intro h ⟨a, b, c⟩; exact h ⟨a, b⟩ c
  · intro h ⟨a, b⟩ c; exact h ⟨a, b, c⟩

theorem flagsProposed_iff (st : State Private) : FlagsProposed st ↔
      ∀ (h : NodeID) (f : Nat × ViewValue),
        h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
          f ∈ st.nodes[h]!.get!.flags → f ∈ st.extra.props := by
  unfold FlagsProposed
  constructor
  · intro H h f ⟨a, b, c⟩; exact H h _ f (honestNode_iff_get!.2 ⟨a, b, rfl⟩) c
  · intro H h node f hn hf
    obtain ⟨a, b, e⟩ := honestNode_iff_get!.1 hn
    exact H h f ⟨a, b, e ▸ hf⟩

theorem flagsSent_iff (st : State Private) : FlagsSent st ↔
      ∀ (h : NodeID) (f : Nat × ViewValue),
        h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
            f ∈ st.nodes[h]!.get!.flags ∧
            LeaderHonest st f.1 ∧ ¬ LeaderRetired st f.1 →
          (st.extra.sent f.1).isSome = true ∧
            (st.extra.sent f.1).get! = f.2 := by
  unfold FlagsSent
  constructor
  · intro H h f ⟨a, b, c, d⟩; exact H h _ f (honestNode_iff_get!.2 ⟨a, b, rfl⟩)
        ⟨c, d⟩
  · intro H h node f hn ⟨hf, d⟩
    obtain ⟨a, b, e⟩ := honestNode_iff_get!.1 hn
    exact H h f ⟨a, b, e ▸ hf, d⟩

theorem flagsHeld_iff (st : State Private) : FlagsHeld st ↔ (NoneRetired st →
        ∀ (h : NodeID) (f : Nat × ViewValue),
          h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
            f ∈ st.nodes[h]!.get!.flags →
            ∃ pf : ViewProof, (f.1, pf, f.2) ∈ st.extra.pfs) := by
  unfold FlagsHeld
  refine imp_congr_right fun _ => ?_
  constructor
  · intro H h f ⟨a, b, c⟩; exact H h _ f (honestNode_iff_get!.2 ⟨a, b, rfl⟩) c
  · intro H h node f hn hf
    obtain ⟨a, b, e⟩ := honestNode_iff_get!.1 hn
    exact H h f ⟨a, b, e ▸ hf⟩

end AbstractSlotMultiview
