import Lib4.LogMultiview.Spec
import Framework.HonestNodeProof

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractLogMultiview

variable {Private Message Nonce : Type}

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get! = initNode := by
  simp only [InitNodes, forall_honestNode_iff_get!]

theorem nodeTickOk_iff (st : State Private) (id : NodeID) :
    NodeTickOk st id ↔ (id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
        st.time ≤ st.nodes[id]!.get!.time + st.delay) :=
  forall_honestNode_iff_get! st.nodes id (fun n => st.time ≤ n.time + st.delay)

theorem allNodesStarted_iff (nodes : List (Option Node)) :
    AllNodesStarted nodes ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get!.vcproof.isSome = true := by
  simp only [AllNodesStarted, forall_honestNode_iff_get!]

theorem terminationEnabled_old (st : State Private) (task : Task) :
    TerminationEnabled st task ↔ (task.dest < st.nodes.length ∧
       st.nodes[task.dest]!.isSome = true ∧
       ¬ st.nodes[task.dest]!.get!.committed = true ∧
       AllNodesStarted st.nodes ∧ st.stable = true) := by
  unfold TerminationEnabled
  rw [exists_honestNode_iff_get! st.nodes task.dest]
  simp only [and_assoc]

theorem validContextNodes_iff (nodes : List (Option Node))
    (unseal_ : LogMultiviewAPI.UnsealQ) : ValidContextNodes nodes unseal_ ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
        ValidContextNodeAt nodes[id]!.get! unseal_ := by
  simp only [ValidContextNodes, forall_honestNode_iff_get!]

theorem fairHelper_old (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : FairHelper pcall crypto codec task st tr ↔
      (let evt := EnumeratedNetwork.transitionEvent crypto tr.base

       let validLocal : Prop :=
         match tr.base with
         | .local_ dest ctx _ =>
           dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
           → (ctx.request ()).isSome = true
         | .global _ => True

       TerminationEnabled st task ∧ validLocal
       →
       match tr.base with
       | .local_ dest ctx (.message _ _ _ _) =>
         dest = task.dest ∧
         (match evt with | .message _ _ => True | _ => False) ∧
         CommitReceiveTransitionOk codec pcall st.extra dest evt ctx.unseal_
       | _ => False) := by
  unfold FairHelper
  dsimp only
  rw [terminationEnabled_old]
  simp only [honestNode_iff_guard]
  exact Iff.rfl

theorem nowCommitOkAt_old (codec : Codec.Bytes Message)
    (pcall : PrivateCall Private)
    (st : State Private) (id : NodeID) (evt : Event) (nowCommit : Option
        (SeqNum × ViewValue)) (unseal_ : LogMultiviewAPI.UnsealQ) :
    NowCommitOkAt codec pcall st id evt nowCommit unseal_ ↔
      (
       (nowCommit.isSome = true →
         match evt with
         | .message msg sigs =>
           pcall.commit unseal_ st.extra.priv id msg sigs =
               some nowCommit.get!.2
         | _ => False) ∧
       (nowCommit.isSome = true ∧ nowCommit.get!.2.isSome = true →
         ∃ r, r ∈ st.extra.reqs ∧ r.1 = nowCommit.get!.2) ∧
       (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
        ¬ st.nodes[id]!.get!.committed = true ∧
        CommitReceiveTransitionOk codec pcall st.extra id evt unseal_
        →
        nowCommit.isSome = true ∧ nowCommit.get!.2.isSome = true)) := by
  unfold NowCommitOkAt
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [forall_honestNode_iff_get! st.nodes id]
  constructor
  · intro h ⟨a, b, c, d⟩; exact h ⟨a, b⟩ ⟨c, d⟩
  · intro h ⟨a, b⟩ ⟨c, d⟩; exact h ⟨a, b, c, d⟩

theorem nextBase_old (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) : nextBase pcall crypto codec st tr =
      (match tr.base with
       | .local_ dest _ _ =>
         if ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) then
           st.extra
         else
           nextExtra pcall crypto codec st tr
       | .global _ =>
         nextExtra pcall crypto codec st tr) := by
  unfold nextBase
  cases h : tr.base with
  | global _ => rfl
  | local_ dest ctx l =>
    simp only [ifHonest_eq_ite_get!]
    by_cases hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · rw [ite_eq_left hg, ite_eq_right (not_not.2 hg)]
    · rw [ite_eq_right hg, ite_eq_left hg]

theorem queryValid_old (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : LogMultiviewAPI.Query) : QueryValid pcall codec st id evt query =
      (if id < st.nodes.length ∧ st.nodes[id]!.isSome = true then
        ∀ unseal_ : LogMultiviewAPI.UnsealQ,
          NowCommitOkAt codec pcall st id evt (query.nowCommit unseal_) unseal_
      else
        True) := by
  unfold QueryValid
  simp only [honestNode_iff_guard]

end AbstractLogMultiview
