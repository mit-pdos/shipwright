import Lib4H.Chain.Spec
import Framework.HonestNodeProof

open Runtime (NodeID Time)
open ProtocolDefinitions (View)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractChain

variable {Private Message Nonce : Type}

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get! = initNode := by
  simp only [InitNodes, forall_honestNode_iff_get!]

theorem allCommittedAt_iff (nodes : List (Option Node)) (w : View) :
    AllCommittedAt nodes w ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
        ((nodes[id]!.get!.views w).commit).isSome = true := by
  simp only [AllCommittedAt, forall_honestNode_iff_get!]

theorem someEntered_iff (nodes : List (Option Node)) (w : View) :
    SomeEntered nodes w ↔
      ∃ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true ∧
        ((nodes[id]!.get!.views w).entry).isSome = true := by
  simp only [SomeEntered, exists_honestNode_iff_get!]

theorem nodeTickOk_iff (st : State Private) (id : NodeID) : NodeTickOk st id ↔
      (id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
       st.time ≤ st.nodes[id]!.get!.time + st.delay ∧
       ∀ w, st.extra.committing w = true ∧
           ((st.nodes[id]!.get!.views w).entry).isSome = true ∧
           (st.nodes[id]!.get!.views w).start + committingTimer st.delay =
             st.time →
         AllCommittedAt st.nodes w) :=
  forall_honestNode_iff_get! st.nodes id (fun n =>
    st.time ≤ n.time + st.delay ∧
    ∀ w, st.extra.committing w = true ∧ ((n.views w).entry).isSome = true ∧
        (n.views w).start + committingTimer st.delay = st.time →
      AllCommittedAt st.nodes w)

theorem liveStep_iff (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) :
    LiveStep pcall crypto st tr ↔
      (match tr.base with
       | .local_ dest ctx _ =>
         dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
           LiveContextAt pcall st st.nodes[dest]!.get! dest
             (EnumeratedNetwork.transitionEvent crypto tr.base) ctx
       | .global _ => True) := by
  unfold LiveStep
  cases tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l =>
    exact forall_honestNode_iff_get! st.nodes dest
      (fun n => LiveContextAt pcall st n dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) ctx)

theorem contextStep_iff (crypto : Cryptosystem Nonce)
    (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) :
    ContextStep crypto pcall st tr ↔
      (match tr.base with
       | .local_ dest ctx _ =>
         dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
           LockCovers st.nodes[dest]!.get! ctx.toReads ∧
           AcceptCovered st.nodes[dest]!.get! ctx.toReads ∧
           (∀ id' node', HonestNode st.nodes id' node' →
             RequestsChecked st.extra node' ctx.toReads) ∧
           PrepareQCChecks pcall st.extra.priv ctx.toReads ∧
           InterruptOk pcall st.extra.priv ctx.toReads (ctx.interrupt ()) ∧
           ProposeCovered pcall st.extra st.nodes[dest]!.get! dest
             (EnumeratedNetwork.transitionEvent crypto tr.base) ctx.toReads
             (ctx.interrupt ()) ∧
           PrepareCovers st.nodes[dest]!.get! ctx.toReads ∧
           EntryReached st.nodes[dest]!.get! ctx.toReads
       | .global _ => True) := by
  unfold ContextStep
  cases tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l =>
    exact forall_honestNode_iff_get! st.nodes dest (fun n =>
      LockCovers n ctx.toReads ∧ AcceptCovered n ctx.toReads ∧
      (∀ id' node', HonestNode st.nodes id' node' →
        RequestsChecked st.extra node' ctx.toReads) ∧
      PrepareQCChecks pcall st.extra.priv ctx.toReads ∧
      InterruptOk pcall st.extra.priv ctx.toReads (ctx.interrupt ()) ∧
      ProposeCovered pcall st.extra n dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
        ctx.toReads (ctx.interrupt ()) ∧
      PrepareCovers n ctx.toReads ∧ EntryReached n ctx.toReads)

theorem nextBase_honest (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) :
    nextBase pcall crypto st tr =
      (match tr.base with
       | .global _ => st.extra
       | .local_ dest _ _ =>
         if dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true then
           nextExtra pcall crypto st tr
         else st.extra) := by
  unfold nextBase
  cases tr.base with
  | global _ => rfl
  | local_ dest ctx l =>
    simp only
    rw [ifHonest_eq_ite_get!]

end AbstractChain
