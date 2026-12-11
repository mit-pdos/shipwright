import Lib4.View.Spec
import Framework.HonestNodeProof

open Runtime (NodeID Time)
open ProtocolDefinitions (View)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractView

variable {Private Message Nonce : Type}

theorem nodeCommitted_iff (nodes : List (Option Node)) (id : NodeID) :
    NodeCommitted nodes id ↔
      (id < nodes.length ∧ nodes[id]!.isSome = true →
          nodes[id]!.get!.ccert.isSome = true) :=
  forall_honestNode_iff_get! nodes id (fun n => n.ccert.isSome = true)

theorem allNodesCommitted_iff (nodes : List (Option Node)) :
    AllNodesCommitted nodes ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get!.ccert.isSome = true :=
  forall_congr' fun id => nodeCommitted_iff nodes id

theorem nodeTickOk_iff (st : State Private) (id : NodeID) : NodeTickOk st id ↔
      (let duration := ProtocolDefinitions.duration
        (duration0 := st.extra.params.duration0)
        (size := st.nodes.length)
        (view := st.extra.params.view)
       id < st.nodes.length ∧
       st.nodes[id]!.isSome = true
       →
       st.time ≤ st.nodes[id]!.get!.time + st.delay ∧
       (st.extra.committing = true ∧ st.nodes[id]!.get!.vproof.isSome = true ∧
           st.nodes[id]!.get!.start + duration = st.time →
         AllNodesCommitted st.nodes)) := by
  unfold NodeTickOk
  dsimp only
  exact forall_honestNode_iff_get! st.nodes id (fun n =>
    st.time ≤ n.time + st.delay ∧
    (st.extra.committing = true ∧ n.vproof.isSome = true ∧
        n.start + ProtocolDefinitions.duration
          (duration0 := st.extra.params.duration0) (size := st.nodes.length)
          (view := st.extra.params.view) = st.time →
      AllNodesCommitted st.nodes))

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get! = initNode := by
  simp only [InitNodes, forall_honestNode_iff_get!]

theorem nodeTimedOut_iff (time : Time) (params : Parameters)
    (nodes : List (Option Node))
    (id : NodeID) : NodeTimedOut time params nodes id ↔
      (let duration := ProtocolDefinitions.duration
        (duration0 := params.duration0)
        (size := nodes.length)
        (view := params.view)
       id < nodes.length ∧
       nodes[id]!.isSome = true ∧
       nodes[id]!.get!.vproof.isSome = true ∧
       nodes[id]!.get!.start + duration < time) := by
  unfold NodeTimedOut
  dsimp only
  rw [exists_honestNode_iff_get! nodes id]

theorem computeCommittable_iff (nodes : List (Option Node)) :
    ComputeCommittable nodes ↔
      (let honest := Partition.count (seqHonest nodes)
       let id := SeqUtil.find
         (SpecLibrary.honestMajorities honest (nodesCommitSends nodes))
       id < nodes.length ∧
       nodes[id]!.isSome = true ∧
       nodes[id]!.get!.pcert.isSome = true ∧
       nodes[id]!.get!.pcommit = true) := by
  unfold ComputeCommittable
  dsimp only
  rw [exists_honestNode_iff_get! nodes]

theorem validContextNodes_iff
    (pcall : PrivateCall Private) (priv : Private) (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ)
    (eccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ) (view : View) :
    ValidContextNodes pcall priv nodes unseal_ eccheck view ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
        ValidContextNodeAt pcall priv nodes[id]!.get! unseal_ eccheck view := by
  simp only [ValidContextNodes, forall_honestNode_iff_get!]

theorem nodeSynchronizedAt_iff (time : Time) (delay : Time)
    (nodes : List (Option Node)) (id : NodeID) :
    NodeSynchronizedAt time delay nodes id ↔ (id < nodes.length ∧
       nodes[id]!.isSome = true →
       if nodes[id]!.get!.vproof.isSome = true then
         time ≤ nodes[id]!.get!.start + synchronizationTolerance delay
       else
         time ≤ nodes[id]!.get!.time + synchronizationTolerance delay) :=
  forall_honestNode_iff_get! nodes id (fun n =>
    if n.vproof.isSome =
        true then time ≤ n.start + synchronizationTolerance delay
    else time ≤ n.time + synchronizationTolerance delay)

theorem allNewViewDelivered_iff (nodes : List (Option Node)) :
    AllNewViewDelivered nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get!.nvrecv = true := by
  simp only [AllNewViewDelivered, forall_honestNode_iff_get!]

theorem someNodeStarted_iff (nodes : List (Option Node)) :
    SomeNodeStarted nodes ↔
      ∃ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true ∧
        nodes[id]!.get!.vproof.isSome = true := by
  simp only [SomeNodeStarted, exists_honestNode_iff_get!]

theorem proxy_old (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (node : Node) : proxy pcall crypto st node =
      (let leader := AbstractView.leader st.extra.params st.nodes.length
       let leaderok := decide (leader < st.nodes.length) &&
         st.nodes[leader]!.isSome
       { extra := st.extra, stable := st.stable, delay := st.delay,
           time := st.time,
         size := st.nodes.length, node := node, leaderok := leaderok,
         xz := summarize st.time st.delay st.extra.params st.nodes }) := by
  unfold proxy
  dsimp only
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, honestNode_iff_guard]

theorem nextNodes_old (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : StateProxy Private)
    (nodes : List (Option Node))
    (tr : Transition Private Nonce) : nextNodes pcall crypto codec st nodes tr =
      (match tr.base with
      | .local_ dest _ctx _ =>
        if dest < nodes.length ∧ nodes[dest]!.isSome = true then
          nodes.set dest (some (nextNodeLocal pcall crypto codec st tr))
        else
          nodes
      | .global _ =>
        nodes) := by
  unfold nextNodes
  cases tr.base with
  | global _ => rfl
  | local_ dest ctx l => simp only [ifHonest_eq_ite_get!]

theorem nextBase_old (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) :
    nextBase pcall crypto codec st tr = (match tr.base with
      | .global _ => st.extra
      | .local_ dest _ _ =>
        if ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) then
          st.extra
        else
          let node := st.nodes[dest]!.get!
          let sp := proxy pcall crypto st node
          let nodes := nextNodes pcall crypto codec sp st.nodes tr
          nextExtra pcall crypto codec sp tr
            (summarize st.time st.delay st.extra.params nodes)) := by
  unfold nextBase
  cases h : tr.base with
  | global g => rfl
  | local_ dest ctx l =>
    simp only [ifHonest_eq_ite_get!]
    by_cases hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · rw [ite_eq_left hg, ite_eq_right (not_not.2 hg)]
    · rw [ite_eq_right hg, ite_eq_left hg]

theorem fairHelper_old (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : FairHelper pcall crypto codec task st tr ↔
      (let evt := EnumeratedNetwork.transitionEvent crypto tr.base
       match task with
       | .commitF tdest =>
         tdest < st.nodes.length ∧
         st.nodes[tdest]!.isSome = true ∧
         st.nodes[tdest]!.get!.ccert.isNone = true ∧
         st.extra.send.isSome = true ∧
         st.extra.send.get!.2.isSome = true ∧
         st.extra.committing = true ∧
         st.extra.cstable = true ∧
         st.stable = true
         →
         match tr.base with
         | .local_ dest ctx (.message ..) =>
           dest = tdest ∧
           (let sp := proxy pcall crypto st st.nodes[tdest]!.get!
            CommitReceiveTransitionOk codec pcall sp dest evt ctx.pp.unseal_)
         | _ => False
       | .terminateF tdest =>
         tdest < st.nodes.length ∧
         st.nodes[tdest]!.isSome = true ∧
         ¬ st.nodes[tdest]!.get!.nvrecv = true ∧
         SomeNodeStarted st.nodes ∧
         st.stable = true
         →
         match tr.base with
         | .local_ dest ctx (.message ..) =>
           dest = tdest ∧
           (let sp := proxy pcall crypto st st.nodes[tdest]!.get!
            NewViewReceiveTransitionOk codec pcall sp dest evt ctx.pp.unseal_
              ctx.checkEarlierPrepareCertificate)
         | _ => False) := by
  unfold FairHelper
  cases task with
  | commitF tdest =>
    simp only
    rw [forall_honestNode_iff_get! st.nodes tdest]
    simp only [and_imp]
    exact Iff.rfl
  | terminateF tdest =>
    simp only
    rw [forall_honestNode_iff_get! st.nodes tdest]
    simp only [and_imp]
    exact Iff.rfl

end AbstractView
