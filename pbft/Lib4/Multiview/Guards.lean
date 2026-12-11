import Lib4.Multiview.Spec
import Framework.HonestNodeProof

open Runtime (NodeID Time Event)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractMultiview

variable {Private Message Nonce : Type}

theorem nodeTimedOut_iff (time : Time) (extra : ExtraState Private)
    (nodes : List (Option Node)) (id : NodeID) :
    NodeTimedOut time extra nodes id ↔
      (let duration := ProtocolDefinitions.duration
        (duration0 := extra.params.duration0)
        (size := nodes.length)
        (view := 0)
       id < nodes.length ∧
       nodes[id]!.isSome = true ∧
       nodes[id]!.get!.vproof.isSome = true ∧
       nodes[id]!.get!.start + duration < time) := by
  unfold NodeTimedOut
  dsimp only
  rw [exists_honestNode_iff_get! nodes id]

theorem validContextNodes_iff (nodes : List (Option Node))
    (unseal_ : MultiviewAPI.UnsealQ) : ValidContextNodes nodes unseal_ ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
        ValidContextNodeAt nodes[id]!.get! unseal_ := by
  simp only [ValidContextNodes, forall_honestNode_iff_get!]

theorem nodeSynchronizedAt_iff (time delay : Time) (nodes : List (Option Node))
    (id : NodeID) : NodeSynchronizedAt time delay nodes id ↔
      (id < nodes.length ∧ nodes[id]!.isSome = true →
       if nodes[id]!.get!.vproof.isSome = true then
         time ≤ nodes[id]!.get!.start + synchronizationTolerance delay
       else
         time ≤ nodes[id]!.get!.time + synchronizationTolerance delay) :=
  forall_honestNode_iff_get! nodes id (fun n =>
    if n.vproof.isSome =
        true then time ≤ n.start + synchronizationTolerance delay
    else time ≤ n.time + synchronizationTolerance delay)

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

theorem clockSyncAt_iff (time delay : Time) (nodes : List (Option Node))
    (id : NodeID) : ClockSyncAt time delay nodes id ↔
      (id < nodes.length ∧ nodes[id]!.isSome = true →
        time ≤ nodes[id]!.get!.time + delay + 1) :=
  forall_honestNode_iff_get! nodes id (fun n => time ≤ n.time + delay + 1)

theorem someNodeStarted_iff (nodes : List (Option Node)) :
    SomeNodeStarted nodes ↔
      ∃ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true ∧
        nodes[id]!.get!.vproof.isSome = true := by
  simp only [SomeNodeStarted, exists_honestNode_iff_get!]

theorem proxy_old (unseal_ : MultiviewAPI.UnsealQ) (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private) (node : Node) :
    proxy unseal_ pcall crypto st node =
      (let leader := AbstractMultiview.leader st.extra.params st.nodes.length
       let leaderok := decide (leader < st.nodes.length) &&
         st.nodes[leader]!.isSome
       { extra := st.extra, stable := st.stable, delay := st.delay,
           time := st.time,
         size := st.nodes.length, node := node, leaderok := leaderok,
         xz := summarize st.time st.delay st.extra st.nodes unseal_ }) := by
  unfold proxy
  dsimp only
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, honestNode_iff_guard]

theorem nodeTickOk_iff (st : State Private) (id : NodeID) :
    NodeTickOk st id ↔ (id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
        st.time ≤ st.nodes[id]!.get!.time + st.delay) :=
  forall_honestNode_iff_get! st.nodes id (fun n => st.time ≤ n.time + st.delay)

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get! = initNode := by
  simp only [InitNodes, forall_honestNode_iff_get!]

theorem allNodesStarted_iff (nodes : List (Option Node)) :
    AllNodesStarted nodes ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get!.vproof.isSome = true := by
  simp only [AllNodesStarted, forall_honestNode_iff_get!]

theorem nextBase_old (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) :
    nextBase pcall crypto codec st tr = (match tr.base with
      | .global g =>
        match g with
        | .noop => st.extra
        | _ =>
          let committing :=
              (st.stable && st.extra.committing) || tr.abs.committing
          { st.extra with committing := committing }
      | .local_ dest ctx _ =>
        if ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) then
          st.extra
        else
          let node := st.nodes[dest]!.get!
          let sp := proxy ctx.unseal_ pcall crypto st node
          nextExtra pcall crypto codec sp tr) := by
  unfold nextBase
  cases h : tr.base with
  | global g => rfl
  | local_ dest ctx l =>
    simp only [ifHonest_eq_ite_get!]
    by_cases hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · rw [ite_eq_left hg, ite_eq_right (not_not.2 hg)]
    · rw [ite_eq_right hg, ite_eq_left hg]

theorem terminationEnabled_old (st : State Private)
    (tr : Transition Private Nonce)
    (task : Task) : TerminationEnabled st tr task ↔
      (task.dest < st.nodes.length ∧ st.nodes[task.dest]!.isSome = true ∧
       st.nodes[task.dest]!.get!.ccert.isNone = true ∧
       AllNodesStarted st.nodes) := by
  unfold TerminationEnabled
  rw [exists_honestNode_iff_get! st.nodes task.dest, and_assoc, and_assoc]

theorem fairHelper_old (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : FairHelper pcall crypto codec task st tr ↔
      (let evt := EnumeratedNetwork.transitionEvent crypto tr.base
       TerminationEnabled st tr task
       →
       match tr.base with
       | .local_ dest ctx (.message ..) =>
         dest = task.dest ∧
         (let sp := proxy ctx.unseal_ pcall crypto st st.nodes[task.dest]!.get!
          CommitReceiveTransitionOk codec pcall sp dest evt ctx.unseal_)
       | _ => False) := by
  unfold FairHelper
  dsimp only
  constructor
  · intro H hte
    have hte' := hte
    obtain ⟨⟨n, hn, -⟩, -⟩ := hte'
    obtain ⟨-, -, rfl⟩ := honestNode_iff_get!.1 hn
    exact H _ hn hte
  · intro H node hn hte
    obtain ⟨-, -, rfl⟩ := honestNode_iff_get!.1 hn
    exact H hte

theorem queryValidHelper_old (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private) (id : NodeID)
    (evt : Event) (query : MultiviewAPI.Query) :
    QueryValidHelper pcall crypto codec st id evt query ↔
      (id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
        NowCommitOk pcall crypto codec st id evt st.nodes[id]!.get!
          query.nowCommit) := by
  unfold QueryValidHelper
  rw [forall_honestNode_iff_get! st.nodes id]

theorem seqHonest_spec {T : Type} (nodes : List (Option T)) :
    nodes.length = (seqHonest nodes).length :=
  EnumeratedNetwork.honestNodes_spec nodes

end AbstractMultiview
