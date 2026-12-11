import Lib4.LogView.Spec
import Framework.HonestNodeProof

open Runtime (NodeID Time)
open ProtocolDefinitions (View)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractLogView

variable {Private Message Nonce : Type}

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome →
        nodes[id]!.get! = initNode := by
  simp only [InitNodes, forall_honestNode_iff_get!]

theorem nodeCommittedAt_iff (nodes : List (Option Node)) (id : NodeID) :
    NodeCommittedAt nodes id ↔
      (id < nodes.length ∧ nodes[id]!.isSome → nodes[id]!.get!.ccert.isSome) :=
  forall_honestNode_iff_get! nodes id (fun n => n.ccert.isSome)

theorem allNodesCommitted_iff (nodes : List (Option Node)) :
    AllNodesCommitted nodes ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
        nodes[id]!.get!.ccert.isSome :=
  forall_congr' fun id => nodeCommittedAt_iff nodes id

theorem nodeTickOk_iff (st : State Private) (id : NodeID) : NodeTickOk st id ↔
      (let duration := ProtocolDefinitions.duration st.extra.params.duration0
        st.nodes.length st.extra.params.view
       id < st.nodes.length ∧
       st.nodes[id]!.isSome
       →
       st.time ≤ st.nodes[id]!.get!.time + st.delay ∧
       (st.extra.committing ∧ st.extra.cstable ∧
           st.nodes[id]!.get!.vcproof.isSome ∧
           st.nodes[id]!.get!.start + duration = st.time
         → AllNodesCommitted st.nodes)) := by
  unfold NodeTickOk
  dsimp only
  exact forall_honestNode_iff_get! st.nodes id (fun n =>
    st.time ≤ n.time + st.delay ∧
    (st.extra.committing ∧ st.extra.cstable ∧ n.vcproof.isSome ∧
        n.start + ProtocolDefinitions.duration st.extra.params.duration0
          st.nodes.length st.extra.params.view = st.time
      → AllNodesCommitted st.nodes))

theorem allNewViewDelivered_iff (nodes : List (Option Node)) :
    AllNewViewDelivered nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome →
        nodes[id]!.get!.nvrecv := by
  simp only [AllNewViewDelivered, forall_honestNode_iff_get!]

theorem nodeSynchronizedAt_iff (time : Time) (delay : Time)
    (nodes : List (Option Node)) (id : NodeID) :
    NodeSynchronizedAt time delay nodes id ↔
      (id < nodes.length ∧ nodes[id]!.isSome →
       if nodes[id]!.get!.vcproof.isSome then
         time ≤ nodes[id]!.get!.start + synchronizationTolerance delay
       else
         time ≤ nodes[id]!.get!.time + synchronizationTolerance delay) :=
  forall_honestNode_iff_get! nodes id (fun n =>
    if n.vcproof.isSome then time ≤ n.start + synchronizationTolerance delay
    else time ≤ n.time + synchronizationTolerance delay)

theorem someNodeStarted_iff (nodes : List (Option Node)) :
    SomeNodeStarted nodes ↔
      ∃ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome ∧
        nodes[id]!.get!.vcproof.isSome := by
  simp only [SomeNodeStarted, exists_honestNode_iff_get!]

theorem validContextNodes_iff
    (pcall : PrivateCall Private) (priv : Private) (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ)
    (eccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ) (view : View) :
    ValidContextNodes pcall priv nodes unseal_ eccheck view ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
        ValidContextNodeAt pcall priv nodes[id]!.get! unseal_ eccheck view := by
  simp only [ValidContextNodes, forall_honestNode_iff_get!]

theorem validContextNodesBase_iff (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ) : ValidContextNodesBase nodes unseal_ ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
        nodes[id]!.get!.vproof.isSome →
          (unseal_ nodes[id]!.get!.vproof.get!.1 ()).isSome ∧
          (unseal_ nodes[id]!.get!.vproof.get!.1 ()).get!.1 =
            nodes[id]!.get!.vproof.get!.2.1 := by
  simp only [ValidContextNodesBase, forall_honestNode_iff_get!]

theorem leaderOk_iff (st : State Private) : LeaderOk st ↔
      (let leader := AbstractLogView.leader st.extra.params st.nodes.length
       leader < st.nodes.length ∧ st.nodes[leader]!.isSome) := by
  unfold LeaderOk
  dsimp only
  simpa using exists_honestNode_iff_get! st.nodes
    (AbstractLogView.leader st.extra.params st.nodes.length) (fun _ => True)

theorem nodeFirstSendOk_old (st : State Private)
    (tr : Transition Private Nonce) : NodeFirstSendOk st tr ↔
      (let duration := ProtocolDefinitions.duration st.extra.params.duration0
        st.nodes.length st.extra.params.view
       match tr.base with
       | .local_ dest _ (.timeout ltime) =>
         dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
         (let node := st.nodes[dest]!.get!
          ¬ node.vcsent ∧
          node.vcproof.isSome ∧
          node.start + duration < ltime ∧
          node.time < ltime ∧
          ltime ≤ st.time)
       | _ => False) := by
  unfold NodeFirstSendOk
  dsimp only
  cases tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l =>
    cases l <;> try exact Iff.rfl
    dsimp only
    rw [exists_honestNode_iff_get! st.nodes dest]

theorem nodeEarlySendOk_old (st : State Private)
    (tr : Transition Private Nonce) : NodeEarlySendOk st tr ↔
      (match tr.base with
       | .local_ dest _ (.message _ _ _ _) =>
         dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
         ¬ st.nodes[dest]!.get!.vcsent ∧
         ExistsViewChangeSent st.nodes ∧
         tr.abs.earlysend
       | _ => False) := by
  unfold NodeEarlySendOk
  cases tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l =>
    cases l <;> try exact Iff.rfl
    dsimp only
    rw [exists_honestNode_iff_get! st.nodes dest]
    simp only [and_assoc]

theorem honestSendTransitionOk_old (st : State Private)
    (tr : Transition Private Nonce) : HonestSendTransitionOk st tr ↔
      (match tr.base with
       | .local_ dest ctx l =>
         (match l with | .interrupt => True | _ => False) ∧
         dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
         dest = AbstractLogView.leader st.extra.params st.nodes.length ∧
         LeaderOk st ∧
         st.extra.send.isNone ∧
         (match ctx.interrupt () with | .send _ _ _ _ => True | _ => False) ∧
         (match ctx.interrupt () with
          | .send num _ _ _ => num = st.extra.params.entry
          | _ => False)
       | _ => False) := by
  unfold HonestSendTransitionOk
  cases tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l =>
    dsimp only
    rw [honestNode_iff_guard]
    simp only [and_assoc]
    exact Iff.rfl

theorem maliciousSendTransitionOk_old (st : State Private)
    (tr : Transition Private Nonce) : MaliciousSendTransitionOk st tr ↔
      (match tr.base with
       | .local_ dest ctx l =>
         (match l with | .message _ _ _ _ => True | _ => False) ∧
         ¬ LeaderOk st ∧
         dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
         ¬ st.nodes[dest]!.get!.vcsent ∧
         st.extra.send.isNone ∧
         tr.abs.msend.isSome ∧
         (ctx.unseal_ tr.abs.msend.get! ()).isSome
       | _ => False) := by
  unfold MaliciousSendTransitionOk
  cases tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l =>
    dsimp only
    rw [exists_honestNode_iff_get! st.nodes dest]
    simp only [and_assoc]
    exact Iff.rfl

theorem deliveredAfter_old (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) :
    DeliveredAfter pcall crypto codec st tr ↔ (match tr.base with
      | .local_ dest _ _ =>
        let nodes' :=
          if dest < st.nodes.length ∧ st.nodes[dest]!.isSome
          then st.nodes.set dest
                (some (nextNodeLocal pcall crypto codec st tr dest
            st.nodes[dest]!.get!))
          else st.nodes
        AllNodesCommitted nodes'
      | .global _ => False) := by
  unfold DeliveredAfter
  cases tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l => simp only [ifHonest_eq_ite_get!]

theorem nextBase_old (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) : nextBase pcall crypto codec st tr =
      (if (match tr.base with
          | .local_ dest _ _ =>
              ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome)
          | .global _ => False) then
        st.extra
      else
        nextExtra pcall crypto codec st tr) := by
  unfold nextBase
  cases h : tr.base with
  | global _ => simp
  | local_ dest ctx l =>
    simp only [ifHonest_eq_ite_get!]
    by_cases hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome
    · rw [ite_eq_left hg, ite_eq_right (not_not.2 (by simpa using hg))]
    · rw [ite_eq_right hg, ite_eq_left (by simpa using hg)]

theorem fairHelper_old (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : FairHelper pcall crypto codec task st tr ↔
      (let evt := EnumeratedNetwork.transitionEvent crypto tr.base

       let notVoted :=
         match tr.base with
         | .local_ dest _ _ =>
           dest < st.nodes.length ∧ st.nodes[dest]!.isSome
           → ¬ st.nodes[dest]!.get!.vcsent
         | _ => True

       match task with
       | .commitF tdest =>
         (notVoted ∧ tdest < st.nodes.length ∧ st.nodes[tdest]!.isSome ∧
          st.nodes[tdest]!.get!.ccert.isNone ∧
          st.extra.send.isSome ∧
          st.extra.send.get!.2.isSome ∧
          st.extra.sentry.isSome ∧
          st.extra.committing ∧
          st.extra.cstable ∧
          st.stable)
         →
         (match tr.base with
          | .local_ dest ctx l =>
            (match l with | .message _ _ _ _ => True | _ => False) ∧
            dest = tdest ∧
            CommitReceiveTransitionOk codec pcall st.extra dest evt ctx.unseal_
          | _ => False)
       | .terminateF tdest =>
         (tdest < st.nodes.length ∧ st.nodes[tdest]!.isSome ∧
          ¬ st.nodes[tdest]!.get!.nvrecv ∧
          SomeNodeStarted st.nodes ∧
          st.stable)
         →
         (match tr.base with
          | .local_ dest ctx l =>
            (match l with | .message _ _ _ _ => True | _ => False) ∧
            dest = tdest ∧
            NewViewReceiveTransitionOk codec pcall st.extra dest evt
              (LogViewAPI.checkViewProof ctx.unseal_)
                ctx.checkEarlierPrepareCertificate
          | _ => False)) := by
  unfold FairHelper
  dsimp only
  cases task with
  | commitF tdest =>
    simp only [forall_honestNode_iff_get!, exists_honestNode_iff_get!,
      and_assoc]
    exact Iff.rfl
  | terminateF tdest =>
    simp only [exists_honestNode_iff_get!, and_assoc]
    exact Iff.rfl

theorem sendFreshPartition_spec (nodes : List (Option Node))
    (pcert : Option ProtocolDefinitions.ValueCertificate) :
    (sendFreshPartition nodes pcert).length = nodes.length := by
  simp [sendFreshPartition, Dafny.Seq.length_gen]

end AbstractLogView
