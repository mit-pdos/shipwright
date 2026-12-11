import Lib4.EphemeralLog.Spec
import Framework.HonestNodeProof

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractEphemeralLog

variable {Private Message Nonce : Type}

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome →
        nodes[id]!.get!.vproof.isNone ∧ nodes[id]!.get!.pcert.isNone ∧
        nodes[id]!.get!.ccert.isNone ∧ nodes[id]!.get!.vcommit.isNone ∧
        nodes[id]!.get!.ventry.isNone := by
  simp only [InitNodes]
  refine forall_congr' fun id => ?_
  exact forall_honestNode_iff_get! nodes id (fun n =>
    n.vproof.isNone ∧ n.pcert.isNone ∧ n.ccert.isNone ∧ n.vcommit.isNone ∧
      n.ventry.isNone)

theorem validContextNodes_iff (nodes : List (Option Node))
    (unseal_ : EphemeralLogAPI.UnsealQ) : ValidContextNodes nodes unseal_ ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
        ValidContextNodeAt nodes[id]!.get! unseal_ := by
  simp only [ValidContextNodes]
  refine forall_congr' fun id => ?_
  exact forall_honestNode_iff_get! nodes id
      (fun n => ValidContextNodeAt n unseal_)

theorem leaderOk_iff (st : State Private) : LeaderOk st ↔
      (let leader := AbstractEphemeralLog.leader st.extra.params st.nodes.length
       leader < st.nodes.length ∧ st.nodes[leader]!.isSome) := by
  unfold LeaderOk
  dsimp only
  have := exists_honestNode_iff_get! st.nodes
    (AbstractEphemeralLog.leader st.extra.params st.nodes.length)
    (fun _ => True)
  simpa using this

theorem nodeCommittedAt_iff (nodes : List (Option Node)) (id : NodeID) :
    NodeCommittedAt nodes id ↔
      (id < nodes.length ∧ nodes[id]!.isSome → nodes[id]!.get!.ccert.isSome) :=
  forall_honestNode_iff_get! nodes id (fun n => n.ccert.isSome)

theorem checkPrepareCertificateCorrectAtEntry_iff
    (certx : Private → ValueCertificate → Option ViewValue)
    (entryx : Private → ValueCertificate → Option SeqNum) (st : State Private) :
    CheckPrepareCertificateCorrectAtEntry certx entryx st ↔
      ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
          st.nodes[id]!.get!.pcert.isSome → st.extra.sentry.isSome ∧
          entryx st.extra.priv st.nodes[id]!.get!.pcert.get!.1 = st.extra.sentry
          → certx st.extra.priv st.nodes[id]!.get!.pcert.get!.1 =
              some st.nodes[id]!.get!.pcert.get!.2 := by
  unfold CheckPrepareCertificateCorrectAtEntry
  refine forall_congr' fun id => ?_
  rw [forall_honestNode_iff_get! st.nodes id (fun n => n.pcert.isSome →
    st.extra.sentry.isSome ∧ entryx st.extra.priv n.pcert.get!.1 =
      st.extra.sentry →
      certx st.extra.priv n.pcert.get!.1 = some n.pcert.get!.2)]
  constructor
  · intro h ⟨a, b, c⟩; exact h ⟨a, b⟩ c
  · intro h ⟨a, b⟩ c; exact h ⟨a, b, c⟩

theorem getPrepareCertificateIsNodes_iff (st : State Private) (id : NodeID)
    (getPrepareCertificate : ViewChangeVoteAPI.GetPrepareCertificateQ) :
    GetPrepareCertificateIsNodes st id getPrepareCertificate ↔
      (id < st.nodes.length ∧ st.nodes[id]!.isSome → getPrepareCertificate ()
          = st.nodes[id]!.get!.pcert) := by
  unfold GetPrepareCertificateIsNodes
  exact forall_honestNode_iff_get! st.nodes id
    (fun n => getPrepareCertificate () = n.pcert)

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
    · rw [ite_eq_left hg, ite_eq_right (not_not.2 hg)]
    · rw [ite_eq_right hg, ite_eq_left hg]

theorem allNodesCommitted_iff (nodes : List (Option Node)) :
    AllNodesCommitted nodes ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
        nodes[id]!.get!.ccert.isSome := by
  unfold AllNodesCommitted
  exact forall_congr' fun id => nodeCommittedAt_iff nodes id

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
  cases h : tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l => simp only [ifHonest_eq_ite_get!]

theorem exists_honest_iff (nodes : List (Option Node)) (dest : NodeID) :
    (∃ node : Node, HonestNode nodes dest node) ↔
      (dest < nodes.length ∧ nodes[dest]!.isSome) := by
  simpa using exists_honestNode_iff_get! nodes dest (fun _ => True)

theorem fairHelper_old (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : FairHelper pcall crypto codec task st tr ↔
      (let evt := EnumeratedNetwork.transitionEvent crypto tr.base
       let validLocal :=
         (match tr.base with
           | .local_ dest ctx _ =>
             dest < st.nodes.length ∧ st.nodes[dest]!.isSome
             → ¬ ctx.checkTimedOut ()
           | .global _ => True)
       if task.dest < st.nodes.length ∧ st.nodes[task.dest]!.isSome then
         let node := st.nodes[task.dest]!.get!
         node.ccert.isNone ∧
         validLocal ∧
         st.extra.send.isSome ∧
         st.extra.send.get!.2.isSome ∧
         st.extra.sentry.isSome ∧
         st.extra.deadline.isSome ∧
         st.extra.pstable ∧
         st.stable
         →
         match tr.base with
         | .local_ dest ctx l =>
           (match l with | .message _ _ _ _ => True | _ => False) ∧
           dest = task.dest ∧
           CommitReceiveTransitionOk codec pcall ctx.unseal_
               st.extra node dest evt
         | .global _ => False
       else
         True) := by
  unfold FairHelper
  simp only [ifHonest_eq_ite_get!, exists_honest_iff]
  exact Iff.rfl

theorem honestSendTransitionOk_old (st : State Private)
    (tr : Transition Private Nonce) :
    HonestSendTransitionOk st tr ↔ (match tr.base with
      | .local_ dest ctx l =>
        (match l with | .interrupt => True | _ => False) ∧
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
        dest = AbstractEphemeralLog.leader st.extra.params st.nodes.length ∧
        LeaderOk st ∧
        st.extra.send.isNone ∧
        (match ctx.interrupt () with | .send _ _ _ _ => True | _ => False) ∧
        (match ctx.interrupt () with
          | .send num _ _ _ => num = st.extra.params.entry
          | _ => False)
      | .global _ => False) := by
  unfold HonestSendTransitionOk
  cases tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l =>
    simp only [exists_honest_iff, and_assoc]
    exact Iff.rfl

theorem maliciousSendTransitionOk_old (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) :
    MaliciousSendTransitionOk pcall crypto st tr ↔
      (let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      match tr.base with
      | .local_ dest ctx l =>
        (match l with | .message _ _ _ _ => True | _ => False) ∧
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome ∧
        ¬ LeaderOk st ∧
        ¬ ctx.checkTimedOut () ∧
        st.extra.send.isNone ∧
        tr.abs.msend ∧
        (match evt with
          | .message msg sigs =>
            let pproof := pcall.pproof ctx.unseal_ st.extra.priv dest msg sigs
            pproof.isSome ∧
            (ctx.unseal_ pproof.get! ()).isSome
          | _ => False)
      | .global _ => False) := by
  unfold MaliciousSendTransitionOk
  cases tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l =>
    simp only [exists_honest_iff, and_assoc]
    exact Iff.rfl

end AbstractEphemeralLog
