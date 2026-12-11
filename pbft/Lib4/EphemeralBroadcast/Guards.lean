import Lib4.EphemeralBroadcast.Spec
import Framework.HonestNodeProof

open Runtime (NodeID)
open ProtocolDefinitions (ViewValue ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractEphemeralBroadcast

variable {Private Message Nonce : Type}

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome →
        nodes[id]!.get!.vproof.isNone ∧ nodes[id]!.get!.pcert.isNone ∧
        nodes[id]!.get!.ccert.isNone ∧ nodes[id]!.get!.precv.isNone ∧
        nodes[id]!.get!.cvote.isNone ∧ ¬ nodes[id]!.get!.retired := by
  simp only [InitNodes, forall_honestNode_iff_get!]

theorem allDelivered_iff (nodes : List (Option Node)) : AllDelivered nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome →
        nodes[id]!.get!.ccert.isSome := by
  simp only [AllDelivered, forall_honestNode_iff_get!]

theorem computeCommitSend_eq (nodes : List (Option Node)) :
    computeCommitSend nodes =
      (let honest := Partition.count (seqHonest nodes)
       let id := SeqUtil.find
         (SpecLibrary.honestMajorities honest (nodesCommitSends nodes))
       if id < nodes.length ∧
         nodes[id]!.isSome then nodes[id]!.get!.cvote else none) :=
  ifHonest_eq_ite_get! _ _ _ _

theorem validContextNodes_iff (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ) : ValidContextNodes nodes unseal_ ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
        ValidContextAt nodes[id]!.get! unseal_ := by
  simp only [ValidContextNodes, forall_honestNode_iff_get!]

theorem someVoted_iff (nodes : List (Option Node)) : SomeVoted nodes ↔
      ∃ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome ∧
        (nodes[id]!.get!.cvote.isSome ∨ nodes[id]!.get!.pcert.isSome) := by
  simp only [SomeVoted, exists_honestNode_iff_get!]

theorem noneRetiredNodes_iff (nodes : List (Option Node)) :
    NoneRetiredNodes nodes ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
        ¬ nodes[id]!.get!.retired := by
  simp only [NoneRetiredNodes, forall_honestNode_iff_get!]

theorem retirementOk_iff (nodes : List (Option Node)) : RetirementOk nodes ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
        CvoteIsFlagAt nodes[id]!.get! ∧ RetiredIsResetAt nodes[id]!.get! := by
  simp only [RetirementOk, forall_honestNode_iff_get!]

theorem cvoteIsFlagAt_none {node : Node} (h : CvoteIsFlagAt node)
    (hr : ¬ node.retired) (hp : node.pcert = none) : node.cvote = none := by
  cases e : node.cvote with
  | none => rfl
  | some v => have := h hr (by simp [e]); rw [e, hp] at this; cases this

theorem commitCertificateIsProposalAt_iff (st : State Private)
    (id : NodeID) : CommitCertificateIsProposalAt st id ↔
      (id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
        st.nodes[id]!.get!.ccert.isSome → st.extra.send.isSome ∧
        st.nodes[id]!.get!.ccert.get!.2 = st.extra.send.get!.1) := by
  unfold CommitCertificateIsProposalAt
  rw [forall_honestNode_iff_get! st.nodes id (fun n => n.ccert.isSome →
    st.extra.send.isSome ∧ n.ccert.get!.2 = st.extra.send.get!.1)]
  constructor
  · intro h ⟨a, b, c⟩; exact h ⟨a, b⟩ c
  · intro h ⟨a, b⟩ c; exact h ⟨a, b, c⟩

theorem checkPrepareCertificateCorrect_iff (certx : Private → ValueCertificate →
        Option ViewValue)
    (st : State Private) : CheckPrepareCertificateCorrect certx st ↔
      ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
          st.nodes[id]!.get!.pcert.isSome →
          certx st.extra.priv st.nodes[id]!.get!.pcert.get!.1 =
            some st.nodes[id]!.get!.pcert.get!.2 := by
  unfold CheckPrepareCertificateCorrect
  refine forall_congr' fun id => ?_
  rw [forall_honestNode_iff_get! st.nodes id (fun n => n.pcert.isSome →
    certx st.extra.priv n.pcert.get!.1 = some n.pcert.get!.2)]
  constructor
  · intro h ⟨a, b, c⟩; exact h ⟨a, b⟩ c
  · intro h ⟨a, b⟩ c; exact h ⟨a, b, c⟩

theorem checkCommitCertificateCorrect_iff (ccertx : Private → ValueCertificate →
      Option ViewValue) (st : State Private) :
    CheckCommitCertificateCorrect ccertx st ↔
      ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
          st.nodes[id]!.get!.ccert.isSome →
          ccertx st.extra.priv st.nodes[id]!.get!.ccert.get!.1 =
            some st.nodes[id]!.get!.ccert.get!.2 := by
  unfold CheckCommitCertificateCorrect
  refine forall_congr' fun id => ?_
  rw [forall_honestNode_iff_get! st.nodes id (fun n => n.ccert.isSome →
    ccertx st.extra.priv n.ccert.get!.1 = some n.ccert.get!.2)]
  constructor
  · intro h ⟨a, b, c⟩; exact h ⟨a, b⟩ c
  · intro h ⟨a, b⟩ c; exact h ⟨a, b, c⟩

theorem sendProofHeld_iff (st : State Private) : SendProofHeld st ↔
      (st.extra.send.isSome ∧ st.extra.send.get!.2.isNone →
        ∃ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome ∧
          st.nodes[id]!.get!.precv.isSome ∧
          st.nodes[id]!.get!.precv.get!.1 = st.extra.send.get!.1) := by
  unfold SendProofHeld
  refine imp_congr_right fun _ => ?_
  rw [exists_congr fun id => exists_honestNode_iff_get! st.nodes id
    (fun n => n.precv.isSome ∧ n.precv.get!.1 = st.extra.send.get!.1)]

theorem leaderok_iff (st : State Private) (leader : NodeID) :
    (∃ n : Node, HonestNode st.nodes leader n ∧ ¬ n.retired) ↔
      (leader < st.nodes.length ∧ st.nodes[leader]!.isSome ∧
          ¬ st.nodes[leader]!.get!.retired) :=
  exists_honestNode_iff_get! st.nodes leader (fun n => ¬ n.retired)

theorem proxy_old (unseal_ : PreprepareAPI.UnsealQ)
    (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private) (node : Node) :
    proxy unseal_ pcall crypto st node =
      { extra := st.extra, node := node,
        leaderok := decide (
          (leader st.extra.params st.nodes.length) < st.nodes.length ∧
          st.nodes[leader st.extra.params st.nodes.length]!.isSome ∧
          ¬ st.nodes[leader st.extra.params st.nodes.length]!.get!.retired),
        stable := st.stable, delay := st.delay, time := st.time, size :=
          st.nodes.length,
        xz := summarize st.nodes unseal_ } := by
  unfold proxy
  simp only [decide_eq_decide.2 (leaderok_iff st _)]

theorem nextNodes_old (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) : nextNodes pcall crypto codec st tr =
      match tr.base with
      | .local_ dest ctx _ =>
        if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
          let _evt := EnumeratedNetwork.transitionEvent crypto tr.base
          st.nodes.set dest (some (nextNodeLocal pcall crypto codec
            (proxy ctx.unseal_ pcall crypto st st.nodes[dest]!.get!) tr))
        else
          st.nodes
      | .global _ => st.nodes := by
  unfold nextNodes
  cases h : tr.base with
  | global _ => rfl
  | local_ dest ctx l => simp only [ifHonest_eq_ite_get!]

theorem nextBase_old (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) : nextBase pcall crypto codec st tr =
      match tr.base with
      | .global _ => st.extra
      | .local_ dest ctx _ =>
        if ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome) then
          st.extra
        else
          let _evt := EnumeratedNetwork.transitionEvent crypto tr.base
          let nodes := nextNodes pcall crypto codec st tr
          let sp := proxy ctx.unseal_ pcall crypto st st.nodes[dest]!.get!
          nextExtra pcall crypto codec sp (summarize nodes ctx.unseal_) tr := by
  unfold nextBase
  cases h : tr.base with
  | global _ => rfl
  | local_ dest ctx l =>
    simp only [ifHonest_eq_ite_get!]
    by_cases hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome
    · rw [ite_eq_left hg, ite_eq_right (not_not.2 hg)]
    · rw [ite_eq_right hg, ite_eq_left hg]

theorem fairHelper_old (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : FairHelper pcall crypto codec task st tr ↔
      (let validLocal : Bool := decide (match tr.base with
        | .local_ dest ctx _ =>
          dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
            ¬ ctx.checkTimedOut () ∧ ¬ ctx.retire () ∧
              ¬ st.nodes[dest]!.get!.retired
        | .global _ => True)
       if task.dest < st.nodes.length ∧ st.nodes[task.dest]!.isSome then
         let node := st.nodes[task.dest]!.get!
         let csend := computeCommitSend st.nodes
         FairProxy pcall crypto codec task st.stable st.nodes.length
           st.extra node csend tr validLocal
       else
         True) := by
  unfold FairHelper
  simp only [ifHonest_eq_ite_get!]
  split_ifs with hg
  · refine iff_of_eq
      (congrArg (FairProxy pcall crypto codec task st.stable st.nodes.length
      st.extra _ _ tr) (decide_eq_decide.2 ?_))
    cases h : tr.base with
    | global _ => exact Iff.rfl
    | local_ dest ctx l =>
      exact forall_honestNode_iff_get! st.nodes dest (fun n =>
        ¬ ctx.checkTimedOut () ∧ ¬ ctx.retire () ∧ ¬ n.retired)
  · exact Iff.rfl

end AbstractEphemeralBroadcast
