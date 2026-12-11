import Lib4.Client.Spec
import Framework.HonestNodeProof

open Runtime (NodeID Event)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractClient

variable {T Private Message Nonce : Type}

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get!.recvreq.isNone = true ∧
          nodes[id]!.get!.sendresp.isNone = true := by
  simp only [InitNodes, forall_honestNode_iff_get!]

theorem allSendsDelivered_iff (nodes : List (Option Node)) :
    AllSendsDelivered nodes ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
        ¬ (nodes[id]!.get!.recvreq.isNone = true) := by
  simp only [AllSendsDelivered, forall_honestNode_iff_get!]

theorem allNodesResponseMatch_iff (nodes : List (Option Node))
    (val : ViewValue) : AllNodesResponseMatch nodes val ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get!.sendresp = some val := by
  simp only [AllNodesResponseMatch, forall_honestNode_iff_get!]

theorem nodesUnanimousResponse_iff (nodes : List (Option Node)) :
    NodesUnanimousResponse nodes ↔
      ∃ id0 : NodeID, id0 < nodes.length ∧ nodes[id0]!.isSome = true ∧
        nodes[id0]!.get!.sendresp.isSome = true ∧
        AllNodesResponseMatch nodes nodes[id0]!.get!.sendresp.get! := by
  unfold NodesUnanimousResponse
  refine exists_congr fun id0 => ?_
  rw [exists_honestNode_iff_get! nodes id0 (fun n => n.sendresp.isSome = true ∧
    AllNodesResponseMatch nodes n.sendresp.get!)]

theorem proxy_old (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) : proxy pcall crypto st =
      { extra := st.extra,
        clientok := decide (st.extra.params.client < st.nodes.length) &&
          st.nodes[st.extra.params.client]!.isSome,
        time := st.time, stable := st.stable, delay := st.delay, xz :=
          summarize st.nodes } := by
  simp only [proxy, StateProxy.mk.injEq, true_and, and_true]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, honestNode_iff_guard]

theorem nextBase_old (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) : nextBase pcall crypto codec st tr =
      match tr.base with
      | .global _ => st.extra
      | .local_ dest _ _ =>
        if ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) then
          st.extra
        else
          let node := st.nodes[dest]!.get!
          let node' :=
            nextNodeLocal pcall crypto codec (proxy pcall crypto st) tr node
          let nodes' := st.nodes.set dest (some node')
          nextExtra pcall crypto codec (proxy pcall crypto st) tr
              (summarize nodes') := by
  unfold nextBase
  cases h : tr.base with
  | global _ => rfl
  | local_ dest ctx l =>
    simp only [ifHonest_eq_ite_get!]
    by_cases hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · rw [ite_eq_left hg, ite_eq_right (not_not.2 hg)]
    · rw [ite_eq_right hg, ite_eq_left hg]

theorem queryValid_old (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private) (id : NodeID)
    (evt : Event) (query : ClientAPI.Query) :
    QueryValid pcall crypto codec st id evt query =
      if id < st.nodes.length ∧ st.nodes[id]!.isSome = true then
        QueryValidHelper pcall crypto codec (proxy pcall crypto st) id evt query
          st.nodes[id]!.get!
      else
        True :=
  ifHonest_eq_ite_get! _ _ _ _

theorem ifHonest_some_eq (nodes : List (Option Node)) (id : Nat) :
    ifHonest nodes id some none =
      if id < nodes.length ∧
        nodes[id]!.isSome = true then nodes[id]! else none := by
  rw [ifHonest_eq_ite_get!]
  by_cases hg : id < nodes.length ∧ nodes[id]!.isSome = true
  · rw [ite_eq_left hg, ite_eq_left hg]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hg.2
    simp [hv]
  · rw [ite_eq_right hg, ite_eq_right hg]

theorem seqHonest_spec {T : Type} (nodes : List (Option T)) :
    nodes.length = (seqHonest nodes).length :=
  EnumeratedNetwork.honestNodes_spec nodes

theorem nodeResponseValues_spec (nodes : List (Option Node)) :
    (nodeResponseValues nodes).length = nodes.length := by
  simp [nodeResponseValues, Dafny.Seq.length_gen]

end AbstractClient
