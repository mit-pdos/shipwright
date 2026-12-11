import Lib4.EphemeralVote.Spec
import Framework.HonestNodeProof

open Runtime (NodeID Event)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractEphemeralVote

variable {Private Message : Type}

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get!.recv.isNone = true ∧
        nodes[id]!.get!.send.isNone = true ∧
        nodes[id]!.get!.vproof.isNone = true ∧
        nodes[id]!.get!.retired = false := by
  simp only [InitNodes, forall_honestNode_iff_get!]

theorem validContext_iff (nodes : List (Option Node))
    (ctx : EphemeralVoteAPI.Context) : ValidContext nodes ctx ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome = true →
        ValidContextAt nodes[id]!.get! ctx := by
  simp only [ValidContext, forall_honestNode_iff_get!]

theorem allDelivered_iff (nodes : List (Option Node)) : AllDelivered nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get!.recv.isSome = true := by
  simp only [AllDelivered, forall_honestNode_iff_get!]

theorem unanimousSend_iff (nodes : List (Option Node))
    (val : Option ViewValue) : UnanimousSend nodes val ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get!.send = val := by
  simp only [UnanimousSend, forall_honestNode_iff_get!]

theorem checkCertificateCorrect_iff (certx : Private → ValueCertificate →
        Option ViewValue)
    (st : State Private) : CheckCertificateCorrect certx st ↔
      ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
          st.nodes[id]!.get!.recv.isSome = true →
        certx st.extra.priv st.nodes[id]!.get!.recv.get!.1 =
          some st.nodes[id]!.get!.recv.get!.2 := by
  unfold CheckCertificateCorrect
  refine forall_congr' fun id => ?_
  rw [forall_honestNode_iff_get! st.nodes id (fun n => n.recv.isSome = true →
    certx st.extra.priv n.recv.get!.1 = some n.recv.get!.2)]
  constructor
  · intro h ⟨a, b, c⟩; exact h ⟨a, b⟩ c
  · intro h ⟨a, b⟩ c; exact h ⟨a, b, c⟩

theorem computeSend_eq (nodes : List (Option Node)) : computeSend nodes =
      (let id := SeqUtil.find
        (SpecLibrary.honestMajorities (Partition.count (seqHonest nodes))
        (nodesSends nodes))
      if id < nodes.length ∧
        nodes[id]!.isSome = true then nodes[id]!.get!.send else none) :=
  ifHonest_eq_ite_get! _ _ _ _

variable {Nonce : Type}

theorem nextNodes_old (vv : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) : nextNodes vv crypto codec st tr =
      match tr.base with
      | .local_ dest _ _ =>
        if dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true then
          let node :=
              nextNodeHelper vv crypto codec st tr dest st.nodes[dest]!.get!
          st.nodes.set dest (some node)
        else
          st.nodes
      | .global _ =>
        st.nodes := by
  unfold nextNodes
  cases h : tr.base with
  | global _ => rfl
  | local_ dest ctx l => simp only [ifHonest_eq_ite_get!]

theorem perturbProtocolStable_iff (st : State Private)
    (tr : Transition Private Nonce) : PerturbProtocolStable st tr ↔
      match tr.base with
      | .local_ dest ctx l =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
        ((match l with
            | .message _ src _ _ =>
              src < st.nodes.length ∧ st.nodes[src]!.isSome = true ∧
                st.nodes[src]!.get!.send.isSome = true
            | _ => False) ∨
          ((match l with | .interrupt => True | _ => False) ∧
            (match ctx.interrupt () with | .send .. => True | _ => False)))
      | .global _ => False := by
  unfold PerturbProtocolStable
  cases h : tr.base with
  | global _ => rfl
  | local_ dest ctx l =>
    cases l <;> simp only [exists_honestNode_iff_get!, honestNode_iff_guard,
        and_assoc] <;> exact Iff.rfl

theorem nextBaseHelper_old (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) : nextBaseHelper vv crypto codec st tr =
      match tr.base with
      | .global _ => st.extra
      | .local_ dest _ _ =>
        if ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) then
          st.extra
        else
          let nodes := nextNodes vv crypto codec st tr
          let send0 := computeSend st.nodes
          let send0' := computeSend nodes
          let send := if UnanimousSend st.nodes send0 then send0 else none
          let send' := if UnanimousSend nodes send0' then send0' else none
          let delivered' := decide (AllDelivered nodes)
          nextExtra vv.certx st.stable st.time st.delay st.extra
              (decide (PerturbProtocolStable st tr))
            send send' delivered' (decide (Retiring st.time tr)) tr.abs := by
  unfold nextBaseHelper
  cases h : tr.base with
  | global _ => rfl
  | local_ dest ctx l =>
    simp only [ifHonest_eq_ite_get!]
    by_cases hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · rw [ite_eq_left hg, ite_eq_right (not_not.2 hg)]
    · rw [ite_eq_right hg, ite_eq_left hg]

theorem nowSendableMessageOkAt_old {pcall : PrivateCall Private}
    {codec : Codec.Bytes Message}
    {nodes : List (Option Node)} {priv : Private} {id : NodeID} {evt : Event}
    {nowSendableMessage : Option (ViewValue × ViewProof × ValueCertificate)}
    {pfcheck : EphemeralVoteAPI.CheckViewProofQ} :
    NowSendableMessageOkAt pcall codec nodes priv id evt
      nowSendableMessage pfcheck ↔
      let send := computeSend nodes
      (nowSendableMessage.isSome = true ↔
        (id < nodes.length ∧ nodes[id]!.isSome = true ∧
          (match evt with
            | .message msg sigs =>
              AcceptCertificateHelper codec pfcheck pcall priv send nodes.length
                nodes[id]!.get! id msg sigs
            | _ => False))) ∧
      (nowSendableMessage.isSome = true →
        let node := nodes[id]!.get!
        let vproof :=
          if node.vproof.isSome then node.vproof.get!.1
          else
            match evt with
            | .message msg sigs => (pcall.decode msg sigs).get!.proof.get!
            | _ => default
        nowSendableMessage.get!.1 = send.get! ∧
        nowSendableMessage.get!.2.1 = vproof) := by
  unfold NowSendableMessageOkAt
  simp only [exists_honestNode_iff_get!, forall_honestNode_iff_get!]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hs => h2 hs ⟨(h1.1 hs).1, (h1.1 hs).2.1⟩⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun hs _ => h2 hs⟩⟩

theorem nowEnterViewOkAt_old {vv : PrivateCall Private}
    {codec : Codec.Bytes Message}
    {nodes : List (Option Node)} {priv : Private} {id : NodeID} {evt : Event}
    {nowEnterView : Option (ViewProof × ViewValue × Option ValueCertificate)}
    {unseal_ : PreprepareAPI.UnsealQ} :
    NowEnterViewOkAt vv codec nodes priv id evt nowEnterView unseal_ ↔
      let pfcheck := EphemeralBroadcastAPI.checkViewProof unseal_
      (nowEnterView.isSome = true ↔
        (id < nodes.length ∧ nodes[id]!.isSome = true ∧
          nodes[id]!.get!.vproof.isNone = true ∧
          (match evt with
            | .message msg sigs =>
              AcceptVoteHelper codec pfcheck vv priv nodes.length
                  nodes[id]!.get! id msg sigs
            | _ => False))) ∧
      (nowEnterView.isSome = true →
        let pf :=
          match evt with
          | .message msg sigs => (vv.decode msg sigs).get!.proof.get!
          | _ => default
        nowEnterView.get!.1 = pf ∧
        (unseal_ pf ()).isSome = true ∧
        nowEnterView.get!.2.1 = (unseal_ pf ()).get!.1 ∧
        nowEnterView.get!.2.2 = (unseal_ pf ()).get!.2) := by
  unfold NowEnterViewOkAt
  simp only [exists_honestNode_iff_get!]
  exact Iff.rfl

theorem queryValid_sendable_old {vv : PrivateCall Private}
    {codec : Codec.Bytes Message}
    {st : State Private} {id : NodeID} {evt : Event}
    {query : EphemeralVoteAPI.Query}
    (h : QueryValidHelper vv codec st id evt query) :
        ¬ (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
          st.nodes[id]!.get!.retired = true) →
      NowSendableMessageOk vv codec st.nodes st.extra.priv id evt
        query.nowSendableMessage :=
  fun b => h.1 (fun ⟨n, hn, hr⟩ => b (by
    obtain ⟨hl, hs, e⟩ := honestNode_iff_get!.1 hn
    exact ⟨hl, hs, e ▸ hr⟩))

theorem fairHelper_old {vv : PrivateCall Private} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes Message} {task : Task} {st : State Private}
    {tr : Transition Private Nonce} (hC : FairHelper vv crypto codec task st tr)
    (h : task.dest < st.nodes.length ∧ st.nodes[task.dest]!.isSome = true ∧
      st.nodes[task.dest]!.get!.recv.isNone = true ∧
        st.nodes[task.dest]!.get!.retired = false ∧
      (computeSend st.nodes).isSome = true ∧
        UnanimousSend st.nodes (computeSend st.nodes) ∧
      st.extra.deadline.isSome = true ∧ st.extra.pstable = true ∧
      (match tr.base with
        | .local_ dest ctx _ => dest = task.dest → ¬ ctx.retire () = true
        | .global _ => True)) :
    match tr.base with
    | .local_ dest _ l =>
      (match l with | .message .. => True | _ => False) ∧
      (match l with | .message _ _ _ presigs => presigs.length =
                     1 | _ => False) ∧
      dest = task.dest ∧
      MessageVoteReceiveOk vv crypto codec (computeSend st.nodes) st.extra
        st.nodes.length st.nodes[task.dest]!.get! tr
    | .global _ => False := by
  unfold FairHelper at hC
  obtain ⟨hl, hs, hr, hret, hsend, hu, hd, hp, hm⟩ := h
  have hn : HonestNode st.nodes task.dest st.nodes[task.dest]!.get! :=
    honestNode_iff_get!.2 ⟨hl, hs, rfl⟩
  have := hC ⟨⟨_, hn, hr, hret⟩, hsend, hu, hd, hp, hm⟩
  revert this
  generalize tr.base = b
  intro this
  cases b with
  | global _ => exact this
  | local_ dest ctx l => exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2 _ hn⟩

theorem not_exists_honest_old {nodes : List (Option Node)} {id : Nat} {P : Prop}
    (h : ¬(∃ n, HonestNode nodes id n) → P) :
    ¬(id < nodes.length ∧ nodes[id]!.isSome = true) → P :=
  fun hn => h fun ⟨_, hn'⟩ => hn hn'.guard

end AbstractEphemeralVote
