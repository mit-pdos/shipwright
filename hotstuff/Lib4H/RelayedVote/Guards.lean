import Lib4H.RelayedVote.Spec
import Framework.HonestNodeProof

open Runtime (NodeID Event)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractRelayedVote

variable {Private Message : Type}

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
        nodes[id]!.get!.recv.isNone = true ∧
        nodes[id]!.get!.send.isNone = true ∧
        nodes[id]!.get!.vproof.isNone = true ∧
        nodes[id]!.get!.retired = false := by
  simp only [InitNodes, forall_honestNode_iff_get!]

theorem existsHonest_iff (nodes : List (Option Node)) :
    ExistsHonest nodes ↔ ∃ id : Nat, id < nodes.length ∧
      nodes[id]!.isSome = true := by
  simp only [ExistsHonest, honestNode_iff_guard]

theorem leaderHonest_iff (st : State Private) : LeaderHonest st ↔
      leaderOf st.extra.params st.nodes.length < st.nodes.length ∧
      st.nodes[leaderOf st.extra.params st.nodes.length]!.isSome = true := by
  simp only [LeaderHonest, honestNode_iff_guard]

theorem validContext_iff (nodes : List (Option Node))
    (ctx : RelayedVoteAPI.Context) : ValidContext nodes ctx ↔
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

theorem acceptVote_iff (codec : Codec.Bytes Message)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ)
    (vv : PrivateCall Private) (st : State Private) (id : NodeID)
    (evt : Event) : AcceptVote codec pfcheck vv st id evt ↔
      match evt with
      | .message msg sigs =>
        id < st.nodes.length ∧
        st.nodes[id]!.isSome = true ∧
        AcceptVoteHelper codec pfcheck vv st.extra.params st.extra.priv
          st.nodes.length st.nodes[id]!.get! id msg sigs
      | _ => False := by
  unfold AcceptVote
  cases evt <;> simp [exists_honestNode_iff_get!]

theorem acceptCertificate_iff (codec : Codec.Bytes Message)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ) (vv : PrivateCall Private)
    (st : State Private) (id : NodeID) (evt : Event) :
    AcceptCertificate codec pfcheck vv st id evt ↔
      match evt with
      | .message msg sigs =>
        id < st.nodes.length ∧
        st.nodes[id]!.isSome = true ∧
        AcceptCertificateHelper codec pfcheck vv st.extra.params st.extra.priv
          (computeSend st.nodes) st.nodes.length st.nodes[id]!.get! id msg sigs
      | _ => False := by
  unfold AcceptCertificate
  cases evt <;> simp [exists_honestNode_iff_get!]

theorem acceptCertificateMessage_iff (codec : Codec.Bytes Message)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ)
    (vv : PrivateCall Private) (st : State Private) (id : NodeID)
    (evt : Event) : AcceptCertificateMessage codec pfcheck vv st id evt ↔
      match evt with
      | .message msg sigs =>
        id < st.nodes.length ∧
        st.nodes[id]!.isSome = true ∧
        AcceptCertificateMessageHelper codec pfcheck vv st.extra.params
          st.extra.priv st.nodes.length st.nodes[id]!.get! id msg sigs
      | _ => False := by
  unfold AcceptCertificateMessage
  cases evt <;> simp [exists_honestNode_iff_get!]

theorem acceptRelayedCertificate_iff (codec : Codec.Bytes Message)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ) (vv : PrivateCall Private)
    (st : State Private) (id : NodeID) (evt : Event) :
    AcceptRelayedCertificate codec pfcheck vv st id evt ↔
      match evt with
      | .message msg sigs =>
        id < st.nodes.length ∧
        st.nodes[id]!.isSome = true ∧
        AcceptRelayedCertificateHelper codec pfcheck vv st.extra.params
          st.extra.priv (computeSend st.nodes) st.nodes.length
          st.nodes[id]!.get! id msg sigs
      | _ => False := by
  unfold AcceptRelayedCertificate
  cases evt <;> simp [exists_honestNode_iff_get!]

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

theorem perturbProtocolStable_iff (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private)
    (tr : Transition Private Nonce) : PerturbProtocolStable vv crypto codec st tr ↔
      match tr.base with
      | .local_ dest ctx l =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
        ((match l with
            | .message _ src _ _ =>
              src < st.nodes.length ∧ st.nodes[src]!.isSome = true ∧
                (st.nodes[src]!.get!.send.isSome = true ∨
                  st.nodes[src]!.get!.recv.isSome = true)
            | _ => False) ∨
          ((match l with | .interrupt => True | _ => False) ∧
            (match ctx.interrupt () with | .send .. => True | _ => False)) ∨
          ((match l with | .message .. => True | _ => False) ∧
            dest = leaderOf st.extra.params st.nodes.length ∧
            ∀ n, HonestNode (nextNodes vv crypto codec st tr) dest n →
              n.recv.isSome = true))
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
      | .local_ dest ctx _ =>
        if ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) then
          st.extra
        else
          let nodes := nextNodes vv crypto codec st tr
          let send0 := computeSend st.nodes
          let send0' := computeSend nodes
          let send := if Ready st.extra.params st.nodes send0 then send0
            else none
          let send' := if Ready st.extra.params nodes send0' then send0'
            else none
          let delivered' := decide (AllDelivered nodes)
          nextExtra vv.certx st.stable st.time st.delay st.extra
            (decide (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
              ValidContext st.nodes ctx))
            (decide (ContextStepOk st.nodes[dest]!.get! tr))
              (decide (PerturbProtocolStable vv crypto codec st tr))
            send send' delivered' (decide (Retiring st.time tr))
            (decide (¬ RetireOk st.nodes[dest]!.get! tr))
            (decide (LeaderHonest st))
            (decide (CertAtLeader st.extra.params nodes)) tr.abs := by
  unfold nextBaseHelper
  cases h : tr.base with
  | global _ => rfl
  | local_ dest ctx l =>
    simp only [ifHonest_eq_ite_get!, forall_honest_iff]
    by_cases hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · rw [ite_eq_left hg, ite_eq_right (not_not.2 hg)]
    · rw [ite_eq_right hg, ite_eq_left hg]

theorem nowSendableMessageOkAt_old {pcall : PrivateCall Private}
    {codec : Codec.Bytes Message}
    {nodes : List (Option Node)} {params : Parameters} {priv : Private}
    {id : NodeID} {evt : Event}
    {nowSendableMessage : Option (ViewValue × ViewProof × ValueCertificate)}
    {pfcheck : RelayedVoteAPI.CheckViewProofQ} :
    NowSendableMessageOkAt pcall codec nodes params priv id evt
      nowSendableMessage pfcheck ↔
      let send := computeSend nodes
      (nowSendableMessage.isSome = true ↔
        (id < nodes.length ∧ nodes[id]!.isSome = true ∧
          (match evt with
            | .message msg sigs =>
              AcceptCertificateHelper codec pfcheck pcall params priv send
                  nodes.length nodes[id]!.get! id msg sigs ∨
                AcceptRelayedCertificateHelper codec pfcheck pcall params priv
                  send nodes.length nodes[id]!.get! id msg sigs
            | _ => False))) ∧
      (nowSendableMessage.isSome = true →
        let node := nodes[id]!.get!
        let vproof :=
          if node.vproof.isSome then node.vproof.get!.1
          else
            match evt with
            | .message msg sigs => messageProof pcall msg sigs
            | _ => default
        nowSendableMessage.get!.1 = send.get! ∧
        nowSendableMessage.get!.2.1 = vproof ∧
        nowSendableMessage.get!.2.2.view = params.view ∧
        pcall.certx priv nowSendableMessage.get!.2.2 = some send.get!) := by
  unfold NowSendableMessageOkAt
  simp only [exists_honestNode_iff_get!, forall_honestNode_iff_get!]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hs => h2 hs ⟨(h1.1 hs).1, (h1.1 hs).2.1⟩⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun hs _ => h2 hs⟩⟩

theorem nowEnterViewOkAt_old {vv : PrivateCall Private}
    {codec : Codec.Bytes Message}
    {nodes : List (Option Node)} {params : Parameters} {priv : Private}
    {id : NodeID} {evt : Event}
    {nowEnterView : Option (ViewProof × ViewValue × Option ValueCertificate)}
    {unseal_ : PreprepareAPI.UnsealQ} :
    NowEnterViewOkAt vv codec nodes params priv id evt nowEnterView unseal_ ↔
      let pfcheck := RelayedVoteAPI.checkViewProof unseal_
      (nowEnterView.isSome = true ↔
        (id < nodes.length ∧ nodes[id]!.isSome = true ∧
          nodes[id]!.get!.vproof.isNone = true ∧
          (match evt with
            | .message msg sigs =>
              AcceptVoteHelper codec pfcheck vv params priv nodes.length
                  nodes[id]!.get! id msg sigs ∨
                AcceptCertificateMessageHelper codec pfcheck vv params priv
                  nodes.length nodes[id]!.get! id msg sigs
            | _ => False))) ∧
      (nowEnterView.isSome = true →
        let pf :=
          match evt with
          | .message msg sigs => messageProof vv msg sigs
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
    {query : RelayedVoteAPI.Query}
    (h : QueryValidHelper vv codec st id evt query) : st.extra.ctxok = true ∧
        ¬ (id < st.nodes.length ∧ st.nodes[id]!.isSome = true ∧
          st.nodes[id]!.get!.retired = true) →
      NowSendableMessageOk vv codec st.nodes st.extra.params st.extra.priv id
        evt query.nowSendableMessage :=
  fun ⟨a, b⟩ => h.1 ⟨a, fun ⟨n, hn, hr⟩ => b (by
    obtain ⟨hl, hs, e⟩ := honestNode_iff_get!.1 hn
    exact ⟨hl, hs, e ▸ hr⟩)⟩

theorem fairHelper_old {vv : PrivateCall Private} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes Message} {task : Task} {st : State Private}
    {tr : Transition Private Nonce} (hC : FairHelper vv crypto codec task st tr)
    (h : task.dest < st.nodes.length ∧ st.nodes[task.dest]!.isSome = true ∧
      st.nodes[task.dest]!.get!.recv.isNone = true ∧
        st.nodes[task.dest]!.get!.retired = false ∧
      (computeSend st.nodes).isSome = true ∧
        Ready st.extra.params st.nodes (computeSend st.nodes) ∧
      st.extra.deadline.isSome = true ∧ st.extra.pstable = true ∧
      LeaderHonest st ∧
      (match tr.base with
        | .local_ dest ctx _ => dest = task.dest → ¬ ctx.retire () = true
        | .global _ => True)) :
    match tr.base with
    | .local_ dest _ l =>
      (match l with | .message .. => True | _ => False) ∧
      dest = task.dest ∧
      (((match l with
          | .message _ _ _ presigs => presigs.length = 1
          | _ => False) ∧
        MessageVoteReceiveOk vv crypto codec (computeSend st.nodes) st.extra
          st.nodes.length st.nodes[task.dest]!.get! tr) ∨
      MessageCertificateReceiveOk vv crypto codec (computeSend st.nodes)
        st.extra st.nodes.length st.nodes[task.dest]!.get! tr)
    | .global _ => False := by
  unfold FairHelper at hC
  obtain ⟨hl, hs, hr, hret, hsend, hu, hd, hp, hlead, hm⟩ := h
  have hn : HonestNode st.nodes task.dest st.nodes[task.dest]!.get! :=
    honestNode_iff_get!.2 ⟨hl, hs, rfl⟩
  have := hC ⟨⟨_, hn, hr, hret⟩, hsend, hu, hd, hp, hlead, hm⟩
  revert this
  generalize tr.base = b
  intro this
  cases b with
  | global _ => exact this
  | local_ dest ctx l => exact ⟨this.1, this.2.1, this.2.2 _ hn⟩

theorem not_exists_honest_old {nodes : List (Option Node)} {id : Nat} {P : Prop}
    (h : ¬(∃ n, HonestNode nodes id n) → P) :
    ¬(id < nodes.length ∧ nodes[id]!.isSome = true) → P :=
  fun hn => h fun ⟨_, hn'⟩ => hn hn'.guard

section RecvVproof

variable {Nonce : Type}

def NodeRecvVproof (node : Node) : Prop :=
  node.recv.isSome = true → node.vproof.isSome = true

theorem messageVoteReceiveOk_vproof {vv : PrivateCall Private}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes Message}
    {send : Option ViewValue} {ex : ExtraState Private} {size : NodeID}
    {node : Node} {tr : Transition Private Nonce}
    (h : MessageVoteReceiveOk vv crypto codec send ex size node tr) :
    node.vproof.isSome = true := by
  unfold MessageVoteReceiveOk at h
  dsimp only at h
  split at h
  · split at h
    · exact h.2.2.1
    · exact h.elim
  · exact h.elim

theorem nextNodeActive_recvVproof (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (send : Option ViewValue) (ex : ExtraState Private)
    (size : NodeID) (time : Runtime.Time)
    (tr : Transition Private Nonce) (node : Node)
    (hn : NodeRecvVproof node) :
    NodeRecvVproof (nextNodeActive vv crypto codec send ex size time tr node true) := by
  unfold NodeRecvVproof at *
  unfold nextNodeActive
  by_cases h1 : Retiring time tr
  · rw [if_pos h1]; simp
  rw [if_neg h1]
  by_cases h2 : InterruptWakeOk node tr
  · rw [if_pos h2]
    split
    · dsimp only
      split
      · simp
      · exact hn
    · exact hn
  rw [if_neg h2]
  by_cases h3 : InterruptSendOk node tr
  · rw [if_pos h3]
    split
    · dsimp only
      split
      · intro hr
        simp only [if_true] at hr
        simp [hn hr]
      · exact hn
    · exact hn
  rw [if_neg h3]
  by_cases h4 : MessageVoteDormantOk vv crypto codec ex size node tr
  · rw [if_pos h4]
    have hv : MessageVoteReceiveOk vv crypto codec send ex size node tr →
        node.vproof.isSome = true := messageVoteReceiveOk_vproof
    clear h1 h2 h3 h4
    dsimp only
    split
    · intro hr
      simp only [ite_true] at hr
      split at hr
      · rename_i hc
        simp [hv hc.1]
      · simp [hn hr]
    · exact hn
  rw [if_neg h4]
  by_cases h5 : MessageCertificateDormantOk vv crypto codec ex size node tr
  · rw [if_pos h5]
    dsimp only
    split
    · intro _
      dsimp only
      split <;> first | assumption | rfl | simp
    · exact hn
  rw [if_neg h5]
  simpa using hn

theorem nextNodeLocal_recvVproof (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (send : Option ViewValue) (ex : ExtraState Private)
    (size : NodeID) (time : Runtime.Time)
    (tr : Transition Private Nonce) (node : Node)
    (hc : (ex.ctxok && ((ex.ctxok && decide (ContextStepOk node tr)) ||
      tr.abs.ctxok)) = true)
    (hn : NodeRecvVproof node) :
    NodeRecvVproof (nextNodeLocal vv crypto codec send ex size time tr node) := by
  have h0 : NodeRecvVproof
      (if RetireOk node tr then node else { node with send := none }) := by
    split
    · exact hn
    · exact hn
  have h1 := nextNodeActive_recvVproof vv crypto codec send ex size time tr _ h0
  rw [← hc] at h1
  exact h1

theorem nextNode_recvVproof (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node)
    (hc : (st.extra.ctxok && ((st.extra.ctxok &&
      decide (ContextStepOk node tr)) || tr.abs.ctxok)) = true)
    (hn : NodeRecvVproof node) :
    NodeRecvVproof (nextNode vv crypto codec st tr id node) := by
  unfold nextNode nextNodeHelper
  split
  · split
    · exact nextNodeLocal_recvVproof _ _ _ _ _ _ _ _ _ hc hn
    · exact hn
  · exact hn

theorem initNodes_recvVproof {nodes : List (Option Node)} (h : InitNodes nodes)
    {id : Nat} {node : Node} (hn : HonestNode nodes id node) :
    NodeRecvVproof node := by
  intro hr
  have := (h id node hn).1
  simp_all

end RecvVproof

section CertAtLeaderSec

theorem nextNodes_eq_pb (vv : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private)
    (tr : Transition Private Nonce) :
    nextNodes vv crypto codec st tr = ProofBuilder.nextNodes
      (nextNode vv crypto codec) st tr := by
  apply List.ext_getElem
  · simp only [nextNodes_old, ProofBuilder.nextNodes,
        Dafny.Seq.length_gen]
    split
    · split <;> simp
    · rfl
  · intro i h1 h2
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen]
    simp only [nextNode]
    rcases hb : tr.base with g | ⟨dest, ctx, l⟩
    · simp only [nextNodes_old, hb] at h1 ⊢
      cases st.nodes[i] <;> simp [nextNodeHelper, hb]
    · simp only [nextNodes_old, hb] at h1 ⊢
      have hi :
          i < st.nodes.length := by simpa [ProofBuilder.nextNodes] using h2
      by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
      · simp only [hv, and_self, ↓reduceIte, List.getElem_set]
        by_cases hdi : dest = i
        · subst hdi
          rw [getElem!_pos st.nodes dest hi] at hv
          obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hv.2
          simp [hn, getElem!_pos st.nodes dest hi]
        · simp only [hdi, ↓reduceIte]
          cases st.nodes[i] <;>
              simp [nextNodeHelper, hb, hdi]
      · simp only [hv, ↓reduceIte]
        cases hn : st.nodes[i] with
        | none => rfl
        | some n =>
          have hdi : dest ≠ i := by
            rintro rfl
            apply hv
            refine ⟨hi, ?_⟩
            rw [getElem!_pos st.nodes dest hi, hn]; rfl
          simp [nextNodeHelper, hb, hdi]

def StableCertAtLeader (st : State Private) : Prop :=
  st.extra.pstable = true → CertAtLeader st.extra.params st.nodes

theorem stableCertAtLeader_next (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (h : StableCertAtLeader st) :
    StableCertAtLeader (ProofBuilder.next TickOk (nextBase vv crypto codec)
      (nextNode vv crypto codec) st tr) := by
  simp only [ProofBuilder.next]
  split_ifs with hk
  · exact h
  rcases hb : tr.base with g | ⟨dest, ctx, l⟩
  · have he : nextBase vv crypto codec st tr = st.extra := by
      simp only [nextBase, nextBaseHelper_old, hb]
    cases g <;> (try simp only [he]) <;> exact h
  · have hn := nextNodes_eq_pb vv crypto codec st tr
    by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · intro hp
      simp only [nextBase, nextBaseHelper_old, hb, hv, and_self,
        not_true_eq_false, ↓reduceIte, nextExtra, Bool.and_eq_true] at hp ⊢
      rw [← hn]
      exact of_decide_eq_true hp.2
    · have he : nextBase vv crypto codec st tr = st.extra := by
        simp only [nextBase, nextBaseHelper_old, hb, hv, not_false_eq_true,
          ↓reduceIte]
      have hn' : nextNodes vv crypto codec st tr = st.nodes := by
        simp only [nextNodes_old, hb, hv, ↓reduceIte]
      simp only [he]
      rw [← hn, hn']
      exact h

theorem stableCertAtLeader_init (pcall : Codec.Bytes Message → PrivateCall Private)
    (st : State Private) (h : Init pcall st) : StableCertAtLeader st := by
  intro _ ln _ id node hn hr
  have h1 := (h.1 id node hn).1
  cases hrv : node.recv <;> simp_all

end CertAtLeaderSec

end AbstractRelayedVote
