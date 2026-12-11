import Lib4H.HSViewChangeVote.Spec
import Framework.HonestNodeProof

open Runtime (NodeID Time)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractHSViewChangeVote

variable {Private Message Nonce : Type}

theorem nodeTickOk_iff (nodes : List (Option Node)) (time delay : Time)
    (id : NodeID) : NodeTickOk nodes time delay id ↔
      (id < nodes.length ∧ nodes[id]!.isSome →
          time ≤ nodes[id]!.get!.time + delay) := by
  simp only [NodeTickOk]
  rw [forall_honestNode_iff_get!]

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome →
        ¬ nodes[id]!.get!.recv ∧ nodes[id]!.get!.send.isNone ∧
        nodes[id]!.get!.vproof.isNone ∧ nodes[id]!.get!.start = 0 ∧
        nodes[id]!.get!.time = 0 := by
  simp only [InitNodes, forall_honestNode_iff_get!]

theorem existsHonest_iff (nodes : List (Option Node)) :
    ExistsHonest nodes ↔ ∃ id : Nat, id < nodes.length ∧ nodes[id]!.isSome := by
  simp only [ExistsHonest, honestNode_iff_guard]

theorem validContext_iff (nodes : List (Option Node))
    (ccheck : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pfcheck : HSViewChangeVoteAPI.CheckViewProofQ) :
    ValidContext nodes ccheck pfcheck ↔
      ∀ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome →
        ValidContextAt nodes[id]!.get! ccheck pfcheck := by
  simp only [ValidContext, forall_honestNode_iff_get!]

theorem allDelivered_iff (nodes : List (Option Node)) : AllDelivered nodes ↔
      ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome →
        nodes[id]!.get!.recv := by
  simp only [AllDelivered, forall_honestNode_iff_get!]

theorem existsStarted_iff (nodes : List (Option Node)) : ExistsStarted nodes ↔
      ∃ id : NodeID, id < nodes.length ∧ nodes[id]!.isSome ∧
        nodes[id]!.get!.vproof.isSome := by
  simp only [ExistsStarted, exists_honestNode_iff_get!]

variable (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes Message)

theorem nextNodes_old (st : State Private) (tr : Transition Private Nonce) :
    nextNodes pcall crypto codec st tr =
      (let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      match tr.base with
      | .local_ dest _ _ =>
        if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
          st.nodes.set dest (some (nextNodeLocal pcall crypto codec
            (proxy pcall st evt st.nodes[dest]!.get!)
            tr))
        else
          st.nodes
      | _ =>
        st.nodes) := by
  unfold nextNodes
  cases h : tr.base with
  | global _ => rfl
  | local_ dest ctx l => simp only [ifHonest_eq_ite_get!]

theorem nextBase_global (st : State Private)
    (tr : Transition Private Nonce) {g : EnumeratedNetwork.GlobalTransition}
    (h : tr.base = .global g) : nextBase pcall crypto codec st tr = st.extra := by
  obtain ⟨base, abs⟩ := tr
  simp only at h
  subst h
  rfl

theorem nextBaseHelper_old (st : State Private)
    (tr : Transition Private Nonce) :
    nextBaseHelper pcall crypto codec st tr = (match tr.base with
      | .global _ => st.extra
      | .local_ dest _ _ =>
        if dest < st.nodes.length ∧ st.nodes[dest]!.isSome then
          let evt := EnumeratedNetwork.transitionEvent crypto tr.base
          let nodes := nextNodes pcall crypto codec st tr
          nextExtra pcall crypto codec (proxy pcall st evt st.nodes[dest]!.get!)
            (summarize nodes) tr
        else
          st.extra) := by
  unfold nextBaseHelper
  cases h : tr.base with
  | global _ => rfl
  | local_ dest ctx l => simp only [ifHonest_eq_ite_get!]

theorem contextStep_old (st : State Private) (tr : Transition Private Nonce) :
    ContextStep st tr ↔ (match tr.base with
      | .local_ dest ctx _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
          ValidContext st.nodes ctx.checkPrepareCertificate ctx.checkViewProof
      | _ => True) := by
  unfold ContextStep
  cases tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l => simp only [honestNode_iff_guard]

theorem liveStep_old (st : State Private) (tr : Transition Private Nonce) :
    LiveStep st tr ↔ (match tr.base with
      | .local_ dest ctx _ =>
        dest < st.nodes.length ∧ st.nodes[dest]!.isSome →
          LiveContextAt st.extra.params ctx
      | _ => True) := by
  unfold LiveStep
  cases tr.base with
  | global _ => exact Iff.rfl
  | local_ dest ctx l =>
    exact forall_honestNode_iff_get! st.nodes dest
      (fun _ => LiveContextAt st.extra.params ctx)

theorem fairHelper_sendF_old {vv : PrivateCall Private}
    {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes Message} {tdest : NodeID} {st : State Private}
    {tr : Transition Private Nonce}
    (h : ¬ FairHelper vv crypto codec (.sendF tdest) st tr) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let vote := match tr.base, evt with
      | .local_ _ _ (.message _ _ lmsg _), .message _ sigs => vv.vote lmsg sigs
      | _, _ => none
    ((tdest < st.nodes.length ∧ st.nodes[tdest]!.isSome ∧
     st.nodes[tdest]!.get!.send.isNone ∧
     ExistsStarted st.nodes ∧
     st.stable ∧
     LiveStep st tr) ∧
    ¬ (match tr.base with
     | .local_ dest _ _ =>
       dest = tdest ∧
       (let sp := proxy vv st evt st.nodes[dest]!.get!
        NodeFirstSendOk sp tr ∨
        (vote.isSome ∧ vote.get!.src < st.nodes.length ∧
            NodeEarlySendOk vv vote.get! sp tr))
     | _ => False)) := by
  dsimp only
  unfold FairHelper at h
  obtain ⟨⟨⟨node, hn, hsend⟩, hst, hstab, hlive⟩, hnc⟩ := not_imp.1 h
  obtain ⟨hl, hs, hnode⟩ := honestNode_iff_get!.1 hn
  refine ⟨⟨hl, hs, hnode ▸ hsend, hst, hstab, hlive⟩, fun hc => hnc ?_⟩
  · revert hc; cases tr.base with
    | global _ => exact id
    | local_ dest ctx l => exact fun hc => ⟨hc.1, fun n hn' => by
        obtain ⟨-, -, rfl⟩ := honestNode_iff_get!.1 hn'
        exact hc.2⟩

theorem fairHelper_receiveF_old {vv : PrivateCall Private}
    {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes Message} {tdest : NodeID} {st : State Private}
    {tr : Transition Private Nonce}
    (h : ¬ FairHelper vv crypto codec (.receiveF tdest) st tr) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let vote := match tr.base, evt with
      | .local_ _ _ (.message _ _ lmsg _), .message _ sigs => vv.vote lmsg sigs
      | _, _ => none
    ((tdest < st.nodes.length ∧ st.nodes[tdest]!.isSome ∧
     ¬ st.nodes[tdest]!.get!.recv ∧
     MajoritySent st.nodes ∧
     st.stable ∧
     LiveStep st tr) ∧
    ¬ (match tr.base with
     | .local_ dest ctx l =>
       (match l with | .message _ _ _ presigs => presigs.length =
                      1 | _ => False) ∧
       dest = tdest ∧
       vote.isSome ∧
       vote.get!.src < st.nodes.length ∧
       MessageReceiveOk vv codec st.nodes.length
         (decide (MajoritySent st.nodes)) st.extra.priv
         st.nodes[dest]!.get! st.nodes[vote.get!.src]! dest evt
           ctx.checkPrepareCertificate
         ctx.checkViewProof
     | _ => False)) := by
  dsimp only
  unfold FairHelper at h
  obtain ⟨⟨⟨node, hn, hrecv⟩, hmaj, hstab, hlive⟩, hnc⟩ := not_imp.1 h
  obtain ⟨hl, hs, hnode⟩ := honestNode_iff_get!.1 hn
  refine ⟨⟨hl, hs, hnode ▸ hrecv, hmaj, hstab, hlive⟩, fun hc => hnc ?_⟩
  · revert hc; cases tr.base with
    | global _ => exact id
    | local_ dest ctx l =>
       exact fun hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, fun n hn' => by
        obtain ⟨-, -, rfl⟩ := honestNode_iff_get!.1 hn'
        exact hc.2.2.2.2⟩

theorem fairHelper_sendF_apply {vv : PrivateCall Private}
    {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes Message} {tdest : NodeID} {st : State Private}
    {tr : Transition Private Nonce}
    (hF : FairHelper vv crypto codec (.sendF tdest) st tr) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let vote := match tr.base, evt with
      | .local_ _ _ (.message _ _ lmsg _), .message _ sigs => vv.vote lmsg sigs
      | _, _ => none
    (tdest < st.nodes.length ∧ st.nodes[tdest]!.isSome ∧
     st.nodes[tdest]!.get!.send.isNone ∧
     ExistsStarted st.nodes ∧
     st.stable ∧
     LiveStep st tr) →
    (match tr.base with
     | .local_ dest _ _ =>
       dest = tdest ∧
       (let sp := proxy vv st evt st.nodes[dest]!.get!
        NodeFirstSendOk sp tr ∨
        (vote.isSome ∧ vote.get!.src < st.nodes.length ∧
            NodeEarlySendOk vv vote.get! sp tr))
     | _ => False) := by
  dsimp only
  unfold FairHelper at hF
  rintro ⟨hl, hs, hsend, hst, hstab, hlive⟩
  have hn : HonestNode st.nodes tdest st.nodes[tdest]!.get! :=
      honestNode_iff_get!.2 ⟨hl, hs, rfl⟩
  have := hF ⟨⟨_, hn, hsend⟩, hst, hstab, hlive⟩
  revert this; cases tr.base with
  | global _ => exact id
  | local_ dest ctx l => exact fun hc => ⟨hc.1, hc.2 _ (hc.1 ▸ hn)⟩

theorem fairHelper_receiveF_apply {vv : PrivateCall Private}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes Message} {tdest : NodeID}
    {st : State Private} {tr : Transition Private Nonce}
    (hF : FairHelper vv crypto codec (.receiveF tdest) st tr) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let vote := match tr.base, evt with
      | .local_ _ _ (.message _ _ lmsg _), .message _ sigs => vv.vote lmsg sigs
      | _, _ => none
    (tdest < st.nodes.length ∧ st.nodes[tdest]!.isSome ∧
     ¬ st.nodes[tdest]!.get!.recv ∧
     MajoritySent st.nodes ∧
     st.stable ∧
     LiveStep st tr) →
    (match tr.base with
     | .local_ dest ctx l =>
       (match l with | .message _ _ _ presigs => presigs.length =
                      1 | _ => False) ∧
       dest = tdest ∧
       vote.isSome ∧
       vote.get!.src < st.nodes.length ∧
       MessageReceiveOk vv codec st.nodes.length
         (decide (MajoritySent st.nodes)) st.extra.priv
         st.nodes[dest]!.get! st.nodes[vote.get!.src]! dest evt
           ctx.checkPrepareCertificate
         ctx.checkViewProof
     | _ => False) := by
  dsimp only
  unfold FairHelper at hF
  rintro ⟨hl, hs, hrecv, hmaj, hstab, hlive⟩
  have hn : HonestNode st.nodes tdest st.nodes[tdest]!.get! :=
      honestNode_iff_get!.2 ⟨hl, hs, rfl⟩
  have := hF ⟨⟨_, hn, hrecv⟩, hmaj, hstab, hlive⟩
  revert this; cases tr.base with
  | global _ => exact id
  | local_ dest ctx l =>
    exact fun hc =>
        ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2 _ (hc.2.1 ▸ hn)⟩

theorem seqHonest_spec {T : Type} (nodes : List (Option T)) :
    nodes.length = (seqHonest nodes).length :=
  EnumeratedNetwork.honestNodes_spec nodes

theorem sendFreshPartition_spec (nodes : List (Option Node))
    (pcert : Option ProtocolDefinitions.ValueCertificate) :
    (sendFreshPartition nodes pcert).length = nodes.length := by
  simp [sendFreshPartition, Dafny.Seq.length_gen]

end AbstractHSViewChangeVote
