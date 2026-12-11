import Lib4.View.Simplify
import Framework.Std.Lemmas

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ViewRestriction

theorem next_nodes {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    (next args).nodes = nextNodes args := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | global g => cases g <;> simp only [next, nextNodes] <;> split <;> rfl
  | local_ dest ctx l => simp [next]

theorem nextNodes_length {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    (nextNodes args).length = args.st.nodes.length := by
  unfold nextNodes
  split
  · split <;> simp
  · rfl

noncomputable def stepNode {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : NodeID) (ctx : ViewAPI.Context) : Node :=
  let pcall := applyCodec args.pcall0 args.codec
  let codec1 := AbstractProtocol2ViewChange.codec1 args.codec
  let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy
  let st1 :=
    proxy1 args.crypto pcall.first args.st args.st.nodes[dest]!.get!.first
    ctx.pp.unseal_
  let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy
  let st2 :=
    proxy2 args.crypto pcall.second args.st tr2 args.st.nodes[dest]!.get!.second
  { first := AbstractEphemeralBroadcast.nextNodeLocal pcall.first args.crypto
      codec1 st1 tr1,
    second := AbstractViewChangeVote.nextNodeLocal pcall.second args.crypto
      args.codec st2 tr2 }

theorem nextNodes_getElem! {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (i : Nat) : (nextNodes args)[i]! =
      match args.tr.base with
      | .local_ dest ctx _ =>
        if i = dest ∧ dest < args.st.nodes.length ∧
            args.st.nodes[dest]!.isSome = true then
          some (stepNode args dest ctx)
        else args.st.nodes[i]!
      | .global _ => args.st.nodes[i]! := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | global g => rfl
  | local_ dest ctx l =>
    simp only [nextNodes]
    by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · simp only [hv, and_self, ↓reduceIte, and_true]
      by_cases hi : i = dest
      · subst hi
        rw [getElem!_pos _ i (by simpa using hv.1)]
        simp [stepNode]
      · simp only [hi, ↓reduceIte]
        by_cases hl : i < st.nodes.length
        · rw [getElem!_pos _ i (by simpa using hl), getElem!_pos _ i hl,
            List.getElem_set_ne (Ne.symm hi)]
        · rw [getElem!_neg _ i (by simpa using hl), getElem!_neg _ i hl]
    · simp only [hv, ↓reduceIte, and_false]

theorem nextNodes_cases {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (i : Nat) : (nextNodes args)[i]! = args.st.nodes[i]! ∨
    ∃ ctx l, args.tr.base = .local_ i ctx l ∧ i < args.st.nodes.length ∧
      args.st.nodes[i]!.isSome = true ∧
        (nextNodes args)[i]! = some (stepNode args i ctx) := by
  rw [nextNodes_getElem!]
  split
  next dest ctx l hb =>
    split
    next h =>
      obtain ⟨rfl, h2, h3⟩ := h
      exact Or.inr ⟨ctx, l, hb, h2, h3, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem vc_nextNodeLocal_send {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (tr : AbstractViewChangeVote.Transition Private Nonce)
    (h : st.node.send.isSome = true) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st tr).send.isSome =
      true := by
  obtain ⟨base, abs⟩ := tr
  have hfs : ¬ AbstractViewChangeVote.NodeFirstSendOk st ⟨base, abs⟩ := by
    intro hf; unfold AbstractViewChangeVote.NodeFirstSendOk at hf
    obtain ⟨-, hf⟩ := hf; split at hf <;> simp_all
  cases base with
  | global g => simp [AbstractViewChangeVote.nextNodeLocal,
                 AbstractViewChangeVote.InterruptWakeOk,
      AbstractViewChangeVote.TimeoutOk, h]
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      simp only [AbstractViewChangeVote.nextNodeLocal,
        AbstractViewChangeVote.TimeoutOk,
        apply_ite AbstractViewChangeVote.Node.send, ↓reduceIte]
      split_ifs
      · split <;> exact h
      · exact h
    | timeout t =>
      simp only [AbstractViewChangeVote.nextNodeLocal,
        AbstractViewChangeVote.InterruptWakeOk,
        apply_ite AbstractViewChangeVote.Node.send, hfs, false_and,
          ↓reduceIte, ite_self]
      exact h
    | message cr src msg ps =>
      simp only [AbstractViewChangeVote.nextNodeLocal,
        AbstractViewChangeVote.InterruptWakeOk,
        AbstractViewChangeVote.TimeoutOk, EnumeratedNetwork.transitionEvent,
        apply_ite AbstractViewChangeVote.Node.send, apply_ite Option.isSome,
          Option.isSome_some,
        h, ite_self, false_and, ↓reduceIte]

theorem eb_step_is_rule_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h4 : QueryValidity args) (h5 : Invar args.crypto args.codec args.st) :
    let pcall := applyCodec args.pcall0 args.codec
    let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy
    let st1 :=
      proxy1 args.crypto pcall.first args.st args.st.nodes[dest]!.get!.first
      ctx.pp.unseal_
    ¬ args.st.nodes[dest]!.get!.first.retired ∧
    ¬ AbstractEphemeralBroadcast.Retiring st1.time tr1 ∧
    AbstractEphemeralBroadcast.RetireOk st1.node tr1 ∧
    AbstractEphemeralBroadcast.nextNodeLocal pcall.first args.crypto
        (AbstractProtocol2ViewChange.codec1 args.codec) st1 tr1 =
      AbstractEphemeralBroadcast.nextNodeRule pcall.first args.crypto
        (AbstractProtocol2ViewChange.codec1 args.codec) st1 tr1 ∧
    (let leader := ViewRestriction.leader args.st.extra args.st.nodes.length
     st1.leaderok = decide (leader < args.st.nodes.length ∧
         args.st.nodes[leader]!.isSome = true)) := by
  have hR := eb_step_is_rule args (by rw [hb]; trivial) (by rw [hb]; exact hv.1)
    (by rw [hb]; exact hv.2) h4 h5
  rw [hb] at hR
  obtain ⟨-, -, -, -, a, b, c, e, f⟩ := hR
  exact ⟨a, b, c, e, f⟩

theorem eb_nextNodeLocal_pcert {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring st.time tr)
    (h : st.node.pcert.isSome = true) :
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec st tr).pcert =
      st.node.pcert ∧
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec st tr).cvote =
      st.node.cvote := by
  unfold AbstractEphemeralBroadcast.nextNodeLocal
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, ite_false]
  repeat' split
  all_goals first
    | exact ⟨rfl, rfl⟩
    | simp_all

theorem nextNodes_isSome {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (i : Nat) : (nextNodes args)[i]!.isSome = args.st.nodes[i]!.isSome := by
  rcases nextNodes_cases args i with h | ⟨ctx, l, -, -, hs, h⟩ <;> rw [h]
  rw [hs]; rfl

theorem nextNodes_pcert {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h4 : QueryValidity args) (h5 : Invar args.crypto args.codec args.st)
    (i : Nat) (hp : args.st.nodes[i]!.get!.first.pcert.isSome = true) :
    (nextNodes args)[i]!.get!.first.pcert =
      args.st.nodes[i]!.get!.first.pcert ∧
    (nextNodes args)[i]!.get!.first.cvote =
      args.st.nodes[i]!.get!.first.cvote := by
  rcases nextNodes_cases args i with h' | ⟨ctx, l, hb, h2, h3, h'⟩ <;> rw [h']
  · exact ⟨rfl, rfl⟩
  obtain ⟨-, hr, -, -, -⟩ :=
      eb_step_is_rule_local args i ctx l hb ⟨h2, h3⟩ h4 h5
  simp only [Option.get!_some, stepNode]
  exact eb_nextNodeLocal_pcert _ _ _ _ _ hr hp

theorem nextNodes_send {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (i : Nat) (hp : args.st.nodes[i]!.get!.second.send.isSome = true) :
    (nextNodes args)[i]!.get!.second.send.isSome = true := by
  rcases nextNodes_cases args i with h' | ⟨ctx, l, -, -, -, h'⟩ <;> rw [h']
  · exact hp
  simp only [Option.get!_some, stepNode]
  exact vc_nextNodeLocal_send _ _ _ _ _ hp

theorem viewChange_sent_monotonic_aux {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    let st' := next args
    AbstractView.seqHonest st'.nodes = AbstractView.seqHonest args.st.nodes ∧
    Partition.sub_ (nodesViewChangeSent args.st.nodes)
      (nodesViewChangeSent st'.nodes) = true ∧
    (MajorityViewChangeSent args.st.nodes → MajorityViewChangeSent
        st'.nodes) := by
  intro st'
  simp only [st', next_nodes]
  have hl := nextNodes_length args
  have hh : AbstractView.seqHonest (nextNodes args) =
      AbstractView.seqHonest args.st.nodes := by
    apply List.ext_getElem
    · simp [AbstractView.seqHonest, EnumeratedNetwork.honestNodes, hl]
    · intro i h1 h2
      rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2, seqHonest_getElem!,
        seqHonest_getElem!, nextNodes_isSome]
  have hsub : Partition.sub_ (nodesViewChangeSent args.st.nodes)
      (nodesViewChangeSent (nextNodes args)) = true := by
    rw [Partition.sub_iff]
    refine ⟨by simp [nodesViewChangeSent, hl], fun i h h' hi => ?_⟩
    have hil :
        i < args.st.nodes.length := by simpa [nodesViewChangeSent] using h
    simp only [nodesViewChangeSent, Dafny.Seq.getElem_gen, Fin.getElem_fin,
      Bool.and_eq_true] at hi ⊢
    rw [← getElem!_pos _ i hil] at hi
    rw [← getElem!_pos _ i (by rw [hl]; exact hil), nextNodes_isSome]
    exact ⟨hi.1, nextNodes_send args i hi.2⟩
  refine ⟨hh, hsub, fun hm => ?_⟩
  unfold MajorityViewChangeSent at hm ⊢
  rw [hh]
  have := Partition.less_eq _ _ hsub
  simp only [Quorum.majority, decide_eq_true_eq] at hm ⊢
  omega

theorem queryValidity_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h : QueryValidity args) :
    ∃ q, args.qy = some q ∧ AbstractEphemeralBroadcast.QueryValidHelper
        (applyCodec args.pcall0 args.codec).first
        args.crypto (AbstractProtocol2ViewChange.codec1 args.codec)
        (AbstractProtocol2ViewChange.state1 args.st) dest
        (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q.first ∧
      AbstractViewChangeVote.QueryValidHelper
        (applyCodec args.pcall0 args.codec).second
        (AbstractProtocol2ViewChange.codec2 args.codec)
        (AbstractProtocol2ViewChange.state2 args.st) dest
        (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q.second := by
  obtain ⟨hiff, hq⟩ := h
  simp only [hb] at hiff hq
  obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.mp (hiff.mp hv)
  have := hq q hq'
  simp only [AbstractProtocol2ViewChange.QueryOk,
    AbstractEphemeralBroadcast.spec,
    AbstractViewChangeVote.spec, AbstractEphemeralBroadcast.QueryValid,
    AbstractViewChangeVote.QueryValid] at this
  exact ⟨q, hq', by rw [hb]; exact this.1, by rw [hb]; exact this.2⟩

theorem interpret_next_dest {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ id ctx l)
    (hv : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true) :
    interpretNode args.codec (next args) id (next args).nodes[id]!.get! =
      interpretNodeHelper (stepNode args id ctx) := by
  rw [next_nodes, nextNodes_getElem!, hb]
  simp only [hv, and_self, ↓reduceIte, Option.get!_some]
  rfl

theorem interpret_next_other {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h : match args.tr.base with
      | .local_ dest _ _ => ¬ (id = dest ∧ dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true)
      | .global _ => True) :
    interpretNode args.codec (ViewRestriction.next args) id
      (ViewRestriction.next args).nodes[id]!.get! =
      interpretNode args.codec args.st id args.st.nodes[id]!.get! := by
  rw [next_nodes, nextNodes_getElem!]
  split
  next dest ctx l hb =>
    rw [hb] at h
    simp only [h, ↓reduceIte]
    rfl
  · rfl

theorem abstract_nextNode_dest {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ id ctx l) (hd : id < args.st.nodes.length)
    (x : AbstractView.Node) :
    AbstractView.nextNode ((interpretPrivateCall args.pcall0) args.codec)
        args.crypto args.codec
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st)
        ⟨args.tr.base, interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy⟩ id x =
      AbstractView.nextNodeLocal (interpretPrivateCall args.pcall0 args.codec)
        args.crypto args.codec
        (AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
          args.crypto
          (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st) x)
        ⟨args.tr.base, interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy⟩ := by
  have hd' : id < (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length := by simpa [ProofBuilder.semiInterpretNodes] using hd
  simp only [AbstractView.nextNode, hb, ProofBuilder.semiInterpretStateExtra,
    hd', and_self, ↓reduceIte]

theorem abstract_nextNode_other {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h : match args.tr.base with
      | .local_ dest _ _ => id ≠ dest
      | .global _ => True)
    (x : AbstractView.Node) :
    AbstractView.nextNode ((interpretPrivateCall args.pcall0) args.codec)
        args.crypto args.codec
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st)
        ⟨args.tr.base, interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy⟩ id x = x := by
  simp only [AbstractView.nextNode]
  split
  next dest ctx l hb =>
    rw [hb] at h
    simp [h]
  · rfl

theorem vc_nextNodeLocal_send_isSome {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (tr : AbstractViewChangeVote.Transition Private Nonce) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st tr).send.isSome =
      true ↔ st.node.send.isSome = true ∨
        AbstractViewChangeVote.NodeFirstSendOk st tr ∨
      (match tr.base, EnumeratedNetwork.transitionEvent crypto tr.base with
        | .local_ _ ctx (.message _ _ lmsg _), .message emsg sigs =>
          (vv.vote lmsg sigs).isSome = true ∧
              (vv.vote lmsg sigs).get!.src < st.size ∧
          (codec.dec emsg).isSome = true ∧
          AbstractViewChangeVote.MessageOk vv st.node st.snode
            (vv.vote lmsg sigs).get!
            ctx.checkPrepareCertificate ctx.checkViewProof ∧
          AbstractViewChangeVote.NodeEarlySendOk vv
              (vv.vote lmsg sigs).get! st tr
        | _, _ => False) := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g =>
    simp [AbstractViewChangeVote.nextNodeLocal,
      AbstractViewChangeVote.InterruptWakeOk,
      AbstractViewChangeVote.TimeoutOk, AbstractViewChangeVote.NodeFirstSendOk]
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      simp only [AbstractViewChangeVote.nextNodeLocal,
        AbstractViewChangeVote.NodeFirstSendOk,
        AbstractViewChangeVote.TimeoutOk]
      split_ifs <;> (try split) <;> simp_all
    | timeout t =>
      simp only [AbstractViewChangeVote.nextNodeLocal,
        AbstractViewChangeVote.InterruptWakeOk,
        false_and, ↓reduceIte, apply_ite AbstractViewChangeVote.Node.send,
        apply_ite Option.isSome, Option.isSome_some, or_false]
      have hf : AbstractViewChangeVote.NodeFirstSendOk st
          ({ base := .local_ dest ctx (.timeout t), abs := abs } :
            AbstractViewChangeVote.Transition Private Nonce) →
          AbstractViewChangeVote.TimeoutOk st.node st.time
            ({ base := .local_ dest ctx (.timeout t), abs := abs } :
              AbstractViewChangeVote.Transition Private Nonce) :=
        fun h => h.1
      by_cases ht : AbstractViewChangeVote.TimeoutOk st.node st.time
          ({ base := .local_ dest ctx (.timeout t), abs := abs } :
            AbstractViewChangeVote.Transition Private Nonce)
      · by_cases hf' : AbstractViewChangeVote.NodeFirstSendOk st
            ({ base := .local_ dest ctx (.timeout t), abs := abs } :
              AbstractViewChangeVote.Transition Private Nonce)
        · simp only [ht, hf', ↓reduceIte, or_true]
        · simp only [ht, hf', ↓reduceIte, or_false]
      · simp only [ht, ↓reduceIte]
        exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd (hf h') ht)⟩
    | message cr src msg presigs =>
      simp only [AbstractViewChangeVote.nextNodeLocal,
        AbstractViewChangeVote.InterruptWakeOk,
        AbstractViewChangeVote.TimeoutOk,
          AbstractViewChangeVote.NodeFirstSendOk,
        EnumeratedNetwork.transitionEvent, false_and, and_false, ↓reduceIte, false_or,
        apply_ite AbstractViewChangeVote.Node.send, apply_ite Option.isSome,
          Option.isSome_some]
      split_ifs <;> simp_all [AbstractViewChangeVote.MessageOk]

theorem av_nextNodeLocal_vcsent {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).vcsent = true ↔
      st.node.vcsent = true ∨ AbstractView.NodeFirstSendOk st tr ∨
      (match tr.base with
        | .local_ dest ctx _ =>
          ¬ AbstractView.CommitReceiveTransitionOk codec pcall st dest
            (EnumeratedNetwork.transitionEvent crypto tr.base) ctx.pp.unseal_ ∧
          (AbstractView.nextNodeViewProof pcall crypto codec st tr).isSome =
              true ∧
          ¬ (tr.abs.prepare.isSome = true ∧
            ¬ AbstractView.NewViewReceiveTransitionOk codec pcall st dest
              (EnumeratedNetwork.transitionEvent crypto tr.base) ctx.pp.unseal_
              ctx.checkEarlierPrepareCertificate) ∧
          AbstractView.NodeEarlySendOk st tr
        | .global _ => False) := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g =>
    simp [AbstractView.nextNodeLocal, AbstractView.TimeoutOk,
        AbstractView.NodeFirstSendOk]
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      simp only [AbstractView.nextNodeLocal, AbstractView.NodeFirstSendOk,
        AbstractView.TimeoutOk, AbstractView.NodeEarlySendOk,
          EnumeratedNetwork.transitionEvent,
        AbstractView.CommitReceiveTransitionOk, false_and,
          and_false, ↓reduceIte]
      simp
    | timeout t =>
      simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
        apply_ite AbstractView.Node.vcsent,
          AbstractView.CommitReceiveTransitionOk,
          AbstractView.NodeEarlySendOk, false_and,
        and_false, ↓reduceIte, or_false]
      have hf : AbstractView.NodeFirstSendOk st
          ({ base := .local_ dest ctx (.timeout t), abs := abs } :
            AbstractView.Transition Private Nonce) →
          AbstractView.TimeoutOk st.node st.time
            ({ base := .local_ dest ctx (.timeout t), abs := abs } :
              AbstractView.Transition Private Nonce) ∧
                st.node.vproof.isSome = true :=
        fun h => ⟨h.1, by have h' := h.2; simp only at h'; exact h'.2.2⟩
      split_ifs <;> simp_all
    | message cr src msg presigs =>
      have hf : ¬ AbstractView.NodeFirstSendOk st
          ({ base := .local_ dest ctx (.message cr src msg presigs), abs :=
              abs } :
            AbstractView.Transition Private Nonce) := fun h => by
        simp [AbstractView.TimeoutOk, AbstractView.NodeFirstSendOk] at h
      simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
        apply_ite AbstractView.Node.vcsent, ite_self, true_and, hf, false_or]
      split_ifs <;> simp_all

theorem interpretTransition_earlysend {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (cparams : List (Option ViewImplementation.Parameters2))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (st : State P1 P2) (tr : Transition P1 P2 Nonce) (qy : Option Query)
    (h : (interpretTransition pcall0 cparams crypto codec st tr qy).earlysend =
        true) :
    match EnumeratedNetwork.transitionEvent crypto tr.base with
    | .message msg _ => ∃ m, codec.dec msg = some (.viewChange m)
    | _ => False := by
  simp only [interpretTransition, decide_eq_true_eq, InterpretNextEarlySend]
      at h
  revert h
  generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt
  cases evt with
  | message msg sigs =>
    intro h
    simp only at h ⊢
    cases hd : codec.dec msg with
    | none => simp [hd] at h
    | some u =>
      cases u with
      | first m => simp [hd] at h
      | second m => simp
  | _ => intro h; exact h.elim

theorem transition2_some {M1 M2 P1 P2 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (tr : Transition P1 P2 Nonce)
    (c c' : Context) (q : Query) : transition2 crypto codec tr c (some q) =
      transition2 crypto codec tr c' (some q) := by
  obtain ⟨base, abs⟩ := tr
  cases base <;> rfl

theorem transition1_some {M1 M2 P1 P2 Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (tr : Transition P1 P2 Nonce)
    (c c' : Context) (q : Query) : transition1 crypto codec tr c (some q) =
      transition1 crypto codec tr c' (some q) := by
  obtain ⟨base, abs⟩ := tr
  cases base <;> rfl

theorem nodesSent_semi_interpret {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2) :
    AbstractView.nodesSent
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      nodesViewChangeSent st.nodes := by
  apply List.ext_getElem
  · simp [AbstractView.nodesSent, nodesViewChangeSent,
        ProofBuilder.semiInterpretNodes]
  · intro i h1 h2
    simp only [AbstractView.nodesSent, nodesViewChangeSent,
      ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    split <;> simp_all [interpretNode, interpretNodeHelper]

theorem checkViewProof_eq (u : PreprepareAPI.UnsealQ) :
    ViewImplementation.checkViewProof u = ViewAPI.checkViewProof u := rfl

theorem interpretNodeHelper_vcsent (x : Node) :
    (interpretNodeHelper x).vcsent = x.second.send.isSome :=
  rfl

theorem vc_nextNodeLocal_recv {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (tr : AbstractViewChangeVote.Transition Private Nonce) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st tr).recv = true ↔
      st.node.recv = true ∨
      (match tr.base with
        | .local_ dest ctx (.message _ _ _ _) =>
          AbstractViewChangeVote.MessageReceiveOk vv codec st.size
            st.xz.msent st.extra.priv
            st.node st.snode dest (EnumeratedNetwork.transitionEvent crypto tr.base)
            ctx.checkPrepareCertificate ctx.checkViewProof
        | _ => False) := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g =>
    simp [AbstractViewChangeVote.nextNodeLocal,
      AbstractViewChangeVote.InterruptWakeOk, AbstractViewChangeVote.TimeoutOk]
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      simp only [AbstractViewChangeVote.nextNodeLocal,
          AbstractViewChangeVote.TimeoutOk]
      split_ifs <;> (try split) <;> simp_all
    | timeout t =>
      simp only [AbstractViewChangeVote.nextNodeLocal,
        AbstractViewChangeVote.InterruptWakeOk,
        false_and, ↓reduceIte, apply_ite AbstractViewChangeVote.Node.recv,
          ite_self, or_false]
    | message cr src msg presigs =>
      simp only [AbstractViewChangeVote.nextNodeLocal,
        AbstractViewChangeVote.InterruptWakeOk,
        AbstractViewChangeVote.TimeoutOk, EnumeratedNetwork.transitionEvent, false_and,
        ↓reduceIte, apply_ite AbstractViewChangeVote.Node.recv]
      split_ifs <;> simp_all [AbstractViewChangeVote.MessageReceiveOk,
          AbstractViewChangeVote.MessageOk]

theorem av_nextNodeViewProof_isSome {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (dest : NodeID) (ctx : ViewAPI.Context) (cr : Time) (src : NodeID)
    (msg : Runtime.Message) (presigs : List (EnumeratedNetwork.Message × Nonce))
    (abs : AbstractView.ExtraTransition Private)
    (h : AbstractView.CheckViewProof pcall ctx.pp.unseal_
      st.extra.priv st.node dest (EnumeratedNetwork.transitionEvent crypto
          (.local_ dest ctx (.message cr src msg presigs)))) :
    (AbstractView.nextNodeViewProof pcall crypto codec st
      ({ base := .local_ dest ctx (.message cr src msg presigs), abs := abs } :
        AbstractView.Transition Private Nonce)).isSome = true := by
  simp only [AbstractView.nextNodeViewProof]
  split
  · assumption
  · have hiw : ¬ AbstractView.InterruptWakeTransitionOk st
        ({ base := .local_ dest ctx (.message cr src msg presigs), abs :=
            abs } :
        AbstractView.Transition Private Nonce) := by
      simp [AbstractView.InterruptWakeTransitionOk]
    simp only [hiw, ↓reduceIte, EnumeratedNetwork.transitionEvent]
    simp_all

theorem av_nextNodeLocal_nvrecv {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).nvrecv = true ↔
      st.node.nvrecv = true ∨
      (match tr.base with
        | .local_ dest ctx _ =>
          AbstractView.NewViewReceiveTransitionOk codec pcall st dest
            (EnumeratedNetwork.transitionEvent crypto tr.base) ctx.pp.unseal_
            ctx.checkEarlierPrepareCertificate
        | .global _ => False) := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => simp [AbstractView.nextNodeLocal, AbstractView.TimeoutOk]
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      simp only [AbstractView.nextNodeLocal, AbstractView.TimeoutOk,
        EnumeratedNetwork.transitionEvent, AbstractView.CommitReceiveTransitionOk,
          AbstractView.NewViewReceiveTransitionOk,
        false_and, ↓reduceIte]
      simp
    | timeout t =>
      simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
        apply_ite AbstractView.Node.nvrecv, ite_self,
          AbstractView.NewViewReceiveTransitionOk,
        AbstractView.CommitReceiveTransitionOk, false_and, ↓reduceIte, or_false]
    | message cr src msg presigs =>
      have ht : ¬ AbstractView.TimeoutOk st.node st.time
          ({ base := .local_ dest ctx (.message cr src msg presigs), abs :=
              abs } :
            AbstractView.Transition Private Nonce) := by
              simp [AbstractView.TimeoutOk]
      have hvp : AbstractView.NewViewReceiveTransitionOk codec pcall st dest
          (EnumeratedNetwork.transitionEvent crypto
              (.local_ dest ctx (.message cr src msg presigs)))
          ctx.pp.unseal_ ctx.checkEarlierPrepareCertificate →
          (AbstractView.nextNodeViewProof pcall crypto codec st
            ({ base := .local_ dest ctx (.message cr src msg presigs), abs :=
                abs } :
        AbstractView.Transition Private Nonce)).isSome = true := by
        intro hn
        apply av_nextNodeViewProof_isSome
        simp only [AbstractView.NewViewReceiveTransitionOk,
            EnumeratedNetwork.transitionEvent] at hn
        exact hn.2.2.2.2.1
      have hcr : AbstractView.NewViewReceiveTransitionOk codec pcall st dest
          (EnumeratedNetwork.transitionEvent crypto
              (.local_ dest ctx (.message cr src msg presigs)))
          ctx.pp.unseal_ ctx.checkEarlierPrepareCertificate →
          ¬ AbstractView.CommitReceiveTransitionOk codec pcall st dest
            (EnumeratedNetwork.transitionEvent crypto
                (.local_ dest ctx (.message cr src msg presigs)))
            ctx.pp.unseal_ := by
        intro hn
        simp only [AbstractView.NewViewReceiveTransitionOk,
            EnumeratedNetwork.transitionEvent] at hn
        exact hn.2.2.2.2.2
      simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent,
        apply_ite AbstractView.Node.nvrecv, ite_self, true_and] at hvp hcr ⊢
      split_ifs
      all_goals first
        | (simp only [Bool.or_eq_true]; exact or_congr_right ⟨of_decide_eq_true, decide_eq_true⟩)
        | simp_all

theorem interpretPrivateCall_nvrecv {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) :
    (interpretPrivateCall pcall0 codec).nvrecv =
      interpretEnterNewView codec (applyCodec pcall0 codec) := rfl

theorem interpretPrivateCall_vproof {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) :
    (interpretPrivateCall pcall0 codec).vproof =
      interpretViewProof codec (applyCodec pcall0 codec) := rfl

theorem interpretPrivateCall_commit {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) :
    (interpretPrivateCall pcall0 codec).commit =
      interpretCommit codec (applyCodec pcall0 codec) := rfl

theorem checkViewProof_of_enter_ok {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2) (n : Node)
    (id : NodeID) (unseal_ : PreprepareAPI.UnsealQ) (msg : Runtime.Message)
    (sigs : List Signature) (m : M2) (v : AbstractViewChangeVote.Vote)
    (hn : st.nodes[id]! = some n) (hid : id < st.nodes.length)
    (hvpm : n.first.vproof = n.second.vproof)
    (hvc : codec.dec msg = some (.viewChange m))
    (hvote : (applyCodec pcall0 codec).second.vote msg sigs = some v)
    (hsrc : v.src < st.nodes.length)
    (hme : AbstractViewChangeVote.MessageEnterOk
      (applyCodec pcall0 codec).second n.second
      (if st.nodes[v.src]!.isSome =
          true then some st.nodes[v.src]!.get!.second else none) v
      (ViewAPI.checkViewProof unseal_)) :
    AbstractView.CheckViewProof (interpretPrivateCall pcall0 codec) unseal_
      (interpretPrivate st) (interpretNodeHelper n) id (.message msg sigs) := by
  have hs : st.nodes[id]!.isSome = true := by rw [hn]; rfl
  have e_node : st.nodes[id]!.get! = n := by rw [hn]; rfl
  simp only [AbstractView.CheckViewProof, interpretPrivateCall_vproof,
    interpretViewProof, hvc,
    hvote, interpretPrivate, Option.isSome_some, Option.get!_some, hid, hs,
      hsrc, true_and,
    and_self, e_node, hme, ↓reduceIte, interpretNodeHelper, hvpm]
  intro hnone
  have := hme.1 (by rw [Option.isNone_iff_eq_none] at hnone ⊢; exact hnone)
  simpa [ViewAPI.checkViewProof, RuntimeLibrary.futureOptionBool] using this

theorem messageReceiveOk_congr {Private Message : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (codec : Codec.Bytes Message)
    (size : NodeID) (msent : Bool) (priv : Private)
    (node : AbstractViewChangeVote.Node)
    (snode : Option AbstractViewChangeVote.Node) (id : NodeID)
    (evt : Event) (c c' : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (pf : ViewChangeVoteAPI.CheckViewProofQ)
    (hc : AbstractViewChangeVote.CheckPrepareCertificateEquivalence c c')
    (hv : AbstractViewChangeVote.VoteNewCertificateEquivalent
        vv.voteNewCertificate) :
    AbstractViewChangeVote.MessageReceiveOk vv codec size msent priv node
      snode id evt c pf ↔
      AbstractViewChangeVote.MessageReceiveOk vv codec size msent priv node
        snode id evt c' pf := by
  cases evt with
  | message msg sigs =>
    simp only [AbstractViewChangeVote.MessageReceiveOk,
        AbstractViewChangeVote.MessageOk]
    rw [hv c c' priv id _ _ sigs hc]
    have : ∀ p, (c p ()).isSome = (c' p ()).isSome := fun p => by rw [hc p]
    simp only [this]
  | _ => simp [AbstractViewChangeVote.MessageReceiveOk]

theorem interpretNodeHelper_nvrecv (x : Node) :
    (interpretNodeHelper x).nvrecv = x.second.recv :=
  rfl

theorem nodeInvar_some {P1 P2 : Type} (st : State P1 P2) (h : NodesInvar st)
    (i : Nat) (n : Node) (hn : st.nodes[i]! = some n) :
    (n.second.time ≤ st.time) ∧ (n.second.start ≤ n.second.time) ∧
    (n.second.vproof.isNone = true → n.second.start = 0) ∧
    (n.second.vproof.isNone = true → n.second.send.isNone = true) ∧
    n.first.vproof = n.second.vproof ∧
    (n.first.pcert.isSome = true → st.extra.first.send.isSome = true) ∧
    (NoNodesTimedOut st → n.second.send.isNone = true) ∧
    (n.second.send.isNone = true ∧ n.first.pcert.isSome = true →
        n.first.cvote.isSome = true) ∧
    (n.second.send.isSome = true ∧ n.first.pcert.isSome = true ∧
      n.first.cvote.isSome = true → n.second.send.get!.isSome = true) ∧
    (n.second.send.isSome = true ∧ n.second.send.get!.isSome = true ∧
        n.first.pcert.isSome = true ∧ n.first.cvote.isSome = true →
      (n.first.pcert.get!.1 = n.second.send.get!.get!.1) ∧
      (n.first.pcert.get!.2 = n.second.send.get!.get!.2)) := by
  have hi : i < st.nodes.length := by
    by_contra hc; rw [getElem!_neg st.nodes i hc] at hn; cases hn
  have := h i ⟨hi, by rw [hn]; rfl⟩
  simp only [hn, Option.get!_some] at this
  obtain ⟨a1, a2, a3, a4, a5, -, a7⟩ := this
  exact ⟨a1, a2, a3, a4, a5, a7⟩

theorem nodesCommitSends_semi_interpret {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2)
    (h : NodesInvar st) : AbstractView.nodesCommitSends
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      nodesCommitSends st.nodes := by
  apply List.ext_getElem
  · simp [AbstractView.nodesCommitSends, nodesCommitSends,
        ProofBuilder.semiInterpretNodes]
  · intro i h1 h2
    have hi : i < st.nodes.length := by simpa [nodesCommitSends] using h2
    simp only [AbstractView.nodesCommitSends, nodesCommitSends,
      ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    cases hn : st.nodes[i] with
    | none => simp
    | some n =>
      obtain ⟨-, -, -, -, -, -, -, -, h9, h10⟩ :=
        nodeInvar_some st h i n (by rw [getElem!_pos st.nodes i hi, hn])
      simp only [interpretNode, interpretNodeHelper, Option.isSome_some,
        Option.get!_some, true_and, Bool.and_eq_true]
      by_cases hp : n.first.pcert.isSome = true ∧ n.first.cvote.isSome = true
      · have hs := fun hs => h9 ⟨hs, hp.1, hp.2⟩
        have he := fun hs hs' => h10 ⟨hs, hs', hp.1, hp.2⟩
        by_cases hsend : n.second.send.isSome = true
        · simp [hp, hsend, hs hsend, (he hsend (hs hsend)).2]
        · simp [hp, hsend]
      · simp [hp]

theorem computeCommittable_iff {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2)
    (h : NodesInvar st) : AbstractView.ComputeCommittable
      (ProofBuilder.semiInterpretNodes interpretNode codec st) ↔
      (computeCommitSend st.nodes).isSome = true := by
  rw [AbstractView.computeCommittable_iff]
  simp only [nodesCommitSends_semi_interpret codec st h,
    seqHonest_semiInterpretNodes, computeCommitSend,
      semiInterpretNodes_getElem!]
  generalize SeqUtil.find _ = id0
  have hl : (ProofBuilder.semiInterpretNodes interpretNode codec st).length =
      st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  rw [hl]
  by_cases hi : id0 < st.nodes.length
  · cases hn : st.nodes[id0]! with
    | none => simp
    | some n =>
      obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := nodeInvar_some st h id0 n hn
      simp only [hi, Option.map_some, Option.isSome_some, Option.get!_some,
        interpretNodeHelper, true_and, Bool.and_eq_true]
      by_cases hp : n.first.pcert.isSome = true ∧ n.first.cvote.isSome = true
      · by_cases hsend : n.second.send.isSome = true
        · simp [hp, hsend, h9 ⟨hsend, hp.1, hp.2⟩]
        · simp [hp, hsend]
      · simp only [hp, ↓reduceIte, Option.isSome_none,
            Bool.false_eq_true, iff_false]
        tauto
  · simp [hi]

theorem computeCommitSend_send {P1 P2 : Type} (st : State P1 P2)
    (h : NodesInvar st) (hc : (computeCommitSend st.nodes).isSome = true) :
    st.extra.first.send.isSome = true := by
  simp only [computeCommitSend] at hc
  generalize SeqUtil.find _ = id0 at hc
  split at hc
  next hcond =>
    have := h id0 ⟨hcond.1, hcond.2.1⟩
    exact this.2.2.2.2.2.2.1 hcond.2.2.1
  · simp at hc

theorem computeCommitSend_eq_send {P1 P2 : Type} (st : State P1 P2)
    (h : InterpretContextOkNodes st.extra st.nodes)
    (hc : (computeCommitSend st.nodes).isSome = true) :
    computeCommitSend st.nodes = some st.extra.first.send.get!.1 := by
  simp only [computeCommitSend] at hc ⊢
  generalize SeqUtil.find _ = id0 at hc ⊢
  split at hc
  next hcond =>
    simp only [hcond, and_self, ↓reduceIte]
    have := h id0 ⟨hcond.1, hcond.2.1⟩ hcond.2.2.1
    rw [this.2]
  · simp at hc

theorem checkViewProof_eb_eq (u : PreprepareAPI.UnsealQ) :
    ViewAPI.checkViewProof u = EphemeralBroadcastAPI.checkViewProof u := rfl

theorem invar_next_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) :
    next args =
      { args.st with extra := nextExtra args (nextNodes args), nodes :=
                      nextNodes args } := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at hb
  subst hb
  simp [next]

theorem invar_next_nextExtra_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (nodes' : List (Option Node)) : nextExtra args nodes' =
      { first := AbstractEphemeralBroadcast.nextExtra
             (applyCodec args.pcall0 args.codec).first args.crypto
             (AbstractProtocol2ViewChange.codec1 args.codec)
             (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
               args.st args.st.nodes[dest]!.get!.first ctx.pp.unseal_)
             (summarize1 nodes' ctx.pp.unseal_)
             (transition1 args.crypto args.codec args.tr args.ctx0 args.qy),
        second := AbstractViewChangeVote.nextExtra
              (applyCodec args.pcall0 args.codec).second args.crypto
              (AbstractProtocol2ViewChange.codec2 args.codec)
              (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
                args.st
                (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
                args.st.nodes[dest]!.get!.second)
              (summarize2 nodes')
              (transition2 args.crypto args.codec args.tr args.ctx0
                  args.qy) } := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at hb
  subst hb
  simp only [nextExtra, hv, and_self, ↓reduceIte]

theorem invar_next_transfer {P1 P2 Message Nonce : Type}
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st st' : State P1 P2)
    (hn : st'.nodes = st.nodes)
    (hs : st'.extra.first.send = st.extra.first.send)
    (hp1 : st'.extra.first.params = st.extra.first.params)
    (hp2 : st'.extra.second.params = st.extra.second.params)
    (hd : st'.extra.second.deadline = st.extra.second.deadline)
    (ht : st.time ≤ st'.time) (hdl : st'.delay = st.delay)
    (hed : st'.extra.first.deadline = st.extra.first.deadline)
    (htk : st'.time = st.time ∨ (st'.time = st.time + 1 ∧ TickOk st))
    (h : Invar crypto codec st) : Invar crypto codec st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hto : NoNodesTimedOut st' → NoNodesTimedOut st := by
    intro hno i hi hti
    apply hno i (by rw [hn]; exact hi)
    simp only [NodeTimedOut, hn, hp2] at hti ⊢
    unfold Time at *
    exact ⟨hti.1, hti.2.1, hti.2.2.1, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs, hp1, hn]; exact h1
  · rw [hp1, hp2]; exact h2
  · rw [hd, hdl]; intro hx; have := h3 hx; unfold Time at *; omega
  · rw [hd, hn]; exact h4
  · intro i hi
    rw [hn] at hi
    have := h5 i hi
    simp only [hn, hs] at this ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := this
    unfold Time at *
    exact
        ⟨by omega, a2, a3, a4, a5, a6, a7, fun hno => a8 (hto hno), a9, a10,
             a11⟩
  · rw [hn]; exact h6
  · obtain ⟨hnodes, hd1, hd2⟩ := h7
    refine ⟨?_, ?_, ?_⟩
    · intro id hid
      rw [hn] at hid ⊢
      have := hnodes id hid
      simp only [InterpretContextOkNodeAt, hs] at this ⊢
      exact this
    · rw [hs, hed]; exact hd1
    · rw [hed]
      intro hd
      have := hd2 hd
      rcases htk with ht | ⟨ht, htick⟩
      · rw [ht]; exact this
      · rw [ht]
        have := htick.1 hd
        unfold Time at *
        omega

theorem invar_next_global {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hb : args.tr.base = .global g)
    (h1 : Invar args.crypto args.codec args.st) :
    Invar args.crypto args.codec (next args) := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at hb
  subst hb
  cases g <;> simp only [next] <;> split_ifs
  all_goals first
    | exact h1
    | (rename_i hnt
       exact invar_next_transfer crypto codec st _ rfl rfl rfl rfl rfl (by simp)
         rfl rfl (Or.inr ⟨rfl, by simpa using hnt⟩) h1)

theorem invar_next_eb_nextExtra {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.StateProxy Private)
    (xz : AbstractEphemeralBroadcast.Summary)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring st.time tr) :
    let ex := AbstractEphemeralBroadcast.nextExtra pcall crypto codec st xz tr
    ex.params = st.extra.params ∧
    (st.extra.send.isSome = true → ex.send = st.extra.send) ∧
    (ex.send.isSome = true ∧ ex.send.get!.2.isSome = true →
      st.extra.send.isSome = true ∨ st.leaderok = true) := by
  intro ex
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => simp only [ex, AbstractEphemeralBroadcast.nextExtra]; exact
                             ⟨trivial, fun _ => trivial, fun h => Or.inl h.1⟩
  | local_ dest ctx l =>
    simp only [ex, AbstractEphemeralBroadcast.nextExtra,
        AbstractEphemeralBroadcast.nextSend, hr,
      decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
    refine ⟨trivial, fun h => by simp [h], fun h => ?_⟩
    by_cases hs : st.extra.send.isSome = true
    · exact Or.inl hs
    right
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hh : AbstractEphemeralBroadcast.HonestSendTransitionOk st
        ({ base := .local_ dest ctx l, abs := abs } :
          AbstractEphemeralBroadcast.Transition Private Nonce)
    · simp only [AbstractEphemeralBroadcast.HonestSendTransitionOk] at hh
      exact hh.2.2.1
    · simp only [hh, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at h
      split_ifs at h <;> simp_all

theorem invar_next_vc_nextDeadline_bounds {Private : Type}
    (stable pstable' : Bool)
    (time delay duration : Time) (deadline : Option Time)
    (maj maj' delivered' : Bool)
    (tr : AbstractViewChangeVote.ExtraTransition Private)
    (hd : deadline.isSome = true → deadline.get! ≤ time +
        (delay + 1) + (delay + 1)) (hm : maj = true → maj' = true) :
    let d := AbstractViewChangeVote.nextDeadline stable pstable' time delay
      duration deadline maj maj' delivered' tr
    (d.isSome = true → d.get! ≤ time + (delay + 1) + (delay + 1)) ∧
    (maj' = false → d.isNone = true) := by
  intro d
  unfold Time at *
  have hb : ∀ x : Nat, x ≤ time + (delay + 1) + (delay + 1) →
      (some x).isSome = true →
      (some x).get! ≤ time + (delay + 1) + (delay + 1) := fun x hx _ => hx
  simp only [d, AbstractViewChangeVote.nextDeadline,
      AbstractViewChangeVote.ValidAcquireDeadline]
  by_cases c1 : delivered' = true
  · simp [c1]
  simp only [c1, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : (stable && pstable' && maj && deadline.isSome) = true
  · simp only [c2, ↓reduceIte]
    simp only [Bool.and_eq_true] at c2
    have hdl := hd c2.2
    refine ⟨fun _ => ?_, fun h => by simp [hm c2.1.2] at h⟩
    simp only [Option.get!_some]
    split
    next h => exact le_trans h.2.2 hdl
    · exact hdl
  simp only [c2, Bool.false_eq_true, ↓reduceIte]
  by_cases c3 : (stable && pstable' && (!maj && maj')) = true
  · simp only [c3, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at c3
    refine ⟨fun _ => ?_, fun h => by simp [c3.2.2] at h⟩
    simp only [Option.get!_some]
    apply Nat.ite_le_of
    · exact fun h => h.2.2
    · intro _; omega
  simp only [c3, Bool.false_eq_true, ↓reduceIte]
  by_cases c4 : (!maj') = true
  · simp [c4]
  simp only [c4, Bool.false_eq_true, ↓reduceIte]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false] at c4
  refine ⟨fun hs => ?_, fun h => by simp [c4] at h⟩
  by_cases c5 : tr.deadline.isSome = true
  · simp only [c5, ↓reduceIte, true_and] at hs ⊢
    apply Option.get!_ite_le_of
    · exact fun h => hd h.1
    · intro _
      simp only [Option.get!_some]
      apply Nat.ite_le_of
      · exact fun h => h.2
      · intro _
        apply Nat.ite_le_of
        · exact hd
        · intro _; omega
  · simp only [c5, Bool.false_eq_true, ↓reduceIte] at hs

theorem invar_next_vc_nextExtra {Private Message Nonce : Type}
    (pcall : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (xz : AbstractViewChangeVote.Summary)
    (tr : AbstractViewChangeVote.Transition Private Nonce)
    (hd : st.extra.deadline.isSome = true →
      st.extra.deadline.get! ≤ st.time + (st.delay + 1) + (st.delay + 1))
    (hm : st.xz.msent = true → xz.msent = true) :
    let ex := AbstractViewChangeVote.nextExtra pcall crypto codec st xz tr
    ex.params = st.extra.params ∧
    (ex.deadline.isSome = true → ex.deadline.get! ≤ st.time + (st.delay + 1) +
        (st.delay + 1)) ∧
    (xz.msent = false → ex.deadline.isNone = true) := by
  intro ex
  have := invar_next_vc_nextDeadline_bounds st.stable
    ((st.extra.pstable && (st.stable || !decide
        (AbstractViewChangeVote.PerturbProtocolStable pcall crypto
          codec st tr))) ||
      tr.abs.pstable) st.time st.delay
    (ProtocolDefinitions.duration st.extra.params.duration0 st.size
        st.extra.params.view)
    st.extra.deadline st.xz.msent xz.msent xz.delivered tr.abs hd hm
  exact ⟨rfl, this.1, this.2⟩

theorem invar_next_vc_node {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractViewChangeVote.StateProxy Private)
    (tr : AbstractViewChangeVote.Transition Private Nonce) :
    let n := sp.node
    let n' := AbstractViewChangeVote.nextNodeLocal vv crypto codec sp tr
    (n.time ≤ n'.time ∧ (n.time ≤ sp.time → n'.time ≤ sp.time)) ∧
    (n.vproof.isSome = true → n'.vproof = n.vproof ∧ n'.start = n.start) ∧
    (n'.vproof.isNone = true → n.vproof.isNone = true ∧ n'.start = n.start ∧
        n'.send = n.send) ∧
    (n'.start = n.start ∨ n'.start = n.time) ∧
    (n.send.isSome = true → n'.send = n.send) ∧
    (n.send.isNone = true → n'.send.isSome = true →
      (AbstractViewChangeVote.NodeFirstSendOk sp tr ∨ sp.xz.esent = true) ∧
      (match tr.base with
        | .local_ _ c _ => (c.getPrepareCertificate ()).isSome = true →
            n'.send = some (c.getPrepareCertificate ())
        | .global _ => True) ∧
      (match tr.base with
        | .local_ _ _ .interrupt => False
        | _ => True)) := by
  intro n n'
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g =>
    simp only [n', n, AbstractViewChangeVote.nextNodeLocal,
      AbstractViewChangeVote.InterruptWakeOk, AbstractViewChangeVote.TimeoutOk]
    simp
    intro h h'; simp [h] at h'
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      simp only [n', n, AbstractViewChangeVote.nextNodeLocal,
          AbstractViewChangeVote.TimeoutOk]
      by_cases hw :
          AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) sp.node
          ⟨.local_ dest ctx .interrupt, abs⟩
      · simp only [hw, ↓reduceIte]
        have hv : sp.node.vproof.isNone = true := hw.2.1
        cases ctx.interrupt () <;> simp_all
      · simp only [hw, ↓reduceIte]; simp_all
    | timeout t =>
      have hw :
          ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) sp.node
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.timeout t), abs⟩ := by
        simp [AbstractViewChangeVote.InterruptWakeOk]
      simp only [n', n, AbstractViewChangeVote.nextNodeLocal, hw, ↓reduceIte]
      by_cases ht :
          AbstractViewChangeVote.TimeoutOk (Nonce := Nonce) sp.node sp.time
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.timeout t), abs⟩
      · simp only [ht, ↓reduceIte]
        simp only [AbstractViewChangeVote.TimeoutOk] at ht
        by_cases hf : AbstractViewChangeVote.NodeFirstSendOk (Nonce := Nonce) sp
            ⟨EnumeratedNetwork.Transition.local_ dest ctx (.timeout t), abs⟩
        · have hf' := hf
          simp only [AbstractViewChangeVote.NodeFirstSendOk] at hf'
          simp only [hf, ↓reduceIte]
          unfold Time at *
          have hvs := hf'.2.2.2
          refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
          all_goals (try (intros; simp_all; done))
          all_goals (split <;> omega)
        · simp only [hf, ↓reduceIte]
          unfold Time at *
          refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
          all_goals (try (intros; simp_all; done))
          all_goals (split <;> omega)
      · simp only [ht, ↓reduceIte]; simp_all
    | message cr src msg ps =>
      have hw :
          ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) sp.node
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.message cr src msg ps),
              abs⟩ := by
        simp [AbstractViewChangeVote.InterruptWakeOk]
      have ht :
          ¬ AbstractViewChangeVote.TimeoutOk (Nonce := Nonce) sp.node sp.time
          ⟨EnumeratedNetwork.Transition.local_ dest ctx (.message cr src msg ps),
              abs⟩ := by
        simp [AbstractViewChangeVote.TimeoutOk]
      simp only [n', n, AbstractViewChangeVote.nextNodeLocal, hw,
        ht, ↓reduceIte,
        EnumeratedNetwork.transitionEvent, apply_ite AbstractViewChangeVote.Node.time,
        apply_ite AbstractViewChangeVote.Node.vproof,
          apply_ite AbstractViewChangeVote.Node.start,
        apply_ite AbstractViewChangeVote.Node.send, ite_self]
      clear hw ht
      by_cases he :
          (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).isSome = true ∧
          (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!.src <
            sp.size ∧
          (codec.dec msg).isSome = true ∧
          AbstractViewChangeVote.MessageEnterOk vv sp.node sp.snode
            (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!
              ctx.checkViewProof
      · simp only [he]
        clear he
        by_cases hv : sp.node.vproof.isSome = true
        · have hv' : sp.node.vproof.isNone = false := by
            cases h : sp.node.vproof <;> simp_all
          have hvn : sp.node.vproof ≠ none := by intro h; simp [h] at hv
          simp only [hv, hv', ↓reduceIte, Bool.false_eq_true]
          by_cases hm : AbstractViewChangeVote.MessageOk vv sp.node sp.snode
              (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!
                ctx.checkPrepareCertificate
              ctx.checkViewProof
          · by_cases hy : AbstractViewChangeVote.NodeEarlySendOk vv
                (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get! sp
                ⟨.local_ dest ctx (.message cr src msg ps), abs⟩
            · simp only [hm, hy, ↓reduceIte]
              simp only [AbstractViewChangeVote.NodeEarlySendOk] at hy
              simp_all
            · simp only [hm, hy, ↓reduceIte]
              simp_all
          · simp only [hm, ↓reduceIte]
            simp_all
        · have hv' : sp.node.vproof.isNone = true := by
            cases h : sp.node.vproof <;> simp_all
          simp only [hv, hv', ↓reduceIte, Bool.false_eq_true]
          by_cases hm : AbstractViewChangeVote.MessageOk vv sp.node sp.snode
              (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!
                ctx.checkPrepareCertificate
              ctx.checkViewProof
          · by_cases hy : AbstractViewChangeVote.NodeEarlySendOk vv
                (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get! sp
                ⟨.local_ dest ctx (.message cr src msg ps), abs⟩
            · simp only [hm, hy, ↓reduceIte]
              simp only [AbstractViewChangeVote.NodeEarlySendOk] at hy
              simp_all
            · simp only [hm, hy, ↓reduceIte]
              simp_all
          · simp only [hm, ↓reduceIte]
            simp_all
      · simp only [he]
        simp_all

theorem invar_next_eb_vproof {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring sp.time tr) :
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp tr).vproof =
      AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto
        codec sp tr := by
  unfold AbstractEphemeralBroadcast.nextNodeLocal
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, ite_false]
  repeat' split
  all_goals rfl

theorem invar_next_eb_node {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring sp.time tr)
    (hc0 : sp.node.pcert = none → sp.node.cvote = none) :
    let n := sp.node
    let n' := AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp tr
    (n.vproof.isSome = true → n'.vproof = n.vproof) ∧
    ((n'.pcert = n.pcert ∧ n'.cvote = n.cvote) ∨ (sp.extra.send.isSome = true ∧
        match tr.base with
        | .local_ _ ctx (.message _ _ _ _) =>
          n'.pcert.isSome = true ∧ n'.cvote.isSome = !ctx.checkTimedOut ()
        | _ => False)) := by
  intro n n'
  have hvp : n.vproof.isSome = true →
      AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto codec sp tr =
        n.vproof := by
    intro h
    obtain ⟨base, abs⟩ := tr
    simp only [AbstractEphemeralBroadcast.nextNodeViewProof]
    cases base with
    | global g => rfl
    | local_ dest ctx l =>
      simp only
      split_ifs with h1 h2
      · simp only [AbstractEphemeralBroadcast.nextMessageViewProof]
        split
        · split_ifs <;> simp_all [n]
        · rfl
      · simp only [AbstractEphemeralBroadcast.InterruptWakeTransitionOk] at h2
        simp_all [n]
      · rfl
  refine ⟨fun h => (invar_next_eb_vproof _ _ _ _ _ hr).trans (hvp h), ?_⟩
  simp only [n', n, AbstractEphemeralBroadcast.nextNodeLocal]
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, ite_false]
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact Or.inl ⟨rfl, rfl⟩
  | local_ dest ctx l =>
    cases l with
    | message cr src msg ps =>
      simp only [EnumeratedNetwork.transitionEvent]
      split
      · left; split <;> exact ⟨rfl, rfl⟩
      · split
        next h2 =>
          split_ifs
          all_goals first
            | (left; exact ⟨rfl, rfl⟩)
            | exact Or.inr ⟨h2.2.2.1, rfl, by
                have := hc0 (Option.isNone_iff_eq_none.mp h2.2.2.2.1)
                simp_all⟩
            | (left; simp_all)
        · left; exact ⟨rfl, rfl⟩
    | _ =>
      left
      simp only [EnumeratedNetwork.transitionEvent, ite_self, false_and, ↓reduceIte,
        and_self]

theorem invar_next_vc_vproof_timeout {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (d : Nat) (c : ViewChangeVoteAPI.Context)
    (abs : AbstractViewChangeVote.ExtraTransition Private) (t : Time) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
        ⟨.local_ d c (.timeout t), abs⟩).vproof = st.node.vproof := by
  have hw : ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
      ⟨.local_ d c (.timeout t), abs⟩ := by
    simp [AbstractViewChangeVote.InterruptWakeOk]
  unfold AbstractViewChangeVote.nextNodeLocal
  simp only [hw, ↓reduceIte]
  split_ifs <;> rfl

theorem invar_next_vc_vproof_message {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : AbstractViewChangeVote.StateProxy Private)
    (d : Nat) (c : ViewChangeVoteAPI.Context)
    (abs : AbstractViewChangeVote.ExtraTransition Private)
    (cr : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce)) (h : sp.node.vproof = none) :
    let sigs := EnumeratedNetwork.signMessages crypto ps src
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec sp
        ⟨.local_ d c (.message cr src msg ps), abs⟩).vproof =
      if (vv.vote msg sigs).isSome = true ∧
          (vv.vote msg sigs).get!.src < sp.size ∧
          (codec.dec msg).isSome = true ∧
          AbstractViewChangeVote.MessageEnterOk vv sp.node sp.snode
            (vv.vote msg sigs).get! c.checkViewProof then
        some ((vv.vote msg sigs).get!.proof,
          (match c.interrupt () with
            | .wake _ v o => (v, o)
            | _ => (none, none) : ViewValue × Option ValueCertificate))
      else none := by
  intro sigs
  have hw : ¬ AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) sp.node
      ⟨.local_ d c (.message cr src msg ps), abs⟩ := by
    simp [AbstractViewChangeVote.InterruptWakeOk]
  have ht : ¬ AbstractViewChangeVote.TimeoutOk (Nonce := Nonce) sp.node sp.time
      ⟨.local_ d c (.message cr src msg ps), abs⟩ := by
    simp [AbstractViewChangeVote.TimeoutOk]
  simp only [AbstractViewChangeVote.nextNodeLocal, hw, ht, ↓reduceIte,
    EnumeratedNetwork.transitionEvent,
    apply_ite AbstractViewChangeVote.Node.vproof, ite_self, h,
      Option.isSome_none,
    Bool.false_eq_true]
  rfl

theorem invar_next_option_eq {α : Type} [Inhabited α] (a b : Option α)
    (h1 : a.isSome = b.isSome) (h2 : a.isSome = true → a.get! = b.get!) : a =
      b := by
  cases a <;> cases b <;> simp_all

theorem invar_next_vproof_lockstep {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) (h3 : QueryValidity args)
    (h5 : Invar args.crypto args.codec args.st) (n : Node)
    (hn : args.st.nodes[dest]! = some n) (he : n.first.vproof = none)
    (hc : n.second.vproof = none) : (stepNode args dest ctx).first.vproof =
      (stepNode args dest ctx).second.vproof := by
  have hlt : dest < args.st.nodes.length := by
    by_contra hcn; rw [getElem!_neg args.st.nodes dest hcn] at hn; cases hn
  have hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true :=
    ⟨hlt, by rw [hn]; rfl⟩
  obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args dest ctx l hb hv h3
  have e_node : args.st.nodes[dest]!.get! = n := by rw [hn]; rfl
  have e1 :
      (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).base =
      AbstractProtocol2ViewChange.lockstep1 args.codec (.local_ dest
        (ViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx) l) := by
    simp only [transition1, base1, hb, hq]
  have e2 :
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base =
      AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ dest
        (ViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx) l) := by
    simp only [transition2, hb, hq]
  have hs1 : (AbstractProtocol2ViewChange.state1 args.st).nodes[dest]! =
      some n.first := by
    simp only [AbstractProtocol2ViewChange.state1, nodes1_getElem!, hn,
        Option.map_some]
  have hs2 : (AbstractProtocol2ViewChange.state2 args.st).nodes[dest]! =
      some n.second := by
    simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hn,
        Option.map_some]
  have hl1 :
      dest < (AbstractProtocol2ViewChange.state1 args.st).nodes.length := by
    simpa [AbstractProtocol2ViewChange.state1,
        ← AbstractProtocol2ViewChange.nodes1_spec] using hlt
  have hl2 :
      dest < (AbstractProtocol2ViewChange.state2 args.st).nodes.length := by
    simpa [AbstractProtocol2ViewChange.state2,
        ← AbstractProtocol2ViewChange.nodes2_spec] using hlt
  have hEn := (hE.2.1 _
      (honestNode_iff_get!.2 ⟨hl1, by rw [hs1]; rfl, rfl⟩)).2.2.2.2.2.2.2
  have hVn :=
      ((forall_honestNode_iff_get! _ _ _).1 hV.2.1 ⟨hl2, by rw [hs2]; rfl⟩).1
  rw [hs1, Option.get!_some] at hEn
  rw [hs2, Option.get!_some] at hVn
  obtain ⟨-, hr, -, -, -⟩ := eb_step_is_rule_local args dest ctx l hb hv h3 h5
  simp only [stepNode]
  rw [invar_next_eb_vproof _ _ _ _ _ hr]
  simp only [e_node]
  rw [hb] at e1 e2 hEn hVn
  generalize transition1 args.crypto args.codec args.tr args.ctx0 args.qy =
      tr1 at e1 ⊢
  generalize transition2 args.crypto args.codec args.tr args.ctx0 args.qy =
      tr2 at e2 ⊢
  obtain ⟨b1, a1⟩ := tr1
  obtain ⟨b2, a2⟩ := tr2
  simp only at e1 e2
  subst e1 e2
  cases l with
  | interrupt =>
    simp only [AbstractProtocol2ViewChange.lockstep1,
      AbstractProtocol2ViewChange.lockstep2,
      AbstractEphemeralBroadcast.nextNodeViewProof, EnumeratedNetwork.transitionEvent,
      AbstractViewChangeVote.nextNodeLocal,
        AbstractViewChangeVote.InterruptWakeOk,
      AbstractEphemeralBroadcast.InterruptWakeTransitionOk,
        ViewImplementation.context,
      ViewImplementation.viewChangeContext,
        ViewImplementation.viewChangeInterrupt,
      ViewImplementation.ephemeralBroadcastInterrupt, proxy1, proxy2, he, hc]
    cases hpi :
        ctx.pp.interrupt () <;> simp [hlt, AbstractViewChangeVote.TimeoutOk, hc]
  | timeout t =>
    simp only [AbstractProtocol2ViewChange.lockstep1,
      AbstractProtocol2ViewChange.lockstep2, invar_next_vc_vproof_timeout]
    simp [AbstractEphemeralBroadcast.nextNodeViewProof, EnumeratedNetwork.transitionEvent,
      AbstractEphemeralBroadcast.InterruptWakeTransitionOk, proxy1,
        proxy2, he, hc]
  | message cr src msg ps =>
    have hevt : EnumeratedNetwork.transitionEvent args.crypto
        (.local_ dest ctx (.message cr src msg ps) : EnumeratedNetwork.Transition
            ViewAPI.Context Nonce) =
        .message msg (EnumeratedNetwork.signMessages args.crypto ps src) := rfl
    rw [hevt] at hEn hVn
    have hev := hEn ctx.pp.unseal_ q.second.checkTimedOut
    simp only [AbstractEphemeralBroadcast.NowEnterViewOkAt] at hev
    rw [← proxy1_eq_proxy] at hev
    have hev' : q.first.nowEnterView ctx.pp.unseal_ q.second.checkTimedOut =
        AbstractEphemeralBroadcast.nextMessageViewProof ctx.pp.unseal_
          (q.second.checkTimedOut ())
          (applyCodec args.pcall0 args.codec).first args.crypto
          (AbstractProtocol2ViewChange.codec1 args.codec)
          (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
              n.first ctx.pp.unseal_)
          dest (.message msg (EnumeratedNetwork.signMessages args.crypto ps src)) := by
      apply invar_next_option_eq _ _ _ hev.2
      rw [hev.1]
      simp [proxy1, he]
    clear hev hEn
    have hvv := hVn (ViewImplementation.checkCertificate q.second.getView
      q.first.checkPrepareCertificate ctx.checkEarlierPrepareCertificate)
        (ViewAPI.checkViewProof ctx.pp.unseal_)
    simp only [AbstractViewChangeVote.NowEnterViewOkAt] at hvv
    clear hVn
    have hd1 : ∀ x, args.codec.dec msg = x → (∀ b, x ≠ some (.broadcast b)) →
        (AbstractProtocol2ViewChange.codec1 args.codec).dec msg = none := by
      intro x hx hnb
      simp only [AbstractProtocol2ViewChange.codec1,
        AbstractProtocol2ViewChange.decode1, SumCodec2View.decode1, hx]
    have hd2 : ∀ x, args.codec.dec msg = x → (∀ m, x ≠ some (.viewChange m)) →
        (AbstractProtocol2ViewChange.codec2 args.codec).dec msg = none := by
      intro x hx hnb
      simp only [AbstractProtocol2ViewChange.codec2,
        AbstractProtocol2ViewChange.decode2, SumCodec2View.decode2, hx]
    have hvnone : (∀ m, args.codec.dec msg ≠ some (.viewChange m)) →
        q.second.nowEnterView
          (ViewImplementation.checkCertificate q.second.getView
          q.first.checkPrepareCertificate ctx.checkEarlierPrepareCertificate)
          (ViewAPI.checkViewProof ctx.pp.unseal_) () = none := by
      intro hnv
      rw [← Option.not_isSome_iff_eq_none, hvv.1]
      rintro ⟨-, hacc⟩
      have := hacc.1
      rw [hd2 _ rfl hnv] at this
      simp at this
    have henone : (∀ b, args.codec.dec msg ≠ some (.broadcast b)) →
        q.first.nowEnterView ctx.pp.unseal_ q.second.checkTimedOut = none := by
      intro hnb
      rw [hev']
      simp [AbstractEphemeralBroadcast.nextMessageViewProof,
          hd1 _ rfl hnb, proxy1, he]
    cases hd : args.codec.dec msg with
    | none =>
      have hvn := hvnone (by simp [hd])
      have hen := henone (by simp [hd])
      simp only [AbstractProtocol2ViewChange.lockstep1,
          AbstractProtocol2ViewChange.lockstep2, hd]
      simp [AbstractEphemeralBroadcast.nextNodeViewProof,
        EnumeratedNetwork.transitionEvent, AbstractViewChangeVote.nextNodeLocal,
          AbstractViewChangeVote.InterruptWakeOk,
        AbstractEphemeralBroadcast.InterruptWakeTransitionOk,
          ViewImplementation.context,
        ViewImplementation.viewChangeContext,
          ViewImplementation.viewChangeInterrupt,
        ViewImplementation.ephemeralBroadcastInterrupt, proxy1, proxy2, he, hc,
          hvn, hen, checkViewProof_eq,
        AbstractViewChangeVote.TimeoutOk]
    | some u =>
      cases u with
      | first b =>
        have hvn := hvnone (by simp [hd])
        simp only [AbstractProtocol2ViewChange.lockstep1,
            AbstractProtocol2ViewChange.lockstep2, hd]
        have hl : AbstractEphemeralBroadcast.nextNodeViewProof
            (applyCodec args.pcall0 args.codec).first
            args.crypto (AbstractProtocol2ViewChange.codec1 args.codec)
            (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
                args.st n.first ctx.pp.unseal_)
            { base := .local_ dest (ViewImplementation.context args.codec
                (EnumeratedNetwork.transitionEvent args.crypto
                    (.local_ dest ctx (.message cr src msg ps))) q
                ctx).first (.message cr src msg ps), abs := a1 } =
            q.first.nowEnterView ctx.pp.unseal_ q.second.checkTimedOut := by
          rw [hev']
          simp only [AbstractEphemeralBroadcast.nextNodeViewProof,
            EnumeratedNetwork.transitionEvent, ↓reduceIte]
          rfl
        rw [hl]
        cases hq' :
            q.first.nowEnterView ctx.pp.unseal_ q.second.checkTimedOut with
        | none =>
          simp [AbstractViewChangeVote.nextNodeLocal,
            AbstractViewChangeVote.InterruptWakeOk,
            ViewImplementation.context, ViewImplementation.viewChangeContext,
            ViewImplementation.viewChangeInterrupt, proxy2, hc, hvn, hq',
              checkViewProof_eq,
            AbstractViewChangeVote.TimeoutOk, hevt]
        | some x =>
          simp [AbstractViewChangeVote.nextNodeLocal,
            AbstractViewChangeVote.InterruptWakeOk,
            ViewImplementation.context, ViewImplementation.viewChangeContext,
            ViewImplementation.viewChangeInterrupt, proxy2, hc, hq',
              checkViewProof_eq, hevt]
      | second m =>
        have hen := henone (by simp [hd])
        simp only [AbstractProtocol2ViewChange.lockstep1,
            AbstractProtocol2ViewChange.lockstep2, hd]
        rw [invar_next_vc_vproof_message _ _ _ _ _ _ _ _ _ _ _
            (by simp [proxy2, hc])]
        simp only [proxy2_eq_proxy
          (tr2 := ⟨.local_ dest (ViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto
                (.local_ dest ctx (.message cr src msg ps))) q ctx).second
            (.message cr src msg ps), a2⟩)]
        simp only [EnumeratedNetwork.transitionEvent]
        set vw := q.second.nowEnterView
          (ViewImplementation.checkCertificate q.second.getView
          q.first.checkPrepareCertificate ctx.checkEarlierPrepareCertificate)
          (ViewAPI.checkViewProof ctx.pp.unseal_) () with hvw
        have hspn :
              (AbstractViewChangeVote.proxy
                (applyCodec args.pcall0 args.codec).second
              (AbstractProtocol2ViewChange.state2 args.st)
              (.message msg (EnumeratedNetwork.signMessages args.crypto ps src))
                n.second).node = n.second := rfl
        have hd2' : (AbstractProtocol2ViewChange.codec2 args.codec).dec msg =
            some m := by
          simp [AbstractProtocol2ViewChange.codec2,
            AbstractProtocol2ViewChange.decode2, SumCodec2View.decode2, hd]
        have hC : ((applyCodec args.pcall0 args.codec).second.vote msg
              (EnumeratedNetwork.signMessages args.crypto ps src)).isSome = true ∧
            ((applyCodec args.pcall0 args.codec).second.vote msg
              (EnumeratedNetwork.signMessages args.crypto ps src)).get!.src <
              (AbstractViewChangeVote.proxy
                (applyCodec args.pcall0 args.codec).second
              (AbstractProtocol2ViewChange.state2 args.st)
              (.message msg (EnumeratedNetwork.signMessages args.crypto ps src))
                n.second).size ∧
            (args.codec.dec msg).isSome = true ∧
            AbstractViewChangeVote.MessageEnterOk
              (applyCodec args.pcall0 args.codec).second
              (AbstractViewChangeVote.proxy
                (applyCodec args.pcall0 args.codec).second
              (AbstractProtocol2ViewChange.state2 args.st)
              (.message msg (EnumeratedNetwork.signMessages args.crypto ps src))
                n.second).node
              (AbstractViewChangeVote.proxy
                (applyCodec args.pcall0 args.codec).second
              (AbstractProtocol2ViewChange.state2 args.st)
              (.message msg (EnumeratedNetwork.signMessages args.crypto ps src))
                n.second).snode
                ((applyCodec args.pcall0 args.codec).second.vote msg
                (EnumeratedNetwork.signMessages args.crypto ps src)).get!
              (ViewImplementation.checkViewProof ctx.pp.unseal_) ↔
                vw.isSome = true := by
          rw [hvv.1, hspn, hc]
          simp only [AbstractViewChangeVote.AcceptVote, hd2', hd,
            Option.isSome_some, true_and,
            Option.isNone_none, hspn, checkViewProof_eq]
        have hvwd : vw = q.second.nowEnterView
            (ViewImplementation.checkCertificate q.second.getView
            q.first.checkPrepareCertificate ctx.checkEarlierPrepareCertificate)
            (ViewImplementation.checkViewProof ctx.pp.unseal_) () := rfl
        by_cases hvs : vw.isSome = true
        · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hvs
          have hpp := hvv.2 hvs
          simp only [hp, Option.get!_some] at hpp
          simp only [ViewImplementation.context,
              ViewImplementation.viewChangeContext]
          simp only [eq_true (hC.mpr hvs), ↓reduceIte]
          have hp' : q.second.nowEnterView
              (ViewImplementation.checkCertificate q.second.getView
              q.first.checkPrepareCertificate
                ctx.checkEarlierPrepareCertificate)
              (ViewImplementation.checkViewProof ctx.pp.unseal_) () = some p :=
                hp
          have hpA : q.second.nowEnterView
              (ViewImplementation.checkCertificate q.second.getView
              q.first.checkPrepareCertificate
                ctx.checkEarlierPrepareCertificate)
              (ViewAPI.checkViewProof ctx.pp.unseal_) () = some p := hp
          rw [← hpp]
          simp only [AbstractEphemeralBroadcast.nextNodeViewProof,
            EnumeratedNetwork.transitionEvent,
            AbstractEphemeralBroadcast.InterruptWakeTransitionOk,
            ViewImplementation.ephemeralBroadcastInterrupt,
            ViewImplementation.viewChangeInterrupt, hen, hp', hpA,
              proxy1, he, hlt]
          cases hu : ctx.pp.unseal_ p () <;> simp [hu]
        · simp only [ViewImplementation.context,
              ViewImplementation.viewChangeContext]
          simp only [eq_false (fun h => hvs (hC.mp h)), ↓reduceIte]
          have hnA : q.second.nowEnterView
              (ViewImplementation.checkCertificate q.second.getView
              q.first.checkPrepareCertificate
                ctx.checkEarlierPrepareCertificate)
              (ViewAPI.checkViewProof ctx.pp.unseal_) () = none := by
            simpa using hvs
          simp [AbstractEphemeralBroadcast.nextNodeViewProof,
            EnumeratedNetwork.transitionEvent,
            AbstractEphemeralBroadcast.InterruptWakeTransitionOk,
            ViewImplementation.ephemeralBroadcastInterrupt, hnA, proxy1, he]

theorem invar_next_first_send_timed {Private Nonce : Type}
    (sp : AbstractViewChangeVote.StateProxy Private)
    (tr : AbstractViewChangeVote.Transition Private Nonce)
    (h : AbstractViewChangeVote.NodeFirstSendOk sp tr) :
    sp.node.vproof.isSome = true ∧ sp.node.start + ProtocolDefinitions.duration
      sp.extra.params.duration0 sp.size sp.extra.params.view < sp.time := by
  obtain ⟨base, abs⟩ := tr
  simp only [AbstractViewChangeVote.NodeFirstSendOk,
      AbstractViewChangeVote.TimeoutOk] at h
  obtain ⟨h1, h2⟩ := h
  cases base with
  | global g => exact h1.elim
  | local_ d c l =>
    cases l with
    | timeout lt =>
      simp only at h1 h2
      obtain ⟨-, h3, h4⟩ := h2
      have h5 : sp.node.vproof.isNone = false := by
        cases hv : sp.node.vproof <;> simp_all
      simp only [h5, Bool.false_eq_true, ↓reduceIte] at h3
      refine ⟨h4, ?_⟩
      unfold Time at *
      split at h3 <;> omega
    | _ => exact h1.elim

theorem invar_next_existsSent (nodes : List (Option Node))
    (h : ExistsViewChangeSent nodes) :
    ∃ j, j < nodes.length ∧ nodes[j]!.isSome = true ∧
      nodes[j]!.get!.second.send.isSome = true := by
  obtain ⟨j, hj, hjv⟩ := (Partition.count1 _).mp h
  have hj' : j < nodes.length := by
    simp only [nodesViewChangeSent, Dafny.Seq.length_gen] at hj; omega
  simp only [nodesViewChangeSent, Dafny.Seq.getElem_gen, Fin.getElem_fin,
    Bool.and_eq_true] at hjv
  rw [← getElem!_pos _ j hj'] at hjv
  exact ⟨j, hj', hjv.1, hjv.2⟩

theorem invar_next_lockstep_excl {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (d : Nat) (c : JoinToView.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    (match AbstractProtocol2ViewChange.lockstep1 codec (.local_ d c l) with
      | .local_ _ _ (.message _ _ _ _) => True
      | _ => False) →
    AbstractProtocol2ViewChange.lockstep2 codec (.local_ d c l) =
        .local_ d c.second .interrupt := by
  cases l with
  | message cr src msg ps =>
    simp only [AbstractProtocol2ViewChange.lockstep1,
        AbstractProtocol2ViewChange.lockstep2]
    cases codec.dec msg with
    | none => simp
    | some u => cases u <;> simp
  | _ => simp [AbstractProtocol2ViewChange.lockstep1]

theorem invar_next_local_present {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h1 : Invar args.crypto args.codec args.st) (h3 : QueryValidity args)
    (hico' : InterpretContextOk (next args)) :
    Invar args.crypto args.codec (next args) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  have e_node : args.st.nodes[dest]!.get! = n := by rw [hn]; rfl
  obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args dest ctx l hb hv h3
  have hmono := viewChange_sent_monotonic_aux args
  simp only [next_nodes] at hmono
  obtain ⟨hhon, -, hmaj⟩ := hmono
  have hlen := nextNodes_length args
  have hsome := nextNodes_isSome args
  have hother : ∀ i, i ≠ dest → (nextNodes args)[i]! = args.st.nodes[i]! := by
    intro i hi
    rw [nextNodes_getElem!, hb]
    simp [hi]
  have hdest : (nextNodes args)[dest]! = some (stepNode args dest ctx) := by
    rw [nextNodes_getElem!, hb]
    simp only [hv, and_self, ↓reduceIte]
  obtain ⟨hret, hr, -, heq, -⟩ :=
      eb_step_is_rule_local args dest ctx l hb hv h3 h1
  have h1' := h1
  obtain ⟨hI1, hI2, hI3, hI4, hI5, hI6⟩ := h1
  have hni := nodeInvar_some args.st hI5 dest n hn
  have hcv' : CvoteIsFlagNodeAt (stepNode args dest ctx) := by
    simp only [stepNode]
    rw [heq]
    exact eb_nextNodeRule_cvote _ _ _ _ _ hr hret
        (nodesInvar_cvote _ hI5 dest hv).2
  have hVN := invar_next_vc_node (applyCodec args.pcall0 args.codec).second
    args.crypto args.codec
    (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) n.second)
    (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
  have hEN :=
    invar_next_eb_node (applyCodec args.pcall0 args.codec).first args.crypto
    (AbstractProtocol2ViewChange.codec1 args.codec)
    (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
        n.first ctx.pp.unseal_)
    (transition1 args.crypto args.codec args.tr args.ctx0 args.qy) hr
    (fun h => by
      have hc := nodesInvar_cvote _ hI5 dest hv
      simp only [e_node] at hc
      exact AbstractEphemeralBroadcast.cvoteIsFlagAt_none hc.2 hc.1 h)
  have hsn : stepNode args dest ctx =
      { first := AbstractEphemeralBroadcast.nextNodeLocal
             (applyCodec args.pcall0 args.codec).first
             args.crypto (AbstractProtocol2ViewChange.codec1 args.codec)
             (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
                 args.st n.first ctx.pp.unseal_)
             (transition1 args.crypto args.codec args.tr args.ctx0 args.qy),
        second := AbstractViewChangeVote.nextNodeLocal
              (applyCodec args.pcall0 args.codec).second args.crypto args.codec
              (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second
                args.st
                (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
                  n.second)
              (transition2 args.crypto args.codec args.tr args.ctx0
                  args.qy) } := by
    simp only [stepNode, e_node]
  have hsv :
      (stepNode args dest ctx).second = AbstractViewChangeVote.nextNodeLocal
      (applyCodec args.pcall0 args.codec).second args.crypto args.codec
      (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) n.second)
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) := by
        rw [hsn]
  have hse :
      (stepNode args dest ctx).first = AbstractEphemeralBroadcast.nextNodeLocal
      (applyCodec args.pcall0 args.codec).first args.crypto
      (AbstractProtocol2ViewChange.codec1 args.codec)
      (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
          n.first ctx.pp.unseal_)
      (transition1 args.crypto args.codec args.tr args.ctx0 args.qy) := by
        rw [hsn]
  simp only at hVN hEN
  rw [← hsv] at hVN
  rw [← hse] at hEN
  simp only [proxy2, summarize2] at hVN
  simp only [proxy1] at hEN
  have hto : NoNodesTimedOut (next args) → NoNodesTimedOut args.st := by
    intro hno j hj htj
    have hlen' : (next args).nodes.length = args.st.nodes.length := by
      rw [next_nodes, hlen]
    have hj' : j < (next args).nodes.length ∧
        (next args).nodes[j]!.isSome = true := by
      rw [hlen', next_nodes, hsome]; exact hj
    apply hno j hj'
    have htime : (next args).time = args.st.time := by
      rw [invar_next_next_local args dest ctx l hb]
    have hpar :
        (next args).extra.second.params = args.st.extra.second.params := by
      rw [invar_next_next_local args dest ctx l hb,
          invar_next_nextExtra_local args dest ctx l hb hv]
      rfl
    unfold NodeTimedOut at htj ⊢
    rw [htime, hpar, hlen', next_nodes]
    obtain ⟨hj1, hj2, hj3, hj4⟩ := htj
    refine ⟨hj1, by rw [hsome]; exact hj2, ?_⟩
    by_cases hjd : j = dest
    · subst hjd
      rw [hdest, Option.get!_some]
      rw [e_node] at hj3 hj4
      obtain ⟨e1, e2⟩ := hVN.2.1 hj3
      rw [e1, e2]
      exact ⟨hj3, hj4⟩
    · rw [hother j hjd]
      exact ⟨hj3, hj4⟩
  rw [invar_next_next_local args dest ctx l hb, invar_next_nextExtra_local args
    dest ctx l hb hv] at hto ⊢
  obtain ⟨hEp, hEs, hEl⟩ :=
    invar_next_eb_nextExtra (applyCodec args.pcall0 args.codec).first
    args.crypto (AbstractProtocol2ViewChange.codec1 args.codec)
    (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
      args.st.nodes[dest]!.get!.first ctx.pp.unseal_)
    (summarize1 (nextNodes args) ctx.pp.unseal_)
    (transition1 args.crypto args.codec args.tr args.ctx0 args.qy) hr
  obtain ⟨hVp, hVd, hVm⟩ :=
    invar_next_vc_nextExtra (applyCodec args.pcall0 args.codec).second
    args.crypto (AbstractProtocol2ViewChange.codec2 args.codec)
    (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
      args.st.nodes[dest]!.get!.second)
    (summarize2 (nextNodes args))
    (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) hI3
    (by simp only [proxy2, summarize2, decide_eq_true_eq]; exact hmaj)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hs
    simp only
    rw [hEp, hlen, hsome]
    by_cases hs0 : args.st.extra.first.send.isSome = true
    · rw [hEs hs0] at hs; exact hI1 hs
    · rcases hEl hs with h | h
      · exact absurd h hs0
      · have h' := (of_decide_eq_true h)
        exact ⟨h'.1, h'.2.1⟩
  · rw [hEp, hVp]; exact hI2
  · exact hVd
  · intro hm
    apply hVm
    simp only [summarize2, decide_eq_false_iff_not]
    exact hm
  · intro i
    unfold NodeInvar
    simp only
    intro hi
    rw [hlen, hsome] at hi
    have hsend : args.st.extra.first.send.isSome = true →
        (AbstractEphemeralBroadcast.nextExtra
          (applyCodec args.pcall0 args.codec).first args.crypto
          (AbstractProtocol2ViewChange.codec1 args.codec)
          (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
            args.st.nodes[dest]!.get!.first ctx.pp.unseal_)
          (summarize1 (nextNodes args) ctx.pp.unseal_)
          (transition1 args.crypto args.codec args.tr args.ctx0
              args.qy)).send.isSome = true := by
      intro h; rw [hEs h]; exact h
    by_cases hid : i = dest
    · rw [hid, hdest, Option.get!_some]
      clear hother
      have hpres1 :
          dest < (AbstractProtocol2ViewChange.state1 args.st).nodes.length ∧
          (AbstractProtocol2ViewChange.state1 args.st).nodes[dest]!.isSome =
            true := by
        refine ⟨by simpa [AbstractProtocol2ViewChange.state1,
          ← AbstractProtocol2ViewChange.nodes1_spec] using hv.1, ?_⟩
        simp only [AbstractProtocol2ViewChange.state1, nodes1_getElem!, hn,
          Option.map_some, Option.isSome_some]
      have hpres2 :
          dest < (AbstractProtocol2ViewChange.state2 args.st).nodes.length ∧
          (AbstractProtocol2ViewChange.state2 args.st).nodes[dest]!.isSome =
            true := by
        refine ⟨by simpa [AbstractProtocol2ViewChange.state2,
          ← AbstractProtocol2ViewChange.nodes2_spec] using hv.1, ?_⟩
        simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hn,
          Option.map_some, Option.isSome_some]
      have hgpc :=
          (hE.2.1 _ (honestNode_iff_get!.2 ⟨hpres1.1, hpres1.2, rfl⟩)).1
      have hcto := ((forall_honestNode_iff_get! _ _ _).1 hV.2.1 hpres2).2.2.2.1
      simp only [AbstractProtocol2ViewChange.state1,
        AbstractProtocol2ViewChange.state2,
        nodes1_getElem!, nodes2_getElem!, hn, Option.map_some,
          Option.get!_some] at hgpc hcto
      have ht1 :
          (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).base =
          AbstractProtocol2ViewChange.lockstep1 args.codec (.local_ dest
            (ViewImplementation.context args.codec
              (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx) l) := by
        simp only [transition1, base1, hb, hq]
      have ht2 :
          (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base =
          AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ dest
            (ViewImplementation.context args.codec
              (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx) l) := by
        simp only [transition2, hb, hq]
      obtain ⟨⟨v0, v1⟩, v2, v3, v4, v5, v6⟩ := hVN
      obtain ⟨e1, e2⟩ := hEN
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hni
      have hpc : ((stepNode args dest ctx).first.pcert = n.first.pcert ∧
          (stepNode args dest ctx).first.cvote = n.first.cvote) ∨
          (args.st.extra.first.send.isSome = true ∧
            (stepNode args dest ctx).first.pcert.isSome = true ∧
            (stepNode args dest ctx).first.cvote.isSome =
              !n.second.send.isSome ∧
            (transition2 args.crypto args.codec args.tr args.ctx0
              args.qy).base =
              .local_ dest (ViewImplementation.context args.codec
                (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx).second
                  .interrupt) := by
        rcases e2 with e2 | ⟨es, e2⟩
        · exact Or.inl e2
        · right
          refine ⟨es, ?_⟩
          rw [ht1] at e2
          have hx := invar_next_lockstep_excl args.codec dest
              (ViewImplementation.context args.codec
              (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx) l
          obtain ⟨l1, hl1⟩ := lockstep1_local args.codec dest
              (ViewImplementation.context args.codec
              (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx) l
          rw [hl1] at e2 hx
          cases l1 with
          | message cr src msg ps =>
            simp only at e2
            refine ⟨e2.1, ?_, ?_⟩
            · rw [e2.2, ← hcto]; rfl
            · rw [ht2]; exact hx trivial
          | _ => exact e2.elim
      have hnew : n.second.send.isNone = true →
          (stepNode args dest ctx).second.send.isSome = true →
          (stepNode args dest ctx).first.pcert = n.first.pcert ∧
          (n.first.pcert.isSome = true → (stepNode args dest ctx).second.send =
            some n.first.pcert) := by
        intro hs0 hs1
        obtain ⟨-, hgp, hnint⟩ := v6 hs0 hs1
        have hpe : (stepNode args dest ctx).first.pcert = n.first.pcert := by
          rcases hpc with ⟨h, -⟩ | ⟨-, -, -, h⟩
          · exact h
          · rw [h] at hnint; exact hnint.elim
        refine ⟨hpe, fun hp => ?_⟩
        rw [ht2] at hgp
        obtain ⟨l2, hl2⟩ := lockstep2_local args.codec dest
            (ViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx) l
        rw [hl2] at hgp
        simp only [ViewImplementation.context,
            ViewImplementation.viewChangeContext] at hgp
        rw [hgpc] at hgp
        simp only [hp, forall_const] at hgp
        exact hgp
      unfold Time at *
      refine ⟨v1 a1, ?_, ?_, ?_, ?_, hcv', ?_, ?_, ?_, ?_, ?_⟩
      · rcases v4 with h | h <;> rw [h] <;> omega
      · intro h; obtain ⟨h1, h2, -⟩ := v3 h; rw [h2]; exact a3 h1
      · intro h; obtain ⟨h1, -, h3⟩ := v3 h; rw [h3]; exact a4 h1
      · unfold ViewProofMatch
        by_cases hvp : n.second.vproof.isSome = true
        · rw [e1 (by rw [a5]; exact hvp), (v2 hvp).1, a5]
        · have hc : n.second.vproof = none := by simpa using hvp
          exact invar_next_vproof_lockstep args dest ctx l hb h3 h1' n hn
              (by rw [a5, hc]) hc
      · intro hp
        rcases hpc with ⟨h, -⟩ | ⟨hs, -⟩
        · rw [h] at hp; exact hsend (a6 hp)
        · exact hsend hs
      · intro hno
        have hno' := hto hno
        have a7' := a7 hno'
        by_contra hs'
        have hs1 : (stepNode args dest ctx).second.send.isSome = true := by
          rw [Option.isSome_iff_ne_none]; simpa using hs'
        obtain ⟨hfs, -, -⟩ := v6 a7' hs1
        rcases hfs with hf | hes
        · obtain ⟨hvs, hlt⟩ := invar_next_first_send_timed _ _ hf
          simp only at hvs hlt
          obtain ⟨e1', e2'⟩ := v2 hvs
          apply hno dest ⟨by rw [hlen]; exact hv.1, by rw [hsome]; exact hv.2⟩
          refine ⟨by rw [hlen]; exact hv.1, by rw [hsome]; exact hv.2, ?_, ?_⟩
          · rw [hdest, Option.get!_some, e1']; exact hvs
          · rw [hdest, Option.get!_some, e2', hlen, hVp]; exact hlt
        · obtain ⟨k, hk, hks, hksend⟩ :=
              invar_next_existsSent _ (of_decide_eq_true hes)
          have := (hI5 k ⟨hk, hks⟩).2.2.2.2.2.2.2.1 hno'
          have h2 : args.st.nodes[k]!.get!.second.send.isSome = true := hksend
          rw [Option.isNone_iff_eq_none] at this
          rw [this] at h2
          exact absurd h2 (by simp)
      · rintro ⟨hs', hp'⟩
        have hsn : n.second.send.isNone = true := by
          by_contra hc
          have hc' : n.second.send.isSome = true := by
            rw [Option.isSome_iff_ne_none]; simpa using hc
          rw [v5 hc'] at hs'
          exact hc hs'
        rcases hpc with ⟨h, hc⟩ | ⟨-, -, hflag, -⟩
        · rw [h] at hp'; rw [hc]; exact a8 ⟨hsn, hp'⟩
        · rw [hflag]; simpa using hsn
      · rintro ⟨hs', hp', hf'⟩
        by_cases hs0 : n.second.send.isSome = true
        · rw [v5 hs0] at hs' ⊢
          rcases hpc with ⟨h, hc⟩ | ⟨-, -, hflag, -⟩
          · rw [h] at hp'; rw [hc] at hf'; exact a9 ⟨hs0, hp', hf'⟩
          · rw [hflag, hs0] at hf'; simp at hf'
        · have hs0' : n.second.send.isNone = true := by simpa using hs0
          obtain ⟨hpe, hval⟩ := hnew hs0' hs'
          rw [hpe] at hp'
          rw [hval hp']
          simpa using hp'
      · rintro ⟨hs', hsv', hp', hf'⟩
        by_cases hs0 : n.second.send.isSome = true
        · rw [v5 hs0] at hs' hsv' ⊢
          rcases hpc with ⟨h, hc⟩ | ⟨-, -, hflag, -⟩
          · rw [h] at hp' ⊢; rw [hc] at hf'; exact a10 ⟨hs0, hsv', hp', hf'⟩
          · rw [hflag, hs0] at hf'; simp at hf'
        · have hs0' : n.second.send.isNone = true := by simpa using hs0
          obtain ⟨hpe, hval⟩ := hnew hs0' hs'
          rw [hpe] at hp' ⊢
          rw [hval hp']
          exact ⟨rfl, rfl⟩
    · rw [hother i hid]
      obtain ⟨a1, a2, a3, a4, a5, a5', a6, a7, a8, a9, a10⟩ := hI5 i hi
      exact ⟨a1, a2, a3, a4, a5, a5', fun h => hsend (a6 h),
          fun h => a7 (hto h), a8, a9, a10⟩
  · simp only [hhon]
    refine ⟨hI6.1, ?_⟩
    rw [invar_next_next_local args dest ctx l hb,
      invar_next_nextExtra_local args dest ctx l hb hv] at hico'
    exact hico'

theorem viewChange_check_equivalences {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (h1 : QueryValidity args)
    (h2 : args.qy.isSome = true) :
    match args.tr.base, args.qy with
    | .local_ _ ctx _, some qy =>
      let pcall := applyCodec args.pcall0 args.codec
      let ccheck := checkPrepareCertificate args.st.extra.second.params.view
        args.st.extra.first.priv
        pcall.first.certx ctx.checkEarlierPrepareCertificate
      let ccheck' := ViewImplementation.checkCertificate qy.second.getView
        qy.first.checkPrepareCertificate ctx.checkEarlierPrepareCertificate
      let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy
      AbstractViewChangeVote.VoteNewCertificateEquivalent
          pcall.second.voteNewCertificate ∧
      AbstractViewChangeVote.AddPrepareCertificateEquivalent
          pcall.second.Pcert' ∧
      AbstractViewChangeVote.CheckPrepareCertificateEquivalence ccheck ccheck' ∧
      (match tr2.base with
        | .local_ _ ctx2 _ =>
          AbstractViewChangeVote.CheckPrepareCertificateEquivalence ccheck
            ctx2.checkPrepareCertificate ∧
          AbstractViewChangeVote.CheckPrepareCertificateEquivalence
            ctx2.checkPrepareCertificate ccheck ∧
          AbstractViewChangeVote.CheckViewProofEquivalence
            (ViewAPI.checkViewProof ctx.pp.unseal_) ctx2.checkViewProof ∧
          AbstractViewChangeVote.CheckViewProofEquivalence ctx2.checkViewProof
            (ViewAPI.checkViewProof ctx.pp.unseal_)
        | .global _ => True)
    | _, _ => True := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | global g => cases qy <;> trivial
  | local_ dest ctx l =>
  have hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true := by
    have := h1.1; simp only at this; exact this.mpr h2
  obtain ⟨q, hq, hE, hV⟩ := queryValidity_local _ dest ctx l rfl hv h1
  simp only at hq; subst hq
  obtain ⟨hview, -, -, -, hvn, hap⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, -, hloc, -⟩ := hE
  simp only [AbstractProtocol2ViewChange.state2] at hview
  simp only [AbstractProtocol2ViewChange.state1] at hloc
  have hcc : AbstractViewChangeVote.CheckPrepareCertificateEquivalence
      (checkPrepareCertificate st.extra.second.params.view st.extra.first.priv
        (applyCodec pcall0 codec).first.certx
          ctx.checkEarlierPrepareCertificate)
      (ViewImplementation.checkCertificate q.second.getView
        q.first.checkPrepareCertificate
        ctx.checkEarlierPrepareCertificate) := by
    intro pcert
    simp only [AbstractViewChangeVote.CheckPrepareCertificateEquivalenceAt,
      checkPrepareCertificate, ViewImplementation.checkCertificate, hview]
    split <;> simp [hloc pcert]
  obtain ⟨l2, e2⟩ := lockstep2_local codec dest
    (ViewImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx) l
  refine ⟨hvn, hap, hcc, ?_⟩
  simp only [transition2, e2]
  refine ⟨hcc, fun p => (hcc p).symm, fun _ => rfl, fun _ => rfl⟩

theorem reachable_node_next_local_new_view_receive {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h1 : Invar args.crypto args.codec args.st)
    (h2 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (h3 : QueryValidity args)
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := ViewRestriction.next args

    (interpretNode args.codec st' id st'.nodes[id]!.get!).nvrecv =
      (AbstractView.nextNode ((interpretPrivateCall args.pcall0) args.codec)
        args.crypto args.codec ast atr id (interpretNode args.codec args.st id
            args.st.nodes[id]!.get!)).nvrecv := by
  intro ast atr st'
  simp only [ast, atr, st']
  obtain ⟨dest, ctx, l, hb⟩ : ∃ dest ctx l, args.tr.base =
      .local_ dest ctx l := by revert h4; cases args.tr.base <;> simp
  by_cases hid : id = dest
  · subst hid
    rw [interpret_next_dest args id ctx l hb h2, abstract_nextNode_dest args
        id ctx l hb h2.1]
    obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args id ctx l hb h2 h3
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2.2
    have hIN : interpretNode args.codec args.st id args.st.nodes[id]!.get! =
        interpretNodeHelper n := by rw [hn]; rfl
    rw [hIN]
    rw [interpretNodeHelper_nvrecv]
    simp only [stepNode]
    rw [Bool.eq_iff_iff, vc_nextNodeLocal_recv, av_nextNodeLocal_nvrecv]
    have htr2 :
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base =
        AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ id
          (ViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx) l) := by
      simp only [transition2, hb, hq]
    have hlen : (ProofBuilder.semiInterpretNodes interpretNode args.codec
        args.st).length =
        args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
    obtain ⟨-, hview, -, -, hNI, -⟩ := h1
    have hni := hNI id h2
    rw [hn] at hni
    simp only [Option.get!_some] at hni
    obtain ⟨-, -, -, -, hvpm, -⟩ := hni
    unfold ViewProofMatch at hvpm
    have e_node : args.st.nodes[id]!.get! = n := by rw [hn]; rfl
    rw [e_node]
    generalize hsp2 :
      proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) n.second =
        sp2
    have f_node : sp2.node = n.second := by rw [← hsp2]; rfl
    have f_time : sp2.time = args.st.time := by rw [← hsp2]; rfl
    have f_size : sp2.size = args.st.nodes.length := by rw [← hsp2]; rfl
    have f_params :
        sp2.extra.params = args.st.extra.second.params := by rw [← hsp2]; rfl
    generalize htr2v :
        transition2 args.crypto args.codec args.tr args.ctx0 args.qy =
        tr2 at htr2 hsp2
    generalize hasp :
      AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
      args.crypto
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
          interpretNode args.st)
      (interpretNodeHelper n) = asp
    have g_node : asp.node = interpretNodeHelper n := by rw [← hasp]; rfl
    have g_time : asp.time = args.st.time := by rw [← hasp]; rfl
    have g_size : asp.size = args.st.nodes.length := by rw [← hasp, ← hlen]; rfl
    have g_params : asp.extra.params = ⟨args.st.extra.first.params.leader0,
        args.st.extra.second.params.duration0,
          args.st.extra.first.params.view⟩ := by rw [← hasp]; rfl
    generalize hatr :
      (⟨args.tr.base, interpretTransition args.pcall0 args.cparams args.crypto
      args.codec args.st args.tr args.qy⟩ : AbstractView.Transition
        (Private P1 P2) Nonce) = atr
    have hatrb : atr.base = .local_ id ctx l := by rw [← hatr, hb]
    have g_nvrecv : asp.node.nvrecv = n.second.recv := by rw [g_node]; rfl
    have g_vproof :
        asp.node.vproof = n.second.vproof := by rw [g_node, ← hvpm]; rfl
    have g_ntime : asp.node.time = n.second.time := by rw [g_node]; rfl
    have g_start : asp.node.start = n.second.start := by rw [g_node]; rfl
    cases l with
    | interrupt =>
      simp only [AbstractProtocol2ViewChange.lockstep2] at htr2
      simp
        [htr2, hatrb, f_node, g_nvrecv, AbstractView.NewViewReceiveTransitionOk,
        EnumeratedNetwork.transitionEvent]
    | timeout t =>
      simp only [AbstractProtocol2ViewChange.lockstep2] at htr2
      simp
        [htr2, hatrb, f_node, g_nvrecv, AbstractView.NewViewReceiveTransitionOk,
        EnumeratedNetwork.transitionEvent]
    | message cr src msg presigs =>
      simp only [AbstractProtocol2ViewChange.lockstep2] at htr2
      split at htr2
      next m hvc =>
        by_cases hr : n.second.recv = true
        · simp [hr, f_node, g_nvrecv]
        have hvce := viewChange_check_equivalences args h3 (by rw [hq]; rfl)
        rw [hb, hq] at hvce
        obtain ⟨hvn, -, hcc, -⟩ := hvce
        simp only [htr2, hatrb, f_node, g_nvrecv, hr,
          Bool.false_eq_true, false_or, EnumeratedNetwork.transitionEvent, hb]
        rw [messageReceiveOk_congr (c := (ViewImplementation.context args.codec
            (Runtime.Event.message msg
                (EnumeratedNetwork.signMessages args.crypto presigs src))
            q ctx).second.checkPrepareCertificate)
          (c' := checkPrepareCertificate args.st.extra.second.params.view
            args.st.extra.first.priv
            (applyCodec args.pcall0 args.codec).first.certx
              ctx.checkEarlierPrepareCertificate)
          (hc := fun p => (hcc p).symm) (hv := hvn)]
        have f_msent :
            sp2.xz.msent = decide (MajorityViewChangeSent args.st.nodes) := by
          rw [← hsp2]; rfl
        have f_priv :
            sp2.extra.priv = args.st.extra.second.priv := by rw [← hsp2]; rfl
        have g_msent :
            asp.xz.msent = decide (MajorityViewChangeSent args.st.nodes) := by
          rw [← hasp]
          simp only [AbstractView.proxy_old, AbstractView.summarize,
            AbstractView.MajoritySent,
            ProofBuilder.semiInterpretStateExtra, nodesSent_semi_interpret,
            seqHonest_semiInterpretNodes, MajorityViewChangeSent]
          exact decide_eq_decide.mpr Iff.rfl
        have g_priv :
            asp.extra.priv = interpretPrivate args.st := by rw [← hasp]; rfl
        have hcr : ¬ AbstractView.CommitReceiveTransitionOk args.codec
            (interpretPrivateCall args.pcall0 args.codec) asp id
            (Runtime.Event.message msg
                (EnumeratedNetwork.signMessages args.crypto presigs src))
            ctx.pp.unseal_ := by
          simp [AbstractView.CommitReceiveTransitionOk,
                interpretPrivateCall_commit, interpretCommit, hvc]
        rw [f_msent, f_priv, f_size]
        cases hvote : (applyCodec args.pcall0 args.codec).second.vote msg
            (EnumeratedNetwork.signMessages args.crypto presigs src) with
        | none =>
          simp [AbstractViewChangeVote.MessageReceiveOk, hvote,
            AbstractView.NewViewReceiveTransitionOk,
              interpretPrivateCall_nvrecv,
            interpretEnterNewView]
        | some v =>
        have f_snode : sp2.snode = if v.src < args.st.nodes.length ∧
            args.st.nodes[v.src]!.isSome = true then some
                                                      args.st.nodes[v.src]!.get!.second
            else none := by
          rw [← hsp2]
          simp only [proxy2, htr2, EnumeratedNetwork.transitionEvent, hvote,
            Option.isSome_some, ↓reduceIte, Option.get!_some]
        simp only [AbstractView.NewViewReceiveTransitionOk,
          interpretPrivateCall_nvrecv,
          interpretEnterNewView, g_priv, interpretPrivate, hvote, hvc, hcr,
            g_msent, g_nvrecv,
          hr, Option.isSome_some, Option.get!_some, h2, true_and,
            not_false_eq_true, and_true,
          e_node, Bool.false_eq_true]
        by_cases hsrc : v.src < args.st.nodes.length
        · have hcvp : (ViewImplementation.context args.codec
              (Runtime.Event.message msg
                  (EnumeratedNetwork.signMessages args.crypto presigs src))
              q ctx).second.checkViewProof =
                ViewAPI.checkViewProof ctx.pp.unseal_ := rfl
          rw [f_snode, hcvp, g_node]
          have key : ∀ snode : Option AbstractViewChangeVote.Node,
              (if args.st.nodes[v.src]!.isSome = true then some
                                                            args.st.nodes[v.src]!.get!.second
                else none) = snode →
              (AbstractViewChangeVote.MessageReceiveOk
                (applyCodec args.pcall0 args.codec).second
                args.codec args.st.nodes.length
                  (decide (MajorityViewChangeSent args.st.nodes))
                args.st.extra.second.priv n.second snode id
                (Runtime.Event.message msg
                    (EnumeratedNetwork.signMessages args.crypto presigs src))
                (checkPrepareCertificate args.st.extra.second.params.view
                  args.st.extra.first.priv
                  (applyCodec args.pcall0 args.codec).first.certx
                    ctx.checkEarlierPrepareCertificate)
                (ViewAPI.checkViewProof ctx.pp.unseal_) ↔
              ((if AbstractViewChangeVote.MessageReceiveOk
                  (applyCodec args.pcall0 args.codec).second
                  args.codec args.st.nodes.length
                    (decide (MajorityViewChangeSent args.st.nodes))
                  args.st.extra.second.priv n.second snode id
                  (Runtime.Event.message msg
                      (EnumeratedNetwork.signMessages args.crypto presigs src))
                  (checkPrepareCertificate args.st.extra.second.params.view
                    args.st.extra.first.priv
                    (applyCodec args.pcall0 args.codec).first.certx
                      ctx.checkEarlierPrepareCertificate)
                  (ViewAPI.checkViewProof ctx.pp.unseal_) then
                (applyCodec args.pcall0 args.codec).second.voteNewCertificate
                  (checkPrepareCertificate args.st.extra.second.params.view
                    args.st.extra.first.priv
                    (applyCodec args.pcall0 args.codec).first.certx
                      ctx.checkEarlierPrepareCertificate)
                  args.st.extra.second.priv id v.src v.raw
                    (EnumeratedNetwork.signMessages args.crypto presigs src)
                else none).isSome = true ∧
              decide (MajorityViewChangeSent args.st.nodes) = true ∧
              AbstractView.CheckViewProof
                (interpretPrivateCall args.pcall0 args.codec)
                ctx.pp.unseal_ (interpretPrivate args.st)
                  (interpretNodeHelper n) id
                (Runtime.Event.message msg
                    (EnumeratedNetwork.signMessages args.crypto presigs src)))) := by
            intro snode hsnode
            constructor
            · intro hP
              have hP' := hP
              simp only [AbstractViewChangeVote.MessageReceiveOk, hvote,
                Option.get!_some, Option.isSome_some, true_and] at hP'
              obtain ⟨-, -, hms, hmok, -, hvnc⟩ := hP'
              refine
                  ⟨by rw [ite_eq_left_iff.mpr (fun h => absurd hP h)];
                       exact hvnc, hms, ?_⟩
              have hme := hmok.1
              rw [← hsnode] at hme
              exact checkViewProof_of_enter_ok args.pcall0 args.codec args.st n
                id ctx.pp.unseal_ msg
                _ m v hn h2.1 hvpm hvc hvote hsrc hme
            · rintro ⟨hi, -, -⟩
              by_contra hP
              rw [ite_eq_right_iff.mpr (fun h => absurd h hP)] at hi
              simp at hi
          simp only [hsrc, true_and, ↓reduceIte]
          cases hsn : args.st.nodes[v.src]! with
          | none => exact key none (by rw [hsn]; rfl)
          | some sn => exact key (some sn.second) (by rw [hsn]; rfl)
        · simp [hsrc, AbstractViewChangeVote.MessageReceiveOk, hvote]
      next hnv =>
        simp only [htr2, hatrb, f_node, g_nvrecv,
          AbstractView.NewViewReceiveTransitionOk,
          EnumeratedNetwork.transitionEvent, or_false]
        simp only [interpretPrivateCall, interpretEnterNewView,
          and_false, ↓reduceIte,
          Option.isSome_none, Bool.false_eq_true, false_and, or_false]
  · rw [interpret_next_other args id (by rw [hb]; simp [hid]),
      abstract_nextNode_other args id (by rw [hb]; exact hid)]

theorem reachable_node_next_local_viewChange_sent {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h1 : Invar args.crypto args.codec args.st)
    (h2 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (h3 : QueryValidity args)
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := ViewRestriction.next args

    (interpretNode args.codec st' id st'.nodes[id]!.get!).vcsent =
      (AbstractView.nextNode ((interpretPrivateCall args.pcall0) args.codec)
        args.crypto args.codec ast atr id (interpretNode args.codec args.st id
            args.st.nodes[id]!.get!)).vcsent := by
  intro ast atr st'
  simp only [ast, atr, st']
  obtain ⟨dest, ctx, l, hb⟩ : ∃ dest ctx l, args.tr.base =
      .local_ dest ctx l := by revert h4; cases args.tr.base <;> simp
  by_cases hid : id = dest
  · subst hid
    rw [interpret_next_dest args id ctx l hb h2, abstract_nextNode_dest args
        id ctx l hb h2.1]
    obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args id ctx l hb h2 h3
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2.2
    have hIN : interpretNode args.codec args.st id args.st.nodes[id]!.get! =
        interpretNodeHelper n := by rw [hn]; rfl
    rw [hIN]
    rw [interpretNodeHelper_vcsent]
    simp only [stepNode]
    rw [Bool.eq_iff_iff, vc_nextNodeLocal_send_isSome, av_nextNodeLocal_vcsent]
    have htr2 :
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base =
        AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ id
          (ViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx) l) := by
      simp only [transition2, hb, hq]
    have hlen : (ProofBuilder.semiInterpretNodes interpretNode args.codec
        args.st).length =
        args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
    obtain ⟨-, hview, -, -, hNI, -⟩ := h1
    have hni := hNI id h2
    rw [hn] at hni
    simp only [Option.get!_some] at hni
    obtain ⟨-, -, -, -, hvpm, -⟩ := hni
    unfold ViewProofMatch at hvpm
    have e_node : args.st.nodes[id]!.get! = n := by rw [hn]; rfl
    rw [e_node]
    generalize hsp2 :
      proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) n.second =
        sp2
    have f_node : sp2.node = n.second := by rw [← hsp2]; rfl
    have f_time : sp2.time = args.st.time := by rw [← hsp2]; rfl
    have f_size : sp2.size = args.st.nodes.length := by rw [← hsp2]; rfl
    have f_params :
        sp2.extra.params = args.st.extra.second.params := by rw [← hsp2]; rfl
    generalize htr2v :
        transition2 args.crypto args.codec args.tr args.ctx0 args.qy =
        tr2 at htr2 hsp2
    generalize hasp :
      AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
      args.crypto
      (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
          interpretNode args.st)
      (interpretNodeHelper n) = asp
    have g_node : asp.node = interpretNodeHelper n := by rw [← hasp]; rfl
    have g_time : asp.time = args.st.time := by rw [← hasp]; rfl
    have g_size : asp.size = args.st.nodes.length := by rw [← hasp, ← hlen]; rfl
    have g_params : asp.extra.params = ⟨args.st.extra.first.params.leader0,
        args.st.extra.second.params.duration0,
          args.st.extra.first.params.view⟩ := by rw [← hasp]; rfl
    generalize hatr :
      (⟨args.tr.base, interpretTransition args.pcall0 args.cparams args.crypto
      args.codec args.st args.tr args.qy⟩ : AbstractView.Transition
        (Private P1 P2) Nonce) = atr
    have hatrb : atr.base = .local_ id ctx l := by rw [← hatr, hb]
    have g_vcsent :
        asp.node.vcsent = n.second.send.isSome := by rw [g_node]; rfl
    have g_vproof :
        asp.node.vproof = n.second.vproof := by rw [g_node, ← hvpm]; rfl
    have g_ntime : asp.node.time = n.second.time := by rw [g_node]; rfl
    have g_start : asp.node.start = n.second.start := by rw [g_node]; rfl
    clear g_node
    cases l with
    | interrupt =>
      simp only [AbstractProtocol2ViewChange.lockstep2] at htr2
      simp [AbstractViewChangeVote.NodeFirstSendOk,
        AbstractViewChangeVote.TimeoutOk,
        AbstractView.NodeFirstSendOk, AbstractView.TimeoutOk,
          AbstractView.NodeEarlySendOk,
        htr2, hatrb, f_node, g_vcsent]
    | timeout t =>
      simp only [AbstractProtocol2ViewChange.lockstep2] at htr2
      simp only [AbstractViewChangeVote.NodeFirstSendOk,
        AbstractViewChangeVote.TimeoutOk,
        AbstractView.NodeFirstSendOk, AbstractView.TimeoutOk,
          AbstractView.NodeEarlySendOk,
        htr2, hatrb, f_node, f_time, f_size, f_params, g_vcsent, g_vproof,
          g_ntime, g_start,
        g_time, g_size, g_params, hview, and_false, or_false]
      simp
    | message cr src msg presigs =>
      have hes := interpretTransition_earlysend args.pcall0 args.cparams
        args.crypto args.codec args.st args.tr args.qy
      rw [hb] at hes
      simp only [EnumeratedNetwork.transitionEvent] at hes
      have hearly : AbstractView.NodeEarlySendOk asp atr →
          ∃ m, args.codec.dec msg = some (.viewChange m) := by
        intro he
        simp only [AbstractView.NodeEarlySendOk, hatrb] at he
        rw [← hatr] at he
        exact hes he.2.2
      have hfs : ¬ AbstractView.NodeFirstSendOk asp atr := by
        simp [AbstractView.NodeFirstSendOk, AbstractView.TimeoutOk, hatrb]
      simp only [AbstractProtocol2ViewChange.lockstep2] at htr2
      split at htr2
      next m hvc =>
        simp only [AbstractViewChangeVote.NodeFirstSendOk,
          AbstractViewChangeVote.TimeoutOk,
          htr2, hfs, f_node, g_vcsent, hatrb, false_or, false_and,
            EnumeratedNetwork.transitionEvent]
        by_cases hs : n.second.send.isSome = true
        · simp [hs]
        simp only [hs]
        have hE : atr.abs.earlysend = true ↔
            ((applyCodec args.pcall0 args.codec).second.vote msg
                (EnumeratedNetwork.signMessages args.crypto presigs src)).isSome = true ∧
            ((applyCodec args.pcall0 args.codec).second.vote msg
                (EnumeratedNetwork.signMessages args.crypto presigs src)).get!.src <
                  args.st.nodes.length ∧
            AbstractViewChangeVote.NodeEarlySendOk
              (applyCodec args.pcall0 args.codec).second
              ((applyCodec args.pcall0 args.codec).second.vote msg
                (EnumeratedNetwork.signMessages args.crypto presigs src)).get! sp2
                  tr2 := by
          rw [← hatr]
          simp only [interpretTransition, decide_eq_true_eq,
              InterpretNextEarlySend]
          rw [hq, transition2_some _ _ _ _ args.ctx0, ← hq, htr2v, hb]
          simp only [EnumeratedNetwork.transitionEvent, hvc, h2, and_true, e_node, hsp2]
          split
          · rename_i hc; exact ⟨fun h => ⟨hc.1, hc.2, h⟩, fun h => h.2.2⟩
          · rename_i hc; exact ⟨False.elim, fun h => hc ⟨h.1, h.2.1⟩⟩
        have hcr : ¬ AbstractView.CommitReceiveTransitionOk args.codec
            (interpretPrivateCall args.pcall0 args.codec) asp id
            (Runtime.Event.message msg
                (EnumeratedNetwork.signMessages args.crypto presigs src))
            ctx.pp.unseal_ := by
          simp [AbstractView.CommitReceiveTransitionOk, interpretPrivateCall,
              interpretCommit, hvc]
        have hprep : atr.abs.prepare = none := by
          rw [← hatr]
          simp only [interpretTransition, interpretNextPrepareCertificate,
            InterpretNextPrepareCertificateCond, hb,
              EnumeratedNetwork.transitionEvent, hvc]
          simp
        have g_esent :
            asp.xz.esent = decide (ExistsViewChangeSent args.st.nodes) := by
          rw [← hasp]
          simp only [AbstractView.proxy_old, AbstractView.summarize,
            AbstractView.ExistsSent,
            ProofBuilder.semiInterpretStateExtra, nodesSent_semi_interpret,
              ExistsViewChangeSent]
          exact decide_eq_decide.mpr Iff.rfl
        have f_esent :
            sp2.xz.esent = decide (ExistsViewChangeSent args.st.nodes) := by
          rw [← hsp2]; rfl
        have g_priv :
            asp.extra.priv = interpretPrivate args.st := by rw [← hasp]; rfl
        cases hvote : (applyCodec args.pcall0 args.codec).second.vote msg
            (EnumeratedNetwork.signMessages args.crypto presigs src) with
        | none =>
          simp only [hvote] at hE
          simp [hE, AbstractView.NodeEarlySendOk, hatrb]
        | some v =>
        simp only [hvote, Option.isSome_some, Option.get!_some, true_and] at hE
        have f_snode : sp2.snode = if v.src < args.st.nodes.length ∧
            args.st.nodes[v.src]!.isSome = true then some
                                                      args.st.nodes[v.src]!.get!.second
            else none := by
          rw [← hsp2]
          simp only [proxy2, htr2, EnumeratedNetwork.transitionEvent, hvote,
            Option.isSome_some, ↓reduceIte, Option.get!_some]
        have hvp : AbstractViewChangeVote.MessageEnterOk
            (applyCodec args.pcall0 args.codec).second n.second
            sp2.snode v (ViewImplementation.checkViewProof ctx.pp.unseal_) →
            v.src < args.st.nodes.length →
            (AbstractView.nextNodeViewProof
              (interpretPrivateCall args.pcall0 args.codec) args.crypto
              args.codec asp atr).isSome = true := by
          intro hme hsrc
          rw [f_snode, checkViewProof_eq] at hme
          simp only [hsrc, true_and] at hme
          simp only [AbstractView.nextNodeViewProof, hatrb, g_vproof]
          by_cases hv0 : n.second.vproof.isSome = true
          · simp [hv0]
          simp only [hv0, Bool.false_eq_true, ↓reduceIte]
          have hcv : AbstractView.CheckViewProof
              (interpretPrivateCall args.pcall0 args.codec)
              ctx.pp.unseal_ asp.extra.priv asp.node id
              (Runtime.Event.message msg
                  (EnumeratedNetwork.signMessages args.crypto presigs src)) := by
            simp only [AbstractView.CheckViewProof, g_vproof,
              g_priv, interpretPrivateCall, interpretViewProof, hvc, hvote,
                interpretPrivate,
              Option.isSome_some, Option.get!_some, h2, hsrc, true_and,
                and_self, e_node, hme,
              ↓reduceIte]
            intro hnone
            have := hme.1
                (by rw [Option.isNone_iff_eq_none] at hnone ⊢; exact hnone)
            simpa [ViewAPI.checkViewProof, RuntimeLibrary.futureOptionBool]
                using this
          have hiw : ¬ AbstractView.InterruptWakeTransitionOk asp atr := by
            simp [AbstractView.InterruptWakeTransitionOk, hatrb]
          simp only [hiw, hcv, ↓reduceIte, EnumeratedNetwork.transitionEvent]
          simp
        simp only [hb, Option.isSome_some, Option.get!_some, true_and,
          f_size, hvc, hcr,
          not_false_eq_true, hprep, Option.isSome_none, Bool.false_eq_true,
            false_and, false_or,
          AbstractView.NodeEarlySendOk, hatrb, g_vcsent, g_esent, hs]
        have hNE : AbstractViewChangeVote.NodeEarlySendOk
            (applyCodec args.pcall0 args.codec).second v sp2 tr2 →
              AbstractViewChangeVote.MessageOk
              (applyCodec args.pcall0 args.codec).second n.second sp2.snode v
              (ViewImplementation.context args.codec
                (Runtime.Event.message msg
                    (EnumeratedNetwork.signMessages args.crypto presigs src)) q
                ctx).second.checkPrepareCertificate
              (ViewImplementation.context args.codec
                (Runtime.Event.message msg
                    (EnumeratedNetwork.signMessages args.crypto presigs src)) q
                ctx).second.checkViewProof ∧
                  decide (ExistsViewChangeSent args.st.nodes) = true := by
          intro hne
          simp only [AbstractViewChangeVote.NodeEarlySendOk, htr2,
            f_node, f_esent, hb, EnumeratedNetwork.transitionEvent] at hne
          exact ⟨hne.1, hne.2.2.1⟩
        constructor
        · rintro ⟨hsrc, hmok, hne⟩
          exact ⟨hvp hmok.1 hsrc, (hNE hne).2, hE.mpr ⟨hsrc, hne⟩⟩
        · rintro ⟨-, -, hea⟩
          obtain ⟨hsrc, hne⟩ := hE.mp hea
          exact ⟨hsrc, (hNE hne).1, hne⟩
      · simp only [AbstractViewChangeVote.NodeFirstSendOk,
          AbstractViewChangeVote.TimeoutOk,
          htr2, hfs, f_node, g_vcsent, hatrb, false_or, or_false, false_and]
        constructor
        · exact Or.inl
        · rintro (h | ⟨-, -, -, he⟩)
          · exact h
          · obtain ⟨m, hm⟩ := hearly he
            rename_i hnv
            exact absurd hm (hnv m)
  · rw [interpret_next_other args id (by rw [hb]; simp [hid]),
      abstract_nextNode_other args id (by rw [hb]; exact hid)]

theorem commit_receive_transition_correspondence {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (cparams : List (Option ViewImplementation.Parameters2))
    (st : State P1 P2) (id : NodeID) (evt : Event) (qy : Query)
    (unseal_ : PreprepareAPI.UnsealQ)

    (h1 : Invar crypto codec st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 :
      let _apcall := interpretPrivateCall pcall0
      let spec1 := AbstractEphemeralBroadcast.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractViewChangeVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let qyp := AbstractProtocol2ViewChange.QueryOk
        (spec1.Qyp crypto (AbstractProtocol2ViewChange.codec1 codec)
          pcall0.first)
        (spec2.Qyp crypto (AbstractProtocol2ViewChange.codec2 codec)
          pcall0.second)
      qyp st id evt qy) :

    let pcall := applyCodec pcall0 codec
    let codec1 := AbstractProtocol2ViewChange.codec1 codec
    let csend := computeCommitSend st.nodes

    let apcall := interpretPrivateCall pcall0 codec
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
        interpretNode st
    let asp := AbstractView.proxy (interpretPrivateCall pcall0 codec) crypto ast
      (interpretNodeHelper st.nodes[id]!.get!)

    AbstractView.CommitReceiveTransitionOk codec apcall asp id evt unseal_
    ↔
    AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec1 unseal_
      pcall.first csend
      st.nodes.length st.extra.first.priv st.nodes[id]!.get!.first id evt := by
  intro pcall codec1 csend apcall ast asp
  obtain ⟨-, -, -, -, hNI, -, hicn, -⟩ := h1
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2.2
  have e_node : st.nodes[id]!.get! = n := by rw [hn]; rfl
  obtain ⟨-, -, -, -, hvpm, -⟩ := nodeInvar_some st hNI id n hn
  have g_node : asp.node = interpretNodeHelper n := by
    simp only [asp, AbstractView.proxy_old, e_node]
  have g_extra : asp.extra = interpretExtra codec st := rfl
  have g_comm : asp.xz.committable = decide (AbstractView.ComputeCommittable
      (ProofBuilder.semiInterpretNodes interpretNode codec st)) := rfl
  rw [e_node]
  clear_value asp
  cases evt with
  | message msg sigs =>
    simp only [AbstractView.CommitReceiveTransitionOk,
      AbstractEphemeralBroadcast.CommitReceiveTransitionOk,
      g_node, g_extra, g_comm]
    simp only [interpretExtra, interpretPrivate, interpretNodeHelper, apcall,
      interpretPrivateCall_commit, interpretCommit, decide_eq_true_eq,
        checkViewProof_eb_eq,
      computeCommittable_iff codec st hNI, codec1,
        AbstractProtocol2ViewChange.codec1,
      AbstractProtocol2ViewChange.decode1, SumCodec2View.decode1, csend, pcall]
    generalize hph : (applyCodec pcall0 codec).first.phase
      (EphemeralBroadcastAPI.checkViewProof unseal_)
      st.extra.first.priv id msg sigs = ph
    have hcvp : (∃ b, codec.dec msg = some (.broadcast b)) →
        (AbstractView.CheckViewProof (interpretPrivateCall pcall0 codec) unseal_
          (interpretPrivate st) (interpretNodeHelper n) id
            (Runtime.Event.message msg sigs) ↔
        AbstractEphemeralBroadcast.CheckViewProof
          (applyCodec pcall0 codec).first unseal_
          st.extra.first.priv n.first id (Runtime.Event.message msg sigs)) := by
      rintro ⟨b, hb⟩
      simp only [AbstractView.CheckViewProof,
        AbstractEphemeralBroadcast.CheckViewProof,
        interpretPrivateCall_vproof, interpretViewProof, hb,
          interpretNodeHelper]
      rfl
    cases hd : codec.dec msg with
    | none => simp
    | some u =>
      cases u with
      | second m => simp
      | first b =>
        cases ph with
        | noop => simp
        | commit cert val =>
          simp only [Option.isSome_some, true_and]
          have hcv := hcvp ⟨b, hd⟩
          have hcv' : AbstractView.CheckViewProof
              (interpretPrivateCall pcall0 codec) unseal_
              (interpretPrivate st) (interpretNodeHelper n) id
                (Runtime.Event.message msg sigs) ↔
              AbstractEphemeralBroadcast.CheckViewProof
                (applyCodec pcall0 codec).first unseal_
                st.extra.first.priv n.first id
                  (Runtime.Event.message msg sigs) := hcv
          simp only [interpretPrivate, interpretNodeHelper] at hcv'
          rw [hcv']
          cases hc : computeCommitSend st.nodes with
          | none => simp
          | some c =>
            have hsend := computeCommitSend_send st hNI (by rw [hc]; rfl)
            simp only [Option.isSome_some, Option.get!_some, hsend,
                true_and, ne_eq]
            by_cases hv : val = c
            · subst hv
              simp only [not_true_eq_false, ↓reduceIte,
                  Option.isSome_some, true_and, Option.isNone_map]
              constructor
              · rintro ⟨-, hcc, hcv⟩; exact ⟨hcv, hcc⟩
              · rintro ⟨hcv, hcc⟩
                refine ⟨?_, hcc, hcv⟩
                have := computeCommitSend_eq_send st hicn (by rw [hc]; rfl)
                rw [hc] at this
                exact Option.some.inj this
            · simp [hv]
  | _ =>
     simp [AbstractView.CommitReceiveTransitionOk,
      AbstractEphemeralBroadcast.CommitReceiveTransitionOk]

theorem next_ctx0_node_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (c : Context) (h : QueryValidity args) :
    next { args with ctx0 := c } = next args := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | global g => rfl
  | local_ dest ctx l =>
  by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
  · have hq := h.1
    simp only at hq
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp (hq.mp hv)
    simp only [next, nextNodes, nextExtra, transition1_some _ _ _ c ctx0,
      transition2_some _ _ _ c ctx0]
  · simp only [next, nextNodes, nextExtra, hv, ↓reduceIte]

theorem first_send_corr_node_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.crypto args.codec args.st)
    (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (q : Query) (hq : args.qy = some q) : AbstractViewChangeVote.NodeFirstSendOk
        (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
          (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
          args.st.nodes[dest]!.get!.second)
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) ↔
      AbstractView.NodeFirstSendOk
        (AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
          args.crypto
          (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st)
          (ProofBuilder.semiInterpretStateExtra args.codec
            interpretExtra interpretNode args.st).nodes[dest]!.get!)
        ⟨args.tr.base, interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy⟩ := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  obtain ⟨-, hview, -, -, hNI, -⟩ := h1
  obtain ⟨-, -, -, -, hvpm, -⟩ := nodeInvar_some args.st hNI dest n hn
  have e1 : args.st.nodes[dest]!.get! = n := by rw [hn]; rfl
  have e2 : (ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode
      args.st).nodes[dest]!.get! = interpretNodeHelper n := by
    simp only [ProofBuilder.semiInterpretStateExtra,
        semiInterpretNodes_getElem!, hn]; rfl
  have hl : (ProofBuilder.semiInterpretNodes interpretNode args.codec
      args.st).length =
      args.st.nodes.length := by simp [ProofBuilder.semiInterpretNodes]
  rw [e1, e2]
  have htr2 :
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base =
      AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ dest
        (ViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx) l) := by
    simp only [transition2, hb, hq]
  simp only [AbstractViewChangeVote.NodeFirstSendOk,
    AbstractViewChangeVote.TimeoutOk,
    AbstractView.NodeFirstSendOk, AbstractView.TimeoutOk, htr2, hb]
  cases l with
  | interrupt => simp [AbstractProtocol2ViewChange.lockstep2]
  | timeout t =>
    simp only [AbstractProtocol2ViewChange.lockstep2, proxy2,
      AbstractView.proxy_old,
      interpretNodeHelper, ProofBuilder.semiInterpretStateExtra, interpretExtra,
        hl, hview, hvpm]
    simp
  | message cr src msg presigs =>
    cases hd : args.codec.dec msg with
    | none => simp [AbstractProtocol2ViewChange.lockstep2, hd]
    | some u => cases u <;> simp [AbstractProtocol2ViewChange.lockstep2, hd]

theorem early_send_corr_node_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (q : Query) (hq : args.qy = some q) {M : Type} (codec' : Codec.Bytes M)
    (h : match
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base,
        EnumeratedNetwork.transitionEvent args.crypto
          (transition2 args.crypto args.codec args.tr args.ctx0
              args.qy).base with
      | .local_ _ _ (.message _ _ lmsg _), .message emsg sigs =>
        ((applyCodec args.pcall0 args.codec).second.vote lmsg sigs).isSome =
            true ∧
        (codec'.dec emsg).isSome = true ∧
        ((applyCodec args.pcall0 args.codec).second.vote lmsg sigs).get!.src <
          (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
            (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
            args.st.nodes[dest]!.get!.second).size ∧
        AbstractViewChangeVote.NodeEarlySendOk
          (applyCodec args.pcall0 args.codec).second
          ((applyCodec args.pcall0 args.codec).second.vote lmsg sigs).get!
          (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
            (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
            args.st.nodes[dest]!.get!.second)
          (transition2 args.crypto args.codec args.tr args.ctx0 args.qy)
      | _, _ => False) :
    AbstractView.NodeEarlySendOk
      (AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
        args.crypto
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st)
        (ProofBuilder.semiInterpretStateExtra args.codec
          interpretExtra interpretNode args.st).nodes[dest]!.get!)
      ⟨args.tr.base, interpretTransition args.pcall0 args.cparams args.crypto
        args.codec args.st args.tr args.qy⟩ := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  have e1 : args.st.nodes[dest]!.get! = n := by rw [hn]; rfl
  have e2 : (ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode
      args.st).nodes[dest]!.get! = interpretNodeHelper n := by
    simp only [ProofBuilder.semiInterpretStateExtra,
        semiInterpretNodes_getElem!, hn]; rfl
  have hes := interpretTransition_earlysend args.pcall0 args.cparams
    args.crypto args.codec args.st args.tr args.qy
  have htr2 :
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base =
      AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ dest
        (ViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx) l) := by
    simp only [transition2, hb, hq]
  rw [htr2] at h
  cases l with
  | interrupt => simp [AbstractProtocol2ViewChange.lockstep2] at h
  | timeout t => simp [AbstractProtocol2ViewChange.lockstep2] at h
  | message cr src msg presigs =>
    cases hvc : args.codec.dec msg with
    | none =>
       simp [AbstractProtocol2ViewChange.lockstep2, hvc,
        EnumeratedNetwork.transitionEvent] at h
    | some u =>
    cases u with
    | first b =>
       simp [AbstractProtocol2ViewChange.lockstep2, hvc,
        EnumeratedNetwork.transitionEvent] at h
    | second m =>
      simp only [AbstractProtocol2ViewChange.lockstep2, hvc,
          EnumeratedNetwork.transitionEvent] at h
      obtain ⟨hvs, -, hsrc, hne⟩ := h
      have hne' := hne
      simp only [AbstractViewChangeVote.NodeEarlySendOk, htr2, hb,
        AbstractProtocol2ViewChange.lockstep2, hvc] at hne'
      obtain ⟨-, hsend, hes', -⟩ := hne'
      simp only [AbstractView.NodeEarlySendOk, hb, e2]
      refine ⟨?_, ?_, ?_⟩
      · simp only [proxy2] at hsend
        rw [e1] at hsend
        simpa [AbstractView.proxy_old, interpretNodeHelper] using hsend
      · simpa [AbstractView.proxy_old, AbstractView.summarize,
          AbstractView.ExistsSent,
          ProofBuilder.semiInterpretStateExtra, nodesSent_semi_interpret,
            proxy2, summarize2,
          ExistsViewChangeSent] using hes'
      · simp only [interpretTransition, decide_eq_true_eq,
          InterpretNextEarlySend, hb, EnumeratedNetwork.transitionEvent, hvc]
        rw [hq, transition2_some _ _ _ _ args.ctx0, ← hq]
        split
        · exact hne
        next hc =>
          exact absurd ⟨hvs, by simpa [proxy2] using hsrc, hv.1, hv.2⟩ hc

theorem query_facts_node_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID) (n : Node)
    (hn : args.st.nodes[id]! = some n) (hid : id < args.st.nodes.length)
    (q : Query) (evt : Event) (hE : AbstractEphemeralBroadcast.QueryValidHelper
      (applyCodec args.pcall0 args.codec).first
      args.crypto (AbstractProtocol2ViewChange.codec1 args.codec)
      (AbstractProtocol2ViewChange.state1 args.st) id evt q.first)
    (hV : AbstractViewChangeVote.QueryValidHelper
      (applyCodec args.pcall0 args.codec).second
      (AbstractProtocol2ViewChange.codec2 args.codec)
      (AbstractProtocol2ViewChange.state2 args.st) id evt q.second) :
    q.second.checkTimedOut () = n.second.send.isSome ∧
    q.first.getPrepareCertificate () = n.first.pcert ∧
    AbstractEphemeralBroadcast.NowEnterViewOk
      (applyCodec args.pcall0 args.codec).first args.crypto
      (AbstractProtocol2ViewChange.codec1 args.codec)
      (AbstractProtocol2ViewChange.state1 args.st)
      id evt n.first q.first.nowEnterView ∧
    AbstractViewChangeVote.NowEnterViewOk
      (applyCodec args.pcall0 args.codec).second
      (AbstractProtocol2ViewChange.codec2 args.codec)
      (AbstractProtocol2ViewChange.state2 args.st)
      evt n.second q.second.nowEnterView := by
  have hl1 := AbstractProtocol2ViewChange.nodes1_spec args.st.nodes
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec args.st.nodes
  have p1 : id < (AbstractProtocol2ViewChange.state1 args.st).nodes.length ∧
      (AbstractProtocol2ViewChange.state1 args.st).nodes[id]!.isSome =
        true := by
    simp only [AbstractProtocol2ViewChange.state1, nodes1_getElem!, hn, ← hl1]
    exact ⟨hid, rfl⟩
  have p2 : id < (AbstractProtocol2ViewChange.state2 args.st).nodes.length ∧
      (AbstractProtocol2ViewChange.state2 args.st).nodes[id]!.isSome =
        true := by
    simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hn, ← hl2]
    exact ⟨hid, rfl⟩
  have g1 : (AbstractProtocol2ViewChange.state1 args.st).nodes[id]!.get! =
      n.first := by
    simp only [AbstractProtocol2ViewChange.state1, nodes1_getElem!, hn,
        Option.map_some, Option.get!_some]
  have g2 : (AbstractProtocol2ViewChange.state2 args.st).nodes[id]!.get! =
      n.second := by
    simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hn,
        Option.map_some, Option.get!_some]
  obtain ⟨-, hE2, -⟩ := hE
  obtain ⟨-, hV2, -⟩ := hV
  obtain ⟨hgp, -, -, -, -, -, -, hne⟩ :=
      hE2 _ (honestNode_iff_get!.2 ⟨p1.1, p1.2, rfl⟩)
  obtain ⟨hve, -, -, hto, -⟩ := (forall_honestNode_iff_get! _ _ _).1 hV2 p2
  rw [g1] at hgp hne
  rw [g2] at hve hto
  exact ⟨hto, hgp, hne, hve⟩

theorem transitions_node_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (q : Query) (hq : args.qy = some q) :
    transition1 args.crypto args.codec args.tr args.ctx0 args.qy =
      ⟨AbstractProtocol2ViewChange.lockstep1 args.codec (.local_ dest
        (ViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto
          (.local_ dest ctx l)) q ctx) l), args.tr.abs.first⟩ ∧
    transition2 args.crypto args.codec args.tr args.ctx0 args.qy =
      ⟨AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ dest
        (ViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto
          (.local_ dest ctx l)) q ctx) l), args.tr.abs.second⟩ := by
  constructor
  · simp only [transition1, base1, hb, hq]
  · simp only [transition2, hb, hq]

theorem eb_nnvp_some_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce) (v)
    (h : st.node.vproof = some v) :
    AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto codec st tr =
      some v := by
  obtain ⟨base, abs⟩ := tr
  unfold AbstractEphemeralBroadcast.nextNodeViewProof
  cases base with
  | global g => simp [h]
  | local_ d c l =>
    simp only
    split_ifs with h1 h2
    · unfold AbstractEphemeralBroadcast.nextMessageViewProof
      split <;> simp_all
    · simp [AbstractEphemeralBroadcast.InterruptWakeTransitionOk, h] at h2
    · exact h

theorem av_nnvp_some_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) (v)
    (h : st.node.vproof = some v) :
    AbstractView.nextNodeViewProof pcall crypto codec st tr = some v := by
  unfold AbstractView.nextNodeViewProof
  simp [h]

theorem av_nnl_vproof_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (dest : NodeID) (ctx : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractView.ExtraTransition Private) :
    (AbstractView.nextNodeLocal pcall crypto codec st
      ⟨.local_ dest ctx l, abs⟩).vproof =
      AbstractView.nextNodeViewProof pcall crypto codec st
        ⟨.local_ dest ctx l, abs⟩ := by
  cases l with
  | message cr src msg ps =>
    simp only [AbstractView.nextNodeLocal, AbstractView.TimeoutOk,
      EnumeratedNetwork.transitionEvent,
      apply_ite AbstractView.Node.vproof, ite_self, ↓reduceIte]
  | timeout t =>
    have : AbstractView.nextNodeViewProof pcall crypto codec st
        ⟨.local_ dest ctx (.timeout t), abs⟩ = st.node.vproof := by
      unfold AbstractView.nextNodeViewProof
      by_cases h : st.node.vproof.isSome = true
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        exact ite_eq_left trivial
    simp only [AbstractView.nextNodeLocal, EnumeratedNetwork.transitionEvent, this,
      apply_ite AbstractView.Node.vproof, ite_self]
  | interrupt =>
    simp only [AbstractView.nextNodeLocal, AbstractView.TimeoutOk,
      EnumeratedNetwork.transitionEvent, AbstractView.CommitReceiveTransitionOk,
      apply_ite AbstractView.Node.vproof, ite_self, ↓reduceIte]

theorem eb_nnl_vproof_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring st.time tr) :
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec st tr).vproof =
      AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto codec st tr :=
  invar_next_eb_vproof pcall crypto codec st tr hr

theorem node_next_local_viewProof {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID) (ctx : ViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ id ctx l)
    (h1 : Invar args.crypto args.codec args.st)
    (h2 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (h3 : QueryValidity args) (n : Node) (hn : args.st.nodes[id]! = some n) :
    (stepNode args id ctx).first.vproof = AbstractView.nextNodeViewProof
        (interpretPrivateCall args.pcall0 args.codec) args.crypto args.codec
        (AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
          args.crypto
          (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st) (interpretNodeHelper n))
        ⟨args.tr.base, interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy⟩ := by
  obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args id ctx l hb h2 h3
  obtain ⟨-, hr, -, -, -⟩ := eb_step_is_rule_local args id ctx l hb h2 h3 h1
  obtain ⟨-, -, -, -, hNI, -⟩ := h1
  obtain ⟨-, -, -, -, hvpm, -⟩ := nodeInvar_some args.st hNI id n hn
  have e_node : args.st.nodes[id]!.get! = n := by rw [hn]; rfl
  obtain ⟨hto, -, hEnv, hVnv⟩ :=
      query_facts_node_next_local args id n hn h2.1 q _ hE hV
  obtain ⟨ht1, ht2⟩ := transitions_node_next_local args id ctx l hb q hq
  obtain ⟨c0, hvp⟩ :
      ∃ c0, (interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr args.qy).vproof =
        interpretNextViewProof { args with ctx0 := c0 } := ⟨_, rfl⟩
  simp only [stepNode]
  rw [eb_nnl_vproof_node_next_local _ _ _ _ _ hr]
  simp only [e_node, ht1]
  generalize interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr args.qy = abs' at hvp ⊢
  rw [hb]
  rw [hb] at hEnv hVnv
  cases hvn : n.first.vproof with
  | some v =>
    rw [eb_nnvp_some_node_next_local _ _ _ _ _ v (by simpa [proxy1] using hvn),
      av_nnvp_some_node_next_local _ _ _ _ _ v
        (by simpa [AbstractView.proxy_old, interpretNodeHelper] using hvn)]
  | none =>
  cases l with
  | interrupt =>
    have hsz : (AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
          args.crypto
          (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st)
          (interpretNodeHelper n)).size = args.st.nodes.length := by
      simp [AbstractView.proxy_old, ProofBuilder.semiInterpretStateExtra,
            ProofBuilder.semiInterpretNodes]
    simp only [AbstractProtocol2ViewChange.lockstep1,
      AbstractEphemeralBroadcast.nextNodeViewProof,
      AbstractView.nextNodeViewProof, EnumeratedNetwork.transitionEvent,
      AbstractEphemeralBroadcast.InterruptWakeTransitionOk,
        AbstractView.InterruptWakeTransitionOk,
      hsz, proxy1, ViewImplementation.context,
        ViewImplementation.ephemeralBroadcastInterrupt]
    simp only [AbstractView.proxy_old, interpretNodeHelper, hvn]
    cases hpi : ctx.pp.interrupt () <;> simp [h2.1]
  | timeout t =>
    simp only [AbstractProtocol2ViewChange.lockstep1,
      AbstractEphemeralBroadcast.nextNodeViewProof,
      AbstractView.nextNodeViewProof, EnumeratedNetwork.transitionEvent,
      AbstractEphemeralBroadcast.InterruptWakeTransitionOk]
    simp [proxy1, AbstractView.proxy_old, interpretNodeHelper, hvn]
  | message cr src msg ps =>
    have hsz : (AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec)
          args.crypto
          (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
              interpretNode args.st)
          (interpretNodeHelper n)).size = args.st.nodes.length := by
      simp [AbstractView.proxy_old, ProofBuilder.semiInterpretStateExtra,
            ProofBuilder.semiInterpretNodes]
    have hT1 := transition1_some args.crypto args.codec args.tr c0 args.ctx0 q
    have hT2 := transition2_some args.crypto args.codec args.tr c0 args.ctx0 q
    rw [hq] at ht1 ht2
    simp only [interpretNextViewProof, hb, hq, h2, and_self,
      ↓reduceIte, e_node, hvn, Option.isNone_none, hT1, hT2, ht1, ht2] at hvp
    cases hd : args.codec.dec msg with
    | none =>
      simp only [AbstractProtocol2ViewChange.lockstep1,
        AbstractProtocol2ViewChange.lockstep2, hd,
        EnumeratedNetwork.transitionEvent] at hvp
      have hvv : ∀ cc pf, (q.second.nowEnterView cc pf ()).isSome = false := by
        intro cc pf
        obtain ⟨hiff, -⟩ := hVnv cc pf
        rw [Bool.eq_false_iff]
        intro hs
        obtain ⟨-, hm⟩ := hiff.mp hs
        simp [EnumeratedNetwork.transitionEvent, AbstractViewChangeVote.AcceptVote,
          AbstractProtocol2ViewChange.codec2,
            AbstractProtocol2ViewChange.decode2,
          SumCodec2View.decode2, hd] at hm
      simp only [AbstractProtocol2ViewChange.lockstep1, hd,
                 AbstractEphemeralBroadcast.nextNodeViewProof,
        AbstractView.nextNodeViewProof, EnumeratedNetwork.transitionEvent,
        AbstractEphemeralBroadcast.InterruptWakeTransitionOk,
          AbstractView.InterruptWakeTransitionOk,
        ViewImplementation.context,
          ViewImplementation.ephemeralBroadcastInterrupt, hvv,
        AbstractView.CheckViewProof, interpretPrivateCall_vproof,
          interpretViewProof, hvp]
      simp [proxy1, AbstractView.proxy_old, interpretNodeHelper, hvn]
    | some u =>
      cases u with
      | first b =>
        simp only [AbstractProtocol2ViewChange.lockstep1, hd,
            EnumeratedNetwork.transitionEvent] at hvp
        simp only [ViewImplementation.context, proxy1] at hvp
        simp only [AbstractProtocol2ViewChange.lockstep1, hd,
                   AbstractEphemeralBroadcast.nextNodeViewProof,
          AbstractView.nextNodeViewProof, EnumeratedNetwork.transitionEvent,
          AbstractEphemeralBroadcast.nextMessageViewProof,
            AbstractView.InterruptWakeTransitionOk,
          ViewImplementation.context, AbstractView.CheckViewProof,
            interpretPrivateCall_vproof,
          interpretViewProof, hto, proxy1]
        simp only [AbstractView.proxy_old, interpretNodeHelper, hvn,
                   ProofBuilder.semiInterpretStateExtra,
          interpretExtra, interpretPrivate, AbstractProtocol2ViewChange.codec1,
          AbstractProtocol2ViewChange.decode1, SumCodec2View.decode1,
            hd, ↓reduceIte,
          Option.isSome_some, Option.isNone_none, and_self, Option.isNone_none]
        rw [hvp]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            true_implies, true_and]
        clear hE hV hEnv hVnv ht1 ht2 hT1 hT2 hsz h3 hvp hNI
        obtain ⟨V, hVd⟩ :
          ∃ V, (applyCodec args.pcall0 args.codec).first.vproof ctx.pp.unseal_
          args.st.extra.first.priv id msg
            (EnumeratedNetwork.signMessages args.crypto ps src) = V := ⟨_, rfl⟩
        obtain ⟨P, hPd⟩ :
          ∃ P, (applyCodec args.pcall0 args.codec).first.pproof ctx.pp.unseal_
          args.st.extra.first.priv id msg
            (EnumeratedNetwork.signMessages args.crypto ps src) = P := ⟨_, rfl⟩
        simp only [hVd, hPd]
        by_cases hA : V.isSome = true ∧ (ctx.pp.unseal_ V.get! ()).isSome = true
        · simp only [hA, and_self, ↓reduceIte]
        · simp only [hA, ↓reduceIte]
          by_cases hB : P.isSome = true ∧
              (ctx.pp.unseal_ P.get! ()).isSome = true ∧
              n.second.send.isNone = true
          · have hB' : P.isSome = true ∧
                (ctx.pp.unseal_ P.get! ()).isSome = true ∧
                ¬ n.second.send.isSome = true := by
              refine ⟨hB.1, hB.2.1, ?_⟩; simpa using hB.2.2
            simp [hB, hB']
          · have hB' :
                ¬ (P.isSome = true ∧ (ctx.pp.unseal_ P.get! ()).isSome = true ∧
                ¬ n.second.send.isSome = true) := by
              intro h; apply hB; refine ⟨h.1, h.2.1, ?_⟩; simpa using h.2.2
            simp only [hB, hB', ↓reduceIte, Option.isSome_none,
                Bool.false_eq_true, false_and]
      | second m =>
        simp only [AbstractProtocol2ViewChange.lockstep1,
          AbstractProtocol2ViewChange.lockstep2, hd,
          EnumeratedNetwork.transitionEvent] at hvp
        simp only [ViewImplementation.context, proxy2] at hvp
        simp only [AbstractProtocol2ViewChange.lockstep1, hd,
                   AbstractEphemeralBroadcast.nextNodeViewProof,
          AbstractView.nextNodeViewProof, EnumeratedNetwork.transitionEvent,
          AbstractEphemeralBroadcast.InterruptWakeTransitionOk,
            AbstractView.InterruptWakeTransitionOk,
          ViewImplementation.context,
            ViewImplementation.ephemeralBroadcastInterrupt,
          AbstractView.CheckViewProof, interpretPrivateCall_vproof,
            interpretViewProof, proxy1]
        simp only [AbstractView.proxy_old, interpretNodeHelper, hvn,
                   ProofBuilder.semiInterpretStateExtra,
          interpretExtra, interpretPrivate, ↓reduceIte,
          Option.isNone_none, Option.isNone_none]
        have hvv := hVnv (ViewImplementation.checkCertificate q.second.getView
          q.first.checkPrepareCertificate ctx.checkEarlierPrepareCertificate)
            (ViewAPI.checkViewProof ctx.pp.unseal_)
        have hl2 := AbstractProtocol2ViewChange.nodes2_spec args.st.nodes
        simp only [AbstractViewChangeVote.NowEnterViewOkAt,
          AbstractViewChangeVote.AcceptVote,
          AbstractViewChangeVote.proxy, EnumeratedNetwork.transitionEvent,
            AbstractProtocol2ViewChange.state2,
          AbstractProtocol2ViewChange.codec2,
            AbstractProtocol2ViewChange.decode2,
          SumCodec2View.decode2, hd, ← hvpm, hvn, ← hl2, nodes2_getElem!] at hvv
        obtain ⟨vv, hvvd⟩ : ∃ vv, q.second.nowEnterView
            (ViewImplementation.checkCertificate q.second.getView
            q.first.checkPrepareCertificate ctx.checkEarlierPrepareCertificate)
            (ViewAPI.checkViewProof ctx.pp.unseal_) () = vv := ⟨_, rfl⟩
        rw [hvvd] at hvv
        simp only [hvvd]
        rw [hvp]
        clear hE hV hEnv hVnv ht1 ht2 hT1 hT2 hsz h3 hvp hNI hvvd
        simp only [e_node, h2.1, h2.2, true_and, Option.isSome_none,
          Bool.false_eq_true,
          ↓reduceIte, true_implies, Bool.true_and, EnumeratedNetwork.transitionEvent]
        have hvcn : n.second.vproof = none := by rw [← hvpm, hvn]
        obtain ⟨vo, hvo⟩ :
            ∃ vo, (applyCodec args.pcall0 args.codec).second.vote msg
            (EnumeratedNetwork.signMessages args.crypto ps src) = vo := ⟨_, rfl⟩
        simp only [hvo] at hvv ⊢
        cases vo with
        | none =>
          have : vv = none := by
            cases vv with
            | none => rfl
            | some _ => simp at hvv
          subst this
          simp
        | some v =>
          simp only [Option.isSome_some, Option.get!_some, true_and,
            Option.isNone_none, ↓reduceIte] at hvv ⊢
          obtain ⟨ns, hns⟩ : ∃ ns, args.st.nodes[v.src]! = ns := ⟨_, rfl⟩
          simp only [hns] at hvv ⊢
          have hsn : (if ns.isSome = true then some ns.get!.second else none) =
              Option.map (fun n => n.second) ns := by cases ns <;> rfl
          by_cases hC : v.src < args.st.nodes.length ∧
              AbstractViewChangeVote.MessageEnterOk
              (applyCodec args.pcall0 args.codec).second n.second
                (Option.map (fun n => n.second) ns) v
              (ViewAPI.checkViewProof ctx.pp.unseal_)
          · have hvs : vv.isSome = true :=
                hvv.1.mpr (by simpa [hC.1] using hC.2)
            have hvg := hvv.2 hvs
            obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.mp hvs
            simp only [Option.get!_some] at hvg
            subst hvg
            have hu : (ctx.pp.unseal_ v.proof ()).isSome = true := by
              have := hC.2.1 (by rw [hvcn]; rfl)
              simpa [ViewAPI.checkViewProof, RuntimeLibrary.futureOptionBool]
                  using this
            simp [hC.1, hC.2, hu, hsn]
          · have hvs : vv = none := by
              cases vv with
              | none => rfl
              | some _ =>
                exfalso; apply hC
                have := hvv.1.mp rfl
                by_cases hs : v.src < args.st.nodes.length
                · exact ⟨hs, by simpa [hs] using this.2⟩
                · exact absurd this.1 hs
            subst hvs
            by_cases hs : v.src < args.st.nodes.length
            · have : ¬ AbstractViewChangeVote.MessageEnterOk
                  (applyCodec args.pcall0 args.codec).second n.second
                    (Option.map (fun n => n.second) ns) v
                  (ViewAPI.checkViewProof ctx.pp.unseal_) := fun h => hC ⟨hs, h⟩
              simp [hs, this, hsn]
            · simp [hs]

theorem av_nnl_interrupt_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (dest : NodeID) (ctx : ViewAPI.Context)
    (abs : AbstractView.ExtraTransition Private) :
    (AbstractView.nextNodeLocal pcall crypto codec st
      ⟨.local_ dest ctx .interrupt, abs⟩).pcert = st.node.pcert ∧
    (AbstractView.nextNodeLocal pcall crypto codec st
      ⟨.local_ dest ctx .interrupt, abs⟩).pcommit = st.node.pcommit := by
  unfold AbstractView.nextNodeLocal
  have c1 : ¬ (match
      (⟨.local_ dest ctx .interrupt, abs⟩ : AbstractView.Transition Private
      Nonce).base with
      | .local_ dest ctx _ => AbstractView.CommitReceiveTransitionOk
                               codec pcall st dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx .interrupt))
                               ctx.pp.unseal_
      | .global _ => False) := by
    simp [AbstractView.CommitReceiveTransitionOk, EnumeratedNetwork.transitionEvent]
  rw [ite_eq_right c1, ite_eq_right (by simp),
      ite_eq_right (by simp [AbstractView.TimeoutOk])]
  exact ⟨rfl, rfl⟩

theorem av_nnl_timeout_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (dest : NodeID) (ctx : ViewAPI.Context) (t : Time)
    (abs : AbstractView.ExtraTransition Private) :
    (AbstractView.nextNodeLocal pcall crypto codec st
      ⟨.local_ dest ctx (.timeout t), abs⟩).pcert =
      (if st.node.pcert.isNone = true ∧ AbstractView.NodeFirstSendOk st
            (⟨.local_ dest ctx (.timeout t), abs⟩ : AbstractView.Transition
                Private Nonce) then
        (if st.node.vproof.get!.2.2.isSome = true then
          some (st.node.vproof.get!.2.2.get!, st.node.vproof.get!.2.1) else
            none)
        else st.node.pcert) ∧
    (AbstractView.nextNodeLocal pcall crypto codec st
      ⟨.local_ dest ctx (.timeout t), abs⟩).pcommit = st.node.pcommit := by
  unfold AbstractView.nextNodeLocal
  have c1 : ¬
      (match (⟨.local_ dest ctx (.timeout t), abs⟩ : AbstractView.Transition
      Private Nonce).base with
      | .local_ dest ctx _ => AbstractView.CommitReceiveTransitionOk
                               codec pcall st dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx (.timeout t)))
                               ctx.pp.unseal_
      | .global _ => False) := by
    simp [AbstractView.CommitReceiveTransitionOk, EnumeratedNetwork.transitionEvent]
  rw [ite_eq_right c1, ite_eq_right (by simp)]
  by_cases c3 : AbstractView.TimeoutOk st.node st.time
      (⟨.local_ dest ctx (.timeout t), abs⟩ :
          AbstractView.Transition Private Nonce)
  · rw [ite_eq_left c3]
    dsimp only
    by_cases c4 : st.node.vproof.isSome = true
    · rw [ite_eq_left c4]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right c4]
      have : ¬ AbstractView.NodeFirstSendOk st
          (⟨.local_ dest ctx (.timeout t), abs⟩ : AbstractView.Transition
              Private Nonce) := by
        intro h; exact c4 h.2.2.2
      simp [this]
  · rw [ite_eq_right c3]
    have : ¬ AbstractView.NodeFirstSendOk st
        (⟨.local_ dest ctx (.timeout t), abs⟩ : AbstractView.Transition Private
            Nonce) := fun h => c3 h.1
    simp [this]

theorem av_nnl_msg_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (d : NodeID) (c : ViewAPI.Context) (cr : Time) (src : NodeID)
    (msg : EnumeratedNetwork.Message) (ps : List (EnumeratedNetwork.Message × Nonce))
    (abs : AbstractView.ExtraTransition Private)
    (tr : AbstractView.Transition Private Nonce)
    (htr : tr = ⟨.local_ d c (.message cr src msg ps), abs⟩)
    (hcr : ¬ AbstractView.CommitReceiveTransitionOk codec pcall st d
      (EnumeratedNetwork.transitionEvent crypto tr.base) c.pp.unseal_) (hnp :
      ¬ (abs.prepare.isSome = true ∧ ¬ AbstractView.NewViewReceiveTransitionOk
      codec pcall st d (EnumeratedNetwork.transitionEvent crypto tr.base) c.pp.unseal_
        c.checkEarlierPrepareCertificate)) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).pcert =
      (if (AbstractView.nextNodeViewProof pcall crypto codec st tr).isSome =
          true ∧
          st.node.pcert.isNone = true ∧ AbstractView.NodeEarlySendOk st tr then
        (if (AbstractView.nextNodeViewProof pcall crypto codec st
            tr).get!.2.2.isSome = true then
          some ((AbstractView.nextNodeViewProof pcall crypto codec st
            tr).get!.2.2.get!,
            (AbstractView.nextNodeViewProof pcall crypto codec st
                tr).get!.2.1) else none)
        else st.node.pcert) ∧
    (AbstractView.nextNodeLocal pcall crypto codec st tr).pcommit =
        st.node.pcommit := by
  subst htr
  unfold AbstractView.nextNodeLocal
  rw [ite_eq_right hcr]
  by_cases hv : (AbstractView.nextNodeViewProof pcall crypto codec st
      (⟨.local_ d c (.message cr src msg ps), abs⟩ : AbstractView.Transition
          Private Nonce)).isSome = true
  · rw [ite_eq_left ⟨trivial, hv⟩]
    dsimp only
    rw [ite_eq_right hnp]
    simp only [hv, true_and]
  · rw [ite_eq_right (fun h => hv h.2)]
    rw [ite_eq_right (by simp [AbstractView.TimeoutOk])]
    simp [hv]

theorem vc_nnl_send_interrupt_node_next_local {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (d : NodeID) (c : ViewChangeVoteAPI.Context)
    (abs : AbstractViewChangeVote.ExtraTransition Private) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
      ⟨.local_ d c .interrupt, abs⟩).send = st.node.send := by
  unfold AbstractViewChangeVote.nextNodeLocal
  by_cases hw : AbstractViewChangeVote.InterruptWakeOk (Nonce := Nonce) st.node
      ⟨.local_ d c .interrupt, abs⟩
  · rw [ite_eq_left hw]
    dsimp only
    split <;> rfl
  · rw [ite_eq_right hw,
        ite_eq_right (by simp [AbstractViewChangeVote.TimeoutOk])]

theorem vc_nnl_send_timeout_node_next_local {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (d : NodeID) (c : ViewChangeVoteAPI.Context) (t : Time)
    (abs : AbstractViewChangeVote.ExtraTransition Private) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
      ⟨.local_ d c (.timeout t), abs⟩).send =
      if AbstractViewChangeVote.NodeFirstSendOk st
          (⟨.local_ d c (.timeout t), abs⟩ : AbstractViewChangeVote.Transition
              Private Nonce) then
        some (if (c.getPrepareCertificate ()).isSome =
            true then c.getPrepareCertificate () else
          (if st.node.vproof.get!.2.2.isSome = true then
            some (st.node.vproof.get!.2.2.get!, st.node.vproof.get!.2.1) else
              none))
      else st.node.send := by
  unfold AbstractViewChangeVote.nextNodeLocal
  rw [ite_eq_right (by simp [AbstractViewChangeVote.InterruptWakeOk])]
  by_cases ht : AbstractViewChangeVote.TimeoutOk st.node st.time
      (⟨.local_ d c (.timeout t), abs⟩ :
          AbstractViewChangeVote.Transition Private Nonce)
  · rw [ite_eq_left ht]
    dsimp only
    split_ifs <;> rfl
  · rw [ite_eq_right ht]
    have : ¬ AbstractViewChangeVote.NodeFirstSendOk st
        (⟨.local_ d c (.timeout t), abs⟩ : AbstractViewChangeVote.Transition
            Private Nonce) :=
      fun h => ht h.1
    rw [ite_eq_right this]

theorem vc_nnl_vproof_message_node_next_local {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (d : NodeID) (c : ViewChangeVoteAPI.Context) (cr : Time) (src : NodeID)
    (msg : EnumeratedNetwork.Message) (ps : List (EnumeratedNetwork.Message × Nonce))
    (abs : AbstractViewChangeVote.ExtraTransition Private) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
      ⟨.local_ d c (.message cr src msg ps), abs⟩).vproof =
      if (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).isSome = true ∧
          (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!.src <
            st.size ∧ (codec.dec msg).isSome = true ∧
          AbstractViewChangeVote.MessageEnterOk vv st.node st.snode
            (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!
              c.checkViewProof then
        (if st.node.vproof.isSome = true then st.node.vproof else
          some ((vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!.proof,
            (match c.interrupt () with
              | .wake _ val ocert =>
                  ((val, ocert) : ViewValue × Option ValueCertificate)
              | _ => (none, none)).1,
            (match c.interrupt () with
              | .wake _ val ocert =>
                  ((val, ocert) : ViewValue × Option ValueCertificate)
              | _ => (none, none)).2))
      else st.node.vproof := by
  simp only [AbstractViewChangeVote.nextNodeLocal,
    AbstractViewChangeVote.InterruptWakeOk,
    AbstractViewChangeVote.TimeoutOk, false_and, ↓reduceIte,
      EnumeratedNetwork.transitionEvent,
    apply_ite AbstractViewChangeVote.Node.vproof, ite_self]
  rfl

theorem vc_nnl_send_message_node_next_local {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (d : NodeID) (c : ViewChangeVoteAPI.Context) (cr : Time) (src : NodeID)
    (msg : EnumeratedNetwork.Message) (ps : List (EnumeratedNetwork.Message × Nonce))
    (abs : AbstractViewChangeVote.ExtraTransition Private) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
      ⟨.local_ d c (.message cr src msg ps), abs⟩).send =
      if (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).isSome = true ∧
          (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!.src <
            st.size ∧ (codec.dec msg).isSome = true ∧
          AbstractViewChangeVote.MessageOk vv st.node st.snode
            (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!
            c.checkPrepareCertificate c.checkViewProof ∧
          AbstractViewChangeVote.NodeEarlySendOk vv
            (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get! st
            ⟨.local_ d c (.message cr src msg ps), abs⟩ then
        some (if (c.getPrepareCertificate ()).isSome =
            true then c.getPrepareCertificate () else
          (if (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
                ⟨.local_ d c (.message cr src msg ps),
                    abs⟩).vproof.get!.2.2.isSome = true then
            some ((AbstractViewChangeVote.nextNodeLocal vv crypto codec st
                ⟨.local_ d c (.message cr src msg ps),
                    abs⟩).vproof.get!.2.2.get!,
              (AbstractViewChangeVote.nextNodeLocal vv crypto codec st
                ⟨.local_ d c (.message cr src msg ps),
                    abs⟩).vproof.get!.2.1) else none))
      else st.node.send := by
  rw [vc_nnl_vproof_message_node_next_local]
  unfold AbstractViewChangeVote.nextNodeLocal
  rw [ite_eq_right (by simp [AbstractViewChangeVote.InterruptWakeOk]),
    ite_eq_right (by simp [AbstractViewChangeVote.TimeoutOk])]
  simp only [EnumeratedNetwork.transitionEvent]
  by_cases h1 :
      (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).isSome = true ∧
      (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!.src < st.size ∧
      (codec.dec msg).isSome = true ∧
      AbstractViewChangeVote.MessageEnterOk vv st.node st.snode
        (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get! c.checkViewProof
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : AbstractViewChangeVote.MessageOk vv st.node st.snode
        (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!
          c.checkPrepareCertificate
        c.checkViewProof
    · rw [ite_eq_left h2]
      by_cases h3 : AbstractViewChangeVote.NodeEarlySendOk vv
          (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get! st
          ⟨.local_ d c (.message cr src msg ps), abs⟩
      · rw [ite_eq_left h3]
        have hc :
          (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).isSome = true ∧
          (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!.src <
            st.size ∧
          (codec.dec msg).isSome = true ∧
          AbstractViewChangeVote.MessageOk vv st.node st.snode
            (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!
            c.checkPrepareCertificate c.checkViewProof ∧
          AbstractViewChangeVote.NodeEarlySendOk vv
            (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get! st
            ⟨.local_ d c (.message cr src msg ps), abs⟩ :=
              ⟨h1.1, h1.2.1, h1.2.2.1, h2, h3⟩
        rw [ite_eq_left hc]
        rfl
      · simp [h3]
    · rw [ite_eq_right h2]
      simp [h2]
  · rw [ite_eq_right h1]
    have : ¬ ((vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).isSome = true ∧
          (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!.src <
            st.size ∧
          (codec.dec msg).isSome = true ∧
          AbstractViewChangeVote.MessageOk vv st.node st.snode
            (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get!
            c.checkPrepareCertificate c.checkViewProof ∧
          AbstractViewChangeVote.NodeEarlySendOk vv
            (vv.vote msg (EnumeratedNetwork.signMessages crypto ps src)).get! st
            ⟨.local_ d c (.message cr src msg ps), abs⟩) :=
      fun h => h1 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.1⟩
    rw [ite_eq_right this]

theorem eb_nnl_pcert_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.StateProxy Private)
    (d : NodeID) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractEphemeralBroadcast.ExtraTransition Private)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring st.time ⟨.local_ d c l, abs⟩) :
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec st
      ⟨.local_ d c l, abs⟩).pcert =
      if ¬ AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec c.unseal_
          pcall st.xz.csend st.size st.extra.priv st.node d
            (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) ∧
        (∃ msg sigs, EnumeratedNetwork.transitionEvent crypto (.local_ d c l) =
          .message msg sigs ∧ (codec.dec msg).isSome = true) ∧
        abs.prepare.isSome = true ∧ st.extra.send.isSome = true ∧
          st.node.pcert.isNone = true ∧
        (AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto codec st
          ⟨.local_ d c l, abs⟩).isSome = true then
        (if pcall.certx st.extra.priv
            { abs.prepare.get! with view := st.extra.params.view } = some
              st.extra.send.get!.1 then
          some ({ abs.prepare.get! with view := st.extra.params.view },
            st.extra.send.get!.1)
         else st.node.pcert)
      else st.node.pcert := by
  unfold AbstractEphemeralBroadcast.nextNodeLocal
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, ite_false]
  cases l with
  | message cr src msg ps =>
    simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq,
      exists_and_left, exists_and_right, exists_eq', exists_eq_left', and_true]
    by_cases hcr : AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec
        c.unseal_ pcall st.xz.csend st.size st.extra.priv st.node d
          (.message msg (EnumeratedNetwork.signMessages crypto ps src))
    · simp only [hcr, not_true_eq_false, false_and, ↓reduceIte]
      split <;> rfl
    · simp only [hcr, not_false_eq_true, true_and, ↓reduceIte]
      by_cases hC : (codec.dec msg).isSome = true ∧ abs.prepare.isSome = true ∧
          st.extra.send.isSome = true ∧ st.node.pcert.isNone = true ∧
          (AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto codec st
            ⟨.local_ d c (.message cr src msg ps), abs⟩).isSome = true
      · simp only [hC, and_self, ↓reduceIte]
      · simp only [hC, ↓reduceIte]
  | _ =>
    simp only [EnumeratedNetwork.transitionEvent,
      ite_self, reduceCtorEq, false_and, and_false, exists_false, ↓reduceIte]

theorem eb_nnl_cvote_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.StateProxy Private)
    (d : NodeID) (c : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractEphemeralBroadcast.ExtraTransition Private)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring st.time ⟨.local_ d c l, abs⟩) :
    (AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec st
      ⟨.local_ d c l, abs⟩).cvote =
      if ¬ AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec c.unseal_
          pcall st.xz.csend st.size st.extra.priv st.node d
            (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) ∧
        (∃ msg sigs, EnumeratedNetwork.transitionEvent crypto (.local_ d c l) =
          .message msg sigs ∧ (codec.dec msg).isSome = true) ∧
        abs.prepare.isSome = true ∧ st.extra.send.isSome = true ∧
          st.node.pcert.isNone = true ∧
        (AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto codec st
          ⟨.local_ d c l, abs⟩).isSome = true then
        (if pcall.certx st.extra.priv
            { abs.prepare.get! with view := st.extra.params.view } = some
              st.extra.send.get!.1 ∧ (!c.checkTimedOut ()) = true then
          some st.extra.send.get!.1 else st.node.cvote)
      else st.node.cvote := by
  unfold AbstractEphemeralBroadcast.nextNodeLocal
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, ite_false]
  cases l with
  | message cr src msg ps =>
    simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq,
      exists_and_left, exists_and_right, exists_eq', exists_eq_left', and_true]
    by_cases hcr : AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec
        c.unseal_ pcall st.xz.csend st.size st.extra.priv st.node d
          (.message msg (EnumeratedNetwork.signMessages crypto ps src))
    · simp only [hcr, not_true_eq_false, false_and, ↓reduceIte]
      split <;> rfl
    · simp only [hcr, not_false_eq_true, true_and, ↓reduceIte]
      by_cases hC : (codec.dec msg).isSome = true ∧ abs.prepare.isSome = true ∧
          st.extra.send.isSome = true ∧ st.node.pcert.isNone = true ∧
          (AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto codec st
            ⟨.local_ d c (.message cr src msg ps), abs⟩).isSome = true
      · simp only [hC, and_self, ↓reduceIte]
        split_ifs <;> simp_all
      · simp only [hC, ↓reduceIte]
  | _ =>
    simp only [EnumeratedNetwork.transitionEvent,
      ite_self, reduceCtorEq, false_and, and_false, exists_false, ↓reduceIte]

theorem av_nnl_cr_pcert_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (d : NodeID) (c : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractView.ExtraTransition Private)
    (hcr : AbstractView.CommitReceiveTransitionOk codec pcall st d
      (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) c.pp.unseal_) :
    (AbstractView.nextNodeLocal pcall crypto codec st
        ⟨.local_ d c l, abs⟩).pcert = st.node.pcert ∧
    (AbstractView.nextNodeLocal pcall crypto codec st
      ⟨.local_ d c l, abs⟩).pcommit = st.node.pcommit := by
  unfold AbstractView.nextNodeLocal
  rw [ite_eq_left hcr]
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem av_nnl_prep_node_next_local {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (d : NodeID) (c : ViewAPI.Context) (cr : Time) (src : NodeID)
    (msg : EnumeratedNetwork.Message) (ps : List (EnumeratedNetwork.Message × Nonce))
    (abs : AbstractView.ExtraTransition Private)
    (hcr : ¬ AbstractView.CommitReceiveTransitionOk codec pcall st d
      (EnumeratedNetwork.transitionEvent crypto (.local_ d c (.message cr src msg ps)))
        c.pp.unseal_) (hp : abs.prepare.isSome = true)
    (hnv : ¬ AbstractView.NewViewReceiveTransitionOk codec pcall st d
      (EnumeratedNetwork.transitionEvent crypto (.local_ d c (.message cr src msg ps)))
        c.pp.unseal_ c.checkEarlierPrepareCertificate) (pcert1 : Option
        (ValueCertificate × ViewValue))
    (hpc1 : pcert1 = AbstractView.setCertificateView
      (if st.extra.send.isSome = true then
        some (abs.prepare.get!.1, st.extra.send.get!.1) else abs.prepare)
            st.extra.params.view)
    (Cnd : Prop)
    (hCnd : Cnd = (st.node.pcert.isNone = true ∧ ¬ st.node.vcsent = true ∧
      st.extra.send.isSome = true ∧
      pcall.pcertx (if AbstractView.NextCheckCertificateValid pcall
          st.extra.priv abs.priv then
        abs.priv else st.extra.priv) pcert1.get!.1 = some pcert1.get!.2 ∧
      pcall.pcertx st.extra.priv pcert1.get!.1 = some st.extra.send.get!.1)) :
    (AbstractView.nextNodeLocal pcall crypto codec st
        ⟨.local_ d c (.message cr src msg ps), abs⟩).pcert =
      (if (AbstractView.nextNodeViewProof pcall crypto codec st
          ⟨.local_ d c (.message cr src msg ps), abs⟩).isSome = true ∧ Cnd then pcert1
        else st.node.pcert) ∧
    (AbstractView.nextNodeLocal pcall crypto codec st
        ⟨.local_ d c (.message cr src msg ps), abs⟩).pcommit =
      (if (AbstractView.nextNodeViewProof pcall crypto codec st
          ⟨.local_ d c (.message cr src msg ps), abs⟩).isSome = true ∧ Cnd then true
        else st.node.pcommit) := by
  unfold AbstractView.nextNodeLocal
  rw [ite_eq_right hcr]
  by_cases hv : (AbstractView.nextNodeViewProof pcall crypto codec st
      (⟨.local_ d c (.message cr src msg ps), abs⟩ : AbstractView.Transition
          Private Nonce)).isSome = true
  · rw [ite_eq_left ⟨trivial, hv⟩]
    dsimp only
    rw [ite_eq_left ⟨hp, hnv⟩]
    rw [← hpc1]
    simp only [← hCnd]
    by_cases hC : Cnd
    · rw [ite_eq_left hC]
      split <;> simp [hv, hC]
    · rw [ite_eq_right hC]
      simp [hC]
  · rw [ite_eq_right (fun h => hv h.2)]
    rw [ite_eq_right (by simp [AbstractView.TimeoutOk])]
    simp [hv]

theorem pc_viewchange_core_node_next_local (n : Node) (vsend : Option (Option
        (ValueCertificate × ViewValue))) (vproof' : Option
      (ViewProof × ViewValue × Option ValueCertificate)) (ebpcert : Option
        (ValueCertificate × ViewValue)) (getPC : Option
        (ValueCertificate × ViewValue))
    (C NES : Prop) {_ : Decidable C} {_ : Decidable NES}
    (hsend : vsend = if C then some (if getPC.isSome = true then getPC else
      (if vproof'.get!.2.2.isSome = true then some
                                                                  (vproof'.get!.2.2.get!, vproof'.get!.2.1)
        else none)) else n.second.send)
    (heb : ebpcert = n.first.pcert)
    (hgp : getPC = n.first.pcert)
    (hC1 : C → n.second.send = none ∧ NES ∧ vproof'.isSome = true)
    (hC2 : NES ∧ vproof'.isSome = true → C) :
    (if vsend.isSome = true then vsend.get! else ebpcert) =
    (if vproof'.isSome = true ∧ (interpretNodeHelper n).pcert.isNone =
        true ∧ NES then
      (if vproof'.get!.2.2.isSome = true then some (vproof'.get!.2.2.get!,
                                               vproof'.get!.2.1)
        else none)
     else (interpretNodeHelper n).pcert) := by
  subst hsend heb hgp
  by_cases hc : C
  · obtain ⟨hs, hn, hv⟩ := hC1 hc
    simp only [hc, ↓reduceIte, Option.isSome_some, Option.get!_some,
      interpretNodeHelper, hs,
      Option.isSome_none, Bool.false_eq_true, hv, hn, and_true, true_and]
    cases n.first.pcert <;> simp
  · have :
        ¬ (vproof'.isSome = true ∧ (interpretNodeHelper n).pcert.isNone = true ∧
        NES) := fun h => hc (hC2 ⟨h.2.2, h.1⟩)
    rw [ite_eq_right this, ite_eq_right hc]
    rfl

theorem prep_cond_node_next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID) (ctx : ViewAPI.Context)
    (cr : Time) (src : NodeID) (msg : EnumeratedNetwork.Message)
    (ps : List (EnumeratedNetwork.Message × Nonce)) (b : M1)
    (hb : args.tr.base = .local_ id ctx (.message cr src msg ps))
    (hd : args.codec.dec msg = some (.broadcast b))
    (h2 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (n : Node) (hn : args.st.nodes[id]! = some n) :
    InterpretNextPrepareCertificateCond (applyCodec args.pcall0 args.codec)
        args.crypto args.codec args.st args.tr ↔
      args.st.extra.first.send.isSome = true ∧
        args.tr.abs.first.prepare.isSome = true ∧ n.second.send.isNone = true ∧
      NextPrepareCertificateOk (applyCodec args.pcall0 args.codec)
        args.st args.tr ∧
      ¬ AbstractEphemeralBroadcast.CommitReceiveTransitionOk
        (AbstractProtocol2ViewChange.codec1 args.codec) ctx.pp.unseal_
        (applyCodec args.pcall0 args.codec).first
          (computeCommitSend args.st.nodes)
        args.st.nodes.length args.st.extra.first.priv n.first id
        (.message msg (EnumeratedNetwork.signMessages args.crypto ps src)) := by
  have e_node : args.st.nodes[id]!.get! = n := by rw [hn]; rfl
  simp only [InterpretNextPrepareCertificateCond, hb, EnumeratedNetwork.transitionEvent,
    hd, h2, e_node, true_and]

theorem pc_broadcast_core_node_next_local (n : Node)
    (CRA CRE P S V CX P' Cnd : Prop)
    {_ : Decidable CRA} {_ : Decidable CRE} {_ : Decidable P} {_ : Decidable S}
    {_ : Decidable V} {_ : Decidable CX} {_ : Decidable P'} {_ : Decidable Cnd}
    (pcrt : ValueCertificate) (pval : ViewValue) (pcert1 : Option
        (ValueCertificate × ViewValue)) (hcr : CRA ↔ CRE)
    (hP1 : P' → S ∧ P ∧ n.second.send.isNone = true ∧ CX ∧ ¬ CRE)
    (hP2 : S ∧ P ∧ n.second.send.isNone = true ∧ CX ∧ ¬ CRE → P')
    (hC1 : n.second.send.isNone = true → n.first.pcert.isNone = true → P' →
        Cnd ∧ pcert1 = some (pcrt, pval))
    (hC2 : n.second.send.isSome = true ∨ n.first.pcert.isSome = true → ¬ Cnd)
    (hcv : n.first.pcert = none → n.first.cvote = none) :
    let ebp := if ¬ CRE ∧ P ∧ S ∧ n.first.pcert.isNone = true ∧ V then
        (if CX then some (pcrt, pval) else n.first.pcert) else n.first.pcert
    let ebc := if ¬ CRE ∧ P ∧ S ∧ n.first.pcert.isNone = true ∧ V then
        (if CX ∧ (!n.second.send.isSome) = true then some pval else
          n.first.cvote) else n.first.cvote
    (if n.second.send.isSome = true then n.second.send.get! else ebp) =
      (if ¬ CRA ∧ P' ∧ V ∧ Cnd then pcert1 else (interpretNodeHelper n).pcert) ∧
    (ebp.isSome && ebc.isSome) =
      (if ¬ CRA ∧ P' ∧ V ∧
          Cnd then true else (interpretNodeHelper n).pcommit) := by
  intro ebp ebc
  by_cases hs : n.second.send.isSome = true
  · have hc := hC2 (Or.inl hs)
    have : ¬ (¬ CRA ∧ P' ∧ V ∧ Cnd) := fun h => hc h.2.2.2
    simp only [this, ↓reduceIte, hs, interpretNodeHelper, true_and]
    simp only [ebp, ebc]
    split_ifs <;> simp_all
  · have hs' : n.second.send.isNone = true := by simpa using hs
    by_cases hp : n.first.pcert.isSome = true
    · have hc := hC2 (Or.inr hp)
      have : ¬ (¬ CRA ∧ P' ∧ V ∧ Cnd) := fun h => hc h.2.2.2
      have hp' : n.first.pcert.isNone =
          false := by cases h : n.first.pcert <;> simp_all
      have hebp : ebp = n.first.pcert := by
        simp only [ebp, hp', Bool.false_eq_true, false_and,
            and_false, ↓reduceIte]
      have hebc : ebc = n.first.cvote := by
        simp only [ebc, hp', Bool.false_eq_true, false_and,
            and_false, ↓reduceIte]
      simp only [this, ↓reduceIte, hs, interpretNodeHelper, hebp, hebc,
          Bool.false_eq_true, and_self]
    · have hp' : n.first.pcert.isNone = true := by simpa using hp
      by_cases hall : ¬ CRA ∧ P' ∧ V
      · obtain ⟨hS, hP, -, hCX, hCRE⟩ := hP1 hall.2.1
        obtain ⟨hCnd, hpc⟩ := hC1 hs' hp' hall.2.1
        simp only [hall, hCnd, and_self, ↓reduceIte, hs, ebp, ebc, hCRE, hP, hS,
          hp', not_false_eq_true, hCX, hpc, Option.isSome_some, Bool.not_false, Bool.and_true]
        simp
      · have : ¬ (¬ CRA ∧ P' ∧ V ∧ Cnd) := fun h => hall ⟨h.1, h.2.1, h.2.2.1⟩
        have hebp : ebp = n.first.pcert := by
          simp only [ebp]
          by_cases h1 : ¬ CRE ∧ P ∧ S ∧ n.first.pcert.isNone = true ∧ V
          · rw [ite_eq_left h1]
            by_cases h2 : CX
            · exfalso
              exact hall ⟨fun h => h1.1 (hcr.mp h),
                hP2 ⟨h1.2.2.1, h1.2.1, hs', h2, h1.1⟩, h1.2.2.2.2⟩
            · rw [ite_eq_right h2]
          · rw [ite_eq_right h1]
        simp only [this, ↓reduceIte, hs, interpretNodeHelper, hebp,
            Bool.false_eq_true]
        simp [Option.isNone_iff_eq_none.mp hp']

theorem reachable_node_next_local_prepare_certificate {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (id : NodeID)
    (h1 : Invar args.crypto args.codec args.st)
    (h2 : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true)
    (h3 : QueryValidity args)
    (h4 :
        match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (hI' : Invar args.crypto args.codec (next args)) :
    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractNetwork.Transition ViewAPI.Context Nonce
        (AbstractView.ExtraTransition (Private P1 P2)) :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }
    let st' := next args

    let lhs := interpretNode args.codec st' id st'.nodes[id]!.get!
    let rhs :=
      AbstractView.nextNode ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec ast
      atr id (interpretNode args.codec args.st id args.st.nodes[id]!.get!)

    lhs.pcert = rhs.pcert ∧
    lhs.pcommit = rhs.pcommit := by
  intro ast atr st' lhs rhs
  simp only [ast, atr, st', lhs, rhs]
  obtain ⟨dest, ctx, l, hb⟩ : ∃ dest ctx l, args.tr.base =
      .local_ dest ctx l := by revert h4; cases args.tr.base <;> simp
  by_cases hid : id = dest
  swap
  · rw [interpret_next_other args id (by rw [hb]; simp [hid]),
      abstract_nextNode_other args id (by rw [hb]; exact hid)]
    exact ⟨rfl, rfl⟩
  subst hid
  rw [interpret_next_dest args id ctx l hb h2, abstract_nextNode_dest args
      id ctx l hb h2.1]
  obtain ⟨q, hq, hE, hV⟩ := queryValidity_local args id ctx l hb h2 h3
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2.2
  have e_node : args.st.nodes[id]!.get! = n := by rw [hn]; rfl
  obtain ⟨hto, hgp, -, -⟩ :=
      query_facts_node_next_local args id n hn h2.1 q _ hE hV
  have hvpE := node_next_local_viewProof args id ctx l hb h1 h2 h3 n hn
  obtain ⟨ht1, ht2⟩ := transitions_node_next_local args id ctx l hb q hq
  have hIN : interpretNode args.codec args.st id n = interpretNodeHelper n :=
      rfl
  rw [e_node, hIN]
  have hEB :
      (stepNode args id ctx).first = AbstractEphemeralBroadcast.nextNodeLocal
      (applyCodec args.pcall0 args.codec).first args.crypto
        (AbstractProtocol2ViewChange.codec1 args.codec)
      (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first args.st
          n.first ctx.pp.unseal_)
      (transition1 args.crypto args.codec args.tr args.ctx0 args.qy) := by
    simp only [stepNode, e_node]
  have hVC :
      (stepNode args id ctx).second = AbstractViewChangeVote.nextNodeLocal
      (applyCodec args.pcall0 args.codec).second args.crypto args.codec
      (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
        (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) n.second)
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy) := by
    simp only [stepNode, e_node]
  obtain ⟨-, hr0, -, -, -⟩ := eb_step_is_rule_local args id ctx l hb h2 h3 h1
  rw [e_node] at hr0
  rw [ht1] at hEB hr0
  rw [ht2] at hVC
  have hmatch : (stepNode args id ctx).first.vproof =
      (stepNode args id ctx).second.vproof := by
    have hs : (next args).nodes[id]! = some (stepNode args id ctx) := by
      rw [next_nodes, nextNodes_getElem!, hb]; simp
          only [h2, and_self, ↓reduceIte]
    obtain ⟨-, -, -, -, hNI', -, -⟩ := hI'
    obtain ⟨-, -, -, -, hm, -⟩ := nodeInvar_some _ hNI' id _ hs
    exact hm
  rw [hEB, hVC] at hmatch
  have hvpE' := hvpE
  rw [hEB] at hvpE'
  have hES := fun {M : Type} (codec' : Codec.Bytes M) h =>
    early_send_corr_node_next_local args id ctx l hb h2 q hq codec' h
  have hFS := first_send_corr_node_next_local args h1 id ctx l hb h2 q hq
  have e2 : (ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode
      args.st).nodes[id]!.get! = interpretNodeHelper n := by
    simp only [ProofBuilder.semiInterpretStateExtra,
        semiInterpretNodes_getElem!, hn]; rfl
  rw [e_node, e2, ht2, hb] at hFS
  simp only [e_node, e2, ht2] at hES
  rw [hb] at hES
  rw [hb] at hvpE hvpE' ⊢
  obtain ⟨c0, hprep, hes, hpriv⟩ : ∃ c0,
      (interpretTransition args.pcall0 args.cparams args.crypto args.codec
        args.st args.tr args.qy).prepare = interpretNextPrepareCertificate
          (applyCodec args.pcall0 args.codec)
          args.crypto args.codec args.st args.tr ∧
      (interpretTransition args.pcall0 args.cparams args.crypto args.codec
        args.st args.tr args.qy).earlysend =
          decide (InterpretNextEarlySend { args with ctx0 := c0 }) ∧
      (interpretTransition args.pcall0 args.cparams args.crypto args.codec
        args.st args.tr args.qy).priv =
          (interpretExtra args.codec (next { args with ctx0 := c0 })).priv :=
    ⟨_, rfl, rfl, rfl⟩
  rw [next_ctx0_node_next_local args c0 h3] at hpriv
  generalize interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr args.qy = abs' at hvpE hvpE' hFS hprep hes hpriv hES ⊢
  generalize hasp :
    AbstractView.proxy (interpretPrivateCall args.pcall0 args.codec) args.crypto
    (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st)
    (interpretNodeHelper n) = asp at hvpE hvpE' hFS hES ⊢
  have g_node : asp.node = interpretNodeHelper n := by rw [← hasp]; rfl
  have g_extra :
      asp.extra = interpretExtra args.codec args.st := by rw [← hasp]; rfl
  simp only [interpretNodeHelper]
  rw [hEB, hVC]
  cases l with
  | interrupt =>
    have hr := hr0
    simp only [AbstractProtocol2ViewChange.lockstep1] at hr
    simp only [AbstractProtocol2ViewChange.lockstep1,
        AbstractProtocol2ViewChange.lockstep2]
    simp only [eb_nnl_pcert_node_next_local _ _ _ _ _ _ _ _ hr,
        eb_nnl_cvote_node_next_local _ _ _ _ _ _ _ _ hr]
    simp only [vc_nnl_send_interrupt_node_next_local,
      av_nnl_interrupt_node_next_local]
    simp [EnumeratedNetwork.transitionEvent, proxy1, proxy2, g_node, interpretNodeHelper]
  | timeout t =>
    have hr := hr0
    simp only [AbstractProtocol2ViewChange.lockstep1] at hr
    simp only [AbstractProtocol2ViewChange.lockstep1,
               AbstractProtocol2ViewChange.lockstep2] at hFS ⊢
    simp only [eb_nnl_pcert_node_next_local _ _ _ _ _ _ _ _ hr,
        eb_nnl_cvote_node_next_local _ _ _ _ _ _ _ _ hr]
    simp only [vc_nnl_send_timeout_node_next_local,
      av_nnl_timeout_node_next_local]
    have hc2g : (ViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto
        (.local_ id ctx (.timeout t))) q ctx).second.getPrepareCertificate =
        q.first.getPrepareCertificate := rfl
    rw [hc2g]
    generalize hsp2 :
      proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
      _ n.second = sp2 at hFS ⊢
    have f_node : sp2.node = n.second := by rw [← hsp2]; rfl
    rw [f_node]
    simp only [EnumeratedNetwork.transitionEvent, reduceCtorEq, false_and,
      exists_const, and_false, ↓reduceIte]
    simp only [EnumeratedNetwork.transitionEvent] at hFS
    have f1 : (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
      args.st n.first ctx.pp.unseal_).node = n.first := rfl
    rw [f1]
    rw [g_node]
    obtain ⟨-, -, -, -, hNI, -⟩ := h1
    obtain ⟨-, -, -, -, hvpm, -⟩ := nodeInvar_some args.st hNI id n hn
    by_cases hf : AbstractView.NodeFirstSendOk asp
      (⟨EnumeratedNetwork.Transition.local_ id ctx (EnumeratedNetwork.LocalTransition.timeout t),
        abs'⟩ : AbstractView.Transition (Private P1 P2) Nonce)
    · have hf2 := hFS.mpr hf
      have hsn : n.second.send = none := by
        have := hf2.2
        rw [f_node] at this
        simpa using this.1
      simp only [hf, hf2, ↓reduceIte, hgp, interpretNodeHelper, hsn, hvpm]
      cases hp : n.first.pcert <;> simp
    · have hf2 : ¬ _ := fun h => hf (hFS.mp h)
      simp only [hf, hf2, ↓reduceIte, and_false, interpretNodeHelper]
      simp
  | message cr src msg ps =>
    have hcrE : ¬ AbstractView.CommitReceiveTransitionOk args.codec
        (interpretPrivateCall args.pcall0 args.codec) asp id
        (EnumeratedNetwork.transitionEvent args.crypto
            (.local_ id ctx (.message cr src msg ps))) ctx.pp.unseal_ ∨
        ∃ b, args.codec.dec msg = some (.broadcast b) := by
      cases hd : args.codec.dec msg with
      | none =>
         left; simp
          [AbstractView.CommitReceiveTransitionOk, EnumeratedNetwork.transitionEvent, hd]
      | some u => cases u with
        | first b => exact Or.inr ⟨b, rfl⟩
        | second m =>
          left
          simp [AbstractView.CommitReceiveTransitionOk, EnumeratedNetwork.transitionEvent,
            interpretPrivateCall_commit, interpretCommit, hd]
    have hes' : ¬ (∃ b, args.codec.dec msg = some (.broadcast b)) →
        abs'.earlysend = true →
        ∃ m, args.codec.dec msg = some (.viewChange m) := by
      intro _ h
      rw [hes, decide_eq_true_eq] at h
      simp only [InterpretNextEarlySend, EnumeratedNetwork.transitionEvent, hb] at h
      revert h
      cases args.codec.dec msg with
      | none => simp
      | some u => cases u <;> simp
    have hevt : EnumeratedNetwork.transitionEvent args.crypto
        (.local_ id ctx (.message cr src msg ps)) =
        .message msg (EnumeratedNetwork.signMessages args.crypto ps src) := rfl
    have f1 : (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
      args.st n.first ctx.pp.unseal_).node = n.first := rfl
    have hNI : NodesInvar args.st := h1.2.2.2.2.1
    obtain ⟨-, -, -, -, hvpm, -⟩ := nodeInvar_some args.st hNI id n hn
    have hr := hr0
    cases hd : args.codec.dec msg with
    | none =>
      simp only [AbstractProtocol2ViewChange.lockstep1, hd] at hr
      have hp0 : abs'.prepare = none := by
        rw [hprep]; simp
          [interpretNextPrepareCertificate, InterpretNextPrepareCertificateCond,
          hb, EnumeratedNetwork.transitionEvent, hd]
      have hes0 : abs'.earlysend = false := by
        cases h : abs'.earlysend
        · rfl
        · obtain ⟨m, hm⟩ := hes' (by simp [hd]) h; simp [hd] at hm
      simp only [AbstractProtocol2ViewChange.lockstep1,
          AbstractProtocol2ViewChange.lockstep2, hd]
      simp only [eb_nnl_pcert_node_next_local _ _ _ _ _ _ _ _ hr,
        eb_nnl_cvote_node_next_local _ _ _ _ _ _ _ _ hr]
      simp only [vc_nnl_send_interrupt_node_next_local]
      obtain ⟨hA1, hA2⟩ :=
        av_nnl_msg_node_next_local (interpretPrivateCall args.pcall0 args.codec)
        args.crypto args.codec asp id ctx cr src msg ps abs' _ rfl
        (by rcases hcrE with h | ⟨b, hb'⟩; exact h; simp [hd] at hb')
        (by simp [hp0])
      rw [hA1, hA2]
      simp [EnumeratedNetwork.transitionEvent, AbstractView.NodeEarlySendOk,
        hes0, g_node, f1, interpretNodeHelper, proxy2]
    | some u =>
    cases u with
    | second m =>
      simp only [AbstractProtocol2ViewChange.lockstep1, hd] at hr
      have hp0 : abs'.prepare = none := by
        rw [hprep]; simp
          [interpretNextPrepareCertificate, InterpretNextPrepareCertificateCond,
          hb, EnumeratedNetwork.transitionEvent, hd]
      obtain ⟨hA1, hA2⟩ :=
        av_nnl_msg_node_next_local (interpretPrivateCall args.pcall0 args.codec)
        args.crypto args.codec asp id ctx cr src msg ps abs' _ rfl
        (by rcases hcrE with h | ⟨b, hb'⟩; exact h; simp [hd] at hb')
        (by simp [hp0])
      rw [hA1, hA2]
      rw [eb_nnl_vproof_node_next_local _ _ _ _ _ hr0] at hmatch hvpE'
      rw [← hvpE', hmatch]
      simp only [AbstractProtocol2ViewChange.lockstep1,
        AbstractProtocol2ViewChange.lockstep2, hd] at hES ⊢
      simp only [EnumeratedNetwork.transitionEvent] at hES hr ⊢
      rw [g_node]
      refine ⟨pc_viewchange_core_node_next_local n _ _ _ _ _ _
        (vc_nnl_send_message_node_next_local _ _ _ _ _ _ _ _ _ _ _)
          ?_ hgp ?_ ?_, ?_⟩
      · simp only [eb_nnl_pcert_node_next_local _ _ _ _ _ _ _ _ hr]
        simp [EnumeratedNetwork.transitionEvent, proxy1]
      · rintro ⟨hv, hs, hd', hmok, hnes⟩
        have hsn : n.second.send = none := by
          have := hnes.2.1
          simpa [proxy2] using this
        refine ⟨hsn, hES args.codec ⟨hv, hd', hs, hnes⟩, ?_⟩
        rw [vc_nnl_vproof_message_node_next_local,
            ite_eq_left ⟨hv, hs, hd', hmok.1⟩]
        split <;> first | assumption | rfl
      · rintro ⟨hnes, hvs⟩
        have hE3 := hnes.2.2
        rw [hes, decide_eq_true_eq] at hE3
        simp only [InterpretNextEarlySend, hb, EnumeratedNetwork.transitionEvent, hd]
            at hE3
        have hT2 :=
            transition2_some args.crypto args.codec args.tr c0 args.ctx0 q
        rw [← hq, ht2] at hT2
        simp only [hT2, e_node, EnumeratedNetwork.transitionEvent,
          AbstractProtocol2ViewChange.lockstep2, hd] at hE3
        split_ifs at hE3 with hcond
        refine
            ⟨hcond.1, by simpa [proxy2] using hcond.2.1, by
                          simp [hd], hE3.1, hE3⟩
      · simp only [eb_nnl_pcert_node_next_local _ _ _ _ _ _ _ _ hr,
        eb_nnl_cvote_node_next_local _ _ _ _ _ _ _ _ hr]
        simp [EnumeratedNetwork.transitionEvent, proxy1, interpretNodeHelper]
    | first b =>
      simp only [AbstractProtocol2ViewChange.lockstep1, hd] at hr
      simp only [AbstractProtocol2ViewChange.lockstep1,
          AbstractProtocol2ViewChange.lockstep2, hd]
      simp only [eb_nnl_pcert_node_next_local _ _ _ _ _ _ _ _ hr,
        eb_nnl_cvote_node_next_local _ _ _ _ _ _ _ _ hr]
      simp only [vc_nnl_send_interrupt_node_next_local]
      simp only [EnumeratedNetwork.transitionEvent, f1]
      rw [eb_nnl_vproof_node_next_local _ _ _ _ _ hr0] at hvpE'
      simp only [AbstractProtocol2ViewChange.lockstep1, hd,
          EnumeratedNetwork.transitionEvent] at hvpE'
      simp only [hvpE']
      have p1 : (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
          args.st n.first ctx.pp.unseal_).extra = args.st.extra.first := rfl
      have p2 : (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
          args.st n.first
          ctx.pp.unseal_).xz.csend = computeCommitSend args.st.nodes :=
        (commit_send_bridge_invar args.st hNI).2.1
      have p3 : (proxy1 args.crypto (applyCodec args.pcall0 args.codec).first
          args.st n.first ctx.pp.unseal_).size = args.st.nodes.length := rfl
      have p4 : (ViewImplementation.context args.codec
          (Runtime.Event.message msg (EnumeratedNetwork.signMessages args.crypto ps src))
            q ctx).first.unseal_ =
          ctx.pp.unseal_ := rfl
      have p5 : (ViewImplementation.context args.codec
          (Runtime.Event.message msg (EnumeratedNetwork.signMessages args.crypto ps src))
            q ctx).first.checkTimedOut
          () = n.second.send.isSome := hto
      have p6 :
          (proxy2 args.crypto (applyCodec args.pcall0 args.codec).second args.st
          (⟨EnumeratedNetwork.Transition.local_ id (ViewImplementation.context args.codec
            (Runtime.Event.message msg
                (EnumeratedNetwork.signMessages args.crypto ps src)) q ctx).second
            EnumeratedNetwork.LocalTransition.interrupt, args.tr.abs.second⟩ :
              AbstractViewChangeVote.Transition P2 Nonce) n.second).node =
                n.second := rfl
      have p7 :
          ((AbstractProtocol2ViewChange.codec1 args.codec).dec msg).isSome =
          true := by
        simp [AbstractProtocol2ViewChange.codec1,
          AbstractProtocol2ViewChange.decode1, SumCodec2View.decode1, hd]
      have pE : ∃ msg_1 sigs,
          (msg = msg_1 ∧ EnumeratedNetwork.signMessages args.crypto ps src = sigs) ∧
          ((AbstractProtocol2ViewChange.codec1 args.codec).dec msg_1).isSome =
            true :=
        ⟨msg, _, ⟨rfl, rfl⟩, p7⟩
      simp only [p1, p2, p3, p4, p5, p6, Runtime.Event.message.injEq, pE,
          true_and]
      obtain ⟨pcert1, hpc1⟩ : ∃ pcert1, pcert1 = AbstractView.setCertificateView
          (if asp.extra.send.isSome = true then
            some (abs'.prepare.get!.1, asp.extra.send.get!.1) else abs'.prepare)
          asp.extra.params.view := ⟨_, rfl⟩
      obtain ⟨Cnd, hCnd⟩ : ∃ Cnd : Prop, Cnd = (asp.node.pcert.isNone = true ∧
          ¬ asp.node.vcsent = true ∧ asp.extra.send.isSome = true ∧
          (interpretPrivateCall args.pcall0 args.codec).pcertx
            (if AbstractView.NextCheckCertificateValid
              (interpretPrivateCall args.pcall0 args.codec)
              asp.extra.priv abs'.priv then abs'.priv else asp.extra.priv)
                pcert1.get!.1 =
            some pcert1.get!.2 ∧
          (interpretPrivateCall args.pcall0 args.codec).pcertx
            asp.extra.priv pcert1.get!.1 = some asp.extra.send.get!.1) :=
              ⟨_, rfl⟩
      have hes0 : abs'.earlysend = false := by
        rw [hes]; simp [InterpretNextEarlySend, hb, EnumeratedNetwork.transitionEvent, hd]
      have hnv : ¬ AbstractView.NewViewReceiveTransitionOk args.codec
          (interpretPrivateCall args.pcall0 args.codec) asp id
          (EnumeratedNetwork.transitionEvent args.crypto
              (.local_ id ctx (.message cr src msg ps))) ctx.pp.unseal_
          ctx.checkEarlierPrepareCertificate := by
        simp [AbstractView.NewViewReceiveTransitionOk, EnumeratedNetwork.transitionEvent,
          interpretPrivateCall_nvrecv, interpretEnterNewView, hd]
      have hAV : (AbstractView.nextNodeLocal
            (interpretPrivateCall args.pcall0 args.codec) args.crypto
            args.codec asp
              ⟨.local_ id ctx (.message cr src msg ps), abs'⟩).pcert =
          (if ¬ AbstractView.CommitReceiveTransitionOk args.codec
              (interpretPrivateCall args.pcall0 args.codec) asp id
              (EnumeratedNetwork.transitionEvent args.crypto
                  (.local_ id ctx (.message cr src msg ps)))
              ctx.pp.unseal_ ∧ abs'.prepare.isSome = true ∧
              (AbstractView.nextNodeViewProof
                (interpretPrivateCall args.pcall0 args.codec) args.crypto
                args.codec asp
                  ⟨.local_ id ctx (.message cr src msg ps), abs'⟩).isSome =
                  true ∧ Cnd
            then pcert1 else asp.node.pcert) ∧
          (AbstractView.nextNodeLocal
            (interpretPrivateCall args.pcall0 args.codec) args.crypto
            args.codec asp
              ⟨.local_ id ctx (.message cr src msg ps), abs'⟩).pcommit =
          (if ¬ AbstractView.CommitReceiveTransitionOk args.codec
              (interpretPrivateCall args.pcall0 args.codec) asp id
              (EnumeratedNetwork.transitionEvent args.crypto
                  (.local_ id ctx (.message cr src msg ps)))
              ctx.pp.unseal_ ∧ abs'.prepare.isSome = true ∧
              (AbstractView.nextNodeViewProof
                (interpretPrivateCall args.pcall0 args.codec) args.crypto
                args.codec asp
                  ⟨.local_ id ctx (.message cr src msg ps), abs'⟩).isSome =
                  true ∧ Cnd
            then true else asp.node.pcommit) := by
        by_cases hcrA : AbstractView.CommitReceiveTransitionOk args.codec
            (interpretPrivateCall args.pcall0 args.codec) asp id
            (EnumeratedNetwork.transitionEvent args.crypto
                (.local_ id ctx (.message cr src msg ps))) ctx.pp.unseal_
        · rw [(av_nnl_cr_pcert_node_next_local _ _ _ _ _ _ _ _ hcrA).1,
            (av_nnl_cr_pcert_node_next_local _ _ _ _ _ _ _ _ hcrA).2]
          simp [hcrA]
        · by_cases hP : abs'.prepare.isSome = true
          · obtain ⟨hA1, hA2⟩ :=
              av_nnl_prep_node_next_local _ _ _ _ _ _ _ _ _ _ _ hcrA hP hnv
              pcert1 hpc1 Cnd hCnd
            rw [hA1, hA2]
            simp only [hcrA, hP, not_false_eq_true, true_and]
          · obtain ⟨hA1, hA2⟩ := av_nnl_msg_node_next_local
              (interpretPrivateCall args.pcall0 args.codec)
              args.crypto args.codec asp id ctx cr src msg ps abs' _ rfl hcrA
                (fun h => hP h.1)
            rw [hA1, hA2]
            simp [hP, AbstractView.NodeEarlySendOk, hes0]
      have hqok : AbstractProtocol2ViewChange.QueryOk
          ((AbstractEphemeralBroadcast.spec (Private := P1) (Message := M1)
              (Nonce := Nonce)).Qyp args.crypto
              (AbstractProtocol2ViewChange.codec1 args.codec) args.pcall0.first)
          ((AbstractViewChangeVote.spec (Private := P2) (Message := M2)
              (Nonce := Nonce)).Qyp args.crypto
              (AbstractProtocol2ViewChange.codec2 args.codec)
              args.pcall0.second) args.st id
          (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q := by
        have := h3.2
        rw [hb] at this
        rw [hb]
        exact this q hq
      have hcorr := commit_receive_transition_correspondence args.pcall0
        args.crypto args.codec args.cparams args.st id
          (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q ctx.pp.unseal_
        h1 h2 hqok
      simp only [e_node, hb, EnumeratedNetwork.transitionEvent] at hcorr
      rw [hasp] at hcorr
      have hPC :=
          prep_cond_node_next_local args id ctx cr src msg ps b hb hd h2 n hn
      have hpw : abs'.prepare.isSome = true ↔
          InterpretNextPrepareCertificateCond
          (applyCodec args.pcall0 args.codec) args.crypto args.codec
            args.st args.tr := by
        rw [hprep]
        simp only [interpretNextPrepareCertificate]
        by_cases hc : InterpretNextPrepareCertificateCond
            (applyCodec args.pcall0 args.codec)
            args.crypto args.codec args.st args.tr
        · have hp := (hPC.mp hc).2.1
          simp [hc]
        · simp [hc]
      have hCXiff : args.st.extra.first.send.isSome = true →
          args.tr.abs.first.prepare.isSome = true →
          (NextPrepareCertificateOk (applyCodec args.pcall0 args.codec)
              args.st args.tr ↔
          (applyCodec args.pcall0 args.codec).first.certx
            args.st.extra.first.priv
            { args.tr.abs.first.prepare.get! with view :=
                                                     args.st.extra.first.params.view } =
            some args.st.extra.first.send.get!.1) := by
        intro hS hP
        simp only [NextPrepareCertificateOk, hP, true_implies]
        simp only [hS, true_implies]
      rw [g_node] at hAV
      rw [hAV.1, hAV.2]
      refine pc_broadcast_core_node_next_local n _ _ _ _ _ _ _ Cnd _ _ pcert1
          hcorr ?_ ?_ ?_ ?_ (fun h => by
            have hc := nodesInvar_cvote _ hNI id h2
            rw [e_node] at hc
            exact AbstractEphemeralBroadcast.cvoteIsFlagAt_none hc.2 hc.1 h)
      · intro hP'
        obtain ⟨hS, hP, hsn, hok, hcr⟩ := hPC.mp (hpw.mp hP')
        exact ⟨hS, hP, hsn, by simpa using (hCXiff hS hP).mp hok, hcr⟩
      · rintro ⟨hS, hP, hsn, hcx, hcr⟩
        exact hpw.mpr (hPC.mpr ⟨hS, hP, hsn,
          (hCXiff hS hP).mpr (by simpa using hcx), hcr⟩)
      · intro hsn hpn hP'
        obtain ⟨hS, hP, -, hok, -⟩ := hPC.mp (hpw.mp hP')
        have hcx := (hCXiff hS hP).mp hok
        have hpv : abs'.prepare = some (args.tr.abs.first.prepare.get!,
                args.st.extra.first.send.get!.1) := by
          rw [hprep]; simp
              only [interpretNextPrepareCertificate, hpw.mp hP', ↓reduceIte]
        have a_send :
            asp.extra.send = args.st.extra.first.send := by rw [g_extra]; rfl
        have a_view :
            asp.extra.params.view = args.st.extra.first.params.view := by
          rw [g_extra]; rfl
        have a_priv : asp.extra.priv.extra.first.priv =
            args.st.extra.first.priv := by rw [g_extra]; rfl
        obtain ⟨pp, hpp⟩ := Option.isSome_iff_exists.mp hP
        have hval : pcert1 = some ({ args.tr.abs.first.prepare.get! with
            view := args.st.extra.first.params.view },
            args.st.extra.first.send.get!.1) := by
          rw [hpc1, a_send, a_view]
          simp [hS, AbstractView.setCertificateView, hpv]
        refine ⟨?_, by simpa using hval⟩
        rw [hCnd, hval, g_node]
        have hpx :
            ∀ pr c, (interpretPrivateCall args.pcall0 args.codec).pcertx pr c =
            (applyCodec args.pcall0 args.codec).first.certx pr.extra.first.priv
              c := fun _ _ => rfl
        have hsn' : n.second.send = none := by simpa using hsn
        have hpn' : n.first.pcert = none := by simpa using hpn
        simp only [Option.get!_some, hpx, a_priv, a_send]
        refine ⟨by simp [interpretNodeHelper, hsn', hpn'], by simp
                                                               [interpretNodeHelper, hsn'], hS,
          ?_, ?_⟩
        · by_cases hN : AbstractView.NextCheckCertificateValid
              (interpretPrivateCall args.pcall0 args.codec)
                asp.extra.priv abs'.priv
          · simp only [hN, ↓reduceIte]
            have := hN.1
                { args.tr.abs.first.prepare.get! with view :=
                                                         args.st.extra.first.params.view }
            simp only [AbstractView.CheckPrepareCertificateMonotonicAt, hpx,
                a_priv] at this
            rw [← this (by rw [hcx]; rfl)]
            exact hcx
          · simp only [hN, ↓reduceIte, a_priv]
            exact hcx
        · exact hcx
      · intro h
        rw [hCnd]
        rintro ⟨h1', h2', -⟩
        rcases h with h | h
        · rw [g_node] at h2'; simp [interpretNodeHelper, h] at h2'
        · rw [g_node] at h1' h2'
          simp only [interpretNodeHelper] at h1' h2'
          have hs : n.second.send = none := by simpa using h2'
          simp [hs] at h1'
          simp [h1'] at h

end ViewRestriction
