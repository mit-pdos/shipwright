import Lib4.OptionalBroadcast.Simplify
import Framework.Std.Lemmas

open Runtime (NodeID Time Event)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical
open AbstractProtocol2OptionalBroadcast
  (nodes1_getElem! nodes1_length nodes2_getElem! nodes2_length
      nodes1_set nodes2_set)

namespace OptionalBroadcastRestriction

theorem next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : NodeID) (ctx : OptionalBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) :
    next args =
      { args.st with extra := nextExtra args (nextNodes args), nodes :=
                      nextNodes args } := by
  simp only [next, hb]
  simp

theorem nextNodes_skip {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h : ∀ dest ctx l q, args.tr.base = .local_ dest ctx l → args.qy = some q →
      ¬ (dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)) :
    nextNodes args = args.st.nodes ∧ ∀ nodes', nextExtra args nodes' =
      args.st.extra := by
  rcases hb : args.tr.base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · simp [nextNodes, nextExtra, hb]
  · rcases hq : args.qy with _ | q
    · simp [nextNodes, nextExtra, hb, hq]
    · have := h dest ctx l q hb hq
      refine ⟨?_, fun _ => ?_⟩ <;>
          simp only [nextNodes, nextExtra, hb, hq, this, ↓reduceIte]

theorem nextNodes_eq {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    ∃ x, nextNodes args = args.st.nodes ∨
      (∃ dest ctx l, args.tr.base = .local_ dest ctx l ∧
        dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true ∧
          nextNodes args = args.st.nodes.set dest (some x)) := by
  rcases hb : args.tr.base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact ⟨default, Or.inl (by simp [nextNodes, hb])⟩
  · rcases hq : args.qy with _ | q
    · exact ⟨default, Or.inl (by simp [nextNodes, hb, hq])⟩
    · by_cases hv : dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      · simp only [nextNodes, hb, hq, hv, and_self, ↓reduceIte]
        exact ⟨_, Or.inr ⟨dest, ctx, l, rfl, hv.1, hv.2, rfl⟩⟩
      · exact
            ⟨default, Or.inl (by simp only [nextNodes, hb, hq, hv, ↓reduceIte])⟩

theorem next_nodes {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    (next args).nodes = args.st.nodes ∨ (next args).nodes = nextNodes args := by
  rcases hb : args.tr.base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · left
    cases g <;> simp only [next, hb] <;> split_ifs <;> rfl
  · right; rw [next_local args dest ctx l hb]

theorem next_nodes_length {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    (next args).nodes.length = args.st.nodes.length := by
  rcases next_nodes args with h | h <;> rw [h]
  obtain ⟨x, h | ⟨dest, ctx, l, -, -, -, h⟩⟩ := nextNodes_eq args <;> rw [h]
  simp

theorem next_nodes_isSome {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (i : Nat) : (next args).nodes[i]!.isSome = args.st.nodes[i]!.isSome := by
  rcases next_nodes args with h | h <;> rw [h]
  obtain ⟨x, h | ⟨dest, ctx, l, -, hd, hs, h⟩⟩ := nextNodes_eq args <;> rw [h]
  rw [List.getElem!_set_option]
  split
  · rename_i h; obtain ⟨rfl, -⟩ := h; rw [hs]; rfl
  · rfl

theorem next_seqHonest {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    AbstractClient.seqHonest (next args).nodes =
      AbstractClient.seqHonest args.st.nodes := by
  apply List.ext_getElem
  · simp [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes, next_nodes_length]
  · intro i h1 h2
    have h := next_nodes_isSome args i
    simp only [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes, List.length_map]
        at h1 h2
    rw [getElem!_pos _ i h1, getElem!_pos _ i h2] at h
    simp [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes, h]

theorem client_nextNodeLocal_sendresp {Private Message Nonce : Type}
    (pcall : AbstractClient.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractClient.StateProxy Private)
    (tr : AbstractClient.Transition Private Nonce)
    (node : AbstractClient.Node) : (node.sendresp.isSome = true →
      (AbstractClient.nextNodeLocal pcall crypto codec st tr node).sendresp =
        node.sendresp) ∧ ((AbstractClient.nextNodeLocal pcall crypto codec st tr
      node).sendresp.isSome = true ∨
      (AbstractClient.nextNodeLocal pcall crypto codec st tr node).sendresp =
        node.sendresp) := by
  unfold AbstractClient.nextNodeLocal
  split
  next dest ctx l hb =>
    by_cases h1 : AbstractClient.RequestReceiveOk codec pcall st dest
      (EnumeratedNetwork.transitionEvent crypto tr.base) node
    · simp only [h1, ↓reduceIte]
      split <;> simp
    · simp only [h1, ↓reduceIte]
      by_cases h2 : AbstractClient.ResponseSendOk st tr node
      · simp only [h2, ↓reduceIte]
        have hn : node.sendresp.isNone = true := by
          unfold AbstractClient.ResponseSendOk at h2
          rw [hb] at h2
          cases l <;> simp_all
        split <;> simp_all
      · simp [h2]
  · simp
theorem nodeResponseValues_getElem! (nodes : List (Option Node)) (i : Nat) :
    (nodeResponseValues nodes)[i]! = (nodes[i]!).bind (·.second.sendresp) := by
  by_cases h : i < nodes.length
  · rw [getElem!_pos _ i (by simpa [nodeResponseValues] using h),
        getElem!_pos nodes i h]
    simp only [nodeResponseValues, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    cases nodes[i] <;> simp
  · rw [getElem!_neg _ i (by simpa [nodeResponseValues] using h),
        getElem!_neg nodes i h]
    rfl

theorem seqHonest_getElem! {T : Type} (nodes : List (Option T)) (i : Nat) :
    (AbstractClient.seqHonest nodes)[i]! = (nodes[i]!).isSome := by
  by_cases h : i < nodes.length
  · rw [getElem!_pos _ i
        (by simpa [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes] using h),
        getElem!_pos nodes i h]
    simp [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes]
  · rw [getElem!_neg _ i
        (by simpa [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes] using h),
        getElem!_neg nodes i h]
    rfl

theorem seqMatch_getElem! {V : Type} [Inhabited V] (vals : List V)
    (v : V) (i : Nat) : (SpecLibrary.seqMatch vals v)[i]! =
      (decide (i < vals.length) && decide (vals[i]! = v)) := by
  by_cases h : i < vals.length
  · rw [getElem!_pos _ i (by simpa [SpecLibrary.seqMatch] using h)]
    simp [SpecLibrary.seqMatch, h]
  · rw [getElem!_neg _ i (by simpa [SpecLibrary.seqMatch] using h)]
    simp [h]

theorem remainingResponsePartition_length {P1 P2 : Type}
    (extra : ExtraState P1 P2) (nodes : List (Option Node)) :
    (remainingResponsePartition extra nodes).length = nodes.length := by
  simp [remainingResponsePartition, Partition.and_eq, AbstractClient.seqHonest,
    EnumeratedNetwork.honestNodes, SpecLibrary.seqMatch, nodeResponseValues]

theorem remainingResponsePartition_getElem! {P1 P2 : Type}
    (extra : ExtraState P1 P2) (nodes : List (Option Node)) (i : Nat) :
    (remainingResponsePartition extra nodes)[i]! = true ↔
      i < nodes.length ∧ ∃ n, nodes[i]! = some n ∧
        n.second.sendresp = none := by
  have hl : (AbstractClient.seqHonest nodes).length =
      (SpecLibrary.seqMatch (nodeResponseValues nodes) none).length := by
    simp [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes, SpecLibrary.seqMatch,
        nodeResponseValues]
  by_cases h : i < nodes.length
  · have h' : i < (remainingResponsePartition extra nodes).length := by
      rw [remainingResponsePartition_length]; exact h
    rw [getElem!_pos _ i h']
    simp only [remainingResponsePartition, Partition.and_eq hl,
      List.getElem_zipWith, Bool.and_eq_true]
    have e1 := seqHonest_getElem! nodes i
    have e2 := seqMatch_getElem! (nodeResponseValues nodes) none i
    have hl1 : i < (AbstractClient.seqHonest nodes).length := by
      simpa [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes] using h
    have hl2 :
        i < (SpecLibrary.seqMatch (nodeResponseValues nodes) none).length := by
      simpa [SpecLibrary.seqMatch, nodeResponseValues] using h
    rw [getElem!_pos _ i hl1] at e1
    rw [getElem!_pos _ i hl2] at e2
    rw [e1, e2, nodeResponseValues_getElem!]
    have hl3 : i < (nodeResponseValues nodes).length := by
      rw [nodeResponseValues_spec]; exact h
    simp only [hl3, h, decide_true, Bool.true_and, decide_eq_true_eq, true_and]
    cases nodes[i]! <;> simp
  · rw [getElem!_neg _ i (by rw [remainingResponsePartition_length]; exact h)]
    simp [h]

theorem next_sendresp {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (i : Nat) (n' : Node)
    (h : (OptionalBroadcastRestriction.next args).nodes[i]! = some n') :
    ∃ n, args.st.nodes[i]! = some n ∧
      (n.second.sendresp.isSome = true → n'.second.sendresp =
          n.second.sendresp) ∧
      (n'.second.sendresp.isSome = true ∨ n'.second.sendresp =
          n.second.sendresp) := by
  rcases next_nodes args with e | e
  · rw [e] at h; exact ⟨n', h, fun _ => rfl, Or.inr rfl⟩
  rw [e] at h
  rcases hb : args.tr.base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · simp only [nextNodes, hb] at h; exact ⟨n', h, fun _ => rfl, Or.inr rfl⟩
  rcases hq : args.qy with _ | q
  · simp only [nextNodes, hb, hq] at h; exact ⟨n', h, fun _ => rfl, Or.inr rfl⟩
  by_cases hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · simp only [nextNodes, hb, hq, hv, and_self, ↓reduceIte,
        List.getElem!_set_option] at h
    split at h
    next hi =>
      obtain ⟨rfl, -⟩ := hi
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
      refine ⟨n, hn, ?_⟩
      cases h
      simp only [hn, Option.get!_some]
      exact client_nextNodeLocal_sendresp _ _ _ _ _ _
    · exact ⟨n', h, fun _ => rfl, Or.inr rfl⟩
  · simp only [nextNodes, hb, hq, hv, ↓reduceIte] at h
    exact ⟨n', h, fun _ => rfl, Or.inr rfl⟩

theorem queryValidity_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h2 : QueryValidity args) (dest : NodeID)
    (ctx : OptionalBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    ∃ q, args.qy = some q ∧ AbstractMultiview.QueryValidHelper
          (args.pcall0.first (AbstractProtocol2OptionalBroadcast.codec1
          args.codec)) args.crypto
            (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
        (AbstractProtocol2OptionalBroadcast.state1 args.st) dest
        (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q.first ∧
      AbstractClient.QueryValidHelper (applyCodec args.pcall0 args.codec).second
        args.crypto (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
        (proxy2 (applyCodec args.pcall0 args.codec) args.crypto args.st) dest
        (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q.second
          args.st.nodes[dest]!.get!.second := by
  obtain ⟨hq1, hq2⟩ := h2
  have hs : args.qy.isSome = true := hq1.mp (by rw [hb]; exact hv)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨q, hq, ?_⟩
  have hpm := proxies_match args (by rw [hb]; trivial) (by rw [hb]; exact hv.1)
    (by rw [hb]; exact hv.2) hs ⟨hq1, hq2⟩
  simp only [hq, hb, applyCodec] at hpm
  simp only [QueryValidityHelper, AbstractProtocol2OptionalBroadcast.QueryOk,
    hq, hb,
    AbstractClient.spec, AbstractClient.queryValid_old, AbstractMultiview.spec,
    AbstractMultiview.QueryValid] at hq2
  obtain ⟨hm, hc⟩ := hq2
  refine ⟨by rw [hb]; exact hm, ?_⟩
  have hv2 :
      dest < (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes.length ∧
      (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes[dest]!.isSome =
        true := by
    simp only [AbstractProtocol2OptionalBroadcast.state2,
      nodes2_getElem!, nodes2_length, Option.isSome_map]; exact hv
  simp only [hv2, and_self, ↓reduceIte] at hc
  have hn2 :
      (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes[dest]!.get! =
      args.st.nodes[dest]!.get!.second := by
    simp only [AbstractProtocol2OptionalBroadcast.state2, nodes2_getElem!]
    cases e : args.st.nodes[dest]! with
    | none => simp [e] at hv
    | some n => rfl
  rw [hn2, ← hpm.2] at hc
  rw [hb]; simpa only [applyCodec] using hc

macro "obc_triv0" : tactic =>
  `(tactic| first | (intro h; exact ⟨False.elim, fun _ => h⟩)
                     | (simp; done) | (right; simp_all; omega))

macro "obc_triv" : tactic =>
  `(tactic| first
      | trivial | rfl | (intros; rfl) | (intros; trivial) | (left; rfl) | obc_triv0)

theorem mv_nextSend_some {Private Nonce : Type}
    (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce)
    (h : st.extra.send.isSome = true) :
    AbstractMultiview.nextSend st tr = st.extra.send := by
  simp [AbstractMultiview.nextSend, h]

theorem mv_nextExtra_send {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce)
    (h : st.extra.send.isSome = true) :
    (AbstractMultiview.nextExtra pcall crypto codec st tr).send =
      st.extra.send := by
  unfold AbstractMultiview.nextExtra
  split
  · rfl
  · simp only [mv_nextSend_some st tr h, ite_self]

theorem mv_nextExtra_params {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce) :
    (AbstractMultiview.nextExtra pcall crypto codec st tr).params =
      st.extra.params := by
  unfold AbstractMultiview.nextExtra
  split <;> rfl

theorem mv_nextExtra_ctx {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce) (dest : Nat)
    (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l) :
    st.extra.committable.isSome = true →
      (AbstractMultiview.nextExtra pcall crypto codec st tr).committable =
        st.extra.committable := by
  unfold AbstractMultiview.nextExtra
  simp only [hb]
  intro hs
  simp [hs]

theorem client_nextExtra_mono {Private Message Nonce : Type}
    (pcall : AbstractClient.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractClient.StateProxy Private)
    (tr : AbstractClient.Transition Private Nonce)
    (xz' : AbstractClient.Summary) :
    let e' := AbstractClient.nextExtra pcall crypto codec st tr xz'
    (st.extra.send.isSome = true → e'.send = st.extra.send) ∧
    (e'.send = none → st.extra.send = none) ∧
    (st.extra.recv.isSome = true → e'.recv = st.extra.recv) ∧
    e'.params = st.extra.params ∧
    (∀ p, (pcall.unseal_ st.extra.priv p).isSome = true →
      pcall.unseal_ e'.priv p = pcall.unseal_ st.extra.priv p) := by
  intro e'
  have hrs : ∀ (dest : Nat) (ctx : ClientAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce),
      tr.base = .local_ dest ctx l → AbstractClient.RequestSendOk st tr →
        st.extra.send = none := by
    intro dest ctx l hb h
    unfold AbstractClient.RequestSendOk at h
    rw [hb] at h
    cases l <;> simp_all
  rcases hb : tr.base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · simp only [e', AbstractClient.nextExtra, hb]
    simp
  · simp only [e', AbstractClient.nextExtra, hb]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · intro hs
      have : ¬ AbstractClient.RequestSendOk st tr := fun h => by
        simp [hrs dest ctx l hb h] at hs
      simp [this]
    · intro h
      by_cases hn : AbstractClient.RequestSendOk st tr
      · exact hrs dest ctx l hb hn
      · simpa [hn] using h
    · intro hs
      have : ¬ st.extra.recv = none := by simp [Option.isSome_iff_ne_none.mp hs]
      simp [this]
    · intro p hp
      split
      next hm => exact (hm p hp).symm
      · rfl

theorem mv_nextNodeLocal_facts {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce) (dest : Nat)
    (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l) :
    let n' := AbstractMultiview.nextNodeLocal pcall crypto codec st tr
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    n'.vproof = AbstractMultiview.nextNodeViewProof pcall crypto codec st tr ∧
    n'.start = (if st.node.vproof.isNone = true ∧ n'.vproof.isSome = true then st.node.time
      else st.node.start) ∧
    (n'.time = st.node.time ∨ (st.node.time ≤ n'.time ∧ n'.time ≤ st.time)) ∧
    (st.node.ccert.isSome = true → n'.ccert = st.node.ccert) ∧
    (st.node.ccert = none →
      (AbstractMultiview.CommitReceiveTransitionOk codec pcall st dest
        evt ctx.unseal_ →
        ∃ msg sigs, evt = .message msg sigs ∧ n'.ccert =
            some (pcall.commit ctx.unseal_ st.extra.priv dest msg sigs).get!) ∧
      (¬ AbstractMultiview.CommitReceiveTransitionOk codec pcall st dest
        evt ctx.unseal_ → n'.ccert = none)) := by
  intro n' evt
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  cases l with
  | timeout t =>
    have hvp : AbstractMultiview.nextNodeViewProof pcall crypto codec st
        ⟨.local_ dest ctx (.timeout t), abs⟩ = st.node.vproof := by
      simp [AbstractMultiview.nextNodeViewProof]
    simp only [n', evt, AbstractMultiview.nextNodeLocal,
      EnumeratedNetwork.transitionEvent,
      AbstractMultiview.CommitReceiveTransitionOk, false_and, ↓reduceIte, hvp,
      AbstractMultiview.TimeoutOk]
    have hst : (if st.node.vproof.isNone = true ∧ st.node.vproof.isSome = true then st.node.time
        else st.node.start) = st.node.start := by
      rw [ite_eq_right_iff.mpr]; rintro ⟨h2a, h2b⟩; cases e :
          st.node.vproof <;> simp_all
    by_cases h1 : st.node.time < t ∧ t ≤ st.time
    · simp only [h1, and_self, ↓reduceIte, hst]
      refine ⟨?_, ?_, Or.inr ⟨Nat.le_of_lt h1.1, trivial⟩, ?_, ?_⟩
      all_goals obc_triv
    · simp only [h1, ↓reduceIte, hst]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      all_goals obc_triv
  | interrupt =>
    simp only [n', evt, AbstractMultiview.nextNodeLocal,
      EnumeratedNetwork.transitionEvent,
      AbstractMultiview.CommitReceiveTransitionOk, false_and, ↓reduceIte,
      AbstractMultiview.TimeoutOk, true_and]
    and_intros
    all_goals obc_triv
  | message c src msg ps =>
    simp only [n', evt, EnumeratedNetwork.transitionEvent] at *
    by_cases hcr :
      AbstractMultiview.CommitReceiveTransitionOk codec pcall st dest
      (.message msg (EnumeratedNetwork.signMessages crypto ps src)) ctx.unseal_
    · by_cases hn : st.node.ccert = none
      · simp only [AbstractMultiview.nextNodeLocal,
          EnumeratedNetwork.transitionEvent, hcr, hn,
          Option.isNone_none, and_self, ↓reduceIte, true_and]
        and_intros
        all_goals obc_triv
      · have hn' : st.node.ccert.isNone =
            false := by cases e : st.node.ccert <;> simp_all
        simp only [AbstractMultiview.nextNodeLocal, EnumeratedNetwork.transitionEvent,
          hn', and_false, Bool.false_eq_true, ↓reduceIte, true_and,
            AbstractMultiview.TimeoutOk]
        and_intros
        all_goals obc_triv
    · simp only [AbstractMultiview.nextNodeLocal, EnumeratedNetwork.transitionEvent,
        hcr, false_and,
        ↓reduceIte, true_and, AbstractMultiview.TimeoutOk]
      and_intros
      all_goals obc_triv

theorem mv_nextNodeViewProof_facts {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce) (dest : Nat)
    (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l) :
    let vp := AbstractMultiview.nextNodeViewProof pcall crypto codec st tr
    (st.node.vproof.isSome = true → vp = st.node.vproof) ∧
    (st.node.vproof.isNone = true → vp.isSome = true →
      (AbstractMultiview.InterruptWakeTransitionOk st tr ∧
        ∃ val pay, ctx.interrupt () = .send val pay ∧ vp = some pay) ∨
      (tr.abs.vproof.isSome = true ∧
        (ctx.unseal_ tr.abs.vproof.get! ()).isSome = true ∧
        (ctx.unseal_ tr.abs.vproof.get! ()).get!.isSome = true ∧
          vp = tr.abs.vproof)) := by
  intro vp
  refine
      ⟨fun h => by simp [vp, AbstractMultiview.nextNodeViewProof, h],
                    fun hn hs => ?_⟩
  have hn' : ¬ st.node.vproof.isSome = true := by simpa using hn
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  simp only [vp, AbstractMultiview.nextNodeViewProof, hn', Bool.false_eq_true,
      ↓reduceIte] at hs ⊢
  have ht : ∀ t, l ≠ .timeout t := by rintro t rfl; simp_all
  have hm : (match l with | .timeout _ => true | _ => false) = false := by
    cases l with
    | timeout t => exact absurd rfl (ht t)
    | _ => rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
  by_cases hw :
      AbstractMultiview.InterruptWakeTransitionOk st ⟨.local_ dest ctx l, abs⟩
  · simp only [hw, ↓reduceIte] at hs ⊢
    left
    refine ⟨trivial, ?_⟩
    cases e : ctx.interrupt () with
    | send val pay => exact ⟨val, pay, rfl, rfl⟩
    | noop => simp [e] at hs; simp_all
  · simp only [hw, ↓reduceIte] at hs ⊢
    right
    split_ifs at hs ⊢ with h3
    · exact ⟨h3.1, h3.2.1, h3.2.2, rfl⟩
    · simp_all

theorem base1_local {M1 M2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (dest : Nat)
    (ctx : OptionalBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (ctx0 : Context)
    (q : Query) : ∃ l1, base1 crypto codec (.local_ dest ctx l) ctx0 (some q) =
        .local_ dest (OptionalBroadcastImplementation.viewContext q ctx) l1 ∧
      (EnumeratedNetwork.transitionEvent crypto
          (.local_ dest (OptionalBroadcastImplementation.viewContext q
          ctx) l1 : EnumeratedNetwork.Transition MultiviewAPI.Context Nonce) =
          EnumeratedNetwork.transitionEvent crypto
            (.local_ dest ctx l : EnumeratedNetwork.Transition
            OptionalBroadcastAPI.Context Nonce) ∨
        ((l1 = .interrupt) ∧ ∀ msg sigs, EnumeratedNetwork.transitionEvent crypto
          (.local_ dest ctx l :
          EnumeratedNetwork.Transition OptionalBroadcastAPI.Context Nonce) =
            .message msg sigs →
            (AbstractProtocol2OptionalBroadcast.codec1 codec).dec msg = none)) ∧
      ((∃ t, l = .timeout t) → l1 = l) ∧
        (l = .interrupt → l1 = .interrupt) := by
  cases l with
  | interrupt => exact ⟨.interrupt, rfl, Or.inl rfl, by simp, fun _ => rfl⟩
  | timeout t => exact ⟨.timeout t, rfl, Or.inl rfl, fun _ => rfl, by simp⟩
  | message c src msg ps =>
    cases e : codec.dec msg with
    | none =>
      refine ⟨.interrupt, by simp [base1,
                              AbstractProtocol2OptionalBroadcast.lockstep1, e,
        OptionalBroadcastImplementation.context],
                              Or.inr ⟨rfl, ?_⟩, by simp, by simp⟩
      intro m s h
      simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at h
      simp [← h.1, AbstractProtocol2OptionalBroadcast.codec1,
        AbstractProtocol2OptionalBroadcast.decode1, SumCodec2Example.decode1, e]
    | some u =>
      cases u with
      | first v =>
        exact ⟨.message c src msg ps, by simp [base1,
                                          AbstractProtocol2OptionalBroadcast.lockstep1,
          e, OptionalBroadcastImplementation.context],
                                          Or.inl rfl, by simp, by simp⟩
      | second v =>
        refine ⟨.interrupt, by simp [base1,
                                AbstractProtocol2OptionalBroadcast.lockstep1, e,
          OptionalBroadcastImplementation.context],
                                Or.inr ⟨rfl, ?_⟩, by simp, by simp⟩
        intro m s h
        simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at h
        simp [← h.1, AbstractProtocol2OptionalBroadcast.codec1,
          AbstractProtocol2OptionalBroadcast.decode1,
            SumCodec2Example.decode1, e]

theorem base2_local {M1 M2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (dest : Nat)
    (ctx : OptionalBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (ctx0 : Context)
    (q : Query) : ∃ l1, base2 crypto codec (.local_ dest ctx l) ctx0 (some q) =
        .local_ dest (OptionalBroadcastImplementation.clientContext
            (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx) l1 ∧
      (EnumeratedNetwork.transitionEvent crypto
          (.local_ dest (OptionalBroadcastImplementation.clientContext
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx) l1 :
            EnumeratedNetwork.Transition ClientAPI.Context Nonce) =
          EnumeratedNetwork.transitionEvent crypto
            (.local_ dest ctx l : EnumeratedNetwork.Transition
            OptionalBroadcastAPI.Context Nonce) ∨
        ((l1 = .interrupt) ∧ ∀ msg sigs, EnumeratedNetwork.transitionEvent crypto
          (.local_ dest ctx l :
          EnumeratedNetwork.Transition OptionalBroadcastAPI.Context Nonce) =
            .message msg sigs →
            (AbstractProtocol2OptionalBroadcast.codec2 codec).dec msg = none)) ∧
      ((∃ t, l = .timeout t) → l1 = l) ∧
        (l = .interrupt → l1 = .interrupt) := by
  cases l with
  | interrupt => exact ⟨.interrupt, rfl, Or.inl rfl, by simp, fun _ => rfl⟩
  | timeout t => exact ⟨.timeout t, rfl, Or.inl rfl, fun _ => rfl, by simp⟩
  | message c src msg ps =>
    cases e : codec.dec msg with
    | none =>
      refine ⟨.interrupt, by simp [base2,
                              AbstractProtocol2OptionalBroadcast.lockstep2, e,
        OptionalBroadcastImplementation.context],
                              Or.inr ⟨rfl, ?_⟩, by simp, by simp⟩
      intro m s h
      simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at h
      simp [← h.1, AbstractProtocol2OptionalBroadcast.codec2,
        AbstractProtocol2OptionalBroadcast.decode2, SumCodec2Example.decode2, e]
    | some u =>
      cases u with
      | second v =>
        exact ⟨.message c src msg ps, by simp [base2,
                                          AbstractProtocol2OptionalBroadcast.lockstep2,
          e, OptionalBroadcastImplementation.context],
                                          Or.inl rfl, by simp, by simp⟩
      | first v =>
        refine ⟨.interrupt, by simp [base2,
                                AbstractProtocol2OptionalBroadcast.lockstep2, e,
          OptionalBroadcastImplementation.context],
                                Or.inr ⟨rfl, ?_⟩, by simp, by simp⟩
        intro m s h
        simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at h
        simp [← h.1, AbstractProtocol2OptionalBroadcast.codec2,
          AbstractProtocol2OptionalBroadcast.decode2,
            SumCodec2Example.decode2, e]

theorem client_nextNodeLocal_facts {Private Message Nonce : Type}
    (pcall : AbstractClient.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractClient.StateProxy Private)
    (tr : AbstractClient.Transition Private Nonce) (dest : Nat)
    (ctx : ClientAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l)
    (node : AbstractClient.Node) :
    let n' := AbstractClient.nextNodeLocal pcall crypto codec st tr node
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    (AbstractClient.RequestReceiveOk codec pcall st dest evt node →
      ∃ msg sigs, evt = .message msg sigs ∧ n' =
          { node with recvreq := pcall.request st.extra.priv dest msg sigs }) ∧
    (¬ AbstractClient.RequestReceiveOk codec pcall st dest evt node →
      AbstractClient.ResponseSendOk st tr node →
        ∃ oval, ctx.interrupt () = .sendResponse oval ∧
          n' = { node with sendresp := some oval }) ∧
    (¬ AbstractClient.RequestReceiveOk codec pcall st dest evt node →
      ¬ AbstractClient.ResponseSendOk st tr node → n' = node) := by
  intro n' evt
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have hm : ∃ msg sigs, evt = .message msg sigs := by
      cases e : evt with
      | message m sg => exact ⟨m, sg, rfl⟩
      | _ => simp [AbstractClient.RequestReceiveOk, e] at h
    obtain ⟨msg, sigs, hm⟩ := hm
    refine ⟨msg, sigs, hm, ?_⟩
    simp only [n', AbstractClient.nextNodeLocal]
    simp only [evt] at hm h
    rw [hm] at h
    simp only [hm, h, ↓reduceIte]
  · have hi : ∃ oval, ctx.interrupt () = .sendResponse oval := by
      cases l <;> simp only [AbstractClient.ResponseSendOk] at h2
      cases e : ctx.interrupt () <;> simp_all
    obtain ⟨oval, hi⟩ := hi
    refine ⟨oval, hi, ?_⟩
    simp only [evt] at h1
    simp only [n', AbstractClient.nextNodeLocal, h1, h2, ↓reduceIte, hi]
  · simp only [evt] at h1
    simp only [n', AbstractClient.nextNodeLocal, h1, h2, ↓reduceIte]

theorem nodeInvarAt_frame {M1 M2 P1 P2 : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (st st' : State P1 P2) (id : Nat) (hi : NodeInvarAt pcall0 codec st id)
    (hlen : st'.nodes.length = st.nodes.length)
    (hsome : ∀ i : Nat, st'.nodes[i]!.isSome = st.nodes[i]!.isSome)
    (hnode : st'.nodes[id]! = st.nodes[id]!) (htime : st.time ≤ st'.time)
    (hparams : st'.extra.second.params = st.extra.second.params)
    (hsend1 : st'.extra.second.send.isNone = true →
        st.extra.second.send.isNone = true)
    (hsend2 : st.extra.second.send.isSome = true → st'.extra.second.send =
        st.extra.second.send) (hpriv : ∀ p,
      ((applyCodec pcall0 codec).second.unseal_ st.extra.second.priv p).isSome =
      true → (applyCodec pcall0 codec).second.unseal_ st'.extra.second.priv p =
        (applyCodec pcall0 codec).second.unseal_ st.extra.second.priv p)
    (hcvv : st.extra.first.committable.isSome = true →
      st'.extra.first.committable = st.extra.first.committable ∧
      committableViewValue st'.extra = committableViewValue st.extra) :
    NodeInvarAt pcall0 codec st' id := by
  intro ⟨hid, hs⟩
  rw [hlen] at hid
  rw [hsome] at hs
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hi ⟨hid, hs⟩
  have hc : (st'.extra.second.params.client < st'.nodes.length ∧
      st'.nodes[st'.extra.second.params.client]!.isSome = true) ↔
      (st.extra.second.params.client < st.nodes.length ∧
      st.nodes[st.extra.second.params.client]!.isSome = true) := by
    rw [hparams, hlen, hsome]
  simp only [hnode]
  refine
    ⟨i1, Nat.le_trans i2 htime, i3, i4, fun h => i5 ⟨hc.mp h.1, hsend1 h.2⟩, i6,
    i7, fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b⟩ := i8 h
    obtain ⟨c, d⟩ := hcvv a
    exact ⟨by rw [c]; exact a, by rw [d]; exact b⟩
  · obtain ⟨a, b⟩ := i9 h
    refine ⟨by rw [hpriv _ a]; exact a, fun hk => ?_⟩
    obtain ⟨c, d⟩ := b (hc.mp hk)
    refine ⟨by rw [hsend2 c]; exact c, ?_⟩
    rw [hpriv _ a, hsend2 c]; exact d

theorem next_extra_frame {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args) :
    let st := args.st
    let st' := next args
    st.time ≤ st'.time ∧
    st'.extra.second.params = st.extra.second.params ∧
    st'.extra.first.params = st.extra.first.params ∧
    (st'.extra.second.send.isNone = true → st.extra.second.send.isNone = true) ∧
    (st.extra.second.send.isSome = true → st'.extra.second.send =
        st.extra.second.send) ∧
    (st.extra.second.recv.isSome = true → st'.extra.second.recv =
        st.extra.second.recv) ∧
    (∀ p,
      ((applyCodec args.pcall0 args.codec).second.unseal_ st.extra.second.priv
      p).isSome = true → (applyCodec args.pcall0 args.codec).second.unseal_
        st'.extra.second.priv p =
        (applyCodec args.pcall0 args.codec).second.unseal_
          st.extra.second.priv p) ∧
    (st.extra.first.send.isSome = true → st'.extra.first.send =
        st.extra.first.send) ∧
    (st.extra.first.committable.isSome = true →
      st'.extra.first.committable = st.extra.first.committable ∧
      committableViewValue st'.extra = committableViewValue st.extra) := by
  intro st st'
  have hcs : st.extra.first.committable.isSome = true ∧
      st.extra.first.committable.get! = true →
      st.extra.first.send.isSome = true := by
    simp only [Invar, InvarHelper] at h1
    exact h1.2.2.2.2.1
  have hcvv : ∀ e : ExtraState P1 P2, e.first.committable =
      st.extra.first.committable →
      (st.extra.first.send.isSome = true → e.first.send = st.extra.first.send) →
      st.extra.first.committable.isSome = true →
      e.first.committable = st.extra.first.committable ∧
      committableViewValue e = committableViewValue st.extra := by
    intro e hc hs hsome
    refine ⟨hc, ?_⟩
    simp only [committableViewValue, hc]
    by_cases hg : st.extra.first.committable.get! = true
    · rw [hs (hcs ⟨hsome, hg⟩)]
    · simp [hg]
  rcases hb : args.tr.base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · have e : st' = st ∨ ∃ c t b,
        st' = { st with stable := b, time := t, extra := { st.extra with
          first := { st.extra.first with committing := c } } } ∧
        st.time ≤ t := by
      cases g <;> simp only [st', next, hb] <;> split_ifs <;>
          first | (left; rfl) | simp [st]
    rcases e with e | ⟨c, t, b, e, ht⟩ <;> rw [e]
    · exact ⟨Nat.le_refl _, rfl, rfl, id, fun _ => rfl, fun _ => rfl,
        fun _ _ => rfl, fun _ => rfl, hcvv _ rfl (fun _ => rfl)⟩
    · exact ⟨ht, rfl, rfl, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
        fun _ => rfl, hcvv _ rfl (fun _ => rfl)⟩
  · by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · obtain ⟨q, hq, -, -⟩ := queryValidity_local args h2 dest ctx l hb hv
      obtain ⟨l1, hl1, -⟩ :=
          base1_local args.crypto args.codec dest ctx l args.ctx0 q
      have htr1 :
          (transition1 args.crypto args.codec args.tr args.ctx0 (some q)).base =
          .local_ dest (OptionalBroadcastImplementation.viewContext q ctx)
            l1 := by
        simp only [transition1, hb, hl1]
      have hmv :=
        mv_nextExtra_ctx (applyCodec args.pcall0 args.codec).first args.crypto
        (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
        (proxy1 (OptionalBroadcastImplementation.preprepareUnseal
          q.second.checkReceivedMessage)
          (applyCodec args.pcall0 args.codec) args.crypto st
            st.nodes[dest]!.get!)
        (transition1 args.crypto args.codec args.tr args.ctx0 (some q))
          dest _ l1 htr1
      have hcl :=
        client_nextExtra_mono (applyCodec args.pcall0 args.codec).second
        args.crypto (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
        (proxy2 (applyCodec args.pcall0 args.codec) args.crypto st)
        (transition2 args.crypto args.codec args.tr args.ctx0 (some q))
      have hst' : st' = { st with
          extra := nextExtra args (nextNodes args), nodes := nextNodes args } :=
        next_local args dest ctx l hb
      simp only [nextExtra, nextNodes, hb, hq, hv, and_self, ↓reduceIte] at hst'
      rw [hst']
      obtain ⟨c1, c2, c3, c4, c5⟩ := hcl (summarize2 _)
      refine ⟨Nat.le_refl _, c4, mv_nextExtra_params _ _ _ _ _,
        fun h => by rw [Option.isNone_iff_eq_none] at h ⊢; exact c2 h, c1, c3,
                                                       c5,
        ?_, ?_⟩
      · intro hs
        exact mv_nextExtra_send _ _ _ _ _ hs
      · intro hs
        exact hcvv _ (hmv hs) (fun h => mv_nextExtra_send _ _ _ _ _ h) hs
    · have e := nextNodes_skip args (by
        intro d c l' q' hb' _
        rw [hb] at hb'
        cases hb'
        exact hv)
      have hst' : st' = st := by
        rw [show st' = _ from next_local args dest ctx l hb, e.1, e.2]
      rw [hst']
      exact ⟨Nat.le_refl _, rfl, rfl, id, fun _ => rfl, fun _ => rfl,
        fun _ _ => rfl, fun _ => rfl, hcvv _ rfl (fun _ => rfl)⟩

theorem lockstep_cases {M1 M2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2)) (dest : Nat)
    (ctx : OptionalBroadcastAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (ctx0 : Context) (q : Query) :
    let evt := EnumeratedNetwork.transitionEvent crypto
      (.local_ dest ctx l : EnumeratedNetwork.Transition
          OptionalBroadcastAPI.Context Nonce)
    let V := OptionalBroadcastImplementation.viewContext q ctx
    let C := OptionalBroadcastImplementation.clientContext evt q ctx
    let b1 := base1 crypto codec (.local_ dest ctx l) ctx0 (some q)
    let b2 := base2 crypto codec (.local_ dest ctx l) ctx0 (some q)
    (l = .interrupt ∧ b1 = .local_ dest V .interrupt ∧
        b2 = .local_ dest C .interrupt) ∨
    (∃ t, l = .timeout t ∧ b1 = .local_ dest V (.timeout t) ∧
        b2 = .local_ dest C (.timeout t)) ∨
    (∃ c src msg ps v, l = .message c src msg ps ∧ codec.dec msg =
      some (.view v) ∧ b1 = .local_ dest V l ∧ b2 = .local_ dest C .interrupt) ∨
    (∃ c src msg ps v, l = .message c src msg ps ∧ codec.dec msg =
      some (.client v) ∧
      b1 = .local_ dest V .interrupt ∧ b2 = .local_ dest C l) ∨
    (∃ c src msg ps, l = .message c src msg ps ∧ codec.dec msg = none ∧
      b1 = .local_ dest V .interrupt ∧ b2 = .local_ dest C .interrupt) := by
  intro evt V C b1 b2
  cases l with
  | interrupt => exact Or.inl ⟨rfl, rfl, rfl⟩
  | timeout t => exact Or.inr (Or.inl ⟨t, rfl, rfl, rfl⟩)
  | message c src msg ps =>
    cases e : codec.dec msg with
    | none =>
      refine Or.inr
        (Or.inr (Or.inr (Or.inr ⟨c, src, msg, ps, rfl, e, ?_, ?_⟩))) <;> simp
          [b1, b2, base1, base2, AbstractProtocol2OptionalBroadcast.lockstep1,
          AbstractProtocol2OptionalBroadcast.lockstep2, e, V, C, evt,
          OptionalBroadcastImplementation.context]
    | some u =>
      cases u with
      | first v =>
        refine Or.inr (Or.inr (Or.inl ⟨c, src, msg, ps, v, rfl, e, ?_, ?_⟩)) <;>
          simp
            [b1, b2, base1, base2, AbstractProtocol2OptionalBroadcast.lockstep1,
            AbstractProtocol2OptionalBroadcast.lockstep2, e, V, C, evt,
            OptionalBroadcastImplementation.context]
      | second v =>
        refine Or.inr
          (Or.inr (Or.inr (Or.inl ⟨c, src, msg, ps, v, rfl, e, ?_, ?_⟩))) <;>
          simp
            [b1, b2, base1, base2, AbstractProtocol2OptionalBroadcast.lockstep1,
            AbstractProtocol2OptionalBroadcast.lockstep2, e, V, C, evt,
            OptionalBroadcastImplementation.context]

theorem codec1_dec {M1 M2 : Type} (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (msg : Codec.BytesT) :
    (AbstractProtocol2OptionalBroadcast.codec1 codec).dec msg =
      match codec.dec msg with | some (.view v) => some v | _ => none := rfl

theorem codec2_dec {M1 M2 : Type} (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (msg : Codec.BytesT) :
    (AbstractProtocol2OptionalBroadcast.codec2 codec).dec msg =
      match codec.dec msg with | some (.client v) => some v | _ => none := rfl

private theorem opt_isSome_of_not_isNone {α : Type} {o : Option α}
    (h : ¬ o.isNone = true) : o.isSome = true := by cases o <;> simp_all

private theorem opt_isSome_false_of_isNone {α : Type} {o : Option α}
    (h : o.isNone = true) : o.isSome = false := by cases o <;> simp_all

theorem nodeInvar_dest {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args) (dest : Nat) (ctx : OptionalBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    NodeInvarAt args.pcall0 args.codec (OptionalBroadcastRestriction.next args)
      dest := by
  obtain ⟨q, hq, hmq, hcq⟩ := queryValidity_local args h2 dest ctx l hb hv
  obtain ⟨-, f2, -, f4, f5, -, f7, -, f10⟩ := next_extra_frame args h1 h2
  have hold : NodeInvarAt args.pcall0 args.codec args.st dest := by
    simp only [Invar, InvarHelper] at h1
    exact h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 dest
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  have hpm := proxies_match args (by rw [hb]; trivial) (by rw [hb]; exact hv.1)
    (by rw [hb]; exact hv.2) (by rw [hq]; rfl) h2
  simp only [hq, hb] at hpm
  have hst' := next_local args dest ctx l hb
  simp only [nextExtra, nextNodes, hb, hq, hv, and_self, ↓reduceIte] at hst'
  rw [hst'] at f2 f4 f5 f7 f10 ⊢
  simp only [hn, Option.get!_some] at hst' f2 f4 f5 f7 f10 hpm hcq ⊢
  set pcall := applyCodec args.pcall0 args.codec with hpcall
  set u := OptionalBroadcastImplementation.preprepareUnseal
      q.second.checkReceivedMessage with hu
  set st1 := proxy1 u pcall args.crypto args.st n with hst1
  set tr1 :=
      transition1 args.crypto args.codec args.tr args.ctx0 (some q) with htr1
  set st2 := proxy2 pcall args.crypto args.st with hst2
  set tr2 :=
      transition2 args.crypto args.codec args.tr args.ctx0 (some q) with htr2
  have hs1 : st1.node = n.first ∧ st1.extra = args.st.extra.first ∧
      st1.time = args.st.time ∧
      st1.size = args.st.nodes.length :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hs2 : st2.extra = args.st.extra.second ∧ (st2.clientok = true ↔
      (args.st.extra.second.params.client < args.st.nodes.length ∧
        args.st.nodes[args.st.extra.second.params.client]!.isSome = true)) := by
    refine ⟨rfl, ?_⟩
    simp [hst2, proxy2]
  have hold' := hold ⟨hv.1, by rw [hn]; rfl⟩
  simp only [hn, Option.get!_some] at hold'
  set vn' := AbstractMultiview.nextNodeLocal pcall.first args.crypto
    (AbstractProtocol2OptionalBroadcast.codec1 args.codec) st1 tr1 with hvn'
  set cn' := AbstractClient.nextNodeLocal pcall.second args.crypto
    (AbstractProtocol2OptionalBroadcast.codec2 args.codec) st2 tr2
      n.second with hcn'
  set ve' := AbstractMultiview.nextExtra pcall.first args.crypto
    (AbstractProtocol2OptionalBroadcast.codec1 args.codec) st1 tr1 with hve'
  set ce' := AbstractClient.nextExtra pcall.second args.crypto
    (AbstractProtocol2OptionalBroadcast.codec2 args.codec) st2 tr2
    (summarize2
        (args.st.nodes.set dest (some { first := vn', second := cn' }))) with
      hce'
  set evt := EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l :
    EnumeratedNetwork.Transition OptionalBroadcastAPI.Context Nonce) with hevt
  have htr1b : tr1.base = base1 args.crypto args.codec (.local_ dest ctx l)
      args.ctx0 (some q) := by simp only [htr1, transition1, hb]
  have htr2b : tr2.base = base2 args.crypto args.codec (.local_ dest ctx l)
      args.ctx0 (some q) := by simp only [htr2, transition2, hb]
  rw [hb] at hmq hcq
  rw [← hevt] at hmq hcq
  have hsome : ∀ i :
      Nat, (args.st.nodes.set dest (some ⟨vn', cn'⟩))[i]!.isSome =
      args.st.nodes[i]!.isSome := by
    intro i; rw [List.getElem!_set_option]; split
    · rename_i h; obtain ⟨rfl, -⟩ := h; rw [hn]; rfl
    · rfl
  have hnd : (args.st.nodes.set dest (some ⟨vn', cn'⟩))[dest]! =
      some ⟨vn', cn'⟩ := by rw [List.getElem!_set_option]; simp [hv.1]
  intro ⟨hid, hs⟩
  simp only [hnd, Option.get!_some, hsome, List.length_set, f2]
  obtain ⟨l1, hl1, -⟩ :=
      base1_local args.crypto args.codec dest ctx l args.ctx0 q
  obtain ⟨l2, hl2, -⟩ :=
      base2_local args.crypto args.codec dest ctx l args.ctx0 q
  rw [hl1] at htr1b
  rw [hl2] at htr2b
  have hmf := mv_nextNodeLocal_facts pcall.first args.crypto
    (AbstractProtocol2OptionalBroadcast.codec1 args.codec) st1 tr1
      dest _ l1 htr1b
  have hvpf := mv_nextNodeViewProof_facts pcall.first args.crypto
    (AbstractProtocol2OptionalBroadcast.codec1 args.codec) st1 tr1
      dest _ l1 htr1b
  have hcf := client_nextNodeLocal_facts pcall.second args.crypto
    (AbstractProtocol2OptionalBroadcast.codec2 args.codec) st2 tr2 dest _
      l2 htr2b n.second
  simp only [← hvn', ← hcn', hs1.1, hs1.2.2.1] at hmf hvpf hcf
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := hold'
  obtain ⟨m1, m2, m3, m4, m5⟩ := hmf
  have hvpsome : n.first.vproof.isSome = true → vn'.vproof = n.first.vproof :=
      fun h => by rw [m1]; exact hvpf.1 h
  obtain ⟨cq1, -, cq3, -⟩ := hcq
  have hnewvp : n.first.vproof.isNone = true → vn'.vproof.isSome = true →
      (pcall.second.unseal_ args.st.extra.second.priv vn'.vproof.get!).isSome =
        true ∧
      (st2.clientok = true → args.st.extra.second.send.isSome = true ∧
        pcall.second.unseal_ args.st.extra.second.priv vn'.vproof.get! =
          args.st.extra.second.send) := by
    intro hn0 hs'
    rw [m1] at hs' ⊢
    rcases hvpf.2 hn0 hs' with ⟨-, val, pay, hi, hp⟩ | ⟨-, hu1, -, hp⟩
    · rw [hp]
      simp only [OptionalBroadcastImplementation.viewContext,
        OptionalBroadcastImplementation.preprepareInterrupt] at hi
      split at hi
      next hres =>
        simp only [MultiviewAPI.InterruptR.send.injEq] at hi
        obtain ⟨-, rfl⟩ := hi
        have hrr := cq1.1.mp hres
        have hm := cq1.2 hres
        unfold AbstractClient.RequestReceiveOk at hrr
        cases e : evt with
        | message msg sigs =>
          simp only [e] at hrr hm
          obtain ⟨hm1, hm2⟩ := hm
          obtain ⟨-, -, -, -, hr3⟩ := hrr
          rw [hs2.1] at hm1 hm2 hr3
          simp only [Option.get!_some, hm1]
          refine ⟨by rw [hm2]; rfl, fun hc => ?_⟩
          obtain ⟨hr4, hr5⟩ := hr3 hc
          refine ⟨hr4, ?_⟩
          rw [hm2, ← hr5]
          cases e2 : args.st.extra.second.send with
          | none =>
             simp only [e2, Option.isSome_none, Bool.false_eq_true] at hr4
          | some w => rfl
        | _ => simp [e] at hrr
      · simp at hi
    · rw [hp]
      have hc := cq3 tr1.abs.vproof.get!
      simp only [AbstractClient.CheckReceivedMessageOkAt, hs2.1] at hc
      simp only [OptionalBroadcastImplementation.viewContext,
        OptionalBroadcastImplementation.preprepareUnseal] at hu1
      split at hu1
      next hcr =>
        rw [hc.1] at hcr
        refine ⟨hcr, fun hk => ?_⟩
        obtain ⟨hk1, hk2⟩ := hc.2 (by rw [hc.1]; exact hcr) hk
        refine ⟨hk1, ?_⟩
        cases e2 : pcall.second.unseal_ args.st.extra.second.priv
            tr1.abs.vproof.get! with
        | none => rw [e2] at hcr; simp at hcr
        | some w =>
          cases e3 : args.st.extra.second.send with
          | none => rw [e3] at hk1; simp at hk1
          | some w' => rw [e2, e3] at hk2; simp at hk2; rw [hk2]
      · simp at hu1
  have hls := lockstep_cases args.crypto args.codec dest ctx l args.ctx0 q
  simp only [hl1, hl2, ← hevt] at hls
  have hcrt : ∀ e : Event, AbstractMultiview.CommitReceiveTransitionOk
      (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
        pcall.first st1 dest e u →
      ∃ msg sigs, e = .message msg sigs ∧
        ((AbstractProtocol2OptionalBroadcast.codec1 args.codec).dec
            msg).isSome = true := by
    intro e h
    unfold AbstractMultiview.CommitReceiveTransitionOk at h
    split at h
    · exact ⟨_, _, rfl, h.1⟩
    · exact h.elim
  have hrro : ∀ e : Event, AbstractClient.RequestReceiveOk
      (AbstractProtocol2OptionalBroadcast.codec2 args.codec) pcall.second st2
        dest e n.second →
      ∃ msg sigs, e = .message msg sigs ∧
        ((AbstractProtocol2OptionalBroadcast.codec2 args.codec).dec
            msg).isSome = true := by
    intro e h
    unfold AbstractClient.RequestReceiveOk at h
    split at h
    · exact ⟨_, _, rfl, h.2.1⟩
    · exact h.2.elim
  have hroute :
      (EnumeratedNetwork.transitionEvent args.crypto tr1.base = evt ∧ l2 = .interrupt ∨
        EnumeratedNetwork.transitionEvent args.crypto tr1.base = evt ∧
          (∃ t, l2 = .timeout t ∧ l = .timeout t)) ∨
      ((∀ msg sigs, evt = .message msg sigs →
          (AbstractProtocol2OptionalBroadcast.codec1 args.codec).dec msg =
            none) ∧
        l1 = .interrupt ∧
          (EnumeratedNetwork.transitionEvent args.crypto tr2.base = evt ∨
            l2 = .interrupt)) := by
    rw [htr1b, htr2b]
    rcases
        hls with ⟨rfl, h1', h2'⟩
                  | ⟨t, rfl, h1', h2'⟩ | ⟨c, src, msg, ps, v, rfl, hd, h1', h2'⟩ |
        ⟨c, src, msg, ps, v, rfl, hd, h1', h2'⟩
            | ⟨c, src, msg, ps, rfl, hd, h1', h2'⟩ <;>
      simp only [EnumeratedNetwork.Transition.local_.injEq, true_and]
          at h1' h2' <;> subst h1' <;> subst h2'
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨rfl, t, rfl, rfl⟩)
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · refine Or.inr ⟨fun m sg he => ?_, rfl, Or.inl rfl⟩
      simp only [hevt, EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq]
          at he
      rw [codec1_dec, ← he.1, hd]
    · refine Or.inr ⟨fun m sg he => ?_, rfl, Or.inr rfl⟩
      simp only [hevt, EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq]
          at he
      rw [codec1_dec, ← he.1, hd]
  have hnc : AbstractMultiview.NowCommitOkAt
      (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
      pcall.first st1 dest evt (q.first.nowCommit u) u := by
    have hn1 :
        (AbstractProtocol2OptionalBroadcast.state1 args.st).nodes[dest]! =
        some n.first := by
      simp only [AbstractProtocol2OptionalBroadcast.state1, nodes1_getElem!, hn,
          Option.map_some]
    have := hmq _ (honestNode_iff_get!.2 ⟨by simpa
                                              [AbstractProtocol2OptionalBroadcast.state1] using hv.1,
      by rw [hn1]; rfl, rfl⟩) u
    simp only [hn1, Option.get!_some] at this
    rw [hpm.1]; exact this
  have hccs : cn'.sendresp.isSome = vn'.ccert.isSome ∧
      (cn'.sendresp.isSome = true → vn'.ccert.isSome = true ∧
        vn'.ccert.get! = cn'.sendresp.get!) ∧
      (vn'.ccert.isSome = true → ve'.committable.isSome = true ∧
        vn'.ccert = committableViewValue { first := ve', second := ce' }) := by
    by_cases hsr : n.second.sendresp.isSome = true
    · have hsr' : cn'.sendresp = n.second.sendresp :=
        (client_nextNodeLocal_sendresp _ _ _ _ _ _).1 hsr
      have hcc' : vn'.ccert = n.first.ccert := m4 (o6 ▸ hsr)
      rw [hsr', hcc']
      refine ⟨o6, o7, fun h => ?_⟩
      obtain ⟨a, b⟩ := o8 h
      obtain ⟨c, d⟩ := f10 a
      rw [c, d]; exact ⟨a, b⟩
    · have hsr0 : n.second.sendresp = none := by simpa using hsr
      have hcc0 : n.first.ccert = none := by
        have := o6; rw [hsr0] at this
        cases e : n.first.ccert with
        | none => rfl
        | some _ => rw [e] at this; exact absurd this (by simp only
                                                           [Option.isSome_none,
            Option.isSome_some, Bool.false_eq_true, not_false_eq_true])
      obtain ⟨m5a, m5b⟩ := m5 hcc0
      have hnc' := hnc (by rw [hs1.1, hcc0]; rfl)
      have hC : (q.first.nowCommit u).isSome = true →
          (OptionalBroadcastImplementation.clientContext evt q ctx).interrupt
            () = .sendResponse (q.first.nowCommit u).get! := by
        intro h
        simp only [OptionalBroadcastImplementation.clientContext,
          OptionalBroadcastImplementation.clientInterrupt, ← hu, h, ↓reduceIte]
      have hC' : (q.first.nowCommit u).isSome = false → ∀ oval,
          (OptionalBroadcastImplementation.clientContext evt q ctx).interrupt
            () ≠ .sendResponse oval := by
        intro h oval
        simp only [OptionalBroadcastImplementation.clientContext,
          OptionalBroadcastImplementation.clientInterrupt, ← hu, h,
            Bool.false_eq_true,
          ↓reduceIte]
        split <;> simp
      by_cases hcm : (q.first.nowCommit u).isSome = true
      · have hcr := hnc'.1.mp hcm
        obtain ⟨msg, sigs, hem, hdec⟩ := hcrt evt hcr
        have hr : EnumeratedNetwork.transitionEvent args.crypto tr1.base = evt ∧
            l2 = .interrupt := by
          rcases hroute with (h | ⟨-, t, -, hlt⟩) | ⟨hn', -⟩
          · exact h
          · simp [hevt, hlt, EnumeratedNetwork.transitionEvent] at hem
          · rw [hn' msg sigs hem] at hdec; simp at hdec
        obtain ⟨msg', sigs', hem', hcc'⟩ := m5a (by rw [hr.1]; exact hcr)
        rw [hr.1, hem] at hem'
        simp only [Runtime.Event.message.injEq] at hem'
        obtain ⟨rfl, rfl⟩ := hem'
        have hnrro : ¬ AbstractClient.RequestReceiveOk
            (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
              pcall.second st2 dest
            (EnumeratedNetwork.transitionEvent args.crypto tr2.base) n.second := by
          intro h
          obtain ⟨m, sg, he, -⟩ := hrro _ h
          rw [htr2b, hr.2] at he
          simp [EnumeratedNetwork.transitionEvent] at he
        have hrso : AbstractClient.ResponseSendOk st2 tr2 n.second := by
          simp only [AbstractClient.ResponseSendOk, htr2b, hr.2, ← hevt]
          simp only [hC hcm, hsr0, Option.isNone_none, true_and]
        obtain ⟨oval, hov, hcn⟩ := hcf.2.1 hnrro hrso
        rw [hC hcm] at hov
        simp only [ClientAPI.InterruptR.sendResponse.injEq] at hov
        rw [hcn, ← hov, hcc']
        unfold AbstractMultiview.CommitReceiveTransitionOk at hcr
        rw [hem] at hcr
        obtain ⟨-, hcs1, hcs2, hcs3, hcs4, -⟩ := hcr
        have hcs4' := hcs4
        have hval := hnc'.2 hcm
        rw [hs1.2.1] at hcs1 hcs2 hcs4' hval
        have hvu : (OptionalBroadcastImplementation.viewContext q ctx).unseal_ =
            u := rfl
        rw [hvu, hs1.2.1, hcs4']
        obtain ⟨fc1, fc2⟩ := f10 hcs1
        rw [fc1, fc2]
        simp only [Option.isSome_some, Option.get!_some, true_and,
            forall_const, hcs1]
        by_cases hg : args.st.extra.first.committable.get! = true
        · simp only [hg, ↓reduceIte] at hval ⊢
          simp [committableViewValue, hcs1, hg, hval.1, hval.2]
        · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hval ⊢
          simp [committableViewValue, hcs1, hg, hval]
      · have hcm' : (q.first.nowCommit u).isSome = false := by simpa using hcm
        have hncr : ¬ AbstractMultiview.CommitReceiveTransitionOk
            (AbstractProtocol2OptionalBroadcast.codec1 args.codec) pcall.first
              st1 dest evt u :=
          fun h => hcm (hnc'.1.mpr h)
        have hncr1 : ¬ AbstractMultiview.CommitReceiveTransitionOk
            (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
              pcall.first st1 dest
            (EnumeratedNetwork.transitionEvent args.crypto tr1.base) u := by
          intro h
          rcases hroute with (⟨he, -⟩ | ⟨he, -⟩) | ⟨-, hl1i, -⟩
          · rw [he] at h; exact hncr h
          · rw [he] at h; exact hncr h
          · obtain ⟨m, sg, he, -⟩ := hcrt _ h
            rw [htr1b, hl1i] at he; simp [EnumeratedNetwork.transitionEvent] at he
        have hvc' : vn'.ccert = none := m5b hncr1
        have hnrso : ¬ AbstractClient.ResponseSendOk st2 tr2 n.second := by
          intro h
          unfold AbstractClient.ResponseSendOk at h
          rw [htr2b] at h
          cases l2 with
          | interrupt =>
            simp only [← hevt] at h
            obtain ⟨-, h⟩ := h
            split at h
            next oval hoe => exact hC' hcm' oval hoe
            · exact h
          | _ => exact h
        have hcs' : cn'.sendresp = none := by
          by_cases hr : AbstractClient.RequestReceiveOk
              (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
                pcall.second st2 dest
              (EnumeratedNetwork.transitionEvent args.crypto tr2.base) n.second
          · obtain ⟨_, _, _, hcn⟩ := hcf.1 hr
            rw [hcn]; exact hsr0
          · rw [hcf.2.2 hr hnrso]; exact hsr0
        rw [hvc', hcs']
        simp

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m2]
    rcases m3 with h | ⟨h, -⟩ <;> split_ifs <;> unfold Time at * <;> omega
  · rcases m3 with h | ⟨-, h⟩
    · rw [h]; exact o2
    · exact h
  · intro hr'
    by_cases hvo : n.first.vproof.isSome = true
    · rw [hvpsome hvo]; exact hvo
    have hrq0 : n.second.recvreq = none := by
      cases e : n.second.recvreq with
      | none => rfl
      | some r => exact absurd (o3 (by simp [e])) hvo
    by_cases hr : AbstractClient.RequestReceiveOk
        (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
          pcall.second st2 dest
        (EnumeratedNetwork.transitionEvent args.crypto tr2.base) n.second
    · obtain ⟨msg, sigs, he2, -⟩ := hcf.1 hr
      have hR : l1 = .interrupt ∧
          EnumeratedNetwork.transitionEvent args.crypto tr2.base = evt := by
        rcases hroute with (⟨-, hl2i⟩ | ⟨-, t, hl2t, -⟩) | ⟨-, hl1i, h3 | hl2i⟩
        · rw [htr2b, hl2i] at he2; simp [EnumeratedNetwork.transitionEvent] at he2
        · rw [htr2b, hl2t] at he2; simp [EnumeratedNetwork.transitionEvent] at he2
        · exact ⟨hl1i, h3⟩
        · rw [htr2b, hl2i] at he2; simp [EnumeratedNetwork.transitionEvent] at he2
      rw [hR.2] at hr
      have hns := cq1.1.mpr hr
      have hiw : AbstractMultiview.InterruptWakeTransitionOk st1 tr1 := by
        simp only [AbstractMultiview.InterruptWakeTransitionOk,
          htr1b, hR.1, hs1.1,
          hs1.2.2.2, OptionalBroadcastImplementation.viewContext,
          OptionalBroadcastImplementation.preprepareInterrupt, hns,
            ↓reduceIte, true_and]
        exact ⟨hv.1, by simpa using hvo⟩
      rw [m1]
      simp only [AbstractMultiview.nextNodeViewProof, hs1.1, hvo,
        Bool.false_eq_true, ↓reduceIte, hiw, htr1b, hR.1]
      simp [OptionalBroadcastImplementation.viewContext,
        OptionalBroadcastImplementation.preprepareInterrupt, hns]
    · exfalso
      by_cases hrso : AbstractClient.ResponseSendOk st2 tr2 n.second
      · obtain ⟨_, -, hcn⟩ := hcf.2.1 hr hrso
        rw [hcn] at hr'; simp [hrq0] at hr'
      · rw [hcf.2.2 hr hrso] at hr'; simp [hrq0] at hr'
  · intro h
    have hn0 : n.first.vproof.isNone = true := by
      cases e : n.first.vproof with
      | none => rfl
      | some p => rw [hvpsome (by simp [e]), e] at h; simp at h
    rw [m2, o4 hn0]
    simp only [opt_isSome_false_of_isNone h, Bool.false_eq_true,
        and_false, ↓reduceIte]
  · rintro ⟨hck, hsn⟩
    have hsn0 := f4 hsn
    obtain ⟨o5a, o5b⟩ := o5 ⟨hck, hsn0⟩
    have hvn : vn'.vproof.isNone = true := by
      by_contra hc
      have h0 := hnewvp o5a (opt_isSome_of_not_isNone hc)
      have := (h0.2 (hs2.2.mpr hck)).1
      rw [opt_isSome_false_of_isNone hsn0] at this
      exact Bool.false_ne_true this
    refine ⟨hvn, ?_⟩
    rw [m2, o5b]
    simp only [opt_isSome_false_of_isNone hvn, Bool.false_eq_true,
        and_false, ↓reduceIte]
  · exact hccs.1
  · exact hccs.2.1
  · exact hccs.2.2
  · intro hvs
    have hgood : (pcall.second.unseal_ args.st.extra.second.priv
        vn'.vproof.get!).isSome = true ∧
        (args.st.extra.second.params.client < args.st.nodes.length ∧
          args.st.nodes[args.st.extra.second.params.client]!.isSome = true →
          args.st.extra.second.send.isSome = true ∧
          pcall.second.unseal_ args.st.extra.second.priv vn'.vproof.get! =
            args.st.extra.second.send) := by
      by_cases hvo : n.first.vproof.isSome = true
      · rw [hvpsome hvo]; exact o9 hvo
      · have h0 := hnewvp (by simpa using hvo) hvs
        exact ⟨h0.1, fun hk => h0.2 (hs2.2.mpr hk)⟩
    refine ⟨by rw [f7 _ hgood.1]; exact hgood.1, fun hk => ?_⟩
    obtain ⟨g1, g2⟩ := hgood.2 hk
    rw [f7 _ hgood.1, f5 g1]
    exact ⟨g1, g2⟩

theorem next_node_other {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (id : Nat) (h : ∀ dest ctx l, args.tr.base = .local_ dest ctx l →
      dest < args.st.nodes.length → args.st.nodes[dest]!.isSome = true →
        id ≠ dest) : (next args).nodes[id]! = args.st.nodes[id]! := by
  rcases next_nodes args with e | e <;> rw [e]
  obtain ⟨x, e | ⟨dest, ctx, l, hb, hd, hs, e⟩⟩ := nextNodes_eq args <;> rw [e]
  rw [List.getElem!_set_option]
  have := h dest ctx l hb hd hs
  simp [Ne.symm this]

theorem reachable_invar_nextNodes {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args) :
    NodesInvar args.pcall0 args.codec (next args) := by
  intro id
  by_cases hd : ∃ dest ctx l, args.tr.base = .local_ dest ctx l ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true ∧
        id = dest
  · obtain ⟨dest, ctx, l, hb, hd1, hd2, rfl⟩ := hd
    exact nodeInvar_dest args h1 h2 id ctx l hb ⟨hd1, hd2⟩
  · have hn := next_node_other args id (fun dest ctx l hb hd1 hd2 he =>
      hd ⟨dest, ctx, l, hb, hd1, hd2, he⟩)
    obtain ⟨f1, f2, -, f4, f5, -, f7, -, f10⟩ := next_extra_frame args h1 h2
    have hold : NodeInvarAt args.pcall0 args.codec args.st id := by
      simp only [Invar, InvarHelper] at h1
      exact h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 id
    exact nodeInvarAt_frame args.pcall0 args.codec args.st (next args) id hold
      (next_nodes_length args) (next_nodes_isSome args) hn f1 f2 f4 f5 f7 f10

theorem client_nextDeadline_ok {Private Nonce : Type}
    (st : AbstractClient.StateProxy Private)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractClient.ExtraTransition Private)
    (xz' : AbstractClient.Summary) (h9 : st.extra.sdeadline.isSome = true →
      st.extra.send.isSome = true ∧ st.time ≤ st.extra.sdeadline.get!) :
    (AbstractClient.nextDeadline st ⟨.local_ dest ctx l, abs⟩ xz').isSome =
      true →
      (if AbstractClient.RequestSendOk st ⟨.local_ dest ctx l, abs⟩ then
        (match ctx.interrupt () with
         | .sendRequest val => some val
         | _ => st.extra.send) else st.extra.send).isSome = true ∧
      st.time ≤
          (AbstractClient.nextDeadline st ⟨.local_ dest ctx l, abs⟩ xz').get! :=
          by
  intro h
  have hrs : AbstractClient.RequestSendOk st ⟨.local_ dest ctx l, abs⟩ →
      st.extra.send.isNone = true := by
    intro hr; unfold AbstractClient.RequestSendOk at hr
    cases l with
    | interrupt => exact hr.2.2.1
    | _ => exact hr.elim
  have hts : AbstractClient.TimeoutSendOk st ⟨.local_ dest ctx l, abs⟩ →
      st.extra.send.isSome = true := by
    intro ht; unfold AbstractClient.TimeoutSendOk at ht
    cases l with
    | timeout _ => exact ht.2.2.2.1
    | _ => exact ht.elim
  have hnr : st.extra.send.isSome = true →
      ¬ AbstractClient.RequestSendOk st ⟨.local_ dest ctx l, abs⟩ := by
    intro hs hr; have := hrs hr; cases e : st.extra.send <;> simp_all
  unfold AbstractClient.nextDeadline at h ⊢
  simp only at h ⊢
  by_cases hst : st.stable = true
  swap
  · simp only [hst, not_false_eq_true, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true] at h
  by_cases hd : xz'.sdelivered = true
  · simp only [hd, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, hst,
      not_true_eq_false] at h
  simp only [hst, hd, not_true_eq_false, ↓reduceIte, Bool.false_eq_true] at h ⊢
  by_cases hsd : st.extra.sdeadline.isSome = true
  · obtain ⟨hs, ht⟩ := h9 hsd
    simp only [hnr hs, ↓reduceIte]
    simp only [hsd, ↓reduceIte]
    refine ⟨hs, ?_⟩
    split_ifs with hc
    · exact hc.2.1.1
    · exact ht
  simp only [hsd, ↓reduceIte, Bool.false_eq_true] at h ⊢
  by_cases hto : AbstractClient.TimeoutSendOk st ⟨.local_ dest ctx l, abs⟩
  · have hs := hts hto
    simp only [hnr hs, ↓reduceIte]
    simp only [hto, ↓reduceIte]
    refine ⟨hs, ?_⟩
    split_ifs with hc
    · exact hc.2.1
    · simp only [Option.get!_some, le_refl]
  simp only [hto, ↓reduceIte] at h ⊢
  generalize (if AbstractClient.RequestSendOk st ⟨.local_ dest ctx l, abs⟩ then
        (match ctx.interrupt () with
         | .sendRequest val => some val
         | _ => st.extra.send) else st.extra.send) = S at h ⊢
  split_ifs at h ⊢ with hn hab hv
  · simp only [Option.isSome_none, Bool.false_eq_true] at h
  · exact ⟨opt_isSome_of_not_isNone hn, hv.1⟩
  · simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hsd
    simp only [hsd, Option.isSome_none, Bool.false_eq_true] at h
  · simp only [hab, Bool.false_eq_true] at h

private theorem nextTimer_isSome {Private Nonce : Type}
    (st : AbstractClient.StateProxy Private)
    (tr : AbstractClient.Transition Private Nonce) :
    (AbstractClient.nextTimer st tr).isSome = st.extra.ctimer.isSome := by
  unfold AbstractClient.nextTimer
  cases hc : st.extra.ctimer with
  | none => rfl
  | some ct =>
    simp only [Option.isSome_some, ↓reduceIte]
    split <;> simp only [apply_ite Option.isSome, Option.isSome_some, ite_self]

private theorem nextTimer_time_le {Private Nonce : Type}
    (st : AbstractClient.StateProxy Private)
    (tr : AbstractClient.Transition Private Nonce) (ct : AbstractClient.Timer)
    (hct : st.extra.ctimer = some ct) (h13 : ct.time ≤ st.time) :
    (AbstractClient.nextTimer st tr).get!.time ≤ st.time := by
  unfold AbstractClient.nextTimer
  simp only [hct, Option.isSome_some, ↓reduceIte, Option.get!_some]
  split
  · split_ifs with h1 h2 h3 h4 h5 <;> simp only [Option.get!_some] <;>
      unfold Time at * <;> omega
  · split_ifs with h1 h2 h3 <;> simp only [Option.get!_some] <;>
                    unfold Time at * <;> omega

theorem client_nextExtra_timer {Private Message Nonce : Type}
    (pcall : AbstractClient.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractClient.StateProxy Private)
    (tr : AbstractClient.Transition Private Nonce)
    (xz' : AbstractClient.Summary)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l)
    (h13 : st.extra.recv.isNone = true ∧ st.extra.ctimer.isSome = true →
      st.extra.ctimer.get!.time ≤ st.time)
    (h14 : st.extra.send.isSome = true ∧ st.extra.recv.isNone = true ∧
      st.extra.ctimer.isSome = true →
      st.extra.ctimer.get!.sent ≤ st.extra.ctimer.get!.time ∧
      st.extra.ctimer.get!.time ≤ st.extra.ctimer.get!.sent +
        st.extra.params.duration) (h9 : st.extra.sdeadline.isSome = true →
      st.extra.send.isSome = true ∧ st.time ≤ st.extra.sdeadline.get!) :
    let e' := AbstractClient.nextExtra pcall crypto codec st tr xz'
    e'.ctimer.isSome = st.extra.ctimer.isSome ∧
    (e'.recv.isNone = true ∧ e'.ctimer.isSome = true →
        e'.ctimer.get!.time ≤ st.time) ∧
    (e'.send.isSome = true ∧ e'.recv.isNone = true ∧ e'.ctimer.isSome = true →
      e'.ctimer.get!.sent ≤ e'.ctimer.get!.time ∧
      e'.ctimer.get!.time ≤ e'.ctimer.get!.sent + e'.params.duration) ∧
    (e'.sdeadline.isSome = true → e'.send.isSome = true ∧
        st.time ≤ e'.sdeadline.get!) := by
  intro e'
  obtain ⟨c1, c2, c3, c4, -⟩ :=
      client_nextExtra_mono pcall crypto codec st tr xz'
  have hrecv : e'.recv.isNone = true → st.extra.recv.isNone = true := by
    intro h; cases e : st.extra.recv with
    | none => rfl
    | some r => have := c3 (by simp [e]); simp_all [e']
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  have hsend : e'.send =
      (if AbstractClient.RequestSendOk st ⟨.local_ dest ctx l, abs⟩ then
      (match ctx.interrupt () with
       | .sendRequest val => some val
       | _ => st.extra.send) else st.extra.send) := rfl
  have htimer :
      e'.ctimer = AbstractClient.nextTimer st ⟨.local_ dest ctx l, abs⟩ := rfl
  have hdl : e'.sdeadline = AbstractClient.nextDeadline st
      ⟨.local_ dest ctx l, abs⟩ xz' := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htimer]
    exact nextTimer_isSome st _
  · rintro ⟨hr, hc⟩
    have hr0 := hrecv hr
    rw [htimer, nextTimer_isSome] at hc
    rw [htimer]
    obtain ⟨ct, hct⟩ : ∃ ct, st.extra.ctimer = some ct :=
        Option.isSome_iff_exists.mp hc
    have o13 := h13 ⟨hr0, hc⟩
    simp only [hct, Option.get!_some] at o13
    exact nextTimer_time_le st _ ct hct o13
  · rintro ⟨hs, hr, hc⟩
    have hr0 := hrecv hr
    rw [c4]
    rw [htimer] at hc ⊢
    obtain ⟨ct, hct⟩ : ∃ ct, st.extra.ctimer = some ct := by
      cases e : st.extra.ctimer with
      | none => simp [AbstractClient.nextTimer, e] at hc
      | some ct => exact ⟨ct, rfl⟩
    by_cases hrs : AbstractClient.RequestSendOk st ⟨.local_ dest ctx l, abs⟩
    · have hl : l = .interrupt := by
        unfold AbstractClient.RequestSendOk at hrs; cases l <;> simp_all
      subst hl
      simp only [AbstractClient.nextTimer, hct, Option.isSome_some,
        ↓reduceIte, hrs, Option.get!_some]
      constructor <;> unfold Time at * <;> omega
    · have hs0 : st.extra.send.isSome =
          true := by rw [hsend] at hs; simpa [hrs] using hs
      have o14 := h14 ⟨hs0, hr0, by simp [hct]⟩
      have o13 := h13 ⟨hr0, by simp [hct]⟩
      simp only [hct, Option.get!_some] at o14 o13
      have hsn : ¬ st.extra.send.isNone =
          true := by cases e : st.extra.send <;> simp_all
      cases l with
      | timeout lt =>
        simp only [AbstractClient.nextTimer, hct, Option.isSome_some,
          ↓reduceIte, hrs, Option.get!_some, hsn, hs0, hr0, true_and]
        split_ifs <;> simp only [Option.get!_some] <;>
            unfold Time at * <;> omega
      | _ =>
        simp only [AbstractClient.nextTimer, hct, Option.isSome_some,
          ↓reduceIte, hrs, Option.get!_some]
        exact o14
  · rw [hdl, hsend]
    exact client_nextDeadline_ok st dest ctx l abs xz' h9

theorem mv_nextExtra_sendfacts {Private Message Nonce : Type}
    (pcall : AbstractMultiview.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractMultiview.StateProxy Private)
    (tr : AbstractMultiview.Transition Private Nonce) (dest : Nat)
    (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l) :
    let e' := AbstractMultiview.nextExtra pcall crypto codec st tr
    let vp := AbstractMultiview.nextNodeViewProof pcall crypto codec st tr
    (e'.send.isSome = true → st.extra.send.isSome = true ∨
      (AbstractMultiview.HonestSendTransitionOk st tr ∧
        ∃ val pay, ctx.interrupt () = .send val pay ∧
          e'.send = some (val.get!, some pay)) ∨
      (AbstractMultiview.MaliciousSendTransitionOk st tr ∧
        e'.send = some ((ctx.unseal_ tr.abs.msend.get! ()).get!.get!, none))) ∧
    (st.extra.send.isNone = true →
      (st.node.vproof.isNone = true → vp.isSome = true) →
      AbstractMultiview.HonestSendTransitionOk st tr → ∀ val pay,
        ctx.interrupt () = .send val pay →
          e'.send = some (val.get!, some pay)) ∧
    (e'.committable.isSome = true → st.extra.committable.isSome = true ∨
        st.xz.started = true) ∧
    ((st.extra.committable.isSome = true ∧ st.extra.committable.get! = true →
        st.extra.send.isSome = true) →
      e'.committable.isSome = true ∧ e'.committable.get! = true →
        e'.send.isSome = true) ∧
    e'.pstable = decide (AbstractMultiview.NextProtocolStable st tr) := by
  intro e' vp
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  have hsend :
      e'.send = if (st.node.vproof.isNone = true → vp.isSome = true) then
      AbstractMultiview.nextSend st ⟨.local_ dest ctx l, abs⟩ else
        st.extra.send := rfl
  refine ⟨fun hs' => ?_, fun hs0 hok hH val pay hi => ?_, fun hcm => ?_,
      fun hold hcm => ?_, rfl⟩
  · by_cases h0 : st.extra.send.isSome = true
    · exact Or.inl h0
    right
    have h0' : st.extra.send.isSome = false := by simpa using h0
    rw [hsend] at hs' ⊢
    split_ifs at hs' ⊢ with hok
    · simp only [AbstractMultiview.nextSend, h0', Bool.false_eq_true,
          ↓reduceIte] at hs' ⊢
      split_ifs at hs' ⊢ with hH hM
      · left
        refine ⟨hH, ?_⟩
        cases e : ctx.interrupt () with
        | send val pay => exact ⟨val, pay, rfl, rfl⟩
        | noop => simp [e, h0'] at hs'
      · right; exact ⟨hM, rfl⟩
      · simp [h0'] at hs'
    · simp [h0'] at hs'
  · have h0' : st.extra.send.isSome = false := by simpa using hs0
    rw [hsend]
    simp only [↓reduceIte, AbstractMultiview.nextSend, h0',
        Bool.false_eq_true, hH, hi]
    rw [ite_eq_left hok]
  · have hcm' := hcm
    simp only [e', AbstractMultiview.nextExtra] at hcm'
    split_ifs at hcm' <;> simp_all
  · obtain ⟨hcm1, hcm2⟩ := hcm
    by_cases g : st.extra.committable.isSome = true
    · have hc2 := mv_nextExtra_ctx pcall crypto codec st
        ⟨.local_ dest ctx l, abs⟩ dest ctx l rfl g
      rw [hc2] at hcm2
      rw [mv_nextExtra_send _ _ _ _ _ (hold ⟨g, hcm2⟩)]; exact hold ⟨g, hcm2⟩
    · have hcm1' := hcm1
      have hcm2' := hcm2
      simp only [e', AbstractMultiview.nextExtra, g,
          Bool.false_eq_true] at hcm1' hcm2'
      rw [← hsend] at hcm1' hcm2'
      split_ifs at hcm1' hcm2' with g2 g3 g4 <;>
        first
        | (simp at hcm1'; done)
        | (simp only [Option.get!_some, Bool.and_eq_true] at hcm2'; exact hcm2'.1)
        | simp_all

theorem invar_global {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args) (g : EnumeratedNetwork.GlobalTransition)
    (hb : args.tr.base = .global g) :
    Invar args.pcall0 args.crypto args.codec (next args) := by
  unfold Invar InvarHelper
  have hN := reachable_invar_nextNodes args h1 h2
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, -⟩ := h1
  cases g with
  | noop =>
    simp only [next, hb] at hN ⊢
    split_ifs at hN ⊢ <;>
                  exact ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
                  i13, i14, hN⟩
  | stabilize =>
    simp only [next, hb] at hN ⊢
    split_ifs at hN ⊢
    · exact ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, hN⟩
    · exact ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, hN⟩
  | tick =>
    simp only [next, hb] at hN ⊢
    split_ifs at hN ⊢ with ht
    · exact ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, hN⟩
    · simp only [true_and, Decidable.not_not] at ht
      refine
        ⟨i1, i2, i3, i4, i5, i6, i7, i8, fun h => ⟨(i9 h).1, ht.1 h⟩, i10, i11,
        i12, fun h => Nat.le_succ_of_le (i13 h), i14, hN⟩

theorem client_nextExtra_sendrecv {Private Message Nonce : Type}
    (pcall : AbstractClient.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractClient.StateProxy Private)
    (tr : AbstractClient.Transition Private Nonce)
    (xz' : AbstractClient.Summary)
    (dest : Nat) (ctx : ClientAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l) :
    let e' := AbstractClient.nextExtra pcall crypto codec st tr xz'
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    (e'.send.isSome = true → st.extra.send.isSome = true ∨
      AbstractClient.RequestSendOk st tr) ∧
    (e'.recv.isSome = true → st.extra.recv.isSome = true ∨
      (AbstractClient.TerminateOk codec pcall st dest evt ∧
        ∃ msg sigs, evt = .message msg sigs ∧
          e'.recv = pcall.response st.extra.priv dest msg sigs)) := by
  intro e' evt
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hr : AbstractClient.RequestSendOk st ⟨.local_ dest ctx l, abs⟩
    · exact Or.inr hr
    · left
      have : e'.send = st.extra.send := by
        simp only [e', AbstractClient.nextExtra, hr, ↓reduceIte]
      rw [← this]; exact h
  · by_cases hr : st.extra.recv.isNone = true ∧
        AbstractClient.TerminateOk codec pcall st dest evt
    · right
      refine ⟨hr.2, ?_⟩
      have ht := hr.2
      unfold AbstractClient.TerminateOk at ht
      cases e : evt with
      | message msg sigs =>
        refine ⟨msg, sigs, rfl, ?_⟩
        simp only [e', AbstractClient.nextExtra]
        simp only [evt] at hr e
        rw [e] at hr
        simp only [e, hr, true_and, ↓reduceIte]
      | _ => simp [e] at ht
    · left
      have : e'.recv = st.extra.recv := by
        simp only [e', AbstractClient.nextExtra]
        simp only [evt] at hr
        simp only [hr, ↓reduceIte]
      rw [← this]; exact h

theorem matchingResponse_next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (r : Option ViewValue) (hr : r.isSome = true)
    (h : MatchingResponse args.st.nodes r) :
      MatchingResponse (next args).nodes r := by
  obtain ⟨sid, hl, hs, he⟩ := h
  have hs' := next_nodes_isSome args sid
  rw [hs] at hs'
  obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
  obtain ⟨n, hn, hp, -⟩ := next_sendresp args sid n' hn'
  refine ⟨sid, by rw [next_nodes_length]; exact hl, by rw [hn']; rfl, ?_⟩
  rw [hn'] ; rw [hn] at he
  simp only [Option.get!_some] at he ⊢
  rw [hp (by rw [he]; exact hr), he]

theorem invar_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args) (dest : Nat) (ctx : OptionalBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    Invar args.pcall0 args.crypto args.codec
      (OptionalBroadcastRestriction.next args) := by
  have hN := reachable_invar_nextNodes args h1 h2
  have hH := next_seqHonest args
  have hMR := matchingResponse_next args
  obtain ⟨q, hq, -, hcq⟩ := queryValidity_local args h2 dest ctx l hb hv
  obtain ⟨-, f2, f3, f4, f5, f6, f7, -, f9⟩ := next_extra_frame args h1 h2
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  have hst' := next_local args dest ctx l hb
  simp only [nextExtra, nextNodes, hb, hq, hv, and_self, ↓reduceIte] at hst'
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13,
      i14, i15⟩ := h1
  clear h2
  rw [hst'] at f2 f3 f4 f5 f6 f7 f9 hN hH hMR ⊢
  simp only [hn, Option.get!_some] at hst' f2 f3 f4 f5 f6 f7 f9 hcq hN hH hMR ⊢
  set pcall := applyCodec args.pcall0 args.codec with hpcall
  set u := OptionalBroadcastImplementation.preprepareUnseal
      q.second.checkReceivedMessage with hu
  set st1 := proxy1 u pcall args.crypto args.st n with hst1
  set tr1 :=
      transition1 args.crypto args.codec args.tr args.ctx0 (some q) with htr1
  set st2 := proxy2 pcall args.crypto args.st with hst2
  set tr2 :=
      transition2 args.crypto args.codec args.tr args.ctx0 (some q) with htr2
  have hs1 : st1.node = n.first ∧ st1.extra = args.st.extra.first ∧
      st1.time = args.st.time ∧
      st1.size = args.st.nodes.length :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hs2 : st2.extra = args.st.extra.second ∧ (st2.clientok = true ↔
      (args.st.extra.second.params.client < args.st.nodes.length ∧
        args.st.nodes[args.st.extra.second.params.client]!.isSome = true)) := by
    refine ⟨rfl, ?_⟩
    simp [hst2, proxy2]
  set vn' := AbstractMultiview.nextNodeLocal pcall.first args.crypto
    (AbstractProtocol2OptionalBroadcast.codec1 args.codec) st1 tr1 with hvn'
  set cn' := AbstractClient.nextNodeLocal pcall.second args.crypto
    (AbstractProtocol2OptionalBroadcast.codec2 args.codec) st2 tr2
      n.second with hcn'
  set ve' := AbstractMultiview.nextExtra pcall.first args.crypto
    (AbstractProtocol2OptionalBroadcast.codec1 args.codec) st1 tr1 with hve'
  set ce' := AbstractClient.nextExtra pcall.second args.crypto
    (AbstractProtocol2OptionalBroadcast.codec2 args.codec) st2 tr2
    (summarize2
        (args.st.nodes.set dest (some { first := vn', second := cn' }))) with
      hce'
  set evt := EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l :
    EnumeratedNetwork.Transition OptionalBroadcastAPI.Context Nonce) with hevt
  have htr1b : tr1.base = base1 args.crypto args.codec (.local_ dest ctx l)
      args.ctx0 (some q) := by simp only [htr1, transition1, hb]
  have htr2b : tr2.base = base2 args.crypto args.codec (.local_ dest ctx l)
      args.ctx0 (some q) := by simp only [htr2, transition2, hb]
  rw [hb] at hcq
  rw [← hevt] at hcq
  have hsome : ∀ i :
      Nat, (args.st.nodes.set dest (some ⟨vn', cn'⟩))[i]!.isSome =
      args.st.nodes[i]!.isSome := by
    intro i; rw [List.getElem!_set_option]; split
    · rename_i h; obtain ⟨rfl, -⟩ := h; rw [hn]; rfl
    · rfl
  have hnd : (args.st.nodes.set dest (some ⟨vn', cn'⟩))[dest]! =
      some ⟨vn', cn'⟩ := by rw [List.getElem!_set_option]; simp [hv.1]
  obtain ⟨l1, hl1, -⟩ :=
      base1_local args.crypto args.codec dest ctx l args.ctx0 q
  obtain ⟨l2, hl2, -⟩ :=
      base2_local args.crypto args.codec dest ctx l args.ctx0 q
  rw [hl1] at htr1b
  rw [hl2] at htr2b
  have hmf := mv_nextNodeLocal_facts pcall.first args.crypto
    (AbstractProtocol2OptionalBroadcast.codec1 args.codec) st1 tr1
      dest _ l1 htr1b
  have hvpf := mv_nextNodeViewProof_facts pcall.first args.crypto
    (AbstractProtocol2OptionalBroadcast.codec1 args.codec) st1 tr1
      dest _ l1 htr1b
  have hcf := client_nextNodeLocal_facts pcall.second args.crypto
    (AbstractProtocol2OptionalBroadcast.codec2 args.codec) st2 tr2 dest _
      l2 htr2b n.second
  simp only [← hvn', ← hcn', hs1.1, hs1.2.2.1] at hmf hvpf hcf
  obtain ⟨m1, -, -, -, -⟩ := hmf
  have hvpsome : n.first.vproof.isSome = true → vn'.vproof = n.first.vproof :=
      fun h => by rw [m1]; exact hvpf.1 h
  obtain ⟨cq1, -, cq3, -⟩ := hcq
  have hls := lockstep_cases args.crypto args.codec dest ctx l args.ctx0 q
  simp only [hl1, hl2, ← hevt] at hls
  have hrro : ∀ e : Event, AbstractClient.RequestReceiveOk
      (AbstractProtocol2OptionalBroadcast.codec2 args.codec) pcall.second st2
        dest e n.second →
      ∃ msg sigs, e = .message msg sigs ∧
        ((AbstractProtocol2OptionalBroadcast.codec2 args.codec).dec
            msg).isSome = true := by
    intro e h
    unfold AbstractClient.RequestReceiveOk at h
    split at h
    · exact ⟨_, _, rfl, h.2.1⟩
    · exact h.2.elim
  have hroute :
      (EnumeratedNetwork.transitionEvent args.crypto tr1.base = evt ∧ l2 = .interrupt ∨
        EnumeratedNetwork.transitionEvent args.crypto tr1.base = evt ∧
          (∃ t, l2 = .timeout t ∧ l = .timeout t)) ∨
      ((∀ msg sigs, evt = .message msg sigs →
          (AbstractProtocol2OptionalBroadcast.codec1 args.codec).dec msg =
            none) ∧
        l1 = .interrupt ∧
          (EnumeratedNetwork.transitionEvent args.crypto tr2.base = evt ∨
            l2 = .interrupt)) := by
    rw [htr1b, htr2b]
    rcases
        hls with ⟨rfl, h1', h2'⟩
                  | ⟨t, rfl, h1', h2'⟩ | ⟨c, src, msg, ps, v, rfl, hd, h1', h2'⟩ |
        ⟨c, src, msg, ps, v, rfl, hd, h1', h2'⟩
            | ⟨c, src, msg, ps, rfl, hd, h1', h2'⟩ <;>
      simp only [EnumeratedNetwork.Transition.local_.injEq, true_and]
          at h1' h2' <;> subst h1' <;> subst h2'
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨rfl, t, rfl, rfl⟩)
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · refine Or.inr ⟨fun m sg he => ?_, rfl, Or.inl rfl⟩
      simp only [hevt, EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq]
          at he
      rw [codec1_dec, ← he.1, hd]
    · refine Or.inr ⟨fun m sg he => ?_, rfl, Or.inr rfl⟩
      simp only [hevt, EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq]
          at he
      rw [codec1_dec, ← he.1, hd]
  have hs2t : st2.time = args.st.time := rfl
  obtain ⟨c8, c13, c14, c9⟩ :=
    client_nextExtra_timer (applyCodec args.pcall0 args.codec).second
    args.crypto (AbstractProtocol2OptionalBroadcast.codec2 args.codec) st2 tr2
    (summarize2 (args.st.nodes.set dest (some { first := vn', second := cn' })))
      dest _ l2 htr2b
    (by rw [hs2.1, hs2t]; exact i13) (by rw [hs2.1]; exact i14)
      (by rw [hs2.1, hs2t]; exact i9)
  obtain ⟨cs, cr⟩ :=
    client_nextExtra_sendrecv (applyCodec args.pcall0 args.codec).second
    args.crypto (AbstractProtocol2OptionalBroadcast.codec2 args.codec) st2 tr2
    (summarize2 (args.st.nodes.set dest (some { first := vn', second := cn' })))
      dest _ l2 htr2b
  obtain ⟨s1, s1', s2, s3, s4⟩ := mv_nextExtra_sendfacts pcall.first args.crypto
    (AbstractProtocol2OptionalBroadcast.codec1 args.codec) st1 tr1
      dest _ l1 htr1b
  simp only [← hve', hs2.1, hs1.2.1, hs2t]
      at c8 c13 c14 c9 cs cr s1 s1' s2 s3 s4
  have hrso : AbstractClient.RequestSendOk st2 tr2 → st2.clientok = true := by
    intro h; unfold AbstractClient.RequestSendOk at h; rw [htr2b] at h
    cases l2 with
    | interrupt => exact h.1
    | _ => exact h.elim
  have hst1l : st1.leaderok = true ↔
      (ProtocolDefinitions.leader args.st.extra.first.params.leader0
      args.st.nodes.length 0 < args.st.nodes.length ∧
        args.st.nodes[ProtocolDefinitions.leader
        args.st.extra.first.params.leader0 args.st.nodes.length 0]!.isSome =
          true) := by
    simp only [hst1, proxy1, AbstractMultiview.leader, Bool.and_eq_true]
    exact ⟨fun ⟨a, b⟩ => ⟨of_decide_eq_true a, b⟩, fun ⟨a, b⟩ =>
        ⟨decide_eq_true a, b⟩⟩
  have hsns : SomeNodeStarted args.st.nodes → SomeNodeStarted
        (args.st.nodes.set dest (some { first := vn', second := cn' })) := by
    rintro ⟨i, hi, his, hiv⟩
    refine ⟨i, by simpa using hi, by rw [hsome]; exact his, ?_⟩
    rw [List.getElem!_set_option]
    split
    · rename_i h; obtain ⟨rfl, -⟩ := h
      rw [hn] at hiv
      simp only [Option.get!_some] at hiv ⊢
      rw [hvpsome hiv]; exact hiv
    · exact hiv
  have hhon :
      ∀ val pay, (OptionalBroadcastImplementation.viewContext q ctx).interrupt
      () = .send val pay → ∃ msg sigs, evt = .message msg sigs ∧
        AbstractClient.RequestReceiveOk
          (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
          pcall.second st2 dest evt n.second ∧
        (pcall.second.request args.st.extra.second.priv dest msg sigs).isSome =
          true ∧
        val = some
          (pcall.second.request args.st.extra.second.priv dest
            msg sigs).get!.1 ∧
        pay =
          (pcall.second.request args.st.extra.second.priv dest
            msg sigs).get!.2 ∧
        pcall.second.unseal_ args.st.extra.second.priv
          (pcall.second.request args.st.extra.second.priv dest
              msg sigs).get!.2 =
          some
            (pcall.second.request args.st.extra.second.priv dest
              msg sigs).get!.1 ∧
        (st2.clientok = true → args.st.extra.second.send.isSome = true ∧
          args.st.extra.second.send.get! =
            (pcall.second.request args.st.extra.second.priv dest msg
              sigs).get!.1) := by
    intro val pay hi
    simp only [OptionalBroadcastImplementation.viewContext,
      OptionalBroadcastImplementation.preprepareInterrupt] at hi
    split at hi
    next hres =>
      simp only [MultiviewAPI.InterruptR.send.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have hrr := cq1.1.mp hres
      have hm := cq1.2 hres
      have hrr' := hrr
      unfold AbstractClient.RequestReceiveOk at hrr'
      cases e : evt with
      | message msg sigs =>
        rw [e] at hrr' hm hrr
        obtain ⟨hm1, hm2⟩ := hm
        obtain ⟨-, -, hr1, hr2, hr3⟩ := hrr'
        rw [hs2.1] at hm1 hm2 hr1 hr2 hr3
        exact ⟨msg, sigs, rfl, hrr, hr1, by rw [hm1], by rw [hm1], hr2, hr3⟩
      | _ => rw [e] at hrr'; exact absurd hrr'.2 id
    · simp at hi
  have hrroute : AbstractClient.RequestReceiveOk
      (AbstractProtocol2OptionalBroadcast.codec2 args.codec) pcall.second st2
        dest evt n.second →
      l1 = .interrupt ∧ EnumeratedNetwork.transitionEvent args.crypto tr2.base = evt := by
    intro hr
    obtain ⟨msg, sigs, hem, hdec⟩ := hrro evt hr
    rw [htr2b]
    rcases
        hls with ⟨rfl, h1', h2'⟩
                  | ⟨t, rfl, h1', h2'⟩ | ⟨c, src, msg', ps, v, rfl, hd, h1', h2'⟩ |
        ⟨c, src, msg', ps, v, rfl, hd, h1', h2'⟩
            | ⟨c, src, msg', ps, rfl, hd, h1', h2'⟩ <;>
      simp only [EnumeratedNetwork.Transition.local_.injEq, true_and]
          at h1' h2' <;> subst h1' <;> subst h2'
    · simp [hevt, EnumeratedNetwork.transitionEvent] at hem
    · simp [hevt, EnumeratedNetwork.transitionEvent] at hem
    · simp only [hevt, EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq]
          at hem
      rw [codec2_dec, ← hem.1, hd] at hdec; simp at hdec
    · exact ⟨rfl, rfl⟩
    · simp only [hevt, EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq]
          at hem
      rw [codec2_dec, ← hem.1, hd] at hdec; simp at hdec
  have hnewrq : n.second.recvreq = none → cn'.recvreq.isSome = true →
      l1 = .interrupt ∧ ∃ msg sigs, evt = .message msg sigs ∧
        AbstractClient.RequestReceiveOk
          (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
          pcall.second st2 dest evt n.second ∧
        cn'.recvreq = pcall.second.request args.st.extra.second.priv
          dest msg sigs := by
    intro hrq0 hr'
    by_cases hr : AbstractClient.RequestReceiveOk
        (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
          pcall.second st2 dest
        (EnumeratedNetwork.transitionEvent args.crypto tr2.base) n.second
    · obtain ⟨msg, sigs, he2, hcn⟩ := hcf.1 hr
      have hR : l1 = .interrupt ∧
          EnumeratedNetwork.transitionEvent args.crypto tr2.base = evt := by
        rcases hroute with (⟨-, hl2i⟩ | ⟨-, t, hl2t, -⟩) | ⟨-, hl1i, h3 | hl2i⟩
        · rw [htr2b, hl2i] at he2; simp [EnumeratedNetwork.transitionEvent] at he2
        · rw [htr2b, hl2t] at he2; simp [EnumeratedNetwork.transitionEvent] at he2
        · exact ⟨hl1i, h3⟩
        · rw [htr2b, hl2i] at he2; simp [EnumeratedNetwork.transitionEvent] at he2
      rw [hR.2] at hr he2
      refine ⟨hR.1, msg, sigs, he2, hr, ?_⟩
      rw [hcn, hs2.1]
    · exfalso
      by_cases hrso : AbstractClient.ResponseSendOk st2 tr2 n.second
      · obtain ⟨_, -, hcn⟩ := hcf.2.1 hr hrso
        rw [hcn] at hr'; simp [hrq0] at hr'
      · rw [hcf.2.2 hr hrso] at hr'; simp [hrq0] at hr'
  have hvpok : l1 = .interrupt → n.first.vproof.isNone = true →
      (q.second.nowSendableMessage ()).isSome = true →
        vn'.vproof.isSome = true := by
    intro hl1i hvo hns
    have hiw : AbstractMultiview.InterruptWakeTransitionOk st1 tr1 := by
      simp only [AbstractMultiview.InterruptWakeTransitionOk,
        htr1b, hl1i, hs1.1,
        hs1.2.2.2, OptionalBroadcastImplementation.viewContext,
        OptionalBroadcastImplementation.preprepareInterrupt, hns,
          ↓reduceIte, true_and]
      exact ⟨hv.1, hvo, rfl⟩
    have hvo' : ¬ n.first.vproof.isSome = true := by simpa using hvo
    rw [m1]
    simp only [AbstractMultiview.nextNodeViewProof, hs1.1, hvo',
      Bool.false_eq_true, ↓reduceIte, hiw, htr1b, hl1i]
    simp [OptionalBroadcastImplementation.viewContext,
      OptionalBroadcastImplementation.preprepareInterrupt, hns]
  have hlsend : ProtocolDefinitions.leader args.st.extra.first.params.leader0
        args.st.nodes.length 0 = dest →
      (ProtocolDefinitions.leader args.st.extra.first.params.leader0
        args.st.nodes.length 0 <
        args.st.nodes.length ∧ args.st.nodes[ProtocolDefinitions.leader
          args.st.extra.first.params.leader0 args.st.nodes.length 0]!.isSome =
            true) →
      args.st.extra.first.send = none → n.second.recvreq = none →
        cn'.recvreq.isSome = true →
      ve'.send = some
        ((q.second.nowSendableMessage ()).get!.1,
          some (q.second.nowSendableMessage ()).get!.2) := by
    intro hL hlo hvs hrq0 hrq
    obtain ⟨hl1i, msg, sigs, he, hrr, -⟩ := hnewrq hrq0 hrq
    have hns := cq1.1.mpr hrr
    have hi : (OptionalBroadcastImplementation.viewContext q ctx).interrupt () =
        .send (some (q.second.nowSendableMessage ()).get!.1)
          (q.second.nowSendableMessage ()).get!.2 := by
      simp [OptionalBroadcastImplementation.viewContext,
        OptionalBroadcastImplementation.preprepareInterrupt, hns]
    have hH : AbstractMultiview.HonestSendTransitionOk st1 tr1 := by
      simp only [AbstractMultiview.HonestSendTransitionOk, htr1b, hl1i, hi,
        true_and, hs1.2.1,
        hvs, Option.isNone_none, Option.isSome_some, and_true]
      refine ⟨?_, hst1l.mpr hlo⟩
      rw [← hL]; simp [hst1, proxy1, AbstractMultiview.leader]
    have := s1' (by rw [hvs]; rfl) (fun hvo => by
      rw [← m1]; exact hvpok hl1i (by rw [hs1.1] at hvo; exact hvo) hns) hH _ _
          hi
    simpa using this
  unfold Invar InvarHelper
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hN⟩
  all_goals (try simp only [List.length_set, hsome, f2, f3])
  · rw [hH]; exact i1
  · intro h
    rcases cs h with h | h
    · exact i2 h
    · exact hs2.2.mp (hrso h)
  · rintro ⟨h, h'⟩
    rcases s1 h with h | ⟨hH', -⟩ | ⟨-, hm⟩
    · have e : ve'.send = args.st.extra.first.send :=
        mv_nextExtra_send _ _ _ _ _ (by rw [hs1.2.1]; exact h)
      rw [e] at h'
      exact i3 ⟨h, h'⟩
    · unfold AbstractMultiview.HonestSendTransitionOk at hH'
      rw [htr1b] at hH'
      exact hst1l.mp hH'.2.2.1
    · rw [hm] at h'; simp at h'
  · intro h
    rcases s2 h with h | h
    · exact hsns (i4 h)
    · simp only [hst1, proxy1, summarize1, decide_eq_true_eq] at h; exact hsns h
  · exact s3 i5
  · rintro ⟨hlo, hrq⟩
    by_cases hvs : args.st.extra.first.send.isSome = true
    · have e : ve'.send = args.st.extra.first.send :=
        mv_nextExtra_send _ _ _ _ _ (by rw [hs1.2.1]; exact hvs)
      rw [e]; exact hvs
    have hvs0 : args.st.extra.first.send = none := by simpa using hvs
    by_cases hL : ProtocolDefinitions.leader args.st.extra.first.params.leader0
        args.st.nodes.length 0 = dest
    · rw [hL, hnd] at hrq
      simp only [Option.get!_some] at hrq
      by_cases hrq0 : n.second.recvreq = none
      · rw [hlsend hL hlo hvs0 hrq0 hrq]; rfl
      · exfalso; apply hvs
        refine i6 ⟨hlo, ?_⟩
        rw [hL, hn]; simp only [Option.get!_some]; exact
            Option.isSome_iff_ne_none.mpr hrq0
    · rw [List.getElem!_set_option] at hrq
      rw [ite_eq_right_iff.mpr (fun h => absurd h.1.symm hL)] at hrq
      exact absurd (i6 ⟨hlo, hrq⟩) hvs

  · rintro ⟨hlo, hck, hsn⟩
    have hsn0 := f4 hsn
    have hps := i7 ⟨hlo, hck, hsn0⟩
    have hvsn : args.st.extra.first.send.isSome = false := by
      by_contra hc
      have := (i11 ⟨Option.isSome_iff_ne_none.mpr (by simpa using hc), hck⟩).1
      rw [Option.isNone_iff_eq_none] at hsn0; rw [hsn0] at this; simp at this
    have hact :
        NoNodesTimedOut args.st.time args.st.extra.first args.st.nodes := by
      rintro id ⟨hid, his, hvp, -⟩
      have h' := ((i15 id ⟨hid, his⟩).2.2.2.2.1 ⟨hck, hsn0⟩).1
      rw [Option.isNone_iff_eq_none] at h'; rw [h'] at hvp; simp at hvp
    have hnp : ¬ AbstractMultiview.PerturbProtocolStable st1 tr1 := by
      unfold AbstractMultiview.PerturbProtocolStable
      rw [htr1b]
      rintro (h | ⟨-, h⟩ | ⟨-, h, -⟩)
      · exact h (hst1l.mpr hlo)
      · rw [hs1.2.1, hvsn] at h; exact Bool.false_ne_true h
      · split at h
        next val pay hi =>
          obtain ⟨_, _, _, _, _, _, _, _, hcs⟩ := hhon val pay hi
          have := (hcs (hs2.2.mpr hck)).1
          rw [Option.isNone_iff_eq_none]
              at hsn0; rw [hsn0] at this; simp at this
        · exact h
    rw [s4, decide_eq_true_eq]
    unfold AbstractMultiview.NextProtocolStable
    rw [htr1b]
    simp only
    rw [ite_eq_left]
    · exact Or.inr (Or.inl hnp)
    · refine ⟨by rw [hs1.2.1]; exact hps, ?_⟩
      simp [hst1, proxy1, summarize1, hact]

  · rw [c8]; exact i8
  · exact c9
  · rintro ⟨hs, hlo⟩
    by_cases hvs : args.st.extra.first.send.isSome = true
    · have e : ve'.send = args.st.extra.first.send :=
        mv_nextExtra_send _ _ _ _ _ (by rw [hs1.2.1]; exact hvs)
      obtain ⟨a, b, c, d⟩ := i10 ⟨hvs, hlo⟩
      have hleader :
          (args.st.nodes.set dest (some { first := vn', second := cn' }))[
          ProtocolDefinitions.leader args.st.extra.first.params.leader0
            args.st.nodes.length 0]!.get!.second.recvreq
          = args.st.nodes[ProtocolDefinitions.leader
            args.st.extra.first.params.leader0
            args.st.nodes.length 0]!.get!.second.recvreq := by
        rw [List.getElem!_set_option]
        split
        next hL =>
          obtain ⟨hL, -⟩ := hL
          rw [← hL, hn] at a ⊢
          simp only [Option.get!_some] at a ⊢
          have hr : ¬ AbstractClient.RequestReceiveOk
              (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
                pcall.second st2 dest
              (EnumeratedNetwork.transitionEvent args.crypto tr2.base) n.second := by
            intro h; unfold AbstractClient.RequestReceiveOk at h
            have := h.1; rw [Option.isNone_iff_eq_none]
                at this; rw [this] at a; simp at a
          by_cases hrso : AbstractClient.ResponseSendOk st2 tr2 n.second
          · obtain ⟨_, -, hcn⟩ := hcf.2.1 hr hrso; rw [hcn]
          · rw [hcf.2.2 hr hrso]
        · rfl
      rw [e, hleader]
      exact ⟨a, b, c, by rw [f7 _ (by rw [d]; rfl)]; exact d⟩
    · rcases s1 hs with h | ⟨hH, val, pay, hi, he⟩ | ⟨hM, -⟩
      · exact absurd h hvs
      · obtain ⟨msg, sigs, hem, hrr, hreqs, hval, hpay, hunseal, -⟩ :=
            hhon val pay hi
        have hL :
            dest = ProtocolDefinitions.leader args.st.extra.first.params.leader0
            args.st.nodes.length 0 := by
          unfold AbstractMultiview.HonestSendTransitionOk at hH
          rw [htr1b] at hH
          have := hH.2.1
          simpa [hst1, proxy1, AbstractMultiview.leader] using this
        have h2e := (hrroute hrr).2
        rw [← h2e] at hrr
        obtain ⟨msg', sigs', hem', hcn⟩ := hcf.1 hrr
        rw [h2e, hem] at hem'
        simp only [Runtime.Event.message.injEq] at hem'
        obtain ⟨rfl, rfl⟩ := hem'
        rw [← hL, hnd, he, hcn, hval, hpay]
        simp only [Option.get!_some, Option.isSome_some, true_and, hs2.1]
        refine ⟨hreqs, ?_⟩
        rw [f7 _ (by rw [hunseal]; rfl), hunseal]
      · unfold AbstractMultiview.MaliciousSendTransitionOk at hM
        rw [htr1b] at hM
        exact absurd (hst1l.mpr hlo) hM.2.1

  · rintro ⟨hs, hck⟩
    rcases s1 hs with h | ⟨-, val, pay, hi, he⟩ | ⟨hM, he⟩
    · have e : ve'.send = args.st.extra.first.send :=
        mv_nextExtra_send _ _ _ _ _ (by rw [hs1.2.1]; exact h)
      obtain ⟨a, b⟩ := i11 ⟨h, hck⟩
      rw [e, f5 a]; exact ⟨a, b⟩
    · obtain ⟨msg, sigs, -, -, -, hval, -, -, hcs⟩ := hhon val pay hi
      obtain ⟨a, b⟩ := hcs (hs2.2.mpr hck)
      rw [he, f5 a, hval]
      exact ⟨a, by simp [b]⟩
    · unfold AbstractMultiview.MaliciousSendTransitionOk at hM
      rw [htr1b] at hM
      obtain ⟨-, -, -, -, hu1, hu2⟩ := hM
      have hc := cq3 tr1.abs.msend.get!
      simp only [AbstractClient.CheckReceivedMessageOkAt, hs2.1] at hc
      simp only [OptionalBroadcastImplementation.viewContext,
        OptionalBroadcastImplementation.preprepareUnseal] at hu1 hu2 he
      split at he
      next hcr =>
        obtain ⟨a, b⟩ := hc.2 hcr (hs2.2.mpr hck)
        rw [he, f5 a]
        refine ⟨a, ?_⟩
        simp only [Option.get!_some, b, hc.1]
      · rename_i hncr; simp only [hncr, Bool.false_eq_true, ↓reduceIte,
            Option.isSome_none] at hu1

  · intro h
    rcases cr h with h' | ⟨ht, msg, sigs, he, hr⟩
    · rw [f6 h']; exact hMR _ h' (i12 h')
    · rw [hr] at h ⊢
      unfold AbstractClient.TerminateOk at ht
      rw [he] at ht
      obtain ⟨-, -, -, sid, hsl, hsid⟩ := ht
      apply hMR _ h
      have hsl' : sid < args.st.nodes.length := by
        simpa [hst2, proxy2, summarize2, nodeResponseValues] using hsl
      have hsid' : (args.st.nodes[sid]!).bind (·.second.sendresp) =
          pcall.second.response args.st.extra.second.priv dest msg sigs := by
        rw [← nodeResponseValues_getElem!]; exact hsid
      cases e : args.st.nodes[sid]! with
      | none => rw [e] at hsid'; rw [← hsid'] at h; simp at h
      | some m =>
        rw [e] at hsid'
        exact ⟨sid, hsl', by rw [e]; rfl, by rw [e]; exact hsid'⟩

  · exact c13
  · rw [f2] at c14; exact c14

theorem reachable_invar_next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args) :
    Invar args.pcall0 args.crypto args.codec (next args) := by
  rcases hb : args.tr.base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact invar_global args h1 h2 g hb
  · by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · exact invar_local args h1 h2 dest ctx l hb hv
    · have e := nextNodes_skip args (by
        intro d c l' q' hb' _
        rw [hb] at hb'
        cases hb'
        exact hv)
      rw [next_local args dest ctx l hb, e.1, e.2]
      exact h1

end OptionalBroadcastRestriction
