import Lib4.OptionalBroadcast.Extra

open Runtime (Time)
open EnumeratedNetwork (Cryptosystem)
open Classical
open AbstractProtocol2OptionalBroadcast
  (nodes1_getElem! nodes1_length nodes2_getElem! nodes2_length
      nodes1_set nodes2_set)

namespace OptionalBroadcastRestriction

theorem partition_find_none (part : Partition.T) :
    (SeqUtil.find part = part.length ↔ part = Partition.noneN part.length) := by
  rw [Partition.noneN_eq]
  induction part with
  | nil => simp [SeqUtil.find_nil]
  | cons a l ih =>
    rw [SeqUtil.find_cons]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.replicate_succ, List.cons.injEq, true_and, ← ih]
      omega
    · simp [List.replicate_succ]

theorem restricted_halves {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h2 : QueryValidity args) (dest : Nat) (ctx : OptionalBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    let rtr : AbstractNetwork.Transition Context Nonce
      (ExtraTransition P1 P2) :=
      { base := ProofBuilder.restrictTransition
          OptionalBroadcastImplementation.context
          args.crypto args.codec args.ctx0 args.qy args.tr.base, abs :=
            args.tr.abs }
    (AbstractProtocol2OptionalBroadcast.transition1 args.codec args.ctx0
      args.st rtr).base =
      (transition1 args.crypto args.codec args.tr args.ctx0 args.qy).base ∧
    (AbstractProtocol2OptionalBroadcast.transition2 args.codec args.ctx0
      args.st rtr).base =
      (transition2 args.crypto args.codec args.tr args.ctx0 args.qy).base := by
  intro rtr
  obtain ⟨q, hq, -, -⟩ := queryValidity_local args h2 dest ctx l hb hv
  simp only [rtr, AbstractProtocol2OptionalBroadcast.transition1,
    AbstractProtocol2OptionalBroadcast.transition2, transition1,
      transition2, hb, hq,
    ProofBuilder.restrictTransition,
      AbstractProtocol2OptionalBroadcast.wrapTransition,
    base1, base2, hv, and_self, ↓reduceIte]

theorem lockstep1_dest {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (d : Nat) (c : JoinToExample.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ c1 l1, AbstractProtocol2OptionalBroadcast.lockstep1 codec
      (.local_ d c l) = .local_ d c1 l1 := by
  simp only [AbstractProtocol2OptionalBroadcast.lockstep1]
  rcases l with _ | _ | ⟨cr, s, m, ps⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · simp only
    split <;> exact ⟨_, _, rfl⟩

theorem lockstep2_dest {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (d : Nat) (c : JoinToExample.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ c1 l1, AbstractProtocol2OptionalBroadcast.lockstep2 codec
      (.local_ d c l) = .local_ d c1 l1 := by
  simp only [AbstractProtocol2OptionalBroadcast.lockstep2]
  rcases l with _ | _ | ⟨cr, s, m, ps⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · simp only
    split <;> exact ⟨_, _, rfl⟩

theorem restricted_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    let rtr : AbstractNetwork.Transition Context Nonce
      (ExtraTransition P1 P2) :=
      { base := ProofBuilder.restrictTransition
          OptionalBroadcastImplementation.context
          args.crypto args.codec args.ctx0 args.qy args.tr.base, abs :=
            args.tr.abs }
    (∀ d c l', (AbstractProtocol2OptionalBroadcast.transition1 args.codec
        args.ctx0 args.st
        rtr).base = .local_ d c l' → ∃ c' l, args.tr.base = .local_ d c' l) ∧
    (∀ d c l', (AbstractProtocol2OptionalBroadcast.transition2 args.codec
        args.ctx0 args.st rtr).base = .local_ d c l' →
          ∃ c' l, args.tr.base = .local_ d c' l) := by
  intro rtr
  refine ⟨fun d c l' h => ?_, fun d c l' h => ?_⟩ <;>
  · simp only [rtr, AbstractProtocol2OptionalBroadcast.transition1,
      AbstractProtocol2OptionalBroadcast.transition2] at h
    rcases hb : args.tr.base with g | ⟨d', c', l⟩
    · simp [hb, ProofBuilder.restrictTransition,
            AbstractProtocol2OptionalBroadcast.wrapTransition,
        AbstractProtocol2OptionalBroadcast.lockstep1,
        AbstractProtocol2OptionalBroadcast.lockstep2] at h
    · refine ⟨c', l, ?_⟩
      simp only [hb, ProofBuilder.restrictTransition,
        AbstractProtocol2OptionalBroadcast.wrapTransition] at h
      split_ifs at h <;>
      · first
        | obtain ⟨c1, l1, e⟩ := lockstep1_dest args.codec d' _ l
          rw [e] at h
          simp only [EnumeratedNetwork.Transition.local_.injEq] at h
          rw [h.1]
        | obtain ⟨c1, l1, e⟩ := lockstep2_dest args.codec d' _ l
          rw [e] at h
          simp only [EnumeratedNetwork.Transition.local_.injEq] at h
          rw [h.1]

theorem find_mono (p q : Partition.T) (hl : q.length = p.length)
    (h : ∀ i : Nat, q[i]! = true → p[i]! = true) : SeqUtil.find p ≤
      SeqUtil.find q := by
  by_contra hc
  have hq := SeqUtil.find_spec q
  have hp := (SeqUtil.find_spec p).1
  have hlt : SeqUtil.find q < q.length := by omega
  have h1 := hq.2 hlt
  have h2 := h (SeqUtil.find q) (by rw [getElem!_pos q _ hlt]; exact h1)
  have h3 := SeqUtil.find_at p (SeqUtil.find q) (by omega)
  rw [getElem!_pos p _ (by omega)] at h2
  rw [h2] at h3; cases h3

theorem find_true (p : Partition.T) (h : SeqUtil.find p < p.length) :
    p[SeqUtil.find p]! = true := by
  rw [getElem!_pos p _ h]; exact (SeqUtil.find_spec p).2 h

theorem nodesNotStarted_getElem! (nodes : List (Option Node)) (i : Nat) :
    (nodesNotStarted nodes)[i]! = true ↔
      ∃ n, nodes[i]! = some n ∧ n.first.vproof = none := by
  by_cases h : i < nodes.length
  · rw [getElem!_pos _ i (by simpa [nodesNotStarted] using h),
        getElem!_pos nodes i h]
    simp only [nodesNotStarted, Dafny.Seq.getElem_gen, Fin.getElem_fin,
        Bool.and_eq_true]
    cases nodes[i] <;> simp
  · rw [getElem!_neg _ i (by simpa [nodesNotStarted] using h),
        getElem!_neg nodes i h]
    simp

theorem next_vproof_mono {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args)
    (i : Nat) (n n' : Node) (hn : args.st.nodes[i]! = some n)
    (hn' : (next args).nodes[i]! = some n')
    (hv : n.first.vproof.isSome = true) : n'.first.vproof.isSome = true := by
  by_cases hd : ∃ dest ctx l, args.tr.base = .local_ dest ctx l ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨dest, ctx, l, hb, hdv⟩ := hd
    exact (local_facts args h1 h2 dest ctx l hb
      hdv).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i n n' hn hn' hv
  · have e :=
        nextNodes_skip args (fun d c l q hb _ hv' => hd ⟨d, c, l, hb, hv'⟩)
    have : (next args).nodes = args.st.nodes := by
      rcases next_nodes args with h | h
      · exact h
      · rw [h, e.1]
    rw [this, hn] at hn'
    cases hn'
    exact hv

theorem proxy1_eq {P1 P2 Nonce : Type} (u : MultiviewAPI.UnsealQ)
    (pcall : PrivateCall P1 P2)
    (crypto : Cryptosystem Nonce) (st : State P1 P2) (n : Node) :
    proxy1 u pcall crypto st n = AbstractMultiview.proxy u pcall.first crypto
        (AbstractProtocol2OptionalBroadcast.state1 st) n.first := by
  obtain ⟨hs1, -⟩ :=
      simplify_next_summarize st.time st.delay st.extra.first st.nodes u
  simp only [proxy1, AbstractMultiview.proxy_old,
    AbstractProtocol2OptionalBroadcast.state1,
    nodes1_length, nodes1_getElem!, Option.isSome_map, hs1]

theorem proxy2_eq {P1 P2 Nonce : Type} (pcall : PrivateCall P1 P2)
    (crypto : Cryptosystem Nonce) (st : State P1 P2) :
    proxy2 pcall crypto st = AbstractClient.proxy pcall.second crypto
        (AbstractProtocol2OptionalBroadcast.state2 st) := by
  obtain ⟨-, hs2⟩ :=
    simplify_next_summarize st.time st.delay st.extra.first st.nodes
    (fun _ => RuntimeLibrary.futureNone)
  simp only [proxy2, AbstractClient.proxy_old,
    AbstractProtocol2OptionalBroadcast.state2,
    nodes2_length, nodes2_getElem!, Option.isSome_map, hs2]

theorem termination_unfair {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args) (hANS : AllNodesStarted args.st.nodes)
    (hne : SeqUtil.find
      (remainingResponsePartition args.st.extra args.st.nodes) ≠
      (remainingResponsePartition args.st.extra args.st.nodes).length)
    (heq : SeqUtil.find
      (remainingResponsePartition (OptionalBroadcastRestriction.next args).extra
      (OptionalBroadcastRestriction.next args).nodes) =
      SeqUtil.find (remainingResponsePartition args.st.extra args.st.nodes)) :
    let rtr : AbstractNetwork.Transition Context Nonce
      (ExtraTransition P1 P2) :=
      { base := ProofBuilder.restrictTransition
          OptionalBroadcastImplementation.context
          args.crypto args.codec args.ctx0 args.qy args.tr.base, abs :=
            args.tr.abs }
    let codec1 := AbstractProtocol2OptionalBroadcast.codec1 args.codec
    ¬ AbstractMultiview.FairHelper (args.pcall0.first codec1) args.crypto codec1
      (.terminationF (SeqUtil.find
          (remainingResponsePartition args.st.extra args.st.nodes)))
      (AbstractProtocol2OptionalBroadcast.state1 args.st)
      (AbstractProtocol2OptionalBroadcast.transition1 args.codec args.ctx0
          args.st rtr) := by
  intro rtr codec1 hF
  have h3 := reachable_invar_next args h1 h2
  set id := SeqUtil.find
      (remainingResponsePartition args.st.extra args.st.nodes) with hid
  obtain ⟨-, R2, -⟩ := response_partition_step args h1 h3
  obtain ⟨-, -, -, hs0, -, hsr0, hinv0⟩ := R2 hne
  have hidl : id < args.st.nodes.length := by
    have := (SeqUtil.find_spec
        (remainingResponsePartition args.st.extra args.st.nodes)).1
    rw [remainingResponsePartition_length] at this hne; omega
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs0
  obtain ⟨-, -, -, -, -, o6, -⟩ := hinv0 ⟨hidl, hs0⟩
  rw [hn] at o6 hsr0
  simp only [Option.get!_some] at o6 hsr0
  have hcc : n.first.ccert = none := by
    cases e : n.first.ccert with
    | none => rfl
    | some _ =>
      rw [e, Option.isNone_iff_eq_none.mp hsr0] at o6; simp at o6
  have hn1 : (AbstractProtocol2OptionalBroadcast.state1 args.st).nodes[id]! =
      some n.first := by
    simp only [AbstractProtocol2OptionalBroadcast.state1]
    rw [nodes1_getElem!, hn]; rfl
  have hTE : AbstractMultiview.TerminationEnabled
      (AbstractProtocol2OptionalBroadcast.state1 args.st)
      (AbstractProtocol2OptionalBroadcast.transition1 args.codec
          args.ctx0 args.st rtr)
      (.terminationF id) := by
    rw [AbstractMultiview.terminationEnabled_old]
    refine ⟨by simpa [AbstractProtocol2OptionalBroadcast.state1,
                AbstractMultiview.Task.dest]
        using hidl, by simp [AbstractMultiview.Task.dest, hn1],
      by simp [AbstractMultiview.Task.dest, hn1, hcc], ?_⟩
    · rw [AbstractMultiview.allNodesStarted_iff]
      rintro i ⟨hi, his⟩
      simp only [AbstractProtocol2OptionalBroadcast.state1, nodes1_length,
        nodes1_getElem!, Option.isSome_map] at hi his ⊢
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp his
      have := hANS i ⟨hi, his⟩
      rw [hm] at this ⊢
      simpa using this
  have hF' := (AbstractMultiview.fairHelper_old _ _ _ _ _ _).1 hF hTE
  generalize hT :
    (AbstractProtocol2OptionalBroadcast.transition1 args.codec args.ctx0 args.st
    rtr).base = b at hF'
  rcases b with g | ⟨d, c, l'⟩
  · exact hF'
  rcases l' with _ | _ | ⟨cr, src, m, ps⟩
  · exact hF'
  · exact hF'
  obtain ⟨rfl, hcr⟩ := hF'
  simp only [AbstractMultiview.Task.dest] at hT hcr
  have hdv : id < args.st.nodes.length ∧ args.st.nodes[id]!.isSome = true :=
      ⟨hidl, hs0⟩
  obtain ⟨c', l, hb⟩ := (restricted_local args).1 _ _ _ hT
  obtain ⟨q, hq, -, -⟩ := queryValidity_local args h2 _ c' l hb hdv
  rw [(restricted_halves args h2 _ c' l hb hdv).1] at hT
  obtain ⟨l1', hl1, hev, -⟩ :=
      base1_local args.crypto args.codec id c' l args.ctx0 q
  simp only [transition1, hb, hq, hl1, EnumeratedNetwork.Transition.local_.injEq] at hT
  obtain ⟨-, rfl, rfl⟩ := hT
  have hevt : EnumeratedNetwork.transitionEvent args.crypto (.local_ id
      (OptionalBroadcastImplementation.viewContext q c')
        (.message cr src m ps) :
        EnumeratedNetwork.Transition MultiviewAPI.Context Nonce) =
      EnumeratedNetwork.transitionEvent args.crypto args.tr.base := by
    rcases hev with h | ⟨h, -⟩
    · rw [hb]; exact h
    · cases h
  rw [hevt, hn1] at hcr
  simp only [Option.get!_some] at hcr
  have hcc' :=
    (local_facts args h1 h2 id c' l hb hdv).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    q n hq hn hcc (by rw [proxy1_eq]; exact hcr)
  obtain ⟨-, -, -, -, -, o6', -⟩ := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2 id
    ⟨by rw [next_nodes_length]; exact hidl, by
         rw [next_nodes_isSome]; exact hs0⟩
  have hlt : SeqUtil.find
      (remainingResponsePartition (OptionalBroadcastRestriction.next args).extra
      (OptionalBroadcastRestriction.next args).nodes) <
      (remainingResponsePartition (OptionalBroadcastRestriction.next args).extra
          (OptionalBroadcastRestriction.next args).nodes).length := by
    rw [heq, remainingResponsePartition_length, next_nodes_length]; exact hidl
  have ht := find_true _ hlt
  rw [heq, rrp_node _ _ _ (by rw [next_nodes_length]; exact hidl)
    (by rw [next_nodes_isSome]; exact hs0)] at ht
  rw [← o6', ht] at hcc'
  simp at hcc'

theorem request_unfair {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args) (hs : args.st.extra.second.send.isSome = true)
    (hr : args.st.extra.second.recv.isNone = true)
    (hck : args.st.extra.second.params.client < args.st.nodes.length ∧
      args.st.nodes[args.st.extra.second.params.client]!.isSome = true)
    (hne : SeqUtil.find (nodesNotStarted args.st.nodes) ≠
        (nodesNotStarted args.st.nodes).length)
    (heq : SeqUtil.find (nodesNotStarted (next args).nodes) =
      SeqUtil.find (nodesNotStarted args.st.nodes)) :
    let rtr : AbstractNetwork.Transition Context Nonce
      (ExtraTransition P1 P2) :=
      { base := ProofBuilder.restrictTransition
          OptionalBroadcastImplementation.context
          args.crypto args.codec args.ctx0 args.qy args.tr.base, abs :=
            args.tr.abs }
    let codec2 := AbstractProtocol2OptionalBroadcast.codec2 args.codec
    ¬ AbstractClient.Fair (args.pcall0.second codec2) args.crypto codec2
      (.requestF (SeqUtil.find (nodesNotStarted args.st.nodes)))
      (AbstractProtocol2OptionalBroadcast.state2 args.st)
      (AbstractProtocol2OptionalBroadcast.transition2 args.codec args.ctx0
          args.st rtr) := by
  intro rtr codec2 hF
  have h3 := reachable_invar_next args h1 h2
  set id1 := SeqUtil.find (nodesNotStarted args.st.nodes) with hid1
  have hlt : id1 < args.st.nodes.length := by
    have := (SeqUtil.find_spec (nodesNotStarted args.st.nodes)).1
    rw [← nodesNotStarted_spec] at this hne; omega
  obtain ⟨n, hn, hnv⟩ := (nodesNotStarted_getElem! _ _).mp
    (find_true _ (by rw [← nodesNotStarted_spec]; exact hlt))
  have hs0 : args.st.nodes[id1]!.isSome = true := by rw [hn]; rfl
  obtain ⟨-, -, o3, -⟩ := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 id1 ⟨hlt, hs0⟩
  rw [hn] at o3
  simp only [Option.get!_some] at o3
  have hrq : n.second.recvreq = none := by
    cases e : n.second.recvreq with
    | none => rfl
    | some _ => have := o3 (by rw [e]; rfl); rw [hnv] at this; simp at this
  have hn2 : (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes[id1]! =
      some n.second := by
    simp only [AbstractProtocol2OptionalBroadcast.state2]
    rw [nodes2_getElem!, hn]; rfl
  have hv2 :
      id1 < (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes.length ∧
      (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes[id1]!.isSome =
        true := by
    simp only [AbstractProtocol2OptionalBroadcast.state2, nodes2_length]
    rw [nodes2_getElem!, hn]; exact ⟨hlt, rfl⟩
  have hc2 :
      (AbstractProtocol2OptionalBroadcast.state2 args.st).extra.params.client <
      (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes.length ∧
      (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes[
        (AbstractProtocol2OptionalBroadcast.state2
            args.st).extra.params.client]!.isSome = true := by
    simp only [AbstractProtocol2OptionalBroadcast.state2, nodes2_length,
      nodes2_getElem!, Option.isSome_map]
    exact hck
  unfold AbstractClient.Fair AbstractClient.FairHelper at hF
  simp only [AbstractClient.ifHonest_some_eq] at hF
  simp only [hv2, hc2, and_self, ↓reduceIte, hn2, Option.isSome_some,
    Option.get!_some, true_and] at hF
  have hF' := hF ⟨hs, hr, by rw [hrq]; rfl⟩
  generalize hT :
    (AbstractProtocol2OptionalBroadcast.transition2 args.codec args.ctx0 args.st
    rtr).base = b at hF'
  rcases b with g | ⟨d, c, l'⟩
  · exact hF'
  obtain ⟨rfl, hrr⟩ := hF'
  have hdv : id1 < args.st.nodes.length ∧ args.st.nodes[id1]!.isSome = true :=
      ⟨hlt, hs0⟩
  obtain ⟨c', l, hb⟩ := (restricted_local args).2 _ _ _ hT
  rw [(restricted_halves args h2 _ c' l hb hdv).2] at hT
  have hP : AbstractClient.proxy (args.pcall0.second codec2) args.crypto
      (AbstractProtocol2OptionalBroadcast.state2 args.st) =
      proxy2 (applyCodec args.pcall0 args.codec) args.crypto args.st :=
        (proxy2_eq _ _ _).symm
  rw [← hT, hP] at hrr
  have hrq' := (local_facts args h1 h2 id1 c' l hb
      hdv).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 n hn hrr
  obtain ⟨-, -, o3', -⟩ := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2 id1
    ⟨by rw [next_nodes_length]; exact hlt, by rw [next_nodes_isSome]; exact hs0⟩
  have hvp' := o3' hrq'
  have hlt' : SeqUtil.find (nodesNotStarted (next args).nodes) <
      (nodesNotStarted (next args).nodes).length := by
    rw [heq, ← nodesNotStarted_spec, next_nodes_length]; exact hlt
  have ht := find_true _ hlt'
  rw [heq, nodesNotStarted_getElem!] at ht
  obtain ⟨n', hn', hnv'⟩ := ht
  rw [hn'] at hvp'
  simp only [Option.get!_some, hnv', Option.isSome_none, Bool.false_eq_true]
      at hvp'

theorem response_is_committable {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (st : State P1 P2) (h : Invar pcall0 crypto codec st) (j : Nat) (m : Node)
    (hm : st.nodes[j]! = some m) (hr : m.second.sendresp.isSome = true) :
    m.second.sendresp = committableViewValue st.extra := by
  obtain ⟨-, -, -, -, -, -, o7, o8, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 j
      ⟨getElem!_some_lt _ _ _ hm, by rw [hm]; rfl⟩
  rw [hm] at o7 o8
  simp only [Option.get!_some] at o7 o8
  obtain ⟨a, b⟩ := o7 hr
  rw [← (o8 a).2]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp a
  rw [hx, hy] at b ⊢
  simp only [Option.get!_some] at b
  rw [b]

theorem response_fair {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args) (hs : args.st.extra.second.send.isSome = true)
    (hr : args.st.extra.second.recv.isNone = true)
    (hck : args.st.extra.second.params.client < args.st.nodes.length ∧
      args.st.nodes[args.st.extra.second.params.client]!.isSome = true)
    (hall : SeqUtil.find
      (remainingResponsePartition args.st.extra args.st.nodes) =
      (remainingResponsePartition args.st.extra args.st.nodes).length) :
    let rtr : AbstractNetwork.Transition Context Nonce
      (ExtraTransition P1 P2) :=
      { base := ProofBuilder.restrictTransition
          OptionalBroadcastImplementation.context
          args.crypto args.codec args.ctx0 args.qy args.tr.base, abs :=
            args.tr.abs }
    let codec2 := AbstractProtocol2OptionalBroadcast.codec2 args.codec
    AbstractClient.Fair (args.pcall0.second codec2) args.crypto
      codec2 .responseF (AbstractProtocol2OptionalBroadcast.state2 args.st)
      (AbstractProtocol2OptionalBroadcast.transition2 args.codec
          args.ctx0 args.st rtr) →
    ∃ dest c cr src m ps, args.tr.base = .local_ dest c (.message cr src m ps) ∧
      dest = args.st.extra.second.params.client ∧
      AbstractClient.TerminateOk codec2
        (applyCodec args.pcall0 args.codec).second
        (proxy2 (applyCodec args.pcall0 args.codec) args.crypto args.st) dest
        (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) := by
  intro rtr codec2 hF
  obtain ⟨cn, hcn⟩ := Option.isSome_iff_exists.mp hck.2
  have hcr := all_responded args.st hall _ cn hcn
  have hun : NodesUnanimousResponse args.st.nodes := by
    refine ⟨_, hck.1, hck.2, by rw [hcn]; exact hcr, fun j ⟨hj, hjs⟩ => ?_⟩
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hjs
    rw [hm, hcn]
    simp only [Option.get!_some]
    rw [response_is_committable args.pcall0 args.crypto args.codec
      args.st h1 j m hm (all_responded args.st hall j m hm),
      ← response_is_committable args.pcall0 args.crypto args.codec args.st
        h1 _ cn hcn hcr]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hcr
    rw [hx]; rfl
  have hP : AbstractClient.proxy (args.pcall0.second codec2) args.crypto
      (AbstractProtocol2OptionalBroadcast.state2 args.st) =
      proxy2 (applyCodec args.pcall0 args.codec) args.crypto args.st :=
        (proxy2_eq _ _ _).symm
  have hc2 :
      (AbstractProtocol2OptionalBroadcast.state2 args.st).extra.params.client <
      (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes.length ∧
      (AbstractProtocol2OptionalBroadcast.state2 args.st).nodes[
        (AbstractProtocol2OptionalBroadcast.state2
            args.st).extra.params.client]!.isSome = true := by
    simp only [AbstractProtocol2OptionalBroadcast.state2, nodes2_length,
      nodes2_getElem!, Option.isSome_map]
    exact hck
  unfold AbstractClient.Fair AbstractClient.FairHelper at hF
  simp only [AbstractClient.ifHonest_some_eq] at hF
  simp only [hc2, and_self, ↓reduceIte, hP] at hF
  have hF' := hF ⟨by simp [proxy2, summarize2, hun], hs, hr, trivial⟩
  generalize hT :
    (AbstractProtocol2OptionalBroadcast.transition2 args.codec args.ctx0 args.st
    rtr).base = b at hF'
  rcases b with g | ⟨d, c, l'⟩
  · exact hF'.elim
  have hto := hF'
  unfold AbstractClient.TerminateOk at hF'
  cases hev : (EnumeratedNetwork.transitionEvent args.crypto (.local_ d c l' :
      EnumeratedNetwork.Transition ClientAPI.Context Nonce)) with
  | message msg sigs =>
    rw [hev] at hF'
    obtain ⟨-, hd, -⟩ := hF'
    have hdc : d = args.st.extra.second.params.client := hd
    subst hdc
    obtain ⟨c', l, hb⟩ := (restricted_local args).2 _ _ _ hT
    obtain ⟨q, hq, -, -⟩ := queryValidity_local args h2 _ c' l hb hck
    rw [(restricted_halves args h2 _ c' l hb hck).2] at hT
    obtain ⟨l2, hl2, hev2, -⟩ := base2_local args.crypto args.codec
      args.st.extra.second.params.client c' l args.ctx0 q
    simp only [transition2, hb, hq, hl2, EnumeratedNetwork.Transition.local_.injEq] at hT
    obtain ⟨-, rfl, rfl⟩ := hT
    have he : EnumeratedNetwork.transitionEvent args.crypto
        (.local_ args.st.extra.second.params.client
        (OptionalBroadcastImplementation.clientContext
          (EnumeratedNetwork.transitionEvent args.crypto
          (.local_ args.st.extra.second.params.client c' l)) q c') l2 :
          EnumeratedNetwork.Transition ClientAPI.Context Nonce) =
        EnumeratedNetwork.transitionEvent args.crypto args.tr.base := by
      rcases hev2 with h | ⟨h, -⟩
      · rw [hb]; exact h
      · rw [h] at hev; simp [EnumeratedNetwork.transitionEvent] at hev
    rw [he] at hev hto
    rw [hb] at hev
    rcases l with _ | _ | ⟨cr, src, m, ps⟩
    · simp [EnumeratedNetwork.transitionEvent] at hev
    · simp [EnumeratedNetwork.transitionEvent] at hev
    · exact ⟨_, c', cr, src, m, ps, hb, rfl, hto⟩
  | _ => rw [hev] at hF'; exact hF'.elim

theorem reachable_task {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args) :
    let st' := next args

    let brtr :=
      ProofBuilder.restrictTransition OptionalBroadcastImplementation.context
      args.crypto args.codec args.ctx0 args.qy args.tr.base
    let rtr :
        AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2) :=
      { base := brtr, abs := args.tr.abs }

    let spec1 :=
        AbstractMultiview.spec (Private := P1) (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractClient.spec
        (PrivParams := ClientImplementation.PrivateParameters) (Private := P2)
        (Message := M2) (Nonce := Nonce)

    let tickp := AbstractProtocol2OptionalBroadcast.And spec1.Tickp spec2.Tickp
    let fair := AbstractProtocol2OptionalBroadcast.Fair args.codec args.ctx0
        (spec1.Fair args.crypto
            (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
            args.pcall0.first) (spec2.Fair args.crypto
            (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
            args.pcall0.second)

    let apcall := interpretPrivateCall args.pcall0

    let ast := ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st
    let atr : AbstractOptionalBroadcast.Transition (Private P1 P2) Nonce :=
      { base := args.tr.base,
        abs := interpretTransition args.pcall0 args.cparams args.crypto
          args.codec args.st args.tr args.qy }

    let (amu, ctask) :=
        measure_ args.codec AbstractOptionalBroadcast.Task.task args.st
    let (amu', ctask') :=
        measure_ args.codec AbstractOptionalBroadcast.Task.task st'

    AbstractOptionalBroadcast.Fair (apcall args.codec) args.crypto args.codec
      AbstractOptionalBroadcast.Task.task ast atr ∨
    amu' < amu ∨
    (¬ ProofBuilder.Fair tickp fair ctask args.st rtr ∧
      amu = amu' ∧ ctask = ctask') := by
  intro st' brtr rtr spec1 spec2 tickp fair apcall ast atr
  generalize hM :
      measure_ args.codec AbstractOptionalBroadcast.Task.task args.st = M
  generalize hM' : measure_ args.codec AbstractOptionalBroadcast.Task.task st' =
      M'
  obtain ⟨amu, ctask⟩ := M
  obtain ⟨amu', ctask'⟩ := M'
  dsimp only
  by_cases hAF : AbstractOptionalBroadcast.Fair
    (apcall args.codec) args.crypto args.codec
    AbstractOptionalBroadcast.Task.task ast atr
  · exact Or.inl hAF
  right
  have hAF' := hAF
  simp
    only [AbstractOptionalBroadcast.Fair, AbstractOptionalBroadcast.FairHelper,
    Classical.not_imp] at hAF'
  obtain ⟨⟨hs, hr, hck, hstab⟩, hnm⟩ := hAF'
  simp only [AbstractOptionalBroadcast.proxy_old, ast,
    ProofBuilder.semiInterpretStateExtra,
    interpretExtra, si_nodes_length, si_nodes_isSome, Bool.and_eq_true,
      decide_eq_true_eq,
    Bool.not_eq_true, Option.isSome_eq_false_iff] at hs hr hck hstab
  have h3 := reachable_invar_next args h1 h2
  obtain ⟨-, -, -, -, f5, -⟩ := next_extra_frame args h1 h2
  have hs' : st'.extra.second.send.isSome = true := by rw [f5 hs]; exact hs
  have hshr :
      SeqUtil.find (remainingResponsePartition args.st.extra args.st.nodes) ≤
      SeqUtil.find (remainingResponsePartition st'.extra st'.nodes) :=
    remainingResponsePartition_shrinks args h1 h2
  have hlen : st'.nodes.length = args.st.nodes.length := next_nodes_length args
  have hrl : (remainingResponsePartition args.st.extra args.st.nodes).length =
      args.st.nodes.length := remainingResponsePartition_length _ _
  have hrl' : (remainingResponsePartition st'.extra st'.nodes).length =
      args.st.nodes.length := by rw [remainingResponsePartition_length, hlen]
  have hf' :=
      (SeqUtil.find_spec (remainingResponsePartition st'.extra st'.nodes)).1
  rw [hrl'] at hf'
  have hnl : (nodesNotStarted args.st.nodes).length = args.st.nodes.length :=
    (nodesNotStarted_spec _).symm
  have hnl' : (nodesNotStarted st'.nodes).length = args.st.nodes.length := by
    rw [← nodesNotStarted_spec, hlen]
  have hFairV : ∀ t, ProofBuilder.Fair tickp fair
      (.extraF (.view t)) args.st rtr ↔
      AbstractMultiview.FairHelper
        (args.pcall0.first (AbstractProtocol2OptionalBroadcast.codec1
        args.codec)) args.crypto
          (AbstractProtocol2OptionalBroadcast.codec1 args.codec) t
        (AbstractProtocol2OptionalBroadcast.state1 args.st)
        (AbstractProtocol2OptionalBroadcast.transition1 args.codec args.ctx0
            args.st rtr) :=
    fun _ => Iff.rfl
  have hFairC : ∀ t, ProofBuilder.Fair tickp fair
      (.extraF (.client t)) args.st rtr ↔
      AbstractClient.Fair (args.pcall0.second
        (AbstractProtocol2OptionalBroadcast.codec2 args.codec)) args.crypto
        (AbstractProtocol2OptionalBroadcast.codec2 args.codec) t
        (AbstractProtocol2OptionalBroadcast.state2 args.st)
        (AbstractProtocol2OptionalBroadcast.transition2 args.codec args.ctx0
            args.st rtr) :=
    fun _ => Iff.rfl
  have hANS' : AllNodesStarted args.st.nodes → AllNodesStarted st'.nodes := by
    rintro ha i ⟨hi, his⟩
    rw [hlen] at hi
    have his0 : args.st.nodes[i]!.isSome =
        true := by rw [← next_nodes_isSome args]; exact his
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp his0
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp his
    have := ha i ⟨hi, his0⟩
    rw [hn] at this
    rw [hn']
    exact next_vproof_mono args h1 h2 i n n' hn hn' this
  unfold measure_ at hM hM'
  simp only [hs, hs', ↓reduceIte] at hM hM'
  by_cases hid :
      SeqUtil.find (remainingResponsePartition args.st.extra args.st.nodes) <
      (remainingResponsePartition args.st.extra args.st.nodes).length
  · simp only [hid, ↓reduceIte] at hM
    rw [hrl] at hid
    by_cases hANS : AllNodesStarted args.st.nodes
    · simp only [hANS, ↓reduceIte, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM
      by_cases hid' :
          SeqUtil.find (remainingResponsePartition st'.extra st'.nodes) <
          (remainingResponsePartition st'.extra st'.nodes).length
      · simp only [hid', hANS' hANS, ↓reduceIte, Prod.mk.injEq] at hM'
        obtain ⟨rfl, rfl⟩ := hM'
        rw [hrl', hrl]
        rcases Nat.lt_or_eq_of_le hshr with hlt | heq
        · left; omega
        · right
          refine ⟨?_, by rw [heq], by rw [heq]⟩
          rw [hFairV]
          exact termination_unfair args h1 h2 hANS (by rw [hrl]; omega) heq.symm
      · simp only [hid', ↓reduceIte, Prod.mk.injEq] at hM'
        obtain ⟨rfl, rfl⟩ := hM'
        left; rw [hrl]; omega
    · simp only [hANS, ↓reduceIte, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM
      have hne1 : SeqUtil.find (nodesNotStarted args.st.nodes) ≠
          (nodesNotStarted args.st.nodes).length := by
        intro h
        apply hANS
        rintro i ⟨hi, his⟩
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp his
        have hnone := (partition_find_none _).mp h
        by_contra hv
        have : (nodesNotStarted args.st.nodes)[i]! = true :=
          (nodesNotStarted_getElem! _ _).mpr
            ⟨n, hn, by rw [hn] at hv; simpa using hv⟩
        rw [hnone, Partition.noneN_eq, getElem!_pos _ i
            (by simpa [hnl] using hi)] at this
        simp at this
      have hn1 := (SeqUtil.find_spec (nodesNotStarted args.st.nodes)).1
      have hmono : SeqUtil.find (nodesNotStarted args.st.nodes) ≤
          SeqUtil.find (nodesNotStarted st'.nodes) := by
        apply find_mono _ _ (by rw [hnl, hnl'])
        intro i hi
        obtain ⟨n', hn', hv'⟩ := (nodesNotStarted_getElem! _ _).mp hi
        have his : args.st.nodes[i]!.isSome = true := by
          rw [← next_nodes_isSome args]; change st'.nodes[i]!.isSome =
              true; rw [hn']; rfl
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp his
        refine (nodesNotStarted_getElem! _ _).mpr ⟨n, hn, ?_⟩
        by_contra hv
        have := next_vproof_mono args h1 h2 i n n' hn hn'
          (Option.isSome_iff_ne_none.mpr hv)
        rw [hv'] at this; simp at this
      have hn1' := (SeqUtil.find_spec (nodesNotStarted st'.nodes)).1
      rw [hnl'] at hn1'
      rw [hnl] at hne1 hn1
      by_cases hid' :
          SeqUtil.find (remainingResponsePartition st'.extra st'.nodes) <
          (remainingResponsePartition st'.extra st'.nodes).length
      · by_cases hANS2 : AllNodesStarted st'.nodes
        · simp only [hid', hANS2, ↓reduceIte, Prod.mk.injEq] at hM'
          obtain ⟨rfl, rfl⟩ := hM'
          left; rw [hrl', hrl, hnl]; omega
        · simp only [hid', hANS2, ↓reduceIte, Prod.mk.injEq] at hM'
          obtain ⟨rfl, rfl⟩ := hM'
          rw [hrl', hrl, hnl, hnl']
          rcases Nat.lt_or_eq_of_le hmono with hlt | heq
          · left; omega
          · right
            refine ⟨?_, by rw [heq], by rw [heq]⟩
            rw [hFairC]
            exact request_unfair args h1 h2 hs hr hck
                (by rw [hnl]; omega) heq.symm
      · simp only [hid', ↓reduceIte, Prod.mk.injEq] at hM'
        obtain ⟨rfl, rfl⟩ := hM'
        left; rw [hrl, hnl]; omega
  · simp only [hid, ↓reduceIte, Prod.mk.injEq] at hM
    obtain ⟨rfl, rfl⟩ := hM
    have hall :
        SeqUtil.find (remainingResponsePartition args.st.extra args.st.nodes) =
        (remainingResponsePartition args.st.extra args.st.nodes).length := by
      have := (SeqUtil.find_spec
          (remainingResponsePartition args.st.extra args.st.nodes)).1
      omega
    have hid' :
        ¬ SeqUtil.find (remainingResponsePartition st'.extra st'.nodes) <
        (remainingResponsePartition st'.extra st'.nodes).length := by
      rw [hrl']; rw [hall, hrl] at hshr; omega
    simp only [hid', ↓reduceIte, Prod.mk.injEq] at hM'
    obtain ⟨rfl, rfl⟩ := hM'
    right
    refine ⟨?_, rfl, rfl⟩
    rw [hFairC]
    intro hF
    obtain ⟨dest, c, cr, src, m, ps, hb, hd, hto⟩ :=
        response_fair args h1 h2 hs hr hck hall hF
    apply hnm
    simp only [atr, hb]
    subst hd
    refine ⟨rfl, ?_⟩
    rw [← hb]
    exact (terminateOk_iff args.pcall0 args.crypto args.codec args.st h1
        _ hck _).mpr hto

theorem tick_sync_strength {P1 P2 : Type} (st : State P1 P2) :
    InterpretTickSync st → InterpretSync st ∧
      InterpretSync { st with time := st.time + 1 } := by
  rintro ⟨h1, h2, h3⟩
  refine ⟨⟨?_, h2, ?_⟩, ⟨?_, h2, ?_⟩⟩
  · exact fun id hid => Nat.le_trans (h1 id hid) (Nat.le_succ _)
  · exact fun h => Nat.le_trans (h3 h) (Nat.le_succ _)
  · exact fun id hid => Nat.succ_le_succ (h1 id hid)
  · exact fun h => Nat.succ_le_succ (h3 h)

end OptionalBroadcastRestriction
