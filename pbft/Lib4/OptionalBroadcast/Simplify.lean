import Lib4.OptionalBroadcast.Defs

open Runtime (NodeID Time)
open Classical
open AbstractProtocol2OptionalBroadcast
  (nodes1_getElem! nodes1_length nodes2_getElem! nodes2_length
      nodes1_set nodes2_set)

namespace OptionalBroadcastRestriction

theorem validContextNodes1_iff (nodes : List (Option Node))
    (unseal_ : MultiviewAPI.UnsealQ) :
    ValidContextNodes nodes unseal_ ↔ AbstractMultiview.ValidContextNodes
      (AbstractProtocol2OptionalBroadcast.nodes1 nodes) unseal_ := by
  simp only [ValidContextNodes, AbstractMultiview.validContextNodes_iff]
  refine forall_congr' fun id => ?_
  rw [nodes1_getElem!, nodes1_length]
  cases nodes[id]! <;>
      simp [ValidContextNodeAt, AbstractMultiview.ValidContextNodeAt]

theorem simplify_next_summarize {Private : Type} (time : Time) (delay : Time)
    (extra : AbstractMultiview.ExtraState Private) (nodes : List (Option Node))
    (unseal_ : MultiviewAPI.UnsealQ) :
    summarize1 time delay extra nodes unseal_ =
      AbstractMultiview.summarize time delay extra
        (AbstractProtocol2OptionalBroadcast.nodes1 nodes) unseal_ ∧
    summarize2 nodes = AbstractClient.summarize
        (AbstractProtocol2OptionalBroadcast.nodes2 nodes) := by
  constructor
  · simp only [summarize1, AbstractMultiview.summarize,
      AbstractMultiview.Summary.mk.injEq, decide_eq_decide]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [NodesSynchronized, AbstractMultiview.NodesSynchronized,
          ClockSync, AbstractMultiview.ClockSync,
        SomeNodeStarted, AbstractMultiview.someNodeStarted_iff, NoNodesTimedOut,
        AbstractMultiview.NoNodesTimedOut, AllNodesCommitted,
          AbstractMultiview.allNodesCommitted_iff]
    · refine forall_congr' fun id => ?_
      simp only [NodeSynchronizedAt, AbstractMultiview.nodeSynchronizedAt_iff,
        nodes1_getElem!, nodes1_length]
      cases nodes[id]! with
      | none => simp
      | some n =>
        simp only [Option.isSome_some, Option.map_some, Option.get!_some]
        by_cases hv : n.first.vproof.isSome = true <;> simp [hv]
    · refine forall_congr' fun id => ?_
      simp only [ClockSyncAt, AbstractMultiview.clockSyncAt_iff,
          nodes1_getElem!, nodes1_length]
      cases nodes[id]! <;> simp
    · refine exists_congr fun id => ?_
      simp only [nodes1_getElem!, nodes1_length]
      cases nodes[id]! <;> simp
    · refine forall_congr' fun id => ?_
      simp only [NodeTimedOut, AbstractMultiview.nodeTimedOut_iff,
          nodes1_getElem!, nodes1_length]
      cases nodes[id]! <;> simp
    · refine forall_congr' fun id => ?_
      simp only [NodeCommitted, nodes1_getElem!, nodes1_length]
      cases nodes[id]! <;> simp
  · have hm : ∀ val, AllNodesResponseMatch nodes val ↔
        AbstractClient.AllNodesResponseMatch
          (AbstractProtocol2OptionalBroadcast.nodes2 nodes) val := by
      intro val
      simp
        only [AllNodesResponseMatch, AbstractClient.allNodesResponseMatch_iff,
        nodes2_getElem!, nodes2_length]
      refine forall_congr' fun id => ?_
      cases nodes[id]! <;> simp
    simp only [summarize2, AbstractClient.summarize,
      AbstractClient.Summary.mk.injEq, decide_eq_decide]
    refine ⟨?_, ?_, ?_⟩
    · apply List.ext_getElem
      · simp [nodeResponseValues, AbstractClient.nodeResponseValues]
      · intro i h1 h2
        have hi : i < nodes.length := by simpa [nodeResponseValues] using h1
        have := nodes2_getElem! nodes i
        rw [getElem!_pos (AbstractProtocol2OptionalBroadcast.nodes2 nodes) i
          (by simpa using hi), getElem!_pos nodes i hi] at this
        simp only [nodeResponseValues, AbstractClient.nodeResponseValues,
          Dafny.Seq.getElem_gen, Fin.getElem_fin]
        simp only [this]
        cases nodes[i] <;> simp
    · simp
        only [NodesUnanimousResponse, AbstractClient.nodesUnanimousResponse_iff,
        ← hm, nodes2_getElem!, nodes2_length]
      refine exists_congr fun id => ?_
      cases nodes[id]! <;> simp
    · simp only [AllSendsDelivered, AbstractClient.allSendsDelivered_iff,
        nodes2_getElem!, nodes2_length]
      refine forall_congr' fun id => ?_
      cases nodes[id]! <;> simp

theorem proxies_match {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : match args.tr.base with | .local_ .. => True | .global _ => False)
    (h2 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length
      | .global _ => True)
    (h3 : match args.tr.base with
      | .local_ dest _ _ => args.st.nodes[dest]!.isSome = true
      | .global _ => True)
    (h4 : args.qy.isSome = true)
    (h5 : QueryValidity args) :
    let pcall := applyCodec args.pcall0 args.codec
    match args.qy, args.tr.base with
    | some qy, .local_ dest _ _ =>
      let unseal_ := OptionalBroadcastImplementation.preprepareUnseal
          qy.second.checkReceivedMessage
      proxy1 unseal_ pcall args.crypto args.st args.st.nodes[dest]!.get! =
        AbstractMultiview.proxy unseal_ pcall.first args.crypto
          (AbstractProtocol2OptionalBroadcast.state1 args.st)
            args.st.nodes[dest]!.get!.first ∧
      proxy2 pcall args.crypto args.st =
        AbstractClient.proxy pcall.second args.crypto
          (AbstractProtocol2OptionalBroadcast.state2 args.st)
    | _, _ => True := by
  intro pcall
  split
  next qy dest _ _ _ _ =>
    obtain ⟨hs1, hs2⟩ :=
      simplify_next_summarize args.st.time args.st.delay args.st.extra.first
      args.st.nodes (OptionalBroadcastImplementation.preprepareUnseal
          qy.second.checkReceivedMessage)
    constructor
    · simp only [proxy1, AbstractMultiview.proxy_old,
        AbstractProtocol2OptionalBroadcast.state1,
        nodes1_length, nodes1_getElem!, Option.isSome_map, hs1]
    · simp only [proxy2, AbstractClient.proxy_old,
        AbstractProtocol2OptionalBroadcast.state2,
        nodes2_length, nodes2_getElem!, Option.isSome_map, hs2]
  · trivial

theorem contextStepOk {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args)
    (h3 : match args.tr.base with | .local_ .. => True | .global _ => False)
    (h4 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length
      | .global _ => True)
    (h5 : match args.tr.base with
      | .local_ dest _ _ => args.st.nodes[dest]!.isSome = true
      | .global _ => True) :
    args.qy.isSome = true ∧
    (match args.qy with
     | some qy =>
       let unseal_ := OptionalBroadcastImplementation.preprepareUnseal
           qy.second.checkReceivedMessage
       ValidContextNodes args.st.nodes unseal_ ∧
       AbstractMultiview.ValidContextExtra args.st.extra.first unseal_
     | none => True) := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | global g => simp at h3
  | local_ dest ctx l =>
    simp only at h1 h2 h4 h5 ⊢
    obtain ⟨hq1, hq2⟩ := h2
    cases qy with
    | none => simp_all
    | some qy =>
      simp only [Option.isSome_some, true_and]
      simp
        only [QueryValidityHelper, AbstractProtocol2OptionalBroadcast.QueryOk,
        AbstractClient.spec, AbstractClient.queryValid_old,
        AbstractProtocol2OptionalBroadcast.state2, nodes2_length,
          nodes2_getElem!,
        Option.isSome_map] at hq2
      obtain ⟨-, hq2⟩ := hq2
      simp only [h4, h5, and_self, ↓reduceIte] at hq2
      obtain ⟨-, -, hcheck, -⟩ := hq2
      simp only [Invar, InvarHelper] at h1
      obtain ⟨-, -, i3, -, -, -, -, -, -, i10, -, -, -, -, i15⟩ := h1
      have hc : ∀ p, qy.second.checkReceivedMessage p () =
          (pcall0.second
              (AbstractProtocol2OptionalBroadcast.codec2 codec)).unseal_
            st.extra.second.priv p :=
        fun p => (hcheck p).1
      constructor
      · intro id ⟨hid, hs⟩
        have hn := i15 id ⟨hid, hs⟩
        simp only [applyCodec] at hn
        obtain ⟨-, -, -, -, -, -, -, -, hn9⟩ := hn
        intro hv
        have := (hn9 hv).1
        simp only [OptionalBroadcastImplementation.preprepareUnseal, hc,
          this, ↓reduceIte, Option.isSome_some, Option.get!_some, and_self]
      · rintro ⟨hs, hs2⟩
        have hl := i3 ⟨hs, hs2⟩
        obtain ⟨-, -, -, hu⟩ := i10 ⟨hs, hl⟩
        simp only [applyCodec] at hu
        simp [OptionalBroadcastImplementation.preprepareUnseal, hc, hu]

theorem nextNodes_single {E T N C NN : Type} [Inhabited N]
    (nextNode : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C NN T → NodeID → N → N)
    (st : ProofBuilder.AbstractState E N)
    (tr : AbstractNetwork.Transition C NN T)
    (dest : Nat) (hd : dest < st.nodes.length)
    (hs : st.nodes[dest]!.isSome = true)
    (h : ∀ i n, i ≠ dest → nextNode st tr i n = n) :
    ProofBuilder.nextNodes nextNode st tr =
      st.nodes.set dest (some (nextNode st tr dest st.nodes[dest]!.get!)) := by
  apply List.ext_getElem
  · simp [ProofBuilder.nextNodes]
  · intro i h1 h2
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin,
      List.getElem_set]
    by_cases hdi : dest = i
    · subst hdi
      simp only [getElem!_pos st.nodes dest hd] at hs ⊢
      simp only [↓reduceIte]
      cases e : st.nodes[dest] with
      | none => simp [e] at hs
      | some n => simp
    · have hi : i < st.nodes.length := by simpa using h2
      simp only [hdi, ↓reduceIte]
      cases e : st.nodes[i] with
      | none => rfl
      | some n => simp [h i n (Ne.symm hdi)]

theorem nextNodes_none {E T N C NN : Type}
    (nextNode : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C NN T → NodeID → N → N)
    (st : ProofBuilder.AbstractState E N)
    (tr : AbstractNetwork.Transition C NN T)
    (h : ∀ i n, i < st.nodes.length → st.nodes[i]! = some n →
        nextNode st tr i n = n) :
    ProofBuilder.nextNodes nextNode st tr = st.nodes := by
  apply List.ext_getElem
  · simp [ProofBuilder.nextNodes]
  · intro i h1 h2
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    cases e : st.nodes[i] with
    | none => rfl
    | some n =>
      have := h i n h2 (by rw [getElem!_pos st.nodes i h2, e])
      simp [this]

theorem simplify_next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : Invar args.pcall0 args.crypto args.codec args.st)
    (h2 : QueryValidity args) :
    let spec1 := AbstractMultiview.spec (Private := P1) (Message := M1)
     (Nonce := Nonce)
    let spec2 :=
      AbstractClient.spec (PrivParams := ClientImplementation.PrivateParameters)
      (Private := P2) (Message := M2) (Nonce := Nonce)

    let tickp := AbstractProtocol2OptionalBroadcast.And spec1.Tickp spec2.Tickp

    let extra' := AbstractProtocol2OptionalBroadcast.extra args.codec args.ctx0
        (spec1.extra' args.crypto
            (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
            args.pcall0.first) (spec2.extra' args.crypto
            (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
            args.pcall0.second)
    let node' := AbstractProtocol2OptionalBroadcast.node args.codec args.ctx0
        (spec1.node' args.crypto
            (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
            args.pcall0.first) (spec2.node' args.crypto
            (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
            args.pcall0.second)

    let brtr :=
      ProofBuilder.restrictTransition OptionalBroadcastImplementation.context
      args.crypto args.codec args.ctx0 args.qy args.tr.base
    let rtr :
        AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2) :=
      { base := brtr, abs := args.tr.abs }

    (match args.tr.base with
     | .local_ dest _ _ =>
       dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true →
         node' args.st rtr dest args.st.nodes[dest]!.get! =
           (nextNodes args)[dest]!.get!
     | .global _ => True) ∧
    ProofBuilder.next tickp extra' node' args.st rtr = next args := by
  have htick : AbstractProtocol2OptionalBroadcast.And
      (AbstractMultiview.spec (Private := P1) (Message := M1)
          (Nonce := Nonce)).Tickp
      (AbstractClient.spec
          (PrivParams := ClientImplementation.PrivateParameters) (Private := P2)
          (Message := M2) (Nonce := Nonce)).Tickp args.st ↔ TickOk args.st := by
    have hn : ∀ id, AbstractMultiview.NodeTickOk
        (AbstractProtocol2OptionalBroadcast.state1
        args.st) id ↔
          NodeTickOk args.st.nodes args.st.time args.st.delay id := by
      intro id
      simp only [AbstractMultiview.nodeTickOk_iff, NodeTickOk,
        AbstractProtocol2OptionalBroadcast.state1,
        nodes1_length, nodes1_getElem!]
      cases args.st.nodes[id]! <;> simp
    simp only [AbstractProtocol2OptionalBroadcast.And, AbstractMultiview.spec,
      AbstractClient.spec, AbstractMultiview.TickOk,
        AbstractClient.TickOk, TickOk,
      AbstractMultiview.NodesTickOk, NodesTickOk, hn]
    simp only [AbstractProtocol2OptionalBroadcast.state1,
        AbstractProtocol2OptionalBroadcast.state2]
    tauto
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at htick h1 h2 ⊢
  cases base with
  | global g =>
    refine ⟨trivial, ?_⟩
    simp only [ProofBuilder.next, next, ProofBuilder.restrictTransition]
    cases g with
    | noop => simp
    | stabilize =>
      simp [AbstractProtocol2OptionalBroadcast.extra, AbstractMultiview.spec,
        AbstractClient.spec,
        AbstractMultiview.nextBase_old, AbstractClient.nextBase_old,
          AbstractProtocol2OptionalBroadcast.transition1,
        AbstractProtocol2OptionalBroadcast.transition2,
          AbstractProtocol2OptionalBroadcast.wrapTransition,
        AbstractProtocol2OptionalBroadcast.lockstep1,
          AbstractProtocol2OptionalBroadcast.lockstep2,
        AbstractProtocol2OptionalBroadcast.state1,
          AbstractProtocol2OptionalBroadcast.state2]
    | tick =>
      by_cases ht : TickOk st
      · have ht' := htick.mpr ht
        simp only [AbstractMultiview.spec, AbstractClient.spec] at ht'
        simp [ht', AbstractProtocol2OptionalBroadcast.extra,
          AbstractMultiview.spec, AbstractClient.spec,
          AbstractMultiview.nextBase_old, AbstractClient.nextBase_old,
          AbstractProtocol2OptionalBroadcast.transition1,
          AbstractProtocol2OptionalBroadcast.transition2,
          AbstractProtocol2OptionalBroadcast.wrapTransition,
          AbstractProtocol2OptionalBroadcast.lockstep1,
            AbstractProtocol2OptionalBroadcast.lockstep2,
          AbstractProtocol2OptionalBroadcast.state1,
            AbstractProtocol2OptionalBroadcast.state2, ht]
      · simp [htick, ht]
  | local_ dest ctx l =>
    by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · cases qy with
      | none => exact absurd (h2.1.mp hv) (by simp)
      | some q =>
        have hcs := contextStepOk ⟨crypto, cparams, codec, ctx0, pcall0, st,
          ⟨.local_ dest ctx l, abs⟩, some q⟩ h1 h2 trivial hv.1 hv.2
        have hpm := proxies_match ⟨crypto, cparams, codec, ctx0, pcall0, st,
          ⟨.local_ dest ctx l, abs⟩, some q⟩ trivial hv.1 hv.2 rfl h2
        simp only [Option.isSome_some, true_and] at hcs hpm
        have ht1 : AbstractProtocol2OptionalBroadcast.transition1 codec ctx0 st
            ⟨.local_ dest (OptionalBroadcastImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
                q ctx) l, abs⟩ =
            transition1 crypto codec ⟨.local_ dest ctx l, abs⟩
              ctx0 (some q) := by
          simp only [AbstractProtocol2OptionalBroadcast.transition1,
            transition1, base1,
            AbstractProtocol2OptionalBroadcast.wrapTransition,
            hv.1, hv.2, and_self, ↓reduceIte]
        have ht2 : AbstractProtocol2OptionalBroadcast.transition2 codec ctx0 st
            ⟨.local_ dest (OptionalBroadcastImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
                q ctx) l, abs⟩ =
            transition2 crypto codec ⟨.local_ dest ctx l, abs⟩
              ctx0 (some q) := by
          simp only [AbstractProtocol2OptionalBroadcast.transition2,
            transition2, base2,
            AbstractProtocol2OptionalBroadcast.wrapTransition,
            hv.1, hv.2, and_self, ↓reduceIte]
        have hl1 : ∃ l1,
            (transition1 crypto codec ⟨.local_ dest ctx l, abs⟩ ctx0
            (some q)).base =
            .local_ dest (OptionalBroadcastImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q
                ctx).first l1 := by
          simp only [transition1, base1,
              AbstractProtocol2OptionalBroadcast.lockstep1]
          cases l with
          | interrupt => exact ⟨_, rfl⟩
          | timeout t => exact ⟨_, rfl⟩
          | message c s m p => split <;> (try split) <;> exact ⟨_, rfl⟩
        have hl2 : ∃ l2,
            (transition2 crypto codec ⟨.local_ dest ctx l, abs⟩ ctx0
            (some q)).base =
            .local_ dest (OptionalBroadcastImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q
                ctx).second l2 := by
          simp only [transition2, base2,
              AbstractProtocol2OptionalBroadcast.lockstep2]
          cases l with
          | interrupt => exact ⟨_, rfl⟩
          | timeout t => exact ⟨_, rfl⟩
          | message c s m p => split <;> (try split) <;> exact ⟨_, rfl⟩
        obtain ⟨l1, hl1⟩ := hl1
        obtain ⟨l2, hl2⟩ := hl2
        have hvc : AbstractMultiview.ValidContextNodes
            (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes)
            (OptionalBroadcastImplementation.preprepareUnseal
                q.second.checkReceivedMessage) := by
          exact (validContextNodes1_iff _ _).mp hcs.1
        have hmv : ∀ id n, AbstractMultiview.nextNode
            (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec))
            crypto (AbstractProtocol2OptionalBroadcast.codec1 codec)
            (AbstractProtocol2OptionalBroadcast.state1 st)
            (transition1 crypto codec ⟨.local_ dest ctx l, abs⟩ ctx0 (some q))
              id n =
            if id = dest then
              AbstractMultiview.nextNodeLocal
                (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec))
                crypto (AbstractProtocol2OptionalBroadcast.codec1 codec)
                (AbstractMultiview.proxy
                  (OptionalBroadcastImplementation.preprepareUnseal
                      q.second.checkReceivedMessage)
                  (pcall0.first
                      (AbstractProtocol2OptionalBroadcast.codec1 codec)) crypto
                  (AbstractProtocol2OptionalBroadcast.state1 st) n)
                (transition1 crypto codec ⟨.local_ dest ctx l, abs⟩ ctx0
                    (some q))
            else n := by
          intro id n
          simp only [AbstractMultiview.nextNode, hl1]
          rfl
        have hcl : ∀ id n, AbstractClient.nextNode
            (pcall0.second (AbstractProtocol2OptionalBroadcast.codec2 codec))
            crypto (AbstractProtocol2OptionalBroadcast.codec2 codec)
            (AbstractProtocol2OptionalBroadcast.state2 st)
            (transition2 crypto codec ⟨.local_ dest ctx l, abs⟩ ctx0 (some q))
              id n =
            if id = dest then
              AbstractClient.nextNodeLocal
                (pcall0.second (AbstractProtocol2OptionalBroadcast.codec2
                codec))
                crypto (AbstractProtocol2OptionalBroadcast.codec2 codec)
                (AbstractClient.proxy (pcall0.second
                  (AbstractProtocol2OptionalBroadcast.codec2 codec))
                  crypto (AbstractProtocol2OptionalBroadcast.state2 st))
                (transition2 crypto codec ⟨.local_ dest ctx l, abs⟩
                    ctx0 (some q)) n
            else n := by
          intro id n
          simp only [AbstractClient.nextNode, hl2]
        simp only [applyCodec] at hpm
        have hn1 :
            (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes)[dest]!.get! =
            st.nodes[dest]!.get!.first := by
          rw [nodes1_getElem!]
          cases e : st.nodes[dest]! with
          | none => simp [e] at hv
          | some n => rfl
        have hn2 :
            (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes)[dest]!.get! =
            st.nodes[dest]!.get!.second := by
          rw [nodes2_getElem!]
          cases e : st.nodes[dest]! with
          | none => simp [e] at hv
          | some n => rfl
        have hv1 :
            dest < (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes).length ∧
            (AbstractProtocol2OptionalBroadcast.nodes1 st.nodes)[dest]!.isSome =
              true := by
          rw [nodes1_getElem!, nodes1_length, Option.isSome_map]; exact hv
        have hv2 :
            dest < (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes).length ∧
            (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes)[dest]!.isSome =
              true := by
          rw [nodes2_getElem!, nodes2_length, Option.isSome_map]; exact hv
        have hsum := (simplify_next_summarize st.time st.delay st.extra.first
          (st.nodes.set dest (some ⟨AbstractMultiview.nextNodeLocal
            (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec))
            crypto (AbstractProtocol2OptionalBroadcast.codec1 codec)
            (AbstractMultiview.proxy
              (OptionalBroadcastImplementation.preprepareUnseal
                  q.second.checkReceivedMessage)
              (pcall0.first (AbstractProtocol2OptionalBroadcast.codec1 codec))
                crypto
              (AbstractProtocol2OptionalBroadcast.state1 st)
                st.nodes[dest]!.get!.first)
            (transition1 crypto codec ⟨.local_ dest ctx l, abs⟩ ctx0 (some q)),
            AbstractClient.nextNodeLocal
              (pcall0.second (AbstractProtocol2OptionalBroadcast.codec2 codec))
              crypto (AbstractProtocol2OptionalBroadcast.codec2 codec)
              (AbstractClient.proxy (pcall0.second
                (AbstractProtocol2OptionalBroadcast.codec2 codec))
                crypto (AbstractProtocol2OptionalBroadcast.state2 st))
              (transition2 crypto codec ⟨.local_ dest ctx l, abs⟩ ctx0 (some q))
              st.nodes[dest]!.get!.second⟩))
          (OptionalBroadcastImplementation.preprepareUnseal
              q.second.checkReceivedMessage)).2
        rw [nodes2_set] at hsum
        have hs1n : (AbstractProtocol2OptionalBroadcast.state1 st).nodes =
          AbstractProtocol2OptionalBroadcast.nodes1 st.nodes := rfl
        have hs2n : (AbstractProtocol2OptionalBroadcast.state2 st).nodes =
          AbstractProtocol2OptionalBroadcast.nodes2 st.nodes := rfl
        have hu : (OptionalBroadcastImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q
              ctx).first.unseal_ =
          OptionalBroadcastImplementation.preprepareUnseal
            q.second.checkReceivedMessage := rfl
        simp only [ProofBuilder.next, next,
          AbstractProtocol2OptionalBroadcast.node,
          AbstractProtocol2OptionalBroadcast.extra,
            ProofBuilder.restrictTransition, ht1, ht2,
          AbstractMultiview.spec, AbstractClient.spec, nextNodes,
            nextExtra, applyCodec,
          hv.1, hv.2, and_self, ↓reduceIte, hpm]
        rw [nextNodes_single   _ _ _ dest hv.1 hv.2 (by
          intro i n hi
          simp only [AbstractProtocol2OptionalBroadcast.node, ht1, ht2, hmv,
              hcl, hi, ↓reduceIte])]
        simp only [AbstractProtocol2OptionalBroadcast.node, ht1, ht2, hmv,
          hcl, ↓reduceIte,
          AbstractMultiview.nextBase_old, AbstractClient.nextBase_old, hl1, hl2,
            hv1, hv2, hn1, hn2,
          not_true_eq_false, hsum, hs1n, hs2n, hu, not_and,
            Bool.false_eq_true, false_and]
        simp only [imp_false, not_true_eq_false, ↓reduceIte, true_implies]
        refine ⟨?_, trivial⟩
        simp [hv.1]
    · refine ⟨fun h => absurd h hv, ?_⟩
      have hnn : nextNodes ⟨crypto, cparams, codec, ctx0, pcall0, st,
          ⟨.local_ dest ctx l, abs⟩, qy⟩ = st.nodes := by
        cases qy with
        | none => rfl
        | some q => simp only [nextNodes, hv, ↓reduceIte]
      have hne : ∀ nodes', nextExtra ⟨crypto, cparams, codec, ctx0, pcall0, st,
          ⟨.local_ dest ctx l, abs⟩, qy⟩ nodes' = st.extra := by
        intro nodes'
        cases qy with
        | none => rfl
        | some q => simp only [nextExtra, hv, ↓reduceIte]
      obtain ⟨c', hc'⟩ : ∃ c', ProofBuilder.restrictTransition
          OptionalBroadcastImplementation.context crypto codec ctx0 qy
            (.local_ dest ctx l) =
          .local_ dest c' l := ⟨_, rfl⟩
      have hl1 :
          ∃ l1, (AbstractProtocol2OptionalBroadcast.transition1 codec ctx0 st
          ⟨.local_ dest c' l, abs⟩).base = .local_ dest ctx0.first l1 := by
        simp only [AbstractProtocol2OptionalBroadcast.transition1,
          AbstractProtocol2OptionalBroadcast.wrapTransition, hv, ↓reduceIte,
          AbstractProtocol2OptionalBroadcast.lockstep1]
        cases l with
        | interrupt => exact ⟨_, rfl⟩
        | timeout t => exact ⟨_, rfl⟩
        | message c s m p => split <;> (try split) <;> exact ⟨_, rfl⟩
      have hl2 :
          ∃ l2, (AbstractProtocol2OptionalBroadcast.transition2 codec ctx0 st
          ⟨.local_ dest c' l, abs⟩).base = .local_ dest ctx0.second l2 := by
        simp only [AbstractProtocol2OptionalBroadcast.transition2,
          AbstractProtocol2OptionalBroadcast.wrapTransition, hv, ↓reduceIte,
          AbstractProtocol2OptionalBroadcast.lockstep2]
        cases l with
        | interrupt => exact ⟨_, rfl⟩
        | timeout t => exact ⟨_, rfl⟩
        | message c s m p => split <;> (try split) <;> exact ⟨_, rfl⟩
      obtain ⟨l1, hl1⟩ := hl1
      obtain ⟨l2, hl2⟩ := hl2
      have hv1 : ¬ (dest <
          (AbstractProtocol2OptionalBroadcast.state1 st).nodes.length ∧
          (AbstractProtocol2OptionalBroadcast.state1 st).nodes[dest]!.isSome =
            true) := by
        simp only [AbstractProtocol2OptionalBroadcast.state1]
        rw [nodes1_getElem!, nodes1_length, Option.isSome_map]; exact hv
      have hv2 : ¬ (dest <
          (AbstractProtocol2OptionalBroadcast.state2 st).nodes.length ∧
          (AbstractProtocol2OptionalBroadcast.state2 st).nodes[dest]!.isSome =
            true) := by
        simp only [AbstractProtocol2OptionalBroadcast.state2]
        rw [nodes2_getElem!, nodes2_length, Option.isSome_map]; exact hv
      simp only [ProofBuilder.next, next, hc', hnn, hne,
        Bool.false_eq_true, false_and, ↓reduceIte]
      rw [nextNodes_none]
      · simp only [AbstractProtocol2OptionalBroadcast.extra,
          AbstractMultiview.spec,
          AbstractClient.spec, AbstractMultiview.nextBase_old,
            AbstractClient.nextBase_old, hl1, hl2, hv1,
          hv2, not_false_eq_true, ↓reduceIte]
        rfl
      · intro i n hi hn
        have hid : i ≠ dest := by
          rintro rfl
          exact hv ⟨hi, by rw [hn]; rfl⟩
        simp only [AbstractProtocol2OptionalBroadcast.node,
          AbstractMultiview.spec,
          AbstractClient.spec, AbstractMultiview.nextNode,
            AbstractClient.nextNode, hl1, hl2, hid, ↓reduceIte]

end OptionalBroadcastRestriction
